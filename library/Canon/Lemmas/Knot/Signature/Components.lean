/-
The signature of every link from a diagram, whatever the determinant.
-/
import Canon.Lemmas.Goeritz.ColouringRadical
import Canon.Lemmas.Inertia.SingularBlock
import Canon.Lemmas.Knot.BandBordered
import Canon.Lemmas.Knot.BandPositionExistence
import Canon.Lemmas.Knot.Signature.Colourings
import Canon.Lemmas.Knot.Signature.Link
import Canon.Lemmas.Knot.SkeinTriple.Diagram

/-!
# The signature of a link with any determinant

Let `S` be a Seifert matrix of a link `L` with singular `S + Sᵀ`, and `x` an integer vector of its
kernel that is not even.  Modulo `2` the kernel of `S + Sᵀ` is spanned by the classes of the
components of `L` but the last, so some component has an odd coefficient in `x`.  A band
between that component and the last one borders `S` by a column `u` and a row `v` with
`(u + v) ⬝ᵥ x` odd.  Thus the bordered matrix keeps the signature, and it loses a Fox colouring
modulo every large prime, so the oriented smoothing keeps the sum of the corner signature and the
writhe.  By induction on the number of components, twice the signature of every Seifert matrix of
a link is minus that sum.

## Main results

* `Knot.exists_isSkeinTriple_bordered_of_det_eq_zero`: the bordered matrices of the chosen band.
* `Knot.IsSeifertMatrix.signature_mul_two_eq_of_isDiagramOf`: the signature from a diagram.
-/

open scoped Manifold Matrix
open Matrix Module

namespace Knot

section ModTwo

variable {g q r : ℕ} {P : Fin g ⊕ Fin g → Fin r → ℤ} {x : Fin q → Fin r → ℤ}
  (bb : Basis ((Fin g ⊕ Fin g) ⊕ Fin q) ℤ (Fin r → ℤ))

/-- The vectors of a basis of `ℤ^r` span modulo `2`, so every vector is a combination of them. -/
theorem exists_eq_sum_cast_basis (hbb : ∀ s, bb s = Sum.elim P x s) (z : Fin r → ZMod 2) :
    ∃ c : (Fin g ⊕ Fin g) ⊕ Fin q → ZMod 2,
      z = ∑ s, c s • fun i => ((Sum.elim P x s i : ℤ) : ZMod 2) := by
  refine ⟨fun s => ((bb.repr fun i => ((z i).val : ℤ)) s : ZMod 2), funext fun i => ?_⟩
  have h := congrArg (Int.cast : ℤ → ZMod 2)
    (congrFun (bb.sum_repr fun i => ((z i).val : ℤ)) i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, hbb,
    Int.cast_natCast, ZMod.natCast_zmod_val] at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact h.symm

/-- The boundary part of a basis of `ℤ^r` is linearly independent modulo `2`. -/
theorem linearIndependent_cast_basis (hbb : ∀ s, bb s = Sum.elim P x s) :
    LinearIndependent (ZMod 2) fun k i => ((x k i : ℤ) : ZMod 2) := by
  have hcard : Fintype.card ((Fin g ⊕ Fin g) ⊕ Fin q) = r := by
    rw [← finrank_eq_card_basis bb, finrank_pi, Fintype.card_fin]
  have h : LinearIndependent (ZMod 2) fun s i => ((Sum.elim P x s i : ℤ) : ZMod 2) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun z _ => ?_) ?_
    · obtain ⟨c, rfl⟩ := exists_eq_sum_cast_basis bb hbb z
      exact Submodule.sum_mem _ fun s _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))
    · rw [hcard, finrank_pi, Fintype.card_fin]
  exact h.comp Sum.inr Sum.inr_injective

/-- **The kernel of an intersection form modulo `2`.**  If the vectors `P` carry a unimodular
skew form `K` and the vectors `x`, in its kernel, complete them to a basis of `ℤ^r`, every
vector killed by `K` modulo `2` is a combination of the `x k` modulo `2`. -/
theorem exists_eq_sum_of_mulVec_eq_zero_mod_two {K : Matrix (Fin r) (Fin r) ℤ} {σ : Fin g → ℤ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (hK : ∀ k, K *ᵥ x k = 0)
    (hP : ∀ s s', P s ⬝ᵥ K *ᵥ P s' =
      (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) s s')
    (hbb : ∀ s, bb s = Sum.elim P x s) {z : Fin r → ZMod 2}
    (hz : K.map (Int.cast : ℤ → ZMod 2) *ᵥ z = 0) :
    ∃ a : Fin q → ZMod 2, z = ∑ k, a k • fun i => ((x k i : ℤ) : ZMod 2) := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_cast_basis bb hbb z
  have hcast : ∀ y : Fin r → ℤ, K.map (Int.cast : ℤ → ZMod 2) *ᵥ (fun i => (y i : ZMod 2)) =
      fun i => (((K *ᵥ y) i : ℤ) : ZMod 2) := fun y => by
    ext i
    simp [mulVec, dotProduct]
  have hσ2 : ∀ k, (σ k : ZMod 2) = 1 := fun k => by
    rcases hσ k with h | h <;> simp [h, ZMod.neg_eq_self_mod_two]
  have h0 : ∀ t, c (Sum.inl t) = 0 := by
    intro t
    have h := congrArg (fun y => (fun i => ((P t.swap i : ℤ) : ZMod 2)) ⬝ᵥ y) hz
    simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, dotProduct_zero,
      hcast, smul_eq_mul] at h
    have hJ : ∀ s, (fun i => ((P t.swap i : ℤ) : ZMod 2)) ⬝ᵥ
        (fun i => (((K *ᵥ Sum.elim P x s) i : ℤ) : ZMod 2)) =
          if s = Sum.inl t then 1 else 0 := by
      intro s
      rw [show (fun i => ((P t.swap i : ℤ) : ZMod 2)) ⬝ᵥ
          (fun i => (((K *ᵥ Sum.elim P x s) i : ℤ) : ZMod 2)) =
            ((P t.swap ⬝ᵥ K *ᵥ Sum.elim P x s : ℤ) : ZMod 2) by simp [dotProduct]]
      rcases s with s | k
      · rw [Sum.elim_inl, hP]
        rcases t with t | t <;> rcases s with s | s <;>
          simp [Matrix.diagonal_apply, apply_ite (Int.cast : ℤ → ZMod 2), hσ2,
            ZMod.neg_eq_self_mod_two, eq_comm]
      · simp [hK k]
    simpa [hJ] using h
  refine ⟨fun k => c (Sum.inr k), ?_⟩
  rw [Fintype.sum_sum_type]
  simp [h0]

end ModTwo

variable {n : ℕ}

/-- A singular integer matrix kills a vector that is not even. -/
theorem exists_mulVec_eq_zero_of_det_eq_zero {r : ℕ} {M : Matrix (Fin r) (Fin r) ℤ}
    (hM : M.det = 0) :
    ∃ x : Fin r → ℤ, M *ᵥ x = 0 ∧ (fun i => (x i : ZMod 2)) ≠ 0 := by
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 hM
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  obtain ⟨x, hx, hgcd⟩ :=
    Finset.extract_gcd v (s := Finset.univ) ⟨i₀, Finset.mem_univ _⟩
  refine ⟨x, ?_, fun h => ?_⟩
  · have hg : Finset.univ.gcd v ≠ 0 := fun h0 =>
      hi₀ (by rw [hx i₀ (Finset.mem_univ _), h0, zero_mul]; rfl)
    have hvx : v = Finset.univ.gcd v • x := funext fun i => hx i (Finset.mem_univ i)
    rw [hvx, mulVec_smul] at hMv
    exact (smul_eq_zero.1 hMv).resolve_left hg
  · have h2 : (2 : ℤ) ∣ Finset.univ.gcd x := Finset.dvd_gcd fun i _ =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).1 (congrFun h i)
    rw [hgcd] at h2
    norm_num at h2

/-- **A band that sees the kernel.**  A link `L` of `n + 2` components with a Seifert matrix `S`
of singular `S + Sᵀ` is isotopic to the third link of a skein triple `(L₊, L₋, L₀)` such that
`L₊` has a Seifert matrix `S` bordered by `u`, `v`, `c`, and `(u + v) ⬝ᵥ x` is odd for an
integer vector `x` killed by `S + Sᵀ`. -/
theorem exists_isSkeinTriple_bordered_of_det_eq_zero
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) (hdet : (S + Sᵀ).det = 0) :
    ∃ (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2))
      (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (u v : Fin r → ℤ) (c : ℤ)
      (x : Fin r → ℤ),
      L.IsotopicB L0 ∧ IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0 ∧
      IsSeifertMatrix L0 S ∧
      IsSeifertMatrix Lp (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => u i)
          (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c))) ∧
      (S + Sᵀ) *ᵥ x = 0 ∧ (((u + v) ⬝ᵥ x : ℤ) : ZMod 2) = 1 := by
  obtain ⟨xc, F, g, P, σ, st, hσ, hK, hP, bb, hbb⟩ := hS.exists_isSeifertState
  obtain ⟨x, hAx, hx2⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdet
  have hsub : ∀ {m : ℕ} (T : Matrix (Fin m) (Fin m) ℤ),
      (T - Tᵀ).map (Int.cast : ℤ → ZMod 2) = (T + Tᵀ).map Int.cast := fun T => by
    ext i j
    simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  -- the kernel vector modulo `2` in the classes of the components
  obtain ⟨a, ha⟩ := exists_eq_sum_of_mulVec_eq_zero_mod_two bb hσ (fun k => hK k.castSucc) hP hbb
    (z := fun i => (x i : ZMod 2)) (by
      rw [hsub]
      ext i
      have h := congrArg (Int.cast : ℤ → ZMod 2) (congrFun hAx i)
      simpa [mulVec, dotProduct] using h)
  obtain ⟨k₀, hk₀⟩ : ∃ k, a k ≠ 0 := by
    by_contra! h
    exact hx2 (by rw [ha]; simp [h])
  have hij : k₀.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last k₀).ne
  obtain ⟨L0, F0, st0, hpos⟩ := st.exists_isBandPosition hij
  obtain ⟨Lp, Lm, u, v, c, hT, hp, -, hrad⟩ := hpos.exists_isSkeinTriple_bordered hij st0
  refine ⟨L0, Lp, Lm, u, v, c, x, st0.1, hT, st0.isSeifertMatrix, hp, hAx, ?_⟩
  set w : Fin r → ZMod 2 := fun i => (((u + v) i : ℤ) : ZMod 2) with hw
  set X : Fin (n + 1) → Fin r → ZMod 2 := fun k i => (xc k.castSucc i : ZMod 2) with hX
  have hwX : ∀ k, k ≠ k₀ → w ⬝ᵥ X k = 0 := by
    intro k hk
    have h := congrArg (Int.cast : ℤ → ZMod 2)
      (hrad k.castSucc (fun h => hk (Fin.castSucc_injective _ h))
        (Fin.castSucc_lt_last k).ne)
    simp only [dotProduct, Int.cast_sum, Int.cast_mul] at h
    simp only [hw, hX, dotProduct, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, h]
    exact CharTwo.add_self_eq_zero _
  -- the class of the chosen component is seen, by the count of the classes after the band
  have hk₀1 : w ⬝ᵥ X k₀ = 1 := by
    by_contra hne
    have hall : ∀ k, w ⬝ᵥ X k = 0 := fun k => by
      by_cases hk : k = k₀
      · subst hk
        exact ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_right hne
      · exact hwX k hk
    obtain ⟨xc', -, g', P', σ', -, hσ', hK', hP', bb', hbb'⟩ := hp.exists_isSeifertState
    set B := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => u i)
        (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c)) with hB
    let ext : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin (r + 1) → ZMod 2) :=
      { toFun := fun y => Sum.elim y 0 ∘ finSumFinEquiv.symm
        map_add' := fun y y' => funext fun i => by
          rcases h : finSumFinEquiv.symm i <;> simp [h]
        map_smul' := fun t y => funext fun i => by
          rcases h : finSumFinEquiv.symm i <;> simp [h] }
    have hext : Function.Injective ext := fun y y' h => funext fun i => by
      simpa [ext] using congrFun h (finSumFinEquiv (Sum.inl i))
    have hker : ∀ k, (B - Bᵀ).map (Int.cast : ℤ → ZMod 2) *ᵥ ext (X k) = 0 := by
      intro k
      rw [hsub]
      have hblock : (B + Bᵀ).map (Int.cast : ℤ → ZMod 2) =
          (Matrix.fromBlocks ((S + Sᵀ).map (Int.cast : ℤ → ZMod 2)) (Matrix.of fun i _ => w i)
            (Matrix.of fun _ i => w i) (Matrix.of fun _ _ => ((c + c : ℤ) : ZMod 2))).submatrix
              finSumFinEquiv.symm finSumFinEquiv.symm := by
        ext i j
        simp only [hB, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply]
        rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
          simp [hw, add_comm]
      have hXA : (S + Sᵀ).map (Int.cast : ℤ → ZMod 2) *ᵥ X k = 0 := by
        rw [← hsub]
        ext i
        have h := congrArg (Int.cast : ℤ → ZMod 2) (congrFun (hK k.castSucc) i)
        simpa [hX, mulVec, dotProduct] using h
      rw [hblock, submatrix_mulVec_equiv]
      show (_ *ᵥ (Sum.elim (X k) 0 ∘ finSumFinEquiv.symm ∘ finSumFinEquiv.symm.symm)) ∘ _ = 0
      rw [Equiv.symm_symm, Equiv.symm_comp_self, Function.comp_id, fromBlocks_mulVec]
      funext i
      rcases h : finSumFinEquiv.symm i with j | j <;> simp [h, hXA]
      exact hall k
    choose α hα using fun k =>
      exists_eq_sum_of_mulVec_eq_zero_mod_two bb' hσ' (fun k => hK' k.castSucc) hP' hbb' (hker k)
    have hli : LinearIndependent (ZMod 2) fun k => ext (X k) :=
      (linearIndependent_cast_basis bb hbb).map' ext (LinearMap.ker_eq_bot.2 hext)
    set Y : Fin n → Fin (r + 1) → ZMod 2 := fun k i => (xc' k.castSucc i : ZMod 2)
    have hspan : Set.range (fun k => ext (X k)) ⊆ Submodule.span (ZMod 2) (Set.range Y) := by
      rintro _ ⟨k, rfl⟩
      show ext (X k) ∈ Submodule.span (ZMod 2) (Set.range Y)
      rw [hα k]
      exact Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have h1 := finrank_span_eq_card hli
    have h2 := Submodule.finrank_mono (Submodule.span_le.2 hspan)
    have h3 := finrank_range_le_card (R := ZMod 2) Y
    rw [h1, Fintype.card_fin] at h2
    unfold Set.finrank at h3
    rw [Fintype.card_fin] at h3
    omega
  calc (((u + v) ⬝ᵥ x : ℤ) : ZMod 2) = w ⬝ᵥ fun i => (x i : ZMod 2) := by simp [hw, dotProduct]
    _ = ∑ k, a k * (w ⬝ᵥ X k) := by rw [ha]; simp [dotProduct_sum, dotProduct_smul, hX]
    _ = a k₀ * (w ⬝ᵥ X k₀) := Finset.sum_eq_single k₀ (fun k _ hk => by rw [hwX k hk, mul_zero])
        fun h => absurd (Finset.mem_univ _) h
    _ = 1 := by
        rw [hk₀1, mul_one]
        exact ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_left hk₀

/-- A bordered symmetric matrix over a field whose column does not vanish on the kernel of the
block kills fewer vectors than the block. -/
theorem natCard_ker_fromBlocks_lt {K : Type*} [Field K] [Finite K] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) K} (hA : A.IsSymm) {b : Fin r → K} {d : K} {x : Fin r → K}
    (hx : A *ᵥ x = 0) (hbx : b ⬝ᵥ x ≠ 0) :
    Nat.card {z : Fin (r + 1) → K // (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => b i)
          (Matrix.of fun (_ : Fin 1) j => b j) (Matrix.of fun _ _ => d))) *ᵥ z = 0} <
      Nat.card {z : Fin r → K // A *ᵥ z = 0} := by
  classical
  have := Fintype.ofFinite K
  have key : ∀ z : Fin (r + 1) → K, (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Fin 1) => b i)
          (Matrix.of fun (_ : Fin 1) j => b j) (Matrix.of fun _ _ => d))) *ᵥ z = 0 →
      z (finSumFinEquiv (Sum.inr 0)) = 0 ∧
        A *ᵥ (z ∘ finSumFinEquiv ∘ Sum.inl) = 0 ∧ b ⬝ᵥ (z ∘ finSumFinEquiv ∘ Sum.inl) = 0 := by
    intro z hz
    set y := z ∘ finSumFinEquiv ∘ Sum.inl
    set t := z (finSumFinEquiv (Sum.inr 0))
    have hsum : ∀ i, (A *ᵥ y) i + b i * t = 0 := fun i => by
      have h := congrFun hz (finSumFinEquiv (Sum.inl i))
      rw [Matrix.reindex_apply, submatrix_mulVec_equiv] at h
      simpa [fromBlocks_mulVec, mulVec, dotProduct, y, t] using h
    have h0 : b ⬝ᵥ y + d * t = 0 := by
      have h := congrFun hz (finSumFinEquiv (Sum.inr 0))
      rw [Matrix.reindex_apply, submatrix_mulVec_equiv] at h
      simpa [fromBlocks_mulVec, mulVec, dotProduct, y, t] using h
    have hAy : A *ᵥ y = -(t • b) := funext fun i => by
      simpa [mul_comm] using eq_neg_of_add_eq_zero_left (hsum i)
    have hxAy : x ⬝ᵥ A *ᵥ y = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, hx, zero_dotProduct]
    rw [hAy, dotProduct_neg, neg_eq_zero, dotProduct_smul, smul_eq_mul, dotProduct_comm,
      mul_eq_zero] at hxAy
    have ht : t = 0 := hxAy.resolve_right hbx
    exact ⟨ht, by rw [hAy, ht, zero_smul, neg_zero], by rwa [ht, mul_zero, add_zero] at h0⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem
    (fun z => ⟨z.1 ∘ finSumFinEquiv ∘ Sum.inl, (key z.1 z.2).2.1⟩) (fun z z' h => ?_)
    (b := ⟨x, hx⟩) ?_
  · refine Subtype.ext (funext fun i => ?_)
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · exact congrFun (congrArg Subtype.val h) i
    · obtain rfl := Subsingleton.elim i 0
      rw [(key z.1 z.2).1, (key z'.1 z'.2).1]
  · rintro ⟨z, hz⟩
    refine hbx ?_
    have e : z.1 ∘ finSumFinEquiv ∘ Sum.inl = x := congrArg Subtype.val hz
    rw [← e]
    exact (key z.1 z.2).2.2

/-- **The signature of a link from a diagram.**  Twice the signature of each Seifert matrix of a
link is minus the sum of the corner signature and the writhe of each of its diagrams, whatever the
determinant. -/
theorem IsSeifertMatrix.signature_mul_two_eq_of_isDiagramOf {m : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) {P : Diagram.PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature * 2 =
      -(Goeritz.cornerSig P + P.writhe o) := by
  induction m generalizing r P with
  | zero => exact hS.signature_eq_of_isDiagramOf one_pos hS.det_add_transpose_ne_zero hP
  | succ m ih =>
    by_cases hdet : (S + Sᵀ).det = 0
    swap
    · exact hS.signature_eq_of_isDiagramOf (m + 1).succ_pos hdet hP
    obtain ⟨L0, Lp, Lm, u, v, c, x, hiso, hT, hS0, hSp, hx, hodd⟩ :=
      exists_isSkeinTriple_bordered_of_det_eq_zero hS hdet
    obtain ⟨Pp, Pm, Pz, hPMZ, hDp, -, hDz⟩ := hT.exists_isSkeinTriple_diagram
    rw [← KhovanovB.cornerSig_add_writhe_eq (hP.of_isotopic hiso) hDz]
    set bx := (u + v) ⬝ᵥ x with hbx
    have hbx0 : bx ≠ 0 := fun h => by rw [h, Int.cast_zero] at hodd; exact zero_ne_one hodd
    set B := Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks S (Matrix.of fun i (_ : Fin 1) => u i)
        (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun _ _ => c)) with hB
    have hblock : ∀ {R : Type} [CommRing R], (B + Bᵀ).map (Int.cast : ℤ → R) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((S + Sᵀ).map (Int.cast : ℤ → R))
            (Matrix.of fun i (_ : Fin 1) => (((u + v) i : ℤ) : R))
            (Matrix.of fun (_ : Fin 1) i => (((u + v) i : ℤ) : R))
            (Matrix.of fun _ _ => ((c + c : ℤ) : R))) := by
      intro R _
      ext i j
      simp only [hB, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
        simp [add_comm]
    have hker : ∀ {R : Type} [CommRing R],
        (S + Sᵀ).map (Int.cast : ℤ → R) *ᵥ (fun i => (x i : R)) = 0 := by
      intro R _
      ext i
      have h := congrArg (Int.cast : ℤ → R) (congrFun hx i)
      simpa [mulVec, dotProduct] using h
    have hdot : ∀ {R : Type} [CommRing R],
        (fun i => (((u + v) i : ℤ) : R)) ⬝ᵥ (fun i => (x i : R)) = (bx : R) := by
      intro R _
      simp [hbx, dotProduct]
    -- the signature of the bordered matrix is that of `S`
    have hsigp := ih hSp hDp
    have hsig : ((B + Bᵀ).map (Int.cast : ℤ → ℝ)).signature =
        ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature := by
      have hH := isHermitian_map_add_transpose B
      rw [hblock, Matrix.reindex_apply] at hH
      rw [hblock, Matrix.reindex_apply, Matrix.signature_submatrix_equiv]
      refine signature_fromBlocks_eq_of_mulVec_eq_zero (isHermitian_map_add_transpose S)
        ((Matrix.isHermitian_submatrix_equiv _).1 hH) (hker (R := ℝ)) ?_
      simp only [Matrix.of_apply]
      rw [hdot]
      exact Int.cast_ne_zero.2 hbx0
    rw [hsig] at hsigp
    -- the smoothing gains colourings
    have hw := hPMZ.writhe_zero
    obtain ⟨k, hk, -, o', -, rfl⟩ := hPMZ
    have e := Diagram.PD.orientedState_of_sign_eq_one Pp.1 Pp.2 k hk
    obtain ⟨N, hN⟩ := Goeritz.exists_forall_cornerSig_resolve_false_eq k
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (N + bx.natAbs + 3)
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hbp : (bx : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hd
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hbx0) (Int.natCast_dvd.1 hd)
      omega
    have hlt : Pp.1.numFoxColourings p <
        (Pp.1.resolve k (Pp.1.orientedState Pp.2 k)).numFoxColourings p := by
      rw [hSp.numFoxColourings_eq_mul_natCard_ker hDp,
        hS0.numFoxColourings_eq_mul_natCard_ker hDz, hblock]
      exact Nat.mul_lt_mul_of_pos_left (natCard_ker_fromBlocks_lt
        (Matrix.IsSymm.ext fun i j => by simp [add_comm]) (hker (R := ZMod p))
        (by rw [hdot]; exact hbp)) hp.pos
    simp only at hlt hw ⊢
    have hcs : Goeritz.cornerSig (Pp.1.resolve k (Pp.1.orientedState Pp.2 k)) =
        Goeritz.cornerSig Pp.1 + 1 := by
      rw [e] at hlt ⊢
      exact hN p hp (by omega) hlt
    omega

end Knot
