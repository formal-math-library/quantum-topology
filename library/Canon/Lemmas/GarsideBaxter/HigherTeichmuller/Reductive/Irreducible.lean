/-
Positive representations are irreducible.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.ArcFrame
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.AdReductive

/-!
# Positive representations are irreducible

A subspace stable under the lifts of two elements with axes without common end is trivial: in the
frame of one axis the line and the hyperplane of every other flag of the positive map avoid all
the coordinate subspaces, and a stable subspace contains the line of the attracting flag of the
second element or lies in the hyperplane of its repelling flag.

## Main statements

* `GarsideBaxter.HigherTeichmuller.eq_bot_or_eq_top_of_axes`
-/

open Matrix FockGoncharov Projectivization GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_pos)

namespace GarsideBaxter.HigherTeichmuller

/-- A subspace stable under a diagonal matrix with distinct entries contains the basis vectors of
the coordinates that do not vanish on it. -/
lemma single_mem_of_diagonal {m : ℕ} {d : Fin m → ℝ} (hd : Function.Injective d)
    {V : Submodule ℝ (Fin m → ℝ)} (hV : ∀ v ∈ V, diagonal d *ᵥ v ∈ V) {v : Fin m → ℝ}
    (hv : v ∈ V) {i : Fin m} (hi : v i ≠ 0) : Pi.single i 1 ∈ V := by
  let y : Fin m → ℝ := fun k => if k = i then 1 else 0
  have h := mem_of_mem_of_eigenbasis (Pi.basisFun ℝ (Fin m)) (T := (diagonal d).mulVecLin)
    (S := (diagonal y).mulVecLin) (x := d) (y := y)
    (fun k => by simp [← Pi.single_smul])
    (fun k => by simp [← Pi.single_smul])
    (fun k l hkl => by rw [hd hkl]) hV v hv
  have e : diagonal y *ᵥ v = v i • Pi.single i 1 := by
    funext k
    rcases eq_or_ne k i with rfl | hk <;> simp [mulVec_diagonal, y, *]
  rw [mulVecLin_apply, e] at h
  simpa [smul_smul, inv_mul_cancel₀ hi] using V.smul_mem (v i)⁻¹ h

/-- Three distinct points are positively ordered in this or in the other order. -/
lemma isInPositiveOrder_three {a b c : ℙ ℝ (Fin 2 → ℝ)} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : IsInPositiveOrder ![a, b, c] ∨ IsInPositiveOrder ![b, a, c] := by
  induction a using Projectivization.ind with
  | h p hp =>
  induction b using Projectivization.ind with
  | h q hq =>
  induction c using Projectivization.ind with
  | h r hr =>
  have key : ∀ (v w : Fin 2 → ℝ) (hv : v ≠ 0) (hw : w ≠ 0), mk ℝ v hv ≠ mk ℝ w hw →
      ∃ (w' : Fin 2 → ℝ) (hw' : w' ≠ 0), mk ℝ w hw = mk ℝ w' hw' ∧ crossValue v w' < 0 := by
    intro v w hv hw hne
    rcases lt_trichotomy (crossValue v w) 0 with h | h | h
    · exact ⟨w, hw, rfl, h⟩
    · refine absurd ?_ hne
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
      refine mk_eq_of_eq_smul hv hw (v k / w k) (funext fun l => ?_)
      simp only [crossValue] at h
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
      fin_cases k <;> fin_cases l <;> simp <;> linarith
    · refine ⟨-w, neg_ne_zero.2 hw, mk_eq_of_eq_smul _ _ (-1) (by simp), ?_⟩
      simp only [crossValue, Pi.neg_apply] at h ⊢
      linarith
  obtain ⟨q', hq', eq', h01⟩ := key p q hp hq hab
  obtain ⟨r', hr', er', h02⟩ := key p r hp hr hac
  rcases lt_trichotomy (crossValue q' r') 0 with h12 | h12 | h12
  · refine .inl ((isInPositiveOrder_iff _).2 ⟨![p, q', r'], fun i => ?_, fun i j hij => ?_⟩)
    · fin_cases i <;> first | exact ⟨hp, rfl⟩ | exact ⟨hq', eq'⟩ | exact ⟨hr', er'⟩
    · fin_cases i <;> fin_cases j <;> simp_all
  · refine absurd ?_ hbc
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hr'
    rw [eq', er']
    refine mk_eq_of_eq_smul hq' hr' (q' k / r' k) (funext fun l => ?_)
    simp only [crossValue] at h12
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
    fin_cases k <;> fin_cases l <;> simp <;> linarith
  · refine .inr ((isInPositiveOrder_iff _).2 ⟨![-q', p, r'], fun i => ?_, fun i j hij => ?_⟩)
    · fin_cases i <;> first | exact ⟨hp, rfl⟩ | exact ⟨hr', er'⟩ |
        exact ⟨neg_ne_zero.2 hq', eq'.trans (mk_eq_of_eq_smul _ _ (-1) (by simp))⟩
    · simp only [crossValue] at h01 h02 h12
      fin_cases i <;> fin_cases j <;> simp_all [crossValue]; linarith

variable {n : ℕ}

/-- In the frame of a positive triple `(x, y, z)` whose first two flags are fixed by a
diagonalisable element with distinct eigenvalues, a proper stable subspace neither contains the
line of `z` nor lies in its hyperplane. -/
lemma line_hyperplane_of_isPositiveTuple {x y z : RealFlag (n + 1)} {A P : GL (Fin (n + 1)) ℝ}
    {d : Fin (n + 1) → ℝ} (hP : ((P * A * P⁻¹ : GL (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = diagonal d) (hd : Function.Injective d)
    (hx : A • x = x) (hy : A • y = y) (h3 : IsPositiveTuple ![x, y, z])
    {U : Submodule ℝ (Fin (n + 1) → ℝ)} (hU : ∀ v ∈ U, A.1 *ᵥ v ∈ U) (hbot : U ≠ ⊥)
    (htop : U ≠ ⊤) :
    (∀ g : GL (Fin (n + 1)) ℝ, g • z = plusFlag (n + 1) → (g⁻¹).1 *ᵥ Pi.single 0 1 ∉ U) ∧
      ∀ g : GL (Fin (n + 1)) ℝ, g • z = minusFlag (n + 1) → ∃ v ∈ U, (g.1 *ᵥ v) 0 ≠ 0 := by
  obtain ⟨h, u', hu', hh⟩ := h3
  set u := u' 0
  have hu : IsTotallyPositiveUnipotent u := hu' 0
  have hx' : h • x = plusFlag (n + 1) := by simpa using hh 0
  have hy' : h • y = minusFlag (n + 1) := by simpa using hh 1
  have hz : h • z = u • minusFlag (n + 1) := by simpa [List.range_succ, u] using hh 2
  set t := h * A * h⁻¹
  have ht : (t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).IsDiag := by
    apply isDiag_of_smul_eq_self
    · rw [mul_smul, mul_smul, ← hx', inv_smul_smul, hx]
    · rw [mul_smul, mul_smul, ← hy', inv_smul_smul, hy]
  have htinj : Function.Injective fun i => t i i := by
    -- both diagonals are the roots of the characteristic polynomial of `A`
    have hroots : ∀ f : Fin (n + 1) → ℝ,
        (diagonal f).charpoly.roots = Finset.univ.val.map f := fun f => by
      rw [charpoly_diagonal, Finset.prod_eq_multiset_prod,
        ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f), Multiset.map_map]
      rfl
    have e : Finset.univ.val.map (fun i => t i i) = Finset.univ.val.map d := by
      rw [← hroots, ← hroots, ← hP, show (diagonal fun i => t i i) = t.1 from ht.diagonal_diag,
        Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul]
      simp [Matrix.charpoly_units_conj]
    have hnd := (Finset.univ (α := Fin (n + 1))).nodup.map hd
    exact fun i j hij => Multiset.inj_on_of_nodup_map (e ▸ hnd) i (Finset.mem_univ i) j
      (Finset.mem_univ j) hij
  set V := U.map h.1.mulVecLin
  have hV : ∀ v ∈ V, diagonal (fun i => t i i) *ᵥ v ∈ V := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, hU v hv, ?_⟩
    rw [show (diagonal fun i => t i i) = (t : Matrix _ _ ℝ) from ht.diagonal_diag]
    simp [t, mulVec_mulVec, mul_assoc]
  refine ⟨fun g hg hmem => htop ?_, fun g hg => ?_⟩
  · -- the line
    set w : GL (Fin (n + 1)) ℝ := revFrame with hw
    have hwm : minusFlag (n + 1) = w • plusFlag (n + 1) := minusFlag_eq_smul_plusFlag
    obtain ⟨T, hT⟩ : ∃ T, T = w⁻¹ * u⁻¹ * h * g⁻¹ := ⟨_, rfl⟩
    have hfix : T • plusFlag (n + 1) = plusFlag (n + 1) := by
      rw [hT, mul_smul, show g⁻¹ • plusFlag (n + 1) = z by rw [← hg, inv_smul_smul], mul_smul, hz,
        mul_smul, inv_smul_smul, hwm, inv_smul_smul]
    have hTri := (smul_plusFlag_eq_self_iff T).1 hfix
    have hT0 : T.1 0 0 ≠ 0 := fun h0 => T.det_ne_zero <|
      (det_of_isUpperTriangular hTri).trans (Finset.prod_eq_zero (Finset.mem_univ 0) h0)
    have hcol : T.1 *ᵥ Pi.single 0 1 = T.1 0 0 • Pi.single 0 1 := by
      funext i
      rw [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · simp [hi, hTri (show (0 : Fin (n + 1)) < i from Fin.pos_iff_ne_zero.2 hi)]
    have hall : ∀ i, (h.1 *ᵥ ((g⁻¹).1 *ᵥ Pi.single 0 1)) i ≠ 0 := fun i => by
      have hhg : h * g⁻¹ = u * w * T := by simp [hT, mul_assoc]
      rw [mulVec_mulVec, ← Units.val_mul, hhg, Units.val_mul, ← mulVec_mulVec, hcol, mulVec_smul,
        Units.val_mul, ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
      refine mul_ne_zero hT0 ?_
      have hwe : w.1 *ᵥ Pi.single 0 1 = Pi.single (Fin.last n) 1 := by
        funext k
        simp [hw, revFrame, Pi.single_apply, Fin.rev_eq_iff, eq_comm]
      rw [hwe, mulVec_single_one, col_apply]
      exact (IsTotallyPositiveUnipotent.apply_pos hu (Fin.le_last i)).ne'
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hV' : V = ⊤ := top_unique <| (Pi.basisFun ℝ (Fin (n + 1))).span_eq ▸
      Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
        simpa using single_mem_of_diagonal htinj hV ⟨_, hmem, rfl⟩ (hall i))
    obtain ⟨v', hv', he⟩ := (hV' ▸ Submodule.mem_top : h.1 *ᵥ v ∈ V)
    rwa [← mulVec_injective_iff_isUnit.2 h.isUnit he]
  · -- the hyperplane
    obtain ⟨v₀, hv₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i, hi⟩ : ∃ i, (h.1 *ᵥ v₀) i ≠ 0 := Function.ne_iff.1 fun e => hne
      (mulVec_injective_iff_isUnit.2 h.isUnit (e.trans (mulVec_zero h.1).symm))
    obtain ⟨v, hv, he⟩ := single_mem_of_diagonal htinj hV ⟨v₀, hv₀, rfl⟩ hi
    refine ⟨v, hv, ?_⟩
    set C := g * h⁻¹ * u
    have hC := (smul_minusFlag_eq_self_iff C).1 (by
      rw [mul_smul, ← hz, mul_smul, inv_smul_smul, hg])
    set q := (u⁻¹).1 *ᵥ Pi.single i 1 with hq
    have huq : u.1 *ᵥ q = Pi.single i 1 := by
      rw [hq, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    have hgv : g.1 *ᵥ v = C.1 *ᵥ q := by
      simp only [mulVecLin_apply] at he
      rw [hq, ← he, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      simp [C, mul_assoc]
    rw [hgv, mulVec, dotProduct, Finset.sum_eq_single 0 (fun k _ hk => by
      simp [hC (show OrderDual.toDual k < OrderDual.toDual (0 : Fin (n + 1)) from
        Fin.pos_iff_ne_zero.2 hk)]) (by simp)]
    refine mul_ne_zero (fun h0 => ?_) fun hq0 => ?_
    · exact C.det_ne_zero <|
        (det_of_isLowerTriangular _ hC).trans (Finset.prod_eq_zero (Finset.mem_univ 0) h0)
    have hhigh : ∀ k, i < k → q k = 0 := by
      intro k
      induction k using WellFoundedGT.induction with
      | ind k ih =>
        intro hk
        have := congrFun huq k
        rw [mulVec, dotProduct, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp), hu.1,
          one_mul, Pi.single_eq_of_ne hk.ne'] at this
        · exact this
        · rcases lt_or_gt_of_ne hl with h' | h'
          · rw [hu.2.1 h', zero_mul]
          · rw [ih l h' (hk.trans h'), mul_zero]
    let c : Fin (i : ℕ) → Fin (n + 1) := fun j => ⟨j + 1, by omega⟩
    let r : Fin (i : ℕ) → Fin (n + 1) := fun j => ⟨j, by omega⟩
    have hc : StrictMono c := fun a b hab => by simpa [c] using hab
    have hdet := (minor_pos hu.2 (r := r) (c := c) (fun a b hab => by simpa [r] using hab) hc
      fun j => by simp [r, c, Fin.le_def]).ne'
    have hlow : ∀ j, q (c j) = 0 := congrFun <| Matrix.eq_zero_of_mulVec_eq_zero hdet <| by
      funext j
      have := congrFun huq (r j)
      rw [Pi.single_eq_of_ne (by simp [r, Fin.ext_iff]; omega), mulVec, dotProduct] at this
      rw [Pi.zero_apply, ← this, mulVec, dotProduct]
      let K : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun k : Fin (n + 1) => k.val ≠ 0 ∧ k ≤ i
      refine (Finset.sum_nbij (t := K) (g := fun k => u.1 (r j) k * q k) c
        (fun j _ => Finset.mem_filter.2
          ⟨Finset.mem_univ _, Nat.succ_ne_zero _, Fin.le_def.2 (show (j : ℕ) + 1 ≤ i by omega)⟩)
        hc.injective.injOn (fun k hk => ?_) fun j _ => rfl).trans
        (Finset.sum_subset (Finset.subset_univ K) fun k _ hk => ?_)
      · simp only [K, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
        have h1 : (k : ℕ) - 1 < i := by have := Fin.le_def.1 hk.2; omega
        refine ⟨⟨(k : ℕ) - 1, h1⟩, by simp, Fin.ext ?_⟩
        change (k : ℕ) - 1 + 1 = k
        omega
      · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not,
          not_le] at hk
        rcases hk with hk | hk
        · simp [show k = 0 from Fin.ext hk, hq0]
        · simp [hhigh k hk]
    have hall : q = 0 := by
      funext k
      rcases lt_or_ge i k with hk | hk
      · exact hhigh k hk
      · rcases eq_or_ne k 0 with rfl | hk0
        · exact hq0
        · have hk1 : (k : ℕ) ≠ 0 := fun e => hk0 (Fin.ext e)
          have := hlow ⟨(k : ℕ) - 1, by have := Fin.le_def.1 hk; omega⟩
          simpa [c, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk1)] using this
    have := congrFun huq i
    simp [hall] at this

variable {Γ : Type*} [Group Γ] {m : ℕ} {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m}
  {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m}

/-- **Irreducibility.**  A subspace stable under lifts of the images of two elements whose axes
have four different ends is trivial. -/
theorem eq_bot_or_eq_top_of_axes
    (hequiv : ∀ (γ : Γ) (M : SL(2, ℝ)) (A : GL (Fin m) ℝ), (M : PSL(2, ℝ)) = ρ₀ γ →
      (A : RealPGL m) = ρ γ → ∀ x ∈ geodesicEndpoints ρ₀, Ψ (M • x) = A • Ψ x)
    (hpos : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), 3 ≤ n →
      (∀ i, x i ∈ geodesicEndpoints ρ₀) → IsInPositiveOrder x → IsPositiveTuple (Ψ ∘ x))
    {η η' : Γ} {M M' : SL(2, ℝ)} {A A' : GL (Fin m) ℝ} (hM : (M : PSL(2, ℝ)) = ρ₀ η)
    (hM' : (M' : PSL(2, ℝ)) = ρ₀ η') (hA : (A : RealPGL m) = ρ η) (hA' : (A' : RealPGL m) = ρ η')
    {a b x₀ a' b' x₀' : ℙ ℝ (Fin 2 → ℝ)} (ha : a ∈ geodesicEndpoints ρ₀)
    (hb : b ∈ geodesicEndpoints ρ₀) (hx₀ : x₀ ∈ geodesicEndpoints ρ₀) (hMa : M • a = a)
    (hMb : M • b = b) (hord : IsInPositiveOrder ![b, x₀, M • x₀, a])
    (ha' : a' ∈ geodesicEndpoints ρ₀) (hb' : b' ∈ geodesicEndpoints ρ₀)
    (hx₀' : x₀' ∈ geodesicEndpoints ρ₀) (hMa' : M' • a' = a') (hMb' : M' • b' = b')
    (hord' : IsInPositiveOrder ![b', x₀', M' • x₀', a'])
    (hab : a ≠ b) (haa : a' ≠ a) (hab' : a' ≠ b) (hba : b' ≠ a) (hbb : b' ≠ b)
    {U : Submodule ℝ (Fin m → ℝ)} (hU : ∀ v ∈ U, A.1 *ᵥ v ∈ U) (hU' : ∀ v ∈ U, A'.1 *ᵥ v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  rcases m with _ | n
  · exact .inl (Subsingleton.elim _ _)
  obtain ⟨g, d, -, -, hd, -, hdanti, -⟩ :=
    exists_arcFrame hequiv hpos hM hA ha hb hx₀ hMa hMb hord
  obtain ⟨g', d', hga', hgb', hd', -, hdanti', -⟩ :=
    exists_arcFrame hequiv hpos hM' hA' ha' hb' hx₀' hMa' hMb' hord'
  have hinj : Function.Injective d := fun i j h => hdanti.injective (congrArg (|·|) h)
  have hinj' : Function.Injective d' := fun i j h => hdanti'.injective (congrArg (|·|) h)
  refine or_iff_not_imp_left.2 fun hbot => by_contra fun htop => ?_
  have fixA : ∀ x ∈ geodesicEndpoints ρ₀, M • x = x → A • Ψ x = Ψ x := fun x hx he => by
    rw [← hequiv η M A hM hA x hx, he]
  have hz : ∀ z ∈ geodesicEndpoints ρ₀, z ≠ a → z ≠ b →
      (∀ k : GL (Fin (n + 1)) ℝ, k • Ψ z = plusFlag (n + 1) → (k⁻¹).1 *ᵥ Pi.single 0 1 ∉ U) ∧
        ∀ k : GL (Fin (n + 1)) ℝ, k • Ψ z = minusFlag (n + 1) → ∃ v ∈ U, (k.1 *ᵥ v) 0 ≠ 0 := by
    intro z hz hza hzb
    have comp : ∀ p q, (![Ψ p, Ψ q, Ψ z] : Fin 3 → RealFlag (n + 1)) = Ψ ∘ ![p, q, z] :=
      fun p q => by funext i; fin_cases i <;> rfl
    rcases isInPositiveOrder_three hab hza.symm hzb.symm with h | h
    · exact line_hyperplane_of_isPositiveTuple hd hinj (fixA a ha hMa) (fixA b hb hMb)
        (comp a b ▸ hpos 3 _ le_rfl (fun i => by fin_cases i <;> assumption) h) hU hbot htop
    · exact line_hyperplane_of_isPositiveTuple hd hinj (fixA b hb hMb) (fixA a ha hMa)
        (comp b a ▸ hpos 3 _ le_rfl (fun i => by fin_cases i <;> assumption) h) hU hbot htop
  obtain ⟨v, hv, hv0⟩ := (hz b' hb' hba hbb).2 g' hgb'
  have hV : ∀ w ∈ U.map g'.1.mulVecLin, diagonal d' *ᵥ w ∈ U.map g'.1.mulVecLin := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, hU' w hw, by simp [← hd', mulVec_mulVec, mul_assoc]⟩
  obtain ⟨w, hw, he⟩ := single_mem_of_diagonal hinj' hV ⟨v, hv, rfl⟩ hv0
  refine (hz a' ha' haa hab').1 g' hga' ?_
  rw [← he]
  simpa [mulVec_mulVec] using hw

end GarsideBaxter.HigherTeichmuller
