/-
Densities of graphs for a two-form which is a sum over the edges of another graph.
-/
import Canon.Jacobi.ConnectedClass
import Canon.Lemmas.Jacobi.PointClusters.WedgeForm
import Canon.Lemmas.Jacobi.Vacuum.LogConnected
import Canon.Lemmas.Jacobi.VogelLadder
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Contraction of a graph with a graph

Let `E` be a trivalent graph and let each of its slots `(v, i)` carry a linear form `α v i` on the
tangent space at the point of `v`. If the two-form at the pair of points of two vertices is the
sum over the edges of `E` between them of the products of the forms at their ends, the density of
a graph `Γ` is the signed number of the ways to permute the slots at each vertex of `Γ` so as to
get `E`, times the determinants of the forms at the vertices. So the normalised sum over the
connected graphs of such densities times classes is the class of `E`.

## Main results

* `Jacobi.Vacuum.configurationDensity_eq_slotSum`;
* `Jacobi.Vacuum.connectedSum_slotSum`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Vacuum

open Diagram Equiv

section algebra

variable {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H}

/-- In an alternating sum over the permutations, exchanging the two ends of a pair changes the
sign. -/
theorem sum_sign_prod_sub (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (f : H → H → H → ℝ) :
    ∑ π : Perm H, ((Perm.sign π : ℤ) : ℝ) *
        ∏ h ∈ T, (f h (π h) (π (p h)) - f h (π (p h)) (π h)) =
      2 ^ T.card * ∑ π : Perm H, ((Perm.sign π : ℤ) : ℝ) *
        ∏ h ∈ T, f h (π h) (π (p h)) := by
  suffices hs : ∀ S ⊆ T, ∑ π : Perm H, ((Perm.sign π : ℤ) : ℝ) *
      ((∏ h ∈ S, (f h (π h) (π (p h)) - f h (π (p h)) (π h))) *
        ∏ h ∈ T \ S, f h (π h) (π (p h))) =
      2 ^ S.card * ∑ π : Perm H, ((Perm.sign π : ℤ) : ℝ) *
        ∏ h ∈ T, f h (π h) (π (p h)) by
    simpa using hs T subset_rfl
  intro S hS
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨haT, hST⟩ := Finset.insert_subset_iff.1 hS
    have ha' : a ≠ p a := fun e => (hT a).1 haT (e ▸ haT)
    have hfix : ∀ h ∈ T, h ≠ a → Equiv.swap a (p a) h = h ∧ Equiv.swap a (p a) (p h) = p h := by
      intro h hh hne
      refine ⟨swap_apply_of_ne_of_ne hne fun e => (hT a).1 haT (e ▸ hh),
        swap_apply_of_ne_of_ne (fun e => (hT h).1 hh (e ▸ haT)) fun e => hne (hp.injective e)⟩
    have hsd : T \ S = insert a (T \ insert a S) := by
      ext h
      by_cases e : h = a
      · simp [e, haT, ha]
      · simp [e]
    set P : Perm H → ℝ := fun π =>
      (∏ h ∈ S, (f h (π h) (π (p h)) - f h (π (p h)) (π h))) *
        ∏ h ∈ T \ insert a S, f h (π h) (π (p h))
    have hP : ∀ π, P (π * Equiv.swap a (p a)) = P π := by
      intro π
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun h hh => ?_)
        (Finset.prod_congr rfl fun h hh => ?_)
      · obtain ⟨e₁, e₂⟩ := hfix h (hST hh) fun e => ha (e ▸ hh)
        simp only [Perm.mul_apply, e₁, e₂]
      · obtain ⟨hhT, hhS⟩ := Finset.mem_sdiff.1 hh
        obtain ⟨e₁, e₂⟩ := hfix h hhT fun e => hhS (e ▸ Finset.mem_insert_self a S)
        simp only [Perm.mul_apply, e₁, e₂]
    rw [Finset.card_insert_of_notMem ha, pow_succ', mul_assoc, ← ih hST, two_mul, hsd]
    simp only [Finset.prod_insert ha,
      Finset.prod_insert (show a ∉ T \ insert a S by simp)]
    have hl : ∀ π : Perm H, ((Perm.sign π : ℤ) : ℝ) *
        (((f a (π a) (π (p a)) - f a (π (p a)) (π a)) *
          ∏ h ∈ S, (f h (π h) (π (p h)) - f h (π (p h)) (π h))) *
          ∏ h ∈ T \ insert a S, f h (π h) (π (p h))) =
        ((Perm.sign π : ℤ) : ℝ) * (f a (π a) (π (p a)) * P π) +
          -(((Perm.sign π : ℤ) : ℝ) * (f a (π (p a)) (π a) * P π)) := fun π => by
      simp only [P]; ring
    rw [Finset.sum_congr rfl fun π _ => hl π, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => by simp only [P]; ring) ?_
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a (p a)))]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Equiv.coe_mulRight, Perm.mul_apply, swap_apply_left, swap_apply_right,
      Perm.sign_mul, Perm.sign_swap ha', hP]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
      Int.cast_one, P]
    ring

/-- The maps of the slots are the choices of two slots at each edge. -/
def pairChoiceEquiv (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) :
    (H → H) ≃ (T → H × H) where
  toFun ψ h := (ψ h, ψ (p h))
  invFun g k := if hk : k ∈ T then (g ⟨k, hk⟩).1 else (g ⟨p k, (hT _).2 (by rwa [hp k])⟩).2
  left_inv ψ := by
    funext k
    by_cases hk : k ∈ T <;> simp [hk, hp k]
  right_inv g := by
    funext h
    simp [h.2, (hT _).1 h.2, hp h.1]

/-- A product over all slots, taken edge by edge. -/
theorem prod_pairs (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (g : H → ℝ) :
    ∏ h ∈ T, (g h * g (p h)) = ∏ k, g k := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl T g]
  refine congrArg _ (Finset.prod_bij' (fun h _ => p h) (fun k _ => p k)
    (fun h hh => Finset.mem_compl.2 ((hT h).1 hh))
    (fun k hk => (hT _).2 (by rw [hp k]; exact Finset.mem_compl.1 hk))
    (fun h _ => hp h) (fun k _ => hp k) fun h _ => rfl)

/-- The alternating sum of the products over the edges of sums of minors of a matrix is its
determinant times the signed number of the permutations which are allowed at every edge. -/
theorem sum_sign_prod_minors (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (m : Matrix H H ℝ) (c : H → H → H → Prop) [∀ h a b, Decidable (c h a b)] :
    ∑ π : Perm H, ((Perm.sign π : ℤ) : ℝ) *
        ∏ h ∈ T, ∑ a, ∑ b,
          (if c h a b then m a (π h) * m b (π (p h)) - m a (π (p h)) * m b (π h) else 0) =
      2 ^ T.card * (∑ ψ : Perm H, if (∀ h ∈ T, c h (ψ h) (ψ (p h))) then
        ((Perm.sign ψ : ℤ) : ℝ) else 0) * m.det := by
  have hsub : ∀ (π : Perm H) h, (∑ a, ∑ b,
      (if c h a b then m a (π h) * m b (π (p h)) - m a (π (p h)) * m b (π h) else 0)) =
      (∑ ab : H × H, if c h ab.1 ab.2 then m ab.1 (π h) * m ab.2 (π (p h)) else 0) -
        ∑ ab : H × H, if c h ab.1 ab.2 then m ab.1 (π (p h)) * m ab.2 (π h) else 0 := by
    intro π h
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  simp only [hsub]
  rw [sum_sign_prod_sub hp hT
    fun h k l => ∑ ab : H × H, if c h ab.1 ab.2 then m ab.1 k * m ab.2 l else 0, mul_assoc]
  congr 1
  have hexp : ∀ π : Perm H,
      (∏ h ∈ T, ∑ ab : H × H, if c h ab.1 ab.2 then m ab.1 (π h) * m ab.2 (π (p h)) else 0) =
      ∑ ψ : H → H, if (∀ h ∈ T, c h (ψ h) (ψ (p h))) then ∏ k, m (ψ k) (π k) else 0 := by
    intro π
    rw [← Finset.prod_coe_sort, Fintype.prod_sum, ← (pairChoiceEquiv hp hT).sum_comp]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    refine Eq.trans ?_ (Eq.trans Finset.prod_ite_zero
      (ite_congr rfl (fun _ => prod_pairs hp hT fun k => m (ψ k) (π k)) fun _ => rfl))
    exact Finset.prod_coe_sort T
      fun h => if c h (ψ h) (ψ (p h)) then m (ψ h) (π h) * m (ψ (p h)) (π (p h)) else 0
  simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine (Fintype.sum_of_injective (fun ψ : Perm H => (ψ : H → H)) DFunLike.coe_injective _ _
    (fun ψ hψ => ?_) fun ψ => ?_).symm
  · by_cases h : ∀ h ∈ T, c h (ψ h) (ψ (p h))
    · simp only [if_pos h]
      have hdet := (Matrix.det_transpose (m.submatrix ψ id)).symm.trans
        (Matrix.det_apply' (m.submatrix ψ id).transpose)
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at hdet
      rw [← hdet]
      obtain ⟨i, j, hij, hne⟩ : ∃ i j, ψ i = ψ j ∧ i ≠ j := by
        by_contra hn
        push Not at hn
        exact hψ ⟨Equiv.ofBijective ψ (Finite.injective_iff_bijective.1 hn), rfl⟩
      exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [hij])
    · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
  · by_cases h : ∀ h ∈ T, c h (ψ h) (ψ (p h))
    · simp only [if_pos h]
      have hdet := (Matrix.det_transpose (m.submatrix ψ id)).symm.trans
        (Matrix.det_apply' (m.submatrix ψ id).transpose)
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at hdet
      rw [← hdet, ← Matrix.det_permute]
    · simp only [if_neg h, mul_zero, Finset.sum_const_zero, zero_mul]

end algebra

variable {N : ℕ}

/-- The signed number of the ways to permute the slots at each vertex of `Γ` so as to get `E`. -/
def slotSum (Γ E : Diagram (Fin N) Empty) : ℝ :=
  open Classical in
  ∑ π : Fin N → Perm (Fin 3), if Γ.conj (slotsPerm Empty π) = E then
    (((∏ v, Perm.sign (π v) : ℤˣ) : ℤ) : ℝ) else 0

theorem slotsPerm_inl' (π : Fin N → Perm (Fin 3)) (h : Fin N × Fin 3) :
    slotsPerm Empty π (Sum.inl h) = Sum.inl (Equiv.prodCongrRight π h) := rfl

theorem slotPair_conj_slotsPerm (Γ : Diagram (Fin N) Empty) (π : Fin N → Perm (Fin 3))
    (h : Fin N × Fin 3) :
    (Γ.conj (slotsPerm Empty π)).slotPair (Equiv.prodCongrRight π h) =
      Equiv.prodCongrRight π (Γ.slotPair h) := by
  apply Sum.inl_injective (β := Empty)
  rw [← pair_inl, ← slotsPerm_inl', ← slotsPerm_inl']
  exact (map_pair_apply _ _ _).trans (congrArg _ (pair_inl Γ h))

/-- Twice the number of edges is the number of slots. -/
theorem two_mul_card_tailSlots (Γ : Diagram (Fin N) Empty) : 2 * Γ.tailSlots.card = 3 * N := by
  have hc : Γ.tailSlots.card = Γ.tailSlotsᶜ.card :=
    Finset.card_bij' (fun h _ => Γ.slotPair h) (fun h _ => Γ.slotPair h)
      (fun h hh => Finset.mem_compl.2 ((PointClusters.mem_tailSlots_iff Γ h).1 hh))
      (fun h hh => (PointClusters.mem_tailSlots_iff Γ _).2
        (by rw [slotPair_slotPair]; exact Finset.mem_compl.1 hh))
      (fun h _ => slotPair_slotPair Γ h) fun h _ => slotPair_slotPair Γ h
  have h := Finset.card_add_card_compl Γ.tailSlots
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- The signed sum over the permutations of the slots which keep the vertices and carry the
edges of `Γ` to those of `E`. -/
theorem sum_sign_eq_slotSum (Γ E : Diagram (Fin N) Empty) :
    (∑ ψ : Perm (Fin N × Fin 3), if (∀ h ∈ Γ.tailSlots, (ψ h).1 = h.1 ∧
        (ψ (Γ.slotPair h)).1 = (Γ.slotPair h).1 ∧ E.slotPair (ψ h) = ψ (Γ.slotPair h)) then
      ((Perm.sign ψ : ℤ) : ℝ) else 0) = slotSum Γ E := by
  classical
  have hinj : Function.Injective (Equiv.prodCongrRight : (Fin N → Perm (Fin 3)) → _) :=
    fun π π' e => funext fun v => Equiv.ext fun i => congrArg Prod.snd (Equiv.congr_fun e (v, i))
  refine (Fintype.sum_of_injective _ hinj _ _ (fun ψ hψ => if_neg fun hc => hψ ?_)
    fun π => ?_).symm
  · have hv : ∀ k, (ψ k).1 = k.1 := fun k => by
      by_cases hk : k ∈ Γ.tailSlots
      · exact (hc k hk).1
      · have h := (hc _ ((PointClusters.mem_tailSlots_iff Γ _).2 (by rwa [slotPair_slotPair]))).2.1
        rwa [slotPair_slotPair] at h
    have hb : ∀ v, Function.Bijective fun i => (ψ (v, i)).2 := fun v =>
      Finite.injective_iff_bijective.1 fun i j e => congrArg Prod.snd
        (ψ.injective (Prod.ext ((hv (v, i)).trans (hv (v, j)).symm) e))
    refine ⟨fun v => Equiv.ofBijective _ (hb v), Equiv.ext fun k => ?_⟩
    exact Prod.ext (hv k).symm rfl
  · rw [Perm.sign_prodCongrRight]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    constructor
    · rintro rfl h -
      exact ⟨rfl, rfl, slotPair_conj_slotsPerm Γ π h⟩
    · intro hc
      refine (ext_slotPair fun k => ?_)
      obtain ⟨h, rfl⟩ := (Equiv.prodCongrRight π).surjective k
      rw [slotPair_conj_slotsPerm]
      by_cases hh : h ∈ Γ.tailSlots
      · exact (hc h hh).2.2.symm
      · have e := (hc _ ((PointClusters.mem_tailSlots_iff Γ _).2 (by rwa [slotPair_slotPair]))).2.2
        rw [slotPair_slotPair] at e
        rw [← e, slotPair_slotPair]

section density

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- For a two-form which at the pairs of points of the configuration is the sum over the edges of
`E` of the products of the linear forms at their ends, the density of `Γ` is the signed number of
the identifications of `Γ` with `E` times the determinants of the forms at the vertices. -/
theorem configurationDensity_eq_slotSum (Γ E : Diagram (Fin N) Empty) (hΓ : Γ.IsLoopFree)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin N → M)
    (u : Fin N × Fin 3 → (EuclideanSpace ℝ (Fin 3))) (α : Fin N → Fin 3 →
        (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) (lam : ℝ)
    (hη : ∀ p q, p ≠ q → ∀ a b : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)), η (x p, x
        q) ![a, b] =
      lam * ∑ i, ∑ j, if E.slotPair (p, i) = (q, j) then
        α p i a.1 * α q j b.2 - α p i b.1 * α q j a.2 else 0) :
    Γ.configurationDensity η x u = lam ^ Γ.tailSlots.card * slotSum Γ E *
      ∏ v, (Matrix.of fun i j => α v i (u (v, j))).det := by
  set m : Matrix (Fin N × Fin 3) (Fin N × Fin 3) ℝ :=
    fun a k => α a.1 a.2 (slotVector a.1 u k) with hm
  have hdet : m.det = ∏ v, (Matrix.of fun i j => α v i (u (v, j))).det := by
    rw [← Matrix.det_blockDiagonal (M := fun v => Matrix.of fun i j => α v i (u (v, j))),
      ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin N) (Fin 3))]
    congr 1
    ext ⟨v, i⟩ ⟨w, j⟩
    by_cases e : v = w
    · subst e; simp [hm, slotVector, Matrix.blockDiagonal_apply]
    · simp [hm, slotVector, Matrix.blockDiagonal_apply, e, Ne.symm e]
  have key : ∀ (π : Perm (Fin N × Fin 3)) h,
      η (x h.1, x (Γ.slotPair h).1)
        ![(slotVector h.1 u (π h), slotVector (Γ.slotPair h).1 u (π h)),
          (slotVector h.1 u (π (Γ.slotPair h)),
            slotVector (Γ.slotPair h).1 u (π (Γ.slotPair h)))] =
      lam * ∑ a, ∑ b, if (a.1 = h.1 ∧ b.1 = (Γ.slotPair h).1 ∧ E.slotPair a = b) then
        m a (π h) * m b (π (Γ.slotPair h)) - m a (π (Γ.slotPair h)) * m b (π h) else 0 := by
    intro π h
    refine (hη _ _ ((isLoopFree_iff Γ).1 hΓ h).symm _ _).trans (congrArg (lam * ·) ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (h.1)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (Γ.slotPair h).1]
      · simp [hm]
      · intro q _ hq
        simp [hq]
      · simp
    · intro q _ hq
      simp [hq]
    · simp
  rw [configurationDensity, edgeWedge, ← sum_sign_eq_slotSum, ← hdet]
  simp only [key, Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (lam ^ _),
    ← Finset.mul_sum]
  rw [sum_sign_prod_minors (slotPair_slotPair Γ) (PointClusters.mem_tailSlots_iff Γ) m
    fun h a b => a.1 = h.1 ∧ b.1 = (Γ.slotPair h).1 ∧ E.slotPair a = b]
  have h2 : (2 : ℝ) ^ Γ.tailSlots.card ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

end density

/-! ### The sum over the connected graphs -/

theorem connected_conj_slotsPerm {D : Diagram (Fin N) Empty} (hD : D.Connected)
    (π : Fin N → Perm (Fin 3)) : (D.conj (slotsPerm Empty π)).Connected := by
  refine ⟨hD.1, ?_⟩
  rintro (v | l) (w | l')
  · refine Linked.map (slotsPerm Empty π) (fun x => map_pair_apply _ _ x) ?_ (hD.2 _ _)
      (Sum.inl (v, 0)) (Sum.inl (w, 0)) rfl rfl
    rintro (x | l) (y | l') hxy
    · exact Linked.of_eq hxy
    all_goals exact Empty.elim ‹_›
  all_goals exact Empty.elim ‹_›

theorem isLoopFree_conj_slotsPerm {D : Diagram (Fin N) Empty} (hD : D.IsLoopFree)
    (π : Fin N → Perm (Fin 3)) : (D.conj (slotsPerm Empty π)).IsLoopFree := by
  rw [isLoopFree_iff] at hD ⊢
  intro k
  obtain ⟨h, rfl⟩ := (Equiv.prodCongrRight π).surjective k
  rw [slotPair_conj_slotsPerm]
  exact hD h

theorem slotsPerm_symm_mul (π : Fin N → Perm (Fin 3)) :
    slotsPerm Empty (fun v => (π v).symm) * slotsPerm Empty π = 1 := by
  ext x
  rcases x with ⟨v, i⟩ | l
  · simp
  · exact l.elim

theorem conj_slotsPerm_eq_iff {Γ E : Diagram (Fin N) Empty} (π : Fin N → Perm (Fin 3)) :
    Γ.conj (slotsPerm Empty π) = E ↔ E.conj (slotsPerm Empty fun v => (π v).symm) = Γ := by
  constructor
  · rintro rfl
    rw [← conj_mul, slotsPerm_symm_mul, conj_one]
  · rintro rfl
    rw [← conj_mul]
    have h := slotsPerm_symm_mul fun v => (π v).symm
    simp only [Equiv.symm_symm] at h
    rw [h, conj_one]

/-- The sum over the connected graphs of the signed numbers of identifications with `E`, times
their classes. -/
theorem sum_slotSum_smul (E : Diagram (Fin N) Empty) :
    ∑ Γ ∈ connected N, slotSum Γ E • Space.of ℝ N Γ = (6 : ℝ) ^ N • (connectedProjection ℝ (Space.of ℝ N E) : Space ℝ Empty) := by
  classical
  have hterm : ∀ π : Fin N → Perm (Fin 3),
      (∑ Γ ∈ connected N, (if Γ.conj (slotsPerm Empty π) = E then
        (((∏ v, Perm.sign (π v) : ℤˣ) : ℤ) : ℝ) else 0) • Space.of ℝ N Γ) =
      if E.conj (slotsPerm Empty fun v => (π v).symm) ∈ connected N then Space.of ℝ N E
        else 0 := by
    intro π
    have e : ∀ Γ, (Γ.conj (slotsPerm Empty π) = E) = (E.conj (slotsPerm Empty fun v => (π v).symm)
        = Γ) :=
      fun Γ => propext (conj_slotsPerm_eq_iff π)
    simp only [ite_smul, zero_smul, e, Finset.sum_ite_eq]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    have h := cls_conj_slotsPerm (R := ℝ) (fun v => (π v).symm) E
    rw [cls_fin, cls_fin] at h
    rw [h, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← Int.cast_mul, ← Units.val_mul]
    simp
  have hcard : Fintype.card (Fin N → Perm (Fin 3)) = 6 ^ N := by
    simp [Fintype.card_perm]
    rfl
  simp only [slotSum, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun π _ => hterm π]
  by_cases hE : E.Connected
  · rw [connectedProjection_of_connected ℝ hE]
    by_cases hL : E.IsLoopFree
    · rw [Finset.sum_congr rfl fun π _ => if_pos (mem_connected.2
        ⟨isLoopFree_conj_slotsPerm hL _, connected_conj_slotsPerm hE _⟩)]
      rw [Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    · have h0 : Space.of ℝ N E = 0 := by
        rw [isLoopFree_iff] at hL
        push Not at hL
        obtain ⟨⟨v, i⟩, hv⟩ := hL
        have h := two_smul_cls_eq_zero_of_loop (R := ℝ) E (v := v) (i := i)
          (j := (E.slotPair (v, i)).2) (by rw [pair_inl]; exact congrArg Sum.inl (Prod.ext hv rfl))
        rw [cls_fin] at h
        exact (smul_eq_zero.1 h).resolve_left two_ne_zero
      simp [h0]
  · rw [connectedProjection_of_not_connected ℝ hE, Submodule.coe_zero, smul_zero]
    refine Finset.sum_eq_zero fun π _ => if_neg fun h => hE ?_
    have h1 := connected_conj_slotsPerm (mem_connected.1 h).2 π
    rwa [(conj_slotsPerm_eq_iff π).2 rfl] at h1

/-- Weights which are the signed numbers of identifications with the renamings of `E` have as
normalised sum over the connected graphs the projection of `E` onto the connected part. -/
theorem connectedSum_slotSum {n : ℕ} (E : Diagram (Fin (2 * n)) Empty)
    (J : ∀ k, Diagram (Fin k) Empty → ℝ) (c : ℝ)
    (h : ∀ Γ ∈ connected (2 * n), J (2 * n) Γ =
      c * ∑ σ : Perm (Fin (2 * n)), slotSum Γ (E.relabel σ)) :
    connectedSum J n = c • (connectedProjection ℝ (Space.of ℝ _ E) : Space ℝ Empty) := by
  rw [connectedSum, Finset.sum_congr rfl fun Γ hΓ => by rw [h Γ hΓ, mul_smul]]
  simp only [Finset.sum_smul, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [sum_slotSum_smul, Space.of_relabel, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  simp only [namingCount]
  push_cast
  have h1 : ((2 * n).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

end Jacobi.Vacuum

end
