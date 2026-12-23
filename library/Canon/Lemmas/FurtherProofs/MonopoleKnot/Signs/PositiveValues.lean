/-
Framings without unknowns whose equations are positive on a basis of the kernel.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns

/-!
# Borders which are positive on a basis

A linear map which is onto has a framing without unknowns, with as many equations as its kernel has
dimensions.  The equations may be chosen to be positive on a given basis of the kernel.  In this way
the linearised equation of a trajectory gets the borders which orient it.

## Main definition

* `FurtherProofs.MonopoleKnot.HasPositiveValues b v`: the equations of `b` are positive on `v`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isFraming_hasPositiveValues`: the framing.
* `FurtherProofs.MonopoleKnot.exists_basis_of_isInvertible`: a basis of the kernel.
* `FurtherProofs.MonopoleKnot.hasSign_of_hasPositiveValues`: the sign of such a framing.
-/

open Module Set
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The border `b` has one equation for each member of `v`, and the determinant of their values is
positive. -/
abbrev HasPositiveValues {U T : Type*} {k : ℕ} (b : Border U T) (v : Fin k → U) : Prop :=
  ∃ h : b.n = k, 0 < (Matrix.of fun i j : Fin k => b.Q (v j) (Fin.cast h.symm i)).det

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X} {Q₀ : Set (X → ℝ)}

/-- Forms which separate the combinations of `w` contain some with positive determinant. -/
theorem exists_det_pos (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u)
    (hmul : ∀ (c : ℝ), ∀ q ∈ Q₀, c • q ∈ Q₀) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    {k : ℕ} {w : Fin k → U} (hw : LinearIndependent ℝ w) :
    ∃ q : Fin k → X → ℝ, (∀ i, q i ∈ Q₀) ∧ 0 < (Matrix.of fun i j => q i (w j)).det := by
  obtain ⟨n, φ, hφ, hφ'⟩ := FarTopology.InstantonClosed.Cylinder.exists_bijective_pi
    {φ : Dual ℝ (Fin k → ℝ) | ∃ q ∈ Q₀, ∀ c, φ c = q (Fintype.linearCombination ℝ w c : U)}
    fun c hc => hw.fintypeLinearCombination_injective (Subtype.ext (by
      rw [map_zero]
      exact hsep _ (Subtype.prop _) fun q hq =>
        (hc ((hQ q hq).mk' _ ∘ₗ Fintype.linearCombination ℝ w) ⟨q, hq, fun _ => rfl⟩)))
  obtain rfl : n = k := by simpa using (LinearEquiv.ofBijective _ hφ').finrank_eq.symm
  choose q hq hq' using hφ
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => q i (w j) with hA
  have hA' : A = LinearMap.toMatrix' (LinearMap.pi φ) := by
    ext i j
    simp [hA, LinearMap.toMatrix'_apply, hq', Fintype.linearCombination_apply_single]
  have hdet : A.det ≠ 0 := by
    rw [hA', LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ hφ')).ne_zero
  rcases n with - | n
  · exact ⟨q, hq, by simp⟩
  · refine ⟨Function.update q 0 (A.det • q 0), fun i => ?_, ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi
      · rw [Function.update_self]
        exact hmul _ _ (hq 0)
      · rw [Function.update_of_ne hi]
        exact hq i
    · have h1 : (Matrix.of fun i j => Function.update q 0 (A.det • q 0) i (w j)) =
          A.updateRow 0 (A.det • A 0) := by
        ext i j
        rcases eq_or_ne i 0 with rfl | hi
        · simp [hA]
        · simp [hA, hi]
      rw [h1, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact mul_self_pos.2 hdet

/-- **A linear map which is onto has a framing without unknowns which is positive on a given basis
of its kernel.** -/
theorem exists_isFraming_hasPositiveValues {D : X → X} (hD : IsLinearMap ℝ fun u : U => D u)
    (hon : ∀ f ∈ U, ∃ u ∈ U, D u = f) (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u)
    (hmul : ∀ (c : ℝ), ∀ q ∈ Q₀, c • q ∈ Q₀) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    {k : ℕ} {w : Fin k → U} (hw : LinearIndependent ℝ w)
    (hker : ∀ u : U, D u = 0 ↔ u ∈ Submodule.span ℝ (range w)) :
    ∃ b : Border X X, b.IsFraming D U U Q₀ ∧ b.m = 0 ∧ HasPositiveValues b fun j => (w j : X) := by
  obtain ⟨q, hq, hdet⟩ := exists_det_pos hQ hmul hsep hw
  set A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => q i (w j) with hA
  let Q : U →ₗ[ℝ] Fin k → ℝ := LinearMap.pi fun i => (hQ (q i) (hq i)).mk' _
  have hQA (c : Fin k → ℝ) : Q (∑ j, c j • w j) = A.mulVec c := by
    ext i
    have h1 : Q (∑ j, c j • w j) i = ∑ j, c j • Q (w j) i := by simp
    rw [h1, Matrix.mulVec_eq_sum]
    simp [hA, Q]
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 hdet.ne'.isUnit
  have hext (v : U) (p : Fin 0 → ℝ) : Border.extend D (Fin.elim0 : Fin 0 → X) (fun u i => q i u)
      (0 : Matrix (Fin k) (Fin 0) ℝ) ((v : X), p) = (D v, Q v) := by
    simp only [Border.extend, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.zero_mulVec]
    rfl
  refine ⟨⟨0, k, Fin.elim0, fun u i => q i u, 0⟩, ⟨fun j => j.elim0, hq, fun u hu v hv => ?_,
    fun c u hu => ?_, fun f hf y => ?_⟩, rfl, rfl, hdet⟩
  · exact Q.map_add ⟨u, hu⟩ ⟨v, hv⟩
  · exact Q.map_smul c ⟨u, hu⟩
  · obtain ⟨u, hu, rfl⟩ := hon f hf
    obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hunit (y - Q ⟨u, hu⟩)
    set z : U := ⟨u, hu⟩ + ∑ j, c j • w j
    have hz : D z = D u := (hD.map_add ⟨u, hu⟩ (∑ j, c j • w j)).trans (by
      rw [(hker (∑ j, c j • w j)).2 (sum_mem fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)), add_zero])
    have hz' : Q z = y := by rw [map_add, hQA, hc, add_sub_cancel]
    refine ⟨(z, 0), ⟨z.2, (hext z 0).trans (Prod.ext hz hz')⟩, ?_⟩
    rintro ⟨v, p⟩ ⟨hv, hvp⟩
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 ((hext ⟨v, hv⟩ p).symm.trans hvp)
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((hker (⟨v, hv⟩ - z)).1 ((hD.map_sub ⟨v, hv⟩ z).trans (by rw [h1, hz, sub_self])))
    have h3 : A.mulVec c' = 0 := by rw [← hQA, hc', map_sub, h2, hz', sub_self]
    obtain rfl : c' = 0 :=
      Matrix.mulVec_injective_iff_isUnit.2 hunit (h3.trans (Matrix.mulVec_zero A).symm)
    have h4 : (⟨v, hv⟩ : U) = z := (sub_eq_zero.1 (hc'.symm.trans (by simp)))
    exact Prod.ext (congrArg Subtype.val h4) (Subsingleton.elim _ _)

section

open InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : WeakSpaces U E F} {D : X → X} {k : ℕ}
  {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin k → ℝ)} (h : P.Realises D (corner S)) (hS : S.IsInvertible)
include h hS

/-- **A basis of the kernel.**  If `k` more equations make an operator invertible, the map which it
realises is onto, and its kernel has a basis on which these equations have given independent values.
-/
theorem exists_basis_of_isInvertible (y : Basis (Fin k) ℝ (Fin k → ℝ)) :
    (∀ f ∈ U, ∃ u ∈ U, D u = f) ∧ ∃ w : Fin k → U, LinearIndependent ℝ w ∧
      (∀ u : U, D u = 0 ↔ u ∈ Submodule.span ℝ (range w)) ∧
      ∀ j, ∃ x, P.incl x = P.value (w j) ∧ S (x, 0) = (0, y j) := by
  have hsurj (v : F × (Fin k → ℝ)) : ∃ x, S (x, 0) = v := by
    obtain ⟨⟨x, p⟩, hx⟩ := hS.surjective v
    exact ⟨x, Subsingleton.elim p 0 ▸ hx⟩
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (P.value ⟨f, hf⟩, 0)
    obtain ⟨u, -, hu⟩ := h.exists_good x ⟨f, hf⟩ (congrArg Prod.fst hx)
    exact ⟨u, u.2, hu⟩
  choose x hx using fun j => hsurj (0, y j)
  choose w hw hw' using fun j => h.exists_good (x j) 0
    ((congrArg Prod.fst (hx j)).trans (map_zero P.value).symm)
  have h1 (c : Fin k → ℝ) : P.incl (∑ j, c j • x j) = P.value (∑ j, c j • w j) := by
    simp only [map_sum, map_smul, hw]
  have h2 (c : Fin k → ℝ) : S (∑ j, c j • x j, 0) = (0, ∑ j, c j • y j) := by
    have h3 : ((∑ j, c j • x j, 0) : E × (Fin 0 → ℝ)) = ∑ j, c j • (x j, 0) :=
      Prod.ext (by simp [Prod.fst_sum]) (Subsingleton.elim _ _)
    rw [h3, map_sum]
    simp only [map_smul, hx]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  refine ⟨w, Fintype.linearIndependent_iff.2 fun c hc => ?_, fun u => ⟨fun hu => ?_, fun hu => ?_⟩,
    fun j => ⟨x j, hw j, hx j⟩⟩
  · have h3 := h2 c
    rw [P.incl_injective ((h1 c).trans (by rw [hc, map_zero, map_zero])), Prod.mk_zero_zero,
      map_zero] at h3
    exact Fintype.linearIndependent_iff.1 y.linearIndependent c (congrArg Prod.snd h3).symm
  · obtain ⟨z, hz, hz'⟩ := h.exists_weak u 0 hu
    have h3 : S (z, 0) = S (∑ j, y.repr (S (z, 0)).2 j • x j, 0) := by
      rw [h2, y.sum_repr]
      exact Prod.ext (hz'.trans (map_zero _)) rfl
    have h4 : u = ∑ j, y.repr (S (z, 0)).2 j • w j := P.value_injective (by
      rw [← h1, ← hz]
      exact congrArg (fun v => P.incl v.1) (hS.injective h3))
    rw [h4]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h3 : Submodule.span ℝ (range w) ≤ LinearMap.ker (h.isLinearMap.mk' _) :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hw' j)
    exact h3 hu

/-- **The sign of a positive border.**  Let `k` more equations make an operator invertible.  A
framing without unknowns has the sign of this operator if its equations are positive on solutions
on which the more equations are positive. -/
theorem hasSign_of_hasPositiveValues {b : Border X X} (hb : b.IsFraming D U U Q₀) (hm : b.m = 0)
    {w : Fin k → U} (hw : HasPositiveValues b fun j => (w j : X)) {x : Fin k → E}
    (hx : ∀ j, P.incl (x j) = P.value (w j)) (hx0 : ∀ j, (S (x j, 0)).1 = 0)
    (hdet : 0 < (Matrix.of fun i j => (S (x j, 0)).2 i).det) (σ : BorderFunction E F) :
    P.HasSign (corner S) σ b (σ S) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨h', hw⟩ := hw
  obtain rfl : m = 0 := hm
  obtain rfl : n = k := h'
  have hv : P.HasVectors (corner S) ψ S := ⟨fun j => j.elim0, fun x p => by
    rw [Subsingleton.elim p 0]
    simp [corner]⟩
  obtain ⟨-, -, hadd, hsmul, -⟩ := hb
  obtain ⟨A, hA⟩ := hv.exists_lastMap h hS (Q := Q)
    ⟨fun u v => hadd u u.2 v v.2, fun c u => hsmul c u u.2⟩ M
  refine ⟨S, ⟨hv, hS, A, ?_, hA⟩, rfl⟩
  have h1 : (Matrix.of fun i j => Q (w j) i) =
      LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) *
        Matrix.of fun i j => (S (x j, 0)).2 i := by
    ext i j
    have h2 := hA (x j, 0) (w j) _ (hx j) (Prod.ext (hx0 j) rfl)
    rw [Matrix.mulVec_zero, add_zero] at h2
    exact (congrFun h2 i).trans
      (congrFun (LinearMap.toMatrix'_mulVec (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) _) i).symm
  have h2 : 0 < (Matrix.of fun i j => Q (w j) i).det := hw
  rw [h1, Matrix.det_mul, LinearMap.det_toMatrix'] at h2
  exact (pos_iff_pos_of_mul_pos h2).2 hdet

end

end FurtherProofs.MonopoleKnot
