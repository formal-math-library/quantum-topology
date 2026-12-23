/-
Product parts of framed four-manifolds are cylinders.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Cylinder

/-!
# Product parts as cylinders

A part of a framed four-manifold which is the product of an interval with a closed three-manifold is
a cylinder whose coordinates are injective.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isCylinder`
* `FurtherProofs.PropertyP.IsCylinder.exists_isProductPart`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Rotations of four-space stay rotations when all signs are changed. -/
theorem neg_mem_specialOrthogonalGroup {A : Matrix (Fin 4) (Fin 4) ℝ}
    (h : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    -A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨h1, h2⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 h
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨?_, by rw [Matrix.det_neg, h2]; norm_num⟩
  rw [Matrix.mem_orthogonalGroup_iff] at h1 ⊢
  exact (neg_mul_neg A (star A)).trans h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}

/-- The fields of a turned frame of a cylinder, which do not depend on the time. -/
def sliceFrame (f : Fin 3 → (y : N) → TangentSpace J y) (R : N → Matrix (Fin 4) (Fin 4) ℝ)
    (k : Fin 4) (y : N) : ℝ × E' :=
  (R y 0 k, ∑ i : Fin 3, R y i.succ k • (f i y : E'))

theorem turnedFrame_eq_sliceFrame (k : Fin 4) (p : ℝ × N) :
    turnedFrame f R k p = sliceFrame f R k p.2 := by
  have h1 : ∀ v : Fin 4 → ℝ × E', ∑ i, (R p.2)ᵀ k i • v i =
      R p.2 0 k • v 0 + ∑ i : Fin 3, R p.2 i.succ k • v i.succ := fun v => Fin.sum_univ_succ _
  refine (h1 fun i => cylinderFrame f i p).trans (Prod.ext ?_ ?_)
  · rw [Prod.fst_add, Prod.fst_sum, Finset.sum_eq_zero fun i _ => mul_zero _, add_zero]
    exact mul_one _
  · rw [Prod.snd_add, Prod.snd_sum]
    exact (congrArg (· + _) (smul_zero _)).trans (zero_add _)

/-- The gradient of the time is the coordinate field of the time. -/
theorem sum_sliceFrame (hR : ∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (y : N) :
    ∑ k, (sliceFrame f R k y).1 • sliceFrame f R k y = (1, 0) := by
  have h1 := cylinderFrame_eq_sum (f := f) hR 0 (0, y)
  simp only [turnedFrame_eq_sliceFrame] at h1
  exact h1.symm

/-- The frame of the slice in the other direction. -/
theorem sliceFrame_neg (k : Fin 4) (y : N) :
    sliceFrame (fun i y => -f i y) (fun y => -R y) k y =
      (-(sliceFrame f R k y).1, (sliceFrame f R k y).2) := by
  refine Prod.ext rfl ?_
  show ∑ i : Fin 3, (-R y i.succ k) • (-f i y : E') = ∑ i : Fin 3, R y i.succ k • (f i y : E')
  exact Finset.sum_congr rfl fun _ _ => neg_smul_neg _ _

omit [MulAction G N] in
/-- A neck in the other direction. -/
theorem IsCylinder.neg_slice {r : N → N → Prop} {a : G → N → N} {Φ : ℝ × N → M}
    (h : IsCylinder J r a (sliceFrame f R) e τ Φ (Ioo (-1) 1)) :
    IsCylinder J r a (sliceFrame (fun i y => -f i y) fun y => -R y) e (fun x => -τ x)
      (fun q => Φ (-q.1, q.2)) (Ioo (-1) 1) := by
  have h1 := h.neg
  rw [Set.neg_Ioo, neg_neg] at h1
  convert h1 using 1
  funext k y
  exact sliceFrame_neg k y

variable {j : OpenPartialHomeomorph (ℝ × N) M}

/-- A product part over all positive times is an end. -/
theorem IsProductPart.isProductEnd (h : IsProductPart G f e (Ioi 0) τ R j) :
    IsProductEnd G f e τ R j where
  source_eq := h.source_eq
  target_eq := h.target_eq
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  contMDiff_turn := h.contMDiff_turn
  turn_mem := h.turn_mem
  mfderiv_eq := h.mfderiv_eq
  height := h.height
  smul := h.smul

/-- **A product part is a cylinder.** -/
theorem IsProductPart.isCylinder (h : IsProductPart G f e S τ R j) :
    IsCylinder J Eq (fun (g : G) (y : N) => g • y) (sliceFrame f R) e τ j S where
  isLocalDiffeomorphAt t y ht := isLocalDiffeomorphAt_of_symm_contMDiffOn j h.contMDiffOn
    h.contMDiffOn_symm (h.mem_source (p := (t, y)) ht)
  height t y ht := h.height (t, y) ht
  exists_eq x hx := by
    have h1 : x ∈ j.target := h.target_eq.superset hx
    exact ⟨(j.symm x).2, by rw [← h.symm_fst hx, Prod.mk.eta, j.right_inv h1]⟩
  eq_iff t y y' ht := (j.injOn.eq_iff (h.mem_source (p := (t, y)) ht)
    (h.mem_source (p := (t, y')) ht)).trans (by simp)
  smul g t y ht := (h.smul g t y ht).symm
  mfderiv_eq k t y ht := by
    rw [← turnedFrame_eq_sliceFrame k (t, y), turnedFrame, map_sum]
    simp only [map_smul, h.mfderiv_eq (t, y) _ ht, Finset.smul_sum, smul_smul,
      Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_column_mul_column (h.turn_mem _), ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **A cylinder with injective coordinates is a product part.** -/
theorem IsCylinder.exists_isProductPart [Nonempty N] {Φ : ℝ × N → M}
    (h : IsCylinder J Eq (fun (g : G) (y : N) => g • y) (sliceFrame f R) e τ Φ S) (hS : IsOpen S)
    (hR : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => R y i k)
    (hR' : ∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ j : OpenPartialHomeomorph (ℝ × N) M, IsProductPart G f e S τ R j ∧ ⇑j = Φ := by
  have hi : InjOn Φ (S ×ˢ univ) := fun p hp p' hp' hpp' => by
    have h1 : p.1 = p'.1 := by rw [← h.height p.1 p.2 hp.1, hpp', h.height p'.1 p'.2 hp'.1]
    refine Prod.ext h1 ((h.eq_iff p.1 p.2 p'.2 hp.1).1 ?_)
    rw [hpp', h1]
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod J) (J := I) (n := ∞) (hS.prod isOpen_univ) hi
    fun p hp => h.isLocalDiffeomorphAt p.1 p.2 hp.1
  refine ⟨j, ⟨hj1, ?_, hj4, hj5, hR, hR', fun p i hp => ?_, fun p hp => ?_, fun g t y ht => ?_⟩,
    hj3⟩
  · rw [hj2]
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      show τ (Φ p) ∈ S
      rw [h.height p.1 p.2 hp.1]
      exact hp.1
    · obtain ⟨y, hy⟩ := h.exists_eq x hx
      exact ⟨(τ x, y), ⟨hx, mem_univ y⟩, hy⟩
  · rw [cylinderFrame_eq_sum hR' i p, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, turnedFrame_eq_sliceFrame, hj3]
    exact congrArg (R p.2 i k • ·) (h.mfderiv_eq k p.1 p.2 hp)
  · rw [hj3, h.height p.1 p.2 hp]
  · rw [hj3, h.smul g t y ht]

end FurtherProofs.PropertyP
