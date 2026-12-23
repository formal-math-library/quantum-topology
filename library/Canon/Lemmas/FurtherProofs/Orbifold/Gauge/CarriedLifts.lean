/-
Lifts of bundles over orbifolds to the unit quaternions, carried to other orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# Lifts are carried along isomorphisms

A lift of a bundle of quaternion algebras to the unit quaternions is carried to isomorphic bundles
and to the cylinder.  Lifts whose ratios are continuous make one lift.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsUnitLift.image`, `IsOddAt.image`: bundles which
  agree.
* `FurtherProofs.Orbifold.QuaternionBundle.IsUnitLift.cylinder`, `IsOddAt.cylinder`: cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.IsUnitLift.sum`: unions.
* `FurtherProofs.Orbifold.QuaternionBundle.IsUnitLift.conj`, `IsOddAt.conj`: conjugations.
-/

open scoped Quaternion
open Set

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {κ : Type*}
  {V : Set X} {O : κ → Set X} {p : κ → X → ℍ[ℝ]}

section Image

variable [I.Boundaryless] [I'.Boundaryless] {j : OpenPartialHomeomorph X X'}

/-- **Lifts are carried along isomorphisms.** -/
theorem IsUnitLift.image (hF : F.IsUnitLift V O p) (hj : F.AgreesAlong F'.toMetricBundle j) :
    F'.IsUnitLift (j '' (V ∩ j.source)) (fun k => j '' (O k ∩ j.source))
      fun k y => p k (j.symm y) where
  isOpen k := j.isOpen_image_of_subset_source ((hF.isOpen k).inter j.open_source)
    inter_subset_right
  iUnion_eq := by rw [← image_iUnion, ← iUnion_inter, hF.iUnion_eq]
  isUnitFrame k := ⟨fun y => (hF.isUnitFrame k).1 _, by
    rintro _ ⟨x, ⟨hx, hxj⟩, rfl⟩ q
    refine (hj.isCovered.isSmoothAt_comp_iff hxj).1
      (((hF.isUnitFrame k).2 x hx q).congr_of_eventuallyEq ?_)
    filter_upwards [j.open_source.mem_nhds hxj] with y hy
    simp [j.left_inv hy]⟩
  continuousOn k l := by
    refine (hF.continuousOn k l).comp (j.continuousOn_symm.mono ?_) ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
      exact j.map_source hx.2
    · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
      obtain rfl := j.injOn hy.2 hx.2 h
      rw [j.left_inv hx.2]
      exact ⟨hx.1, hy.1⟩

/-- The same points are odd. -/
theorem IsOddAt.image {x : X} (h : F.IsOddAt O p x) (hj : F.AgreesAlong F'.toMetricBundle j)
    (hx : x ∈ j.source) :
    F'.IsOddAt (fun k => j '' (O k ∩ j.source)) (fun k y => p k (j.symm y)) (j x) := by
  intro A hA hxA g hg
  obtain ⟨k, hk⟩ := h (j.source ∩ j ⁻¹' A) (j.isOpen_inter_preimage hA) ⟨hx, hxA⟩ (g ∘ j)
    ⟨fun y => hg.1 _, fun y hy q => (hj.isCovered.isSmoothAt_comp_iff
      (f := fun z => g z * q * (g z)⁻¹) hy.1).2 (hg.2 _ hy.2 q)⟩
  refine ⟨k, fun h1 => hk ?_⟩
  refine (h1.comp (j.continuousOn.mono fun y hy => hy.2.1) fun y hy =>
    ⟨⟨y, ⟨hy.1, hy.2.1⟩, rfl⟩, hy.2.2⟩).congr fun y hy => ?_
  simp [j.left_inv hy.2.1]

end Image

/-- **Lifts over cylinders.** -/
theorem IsUnitLift.cylinder (hF : F.IsUnitLift V O p) :
    F.cylinder.IsUnitLift (univ ×ˢ V) (fun k => univ ×ˢ O k) fun k q => p k q.2 where
  isOpen k := isOpen_univ.prod (hF.isOpen k)
  iUnion_eq := by rw [← prod_iUnion, hF.iUnion_eq]
  isUnitFrame k := ⟨fun q => (hF.isUnitFrame k).1 _, fun q hq r =>
    MetricBundle.IsSmoothAt.comp_snd ((hF.isUnitFrame k).2 q.2 hq.2 r)⟩
  continuousOn k l := (hF.continuousOn k l).comp continuousOn_snd fun q hq => ⟨hq.1.2, hq.2.2⟩

/-- The lines over the odd points are odd. -/
theorem IsOddAt.cylinder {x : X} (h : F.IsOddAt O p x) (t : ℝ) :
    F.cylinder.IsOddAt (fun k => univ ×ˢ O k) (fun k q => p k q.2) (t, x) := by
  intro A hA hx g hg
  have hc : Continuous fun y : X => (t, y) := .prodMk_right t
  obtain ⟨k, hk⟩ := h _ (hA.preimage hc) hx (fun y => g (t, y)) ⟨fun y => hg.1 _, fun y hy q =>
    MetricBundle.IsSmoothAt.slice (f := fun z => g z * q * (g z)⁻¹) (hg.2 (t, y) hy q)⟩
  refine ⟨k, fun h1 => hk fun y hy => ?_⟩
  have h2 : MapsTo (fun y : X => (t, y)) (O k ∩ (fun y => (t, y)) ⁻¹' A) (univ ×ˢ O k ∩ A) :=
    fun y hy => ⟨⟨mem_univ _, hy.1⟩, hy.2⟩
  exact (h1 (t, y) (h2 hy)).comp hc.continuousWithinAt h2

section Sum

variable {κ' : Type*} {V' : Set X} {O' : κ' → Set X} {p' : κ' → X → ℍ[ℝ]}

/-- **Lifts with continuous ratios** make one lift. -/
theorem IsUnitLift.sum (h : F.IsUnitLift V O p) (h' : F.IsUnitLift V' O' p')
    (hr : ∀ k l, ContinuousOn (fun x => (p k x)⁻¹ * p' l x) (O k ∩ O' l)) :
    F.IsUnitLift (V ∪ V') (Sum.elim O O') (Sum.elim p p') where
  isOpen := Sum.rec h.isOpen h'.isOpen
  iUnion_eq := by
    rw [← h.iUnion_eq, ← h'.iUnion_eq]
    exact iUnion_sum
  isUnitFrame := Sum.rec h.isUnitFrame h'.isUnitFrame
  continuousOn := by
    have h0 (k x) : p k x ≠ 0 := norm_ne_zero_iff.1 (by simp [(h.isUnitFrame k).1])
    have h1 (k x) : p' k x ≠ 0 := norm_ne_zero_iff.1 (by simp [(h'.isUnitFrame k).1])
    rintro (k | k) (l | l)
    · exact h.continuousOn k l
    · exact hr k l
    · refine (((hr l k).inv₀ fun x _ => mul_ne_zero (inv_ne_zero (h0 l x)) (h1 k x)).mono
        fun x hx => ⟨hx.2, hx.1⟩).congr fun x _ => by simp
    · exact h'.continuousOn k l

/-- Odd points of a part of a lift are odd. -/
theorem IsOddAt.of_comp {x : X} {e : κ → κ'} (h : F.IsOddAt (O' ∘ e) (p' ∘ e) x) :
    F.IsOddAt O' p' x := fun A hA hx g hg => (h A hA hx g hg).imp' e fun _ => id

end Sum

section Conj

variable [I.Boundaryless] {F₁ : QuaternionBundle T} {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hR : F₁.IsCovered F.toMetricBundle (.refl X) R) {r : X → ℍ[ℝ]} (hr : ∀ x, ‖r x‖ = 1)
  (hRr : ∀ x q, R x q = r x * q * (r x)⁻¹)
include hR hr hRr

private theorem isUnitFrame_conj {A : Set X} {g : X → ℍ[ℝ]} (hg : F.IsUnitFrame A g) :
    F₁.IsUnitFrame A fun x => (r x)⁻¹ * g x := by
  have h0 (x : X) : r x ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  refine ⟨fun x => by simp [hr, hg.1], fun x hx q => ?_⟩
  refine (hR.isFibreMap.isSmoothAt (mem_univ x) (hg.2 x hx q)).congr_of_eventuallyEq
    (.of_forall fun y => ((R y).symm_apply_eq.2 ?_).symm)
  simp [hRr, mul_assoc, h0]

/-- **Lifts are carried along conjugations.** -/
theorem IsUnitLift.conj (hF : F.IsUnitLift V O p) :
    F₁.IsUnitLift V O fun k x => (r x)⁻¹ * p k x where
  isOpen := hF.isOpen
  iUnion_eq := hF.iUnion_eq
  isUnitFrame k := isUnitFrame_conj hR hr hRr (hF.isUnitFrame k)
  continuousOn k l := (hF.continuousOn k l).congr fun x _ => by
    have h0 : r x ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
    simp [mul_assoc, h0]

/-- The same points are odd. -/
theorem IsOddAt.conj {x : X} (hF : F.IsOddAt O p x) :
    F₁.IsOddAt O (fun k x => (r x)⁻¹ * p k x) x := fun A hA hx g hg => by
  have h0 (x : X) : r x ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  obtain ⟨k, hk⟩ := hF A hA hx _ (isUnitFrame_conj hR.symm (r := fun x => (r x)⁻¹)
    (fun x => by simp [hr]) (fun x q => (R x).symm_apply_eq.2 (by simp [hRr, mul_assoc, h0])) hg)
  refine ⟨k, fun h => hk (h.congr fun x _ => ?_)⟩
  simp [mul_assoc]

end Conj

end FurtherProofs.Orbifold.QuaternionBundle
