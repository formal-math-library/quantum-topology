/-
Sections over orbifolds which are carried along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Sections which are carried along identifications

Let parts of two orbifolds be identified, with bundles over them.  A section over the first orbifold
which vanishes off a set in its part is a section over the other orbifold, which vanishes off the
image of this set.

## Main definition

* `FurtherProofs.Orbifold.carrySection i f`: sections carried along `i`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.isSmooth_carrySection`
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.orderSize_carrySection`
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

section Carry

variable {X X' V : Type*} [TopologicalSpace X] [TopologicalSpace X'] [Zero V]
  (i : OpenPartialHomeomorph X X') (f : X → V)

/-- The function `f`, carried along the partial homeomorphism `i` and extended by zero. -/
def carrySection : X' → V := i.target.indicator (f ∘ i.symm)

variable {i f} {x : X} {y : X'} {C : Set X}

theorem carrySection_apply (hx : x ∈ i.source) : carrySection i f (i x) = f x :=
  (indicator_of_mem (i.map_source hx) _).trans (congrArg f (i.left_inv hx))

theorem carrySection_comp_eventuallyEq (hx : x ∈ i.source) : carrySection i f ∘ i =ᶠ[𝓝 x] f := by
  filter_upwards [i.open_source.mem_nhds hx] with z hz using carrySection_apply hz

theorem carrySection_eq_zero (h0 : ∀ x ∉ C, f x = 0) (hy : y ∉ i '' C) :
    carrySection i f y = 0 :=
  indicator_apply_eq_zero.2 fun hy' => h0 _ fun h => hy ⟨_, h, i.right_inv hy'⟩

theorem carrySection_eventuallyEq_zero (hC : IsClosed (i '' C)) (h0 : ∀ x ∉ C, f x = 0)
    (hy : y ∉ i '' C) : carrySection i f =ᶠ[𝓝 y] 0 := by
  filter_upwards [hC.isOpen_compl.mem_nhds hy] with z hz using carrySection_eq_zero h0 hz

/-- Functions on cylinders are carried on each slice. -/
theorem carrySection_prod (g : ℝ × X → V) (p : ℝ × X') :
    carrySection ((OpenPartialHomeomorph.refl ℝ).prod i) g p =
      carrySection i (fun x => g (p.1, x)) p.2 := by
  by_cases hp : p.2 ∈ i.target
  · exact (indicator_of_mem (show p ∈ univ ×ˢ i.target from ⟨mem_univ _, hp⟩) _).trans
      (indicator_of_mem hp (fun y => g (p.1, i.symm y))).symm
  · exact (indicator_of_notMem (show p ∉ univ ×ˢ i.target from fun h => hp h.2) _).trans
      (indicator_of_notMem hp _).symm

theorem carrySection_add {V : Type*} [AddCommGroup V] (f g : X → V) :
    carrySection i (f + g) = carrySection i f + carrySection i g := indicator_add' _ _ _

theorem carrySection_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℝ) (f : X → V) :
    carrySection i (c • f) = c • carrySection i f :=
  indicator_const_smul i.target c (f ∘ i.symm)

/-- Measurable functions are carried to measurable functions. -/
theorem measurable_carrySection [MeasurableSpace X] [BorelSpace X] [MeasurableSpace X']
    [BorelSpace X'] [MeasurableSpace V] (hf : Measurable f) : Measurable (carrySection i f) := by
  refine measurable_of_restrict_of_restrict_compl i.open_target.measurableSet ?_ ?_
  · rw [show i.target.domRestrict (carrySection i f) = f ∘ i.target.domRestrict i.symm from
      funext fun y => indicator_of_mem y.2 _]
    exact hf.comp i.continuousOn_symm.domRestrict.measurable
  · rw [show i.targetᶜ.domRestrict (carrySection i f) = 0 from
      funext fun y => indicator_of_notMem y.2 _]
    exact measurable_zero

end Carry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {i : OpenPartialHomeomorph X X'} {C : Set X} {f : X → V}

namespace MetricBundle.IsIdentification

variable (h : F.IsIdentification F' i) (hf : F.IsSmooth f)
include h hf

theorem isSmoothAt_carrySection {x : X} (hx : x ∈ i.source) :
    F'.IsSmoothAt (carrySection i f) (i x) :=
  (h.isSmoothAt_comp_iff hx).1
    ((hf.isSmoothAt x).congr_of_eventuallyEq (carrySection_comp_eventuallyEq hx))

/-- The sizes of a section which is carried along an identification. -/
theorem orderSize_carrySection (m : ℕ) {x : X} (hx : x ∈ i.source) :
    F'.orderSize m (carrySection i f) (i x) = F.orderSize m f x := by
  rw [← h.orderSize_comp m hx (h.isSmoothAt_carrySection hf hx),
    orderSize_congr_of_eventuallyEq m (carrySection_comp_eventuallyEq hx)]

/-- The covariant derivatives of a section which is carried along an identification. -/
theorem gradient_carrySection {x : X} (hx : x ∈ i.source) :
    F'.gradient (carrySection i f) (i x) = F.gradient f x := by
  rw [← h.gradient_comp hx (h.isSmoothAt_carrySection hf hx).isDiffAt]
  exact PiLp.ext fun k => deriv_congr_of_eventuallyEq (carrySection_comp_eventuallyEq hx) k

/-- **Smooth sections** are carried to smooth sections. -/
theorem isSmooth_carrySection (hC : IsClosed (i '' C)) (hCi : C ⊆ i.source)
    (h0 : ∀ x ∉ C, f x = 0) : F'.IsSmooth (carrySection i f) := isSmooth_iff.2 fun y => by
  by_cases hy : y ∈ i '' C
  · obtain ⟨x, hx, rfl⟩ := hy
    exact h.isSmoothAt_carrySection hf (hCi hx)
  · exact (isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq
      (carrySection_eventuallyEq_zero hC h0 hy)

end MetricBundle.IsIdentification

namespace QuaternionBundle

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {A : ℝ → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F.IsIdentification F'.toMetricBundle i) (hA : F.IsConnectionPath A)
include h hA

/-- The sizes of a path of connections which is carried along an identification. -/
theorem orderSize_path_carrySection (m : ℕ) (t : ℝ) {x : X} (hx : x ∈ i.source) :
    F'.forms.cylinder.orderSize m (fun p => carrySection i (A p.1) p.2) (t, i x) =
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2) (t, x) := by
  rw [← h.forms.cylinder.orderSize_carrySection hA.isSmooth m (x := (t, x)) ⟨mem_univ _, hx⟩]
  exact congrArg (F'.forms.cylinder.orderSize m · (t, i x))
    (funext fun p => (carrySection_prod (fun p => A p.1 p.2) p).symm)

/-- **Paths of connections** are carried to paths of connections. -/
theorem isConnectionPath_carrySection (hC : IsClosed (i '' C)) (hCi : C ⊆ i.source)
    (h0 : ∀ t, ∀ x ∉ C, A t x = 0) : F'.IsConnectionPath fun t => carrySection i (A t) := by
  refine ⟨?_, fun t y k => ?_⟩
  · have h1 : (OpenPartialHomeomorph.refl ℝ).prod i '' univ ×ˢ C = univ ×ˢ (i '' C) :=
      (prodMap_image_prod id i univ C).trans (by rw [image_id])
    have h2 := h.forms.cylinder.isSmooth_carrySection hA.isSmooth (C := univ ×ˢ C)
      (h1 ▸ isClosed_univ.prod hC) (prod_mono (subset_univ _) hCi)
      fun p hp => h0 p.1 p.2 fun hp' => hp ⟨mem_univ _, hp'⟩
    exact (congrArg F'.forms.cylinder.IsSmooth
      (funext fun p => carrySection_prod (fun p => A p.1 p.2) p)).mp h2
  · by_cases hy : y ∈ i '' C
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [carrySection_apply (hCi hx), hA.re_eq_zero]
    · rw [carrySection_eq_zero (h0 t) hy]
      rfl

end QuaternionBundle

end FurtherProofs.Orbifold
