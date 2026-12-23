/-
Bundles of quaternion algebras whose fibres are made of a complex line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NormalLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reframe

/-!
# Bundles which consist of a line

The fibres of the bundle of a line may be identified with the quaternions in one way for all
manifolds: the quaternion `z + w j` over `x` is the number `z` with a multiple of a unit vector,
which is chosen once for each line.  Then two such bundles agree as soon as their lines are equal.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConsistsOf F P`: bundles with these fibres.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConsistsAt F P x`: the same near a point.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConsistsOf.agreesAlong`: they agree.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConsistsAt.of_agreesAlong`: pieces of bundles.
* `FurtherProofs.InstantonKnot.IsLineField.exists_consistsOf`: each line has such a bundle.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {m : ℕ}

/-- The unit vectors of a measurable field of lines are measurable. -/
theorem measurable_unitVector {M : Type*} [MeasurableSpace M] {P : M → Matrix (Fin m) (Fin m) ℂ}
    (hP : ∀ a b, Measurable fun x => P x a b) (a : Fin m) :
    Measurable fun x => unitVector (P x) a := by
  classical
  let g (q : Set (Fin m) × (Fin m → Fin m → ℂ)) : ℂ :=
    if h : ∃ b, b ∈ q.1 then unitColumn q.2 h.choose a else 0
  have hg : Measurable g := measurable_from_prod_countable_right fun s => by
    by_cases h : ∃ b, b ∈ s
    · simp only [g, dif_pos h, unitColumn]
      fun_prop
    · simp only [g, dif_neg h]
      fun_prop
  have hs : Measurable fun x => {b | P x b b ≠ 0} := measurable_set_iff.2 fun b =>
    measurableSet_setOfPred.1 (hP b b (measurableSet_singleton 0).compl)
  have h : (fun x => unitVector (P x) a) = fun x => g ({b | P x b b ≠ 0}, fun b c => P x b c) := by
    funext x
    by_cases h : ∃ b, P x b b ≠ 0
    · have h1 : g ({b | P x b b ≠ 0}, fun b c => P x b c) = unitColumn (P x) h.choose a := dif_pos h
      exact (congrFun (dif_pos h) a).trans h1.symm
    · have h1 : g ({b | P x b b ≠ 0}, fun b c => P x b c) = 0 := dif_neg h
      exact (congrFun (dif_neg h) a).trans h1.symm
  rw [h]
  exact hg.comp (hs.prodMk (measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun c => hP b c))

/-- A quaternion in terms of a unit vector of a line. -/
theorem ProjectsOnto.ofPair_eq {P : Matrix (Fin m) (Fin m) ℂ} {s : Fin m → ℂ}
    (h : ProjectsOnto P s) (z w : ℂ) :
    ofPair z w = ofPair z 0 + ∑ a, ofPair (w * s a) 0 * ofPair 0 (conj (s a)) := by
  let φ : ℂ →+ ℍ[ℝ] := ⟨⟨fun w => ofPair 0 w, by ext <;> simp⟩, fun v w => by ext <;> simp⟩
  have h1 (a : Fin m) :
      ofPair (w * s a) 0 * ofPair 0 (conj (s a)) = φ (w * (s a * conj (s a))) := by
    rw [← mul_assoc]
    show _ = ofPair 0 (w * s a * conj (s a))
    ext <;> simp
  simp only [h1, ← map_sum, ← Finset.mul_sum, h.sum_eq, mul_one]
  show _ = ofPair z 0 + ofPair 0 w
  ext <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {P : M → Matrix (Fin m) (Fin m) ℂ} {P' : N → Matrix (Fin m) (Fin m) ℂ}
  {j : OpenPartialHomeomorph N M}

/-- Isomorphisms carry smooth sections to smooth sections. -/
theorem MetricBundle.IsCovered.isSmoothAt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F' : MetricBundle T' V} {F : MetricBundle T V} {U : N → V ≃ₗᵢ[ℝ] V}
    (hU : F'.IsCovered F j U) (hj : ContMDiffOn I I' ∞ j.symm j.target) {f : N → V} {y : M}
    (hy : y ∈ j.target) (hf : F'.IsSmoothAt f (j.symm y)) :
    F.IsSmoothAt (fun y => U (j.symm y) (f (j.symm y))) y := by
  have hjy := hj.contMDiffAt (j.open_target.mem_nhds hy)
  have h1 := (hU (T.index y) _ _ (j.map_target hy) (by
    rw [j.right_inv hy]
    exact T.mem_source_index y) (T'.mem_source_index _)).comp y hjy
  refine (h1.clm_apply (hf.comp y hjy)).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds hy] with z hz
  show F.turn _ z (U (j.symm z) (f (j.symm z))) = F.turn _ (j (j.symm z))
    (U (j.symm z) ((F'.turn _ (j.symm z)).symm (F'.turn _ (j.symm z) (f (j.symm z)))))
  rw [LinearIsometryEquiv.symm_apply_apply, j.right_inv hz]

namespace QuaternionBundle

/-- The quaternion `z + w j` in the fibre of the bundle over `x` is the complex number `z` with the
multiple `w` of the unit vector of the line onto which `P x` projects. -/
abbrev ConsistsOf (F : QuaternionBundle T) (P : M → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  F.IsLineBy P fun _ => .refl ℝ ℍ[ℝ]

/-- Near the point `x` the bundle consists of the line. -/
structure ConsistsAt (F : QuaternionBundle T) (P : M → Matrix (Fin m) (Fin m) ℂ) (x : M) :
    Prop where
  exists_projectsOnto : ∃ s, ProjectsOnto (P x) s
  isSmoothAt_I : F.IsSmoothAt (fun _ => ofPair Complex.I 0) x
  isSmoothAt_vector (a : Fin m) : F.IsSmoothAt (fun y => ofPair 0 (conj (unitVector (P y) a))) x

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'}

theorem consistsOf_iff : F.ConsistsOf P ↔ ∀ x, F.ConsistsAt P x :=
  ⟨fun h x => ⟨h.exists_projectsOnto x, h.isSmooth_I.isSmoothAt x,
    fun a => (h.isSmooth_vector a).isSmoothAt x⟩, fun h => ⟨fun x => (h x).exists_projectsOnto,
      fun _ _ _ => rfl, MetricBundle.isSmooth_iff.2 fun x => (h x).isSmoothAt_I,
        fun a => MetricBundle.isSmooth_iff.2 fun x => (h x).isSmoothAt_vector a⟩⟩

/-- **Bundles which consist of the same lines agree.** -/
theorem ConsistsOf.agreesAlong (h' : F'.ConsistsOf P') (h : F.ConsistsOf P)
    (hj : T'.IsPositive T j) (hP : ∀ x ∈ j.source, P' x = P (j x)) :
    F'.AgreesAlong F.toMetricBundle j :=
  IsLineBy.agreesAlong h' h hj hP fun _ _ => rfl

/-- **A bundle consists of lines** at the points of a piece which does so. -/
theorem ConsistsAt.of_agreesAlong {x : N} (h' : F'.ConsistsAt P' x)
    (hj : F'.AgreesAlong F.toMetricBundle j) (hP : ∀ x ∈ j.source, P' x = P (j x))
    (hx : x ∈ j.source) : F.ConsistsAt P (j x) := by
  have key {f : N → ℍ[ℝ]} (hf : F'.IsSmoothAt f x) : F.IsSmoothAt (fun y => f (j.symm y)) (j x) :=
    hj.isCovered.isSmoothAt hj.isPositive.contMDiffOn_symm (j.map_source hx)
      (by rwa [j.left_inv hx])
  refine ⟨hP x hx ▸ h'.exists_projectsOnto, key h'.isSmoothAt_I, fun a =>
    (key (h'.isSmoothAt_vector a)).congr_of_eventuallyEq ?_⟩
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
  rw [hP _ (j.map_target hy), j.right_inv hy]

/-- The identifications of the fibres of the bundle of a line are measurable. -/
theorem IsLineBy.measurable {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsLineBy P U) (p : ℍ[ℝ]) :
    @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => U x p := by
  borelize M ℍ[ℝ]
  have hs := measurable_unitVector fun a b =>
    (h.isOfLine.isLineField.contMDiff a b).continuous.measurable
  have hI := h.isSmooth_I.stronglyMeasurable.measurable
  have hv := fun a => (h.isSmooth_vector a).stronglyMeasurable.measurable
  have h1 (x : M) : U x 1 = 1 := by
    have h2 := h.map_mul x 1 1
    rw [mul_one] at h2
    exact (mul_eq_left₀ (by simp)).1 h2.symm
  have h2 (x : M) (z : ℂ) : U x (ofPair z 0) = z.re • 1 + z.im • U x (ofPair Complex.I 0) := by
    rw [← h1 x, ← map_smul, ← map_smul, ← map_add]
    exact congrArg (U x) (by ext <;> simp)
  let w : ℂ := ⟨p.imJ, p.imK⟩
  have h3 : (fun x => U x p) = fun x => p.re • 1 + p.imI • U x (ofPair Complex.I 0) +
      ∑ a, ((w * unitVector (P x) a).re • 1 + (w * unitVector (P x) a).im •
        U x (ofPair Complex.I 0)) * U x (ofPair 0 (conj (unitVector (P x) a))) := by
    funext x
    have h4 := (h.exists_projectsOnto x).choose_spec.projectsOnto_unitVector.ofPair_eq
      ⟨p.re, p.imI⟩ w
    refine (congrArg (U x) h4).trans ((map_add _ _ _).trans ?_)
    rw [map_sum, h2]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [h.map_mul, h2])
  rw [h3]
  refine ((hI.const_smul p.imI).const_add _).add (Finset.measurable_fun_sum _ fun a _ =>
    .mul ?_ (hv a))
  have h5 := (hs a).const_mul w
  exact ((Complex.measurable_re.comp h5).smul_const 1).add ((Complex.measurable_im.comp h5).smul hI)

end QuaternionBundle

/-- **Each line has such a bundle**, over the same frame with smaller gauges. -/
theorem IsLineField.exists_consistsOf [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (h : IsLineField I P) (T : MetricFrame I M n) :
    ∃ (ι : Type) (_ : Countable ι) (s : ι → Set M) (hs : ∀ a, IsOpen (s a)) (h : ∀ x, ∃ a, x ∈ s a)
      (F : QuaternionBundle (T.refine hs h)), F.ConsistsOf P := by
  obtain ⟨T₀, F₀, hT₀, hF₀⟩ := h.exists_isOfLine T
  obtain ⟨U, hU⟩ := hF₀.exists_isLineBy
  have hU' (x : M) (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [hU.map_mul])
  let F₁ := F₀.withFibres (fun x => (U x).symm) (fun k p => by
    borelize M ℍ[ℝ]
    exact (F₀.stronglyMeasurable_turn k (hU.measurable p).stronglyMeasurable).measurable) hU'
  have hF₁ {f : M → ℍ[ℝ]} (hf : F₀.IsSmooth fun x => U x (f x)) : F₁.IsSmooth f := hf
  obtain ⟨ι, hι, s, hs, hc, F₂, hF₂⟩ := F₁.exists_refine hT₀.isPositive.symm rfl
  have h1 : F₁.ConsistsOf P := ⟨hU.exists_projectsOnto, fun _ _ _ => rfl, hF₁ hU.isSmooth_I,
    fun a => hF₁ (hU.isSmooth_vector a)⟩
  exact ⟨ι, hι, s, hs, hc, F₂, h1.of_agreesAlong rfl hF₂⟩

end FurtherProofs.InstantonKnot
