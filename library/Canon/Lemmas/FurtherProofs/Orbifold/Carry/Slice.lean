/-
Data of instanton homology for an isomorphic bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Signs

/-!
# Data of instanton homology for an isomorphic bundle

Isomorphic bundles over a closed three-orbifold have the same data of instanton homology: the
generators correspond, with their degrees and with the numbers of trajectories.

## Main definition

* `FurtherProofs.Orbifold.FloerSlice.carry`: **the data** for an isomorphic bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.detects_image`: perturbations which detect
  one-forms.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply re_apply_of_map_mul)

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Perturbations which detect one-forms** are carried to such perturbations. -/
theorem QuaternionBundle.IsTurn.detects_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace J X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame J X 3}
    {F F' : QuaternionBundle T} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : F'.IsTurn F U b) {𝓣 : Set (SliceTerm F)} (h𝓣 : SliceTerm.Detects 𝓣)
    {f : SliceTerm F → SliceTerm F'} (hf : ∀ S A x,
      (f S).toFun (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun A x)) :
    SliceTerm.Detects (f '' 𝓣) := by
  refine h.carry.surjective.forall.2 fun A hA hi a ha hd h0 => ?_
  have h1 (x : X) : formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x)) = a x := by
    rw [formMap_formMap]
    simp
  have ha' : F.IsConnection fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x) :=
    h.symm.isConnection_formMap ha
  have h2 := h𝓣 A (h.isConnection_carry.1 hA) (fun ψ hψ hψ0 => ?_) _ ha' (fun x => ?_)
    fun S hS => ?_
  · refine funext fun x => (h1 x).symm.trans ?_
    exact (congrArg (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (congrFun h2 x)).trans (map_zero _)
  · have h3 := hi (fun x => (U x).symm (ψ x)) ⟨MetricBundle.isSmooth_iff.2 fun x =>
      h.isBundleMap.isSmoothAt_comp (x := x) trivial (hψ.isSmooth.isSmoothAt _),
        hψ.hasCompactSupport.mono fun x hx h0 => hx (by simp [h0]), fun x => by
          rw [re_apply_of_map_mul (h.symm_mul x), hψ.re_eq_zero]⟩
      (funext fun x => PiLp.ext fun i => by
        rw [h.covForm_carry A (hψ.isSmooth.isDiffAt x), hψ0]
        exact map_zero _)
    exact funext fun x => (map_eq_zero_iff _ (U x).symm.injective).1 (congrFun h3 x)
  · have h3 := h.divergence_add_carry A (ha'.1.isDiffAt x)
    simp only [← formMap_one_apply (U x).symm, h1] at h3
    exact (map_eq_zero_iff _ (U x).symm.injective).1 (h3.symm.trans (hd x))
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h0 _ ⟨S, hS, rfl⟩)
    beta_reduce
    rw [hf, PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [formMap_one_apply, formMap_one_apply]
      exact ((U x).symm.inner_map_eq_flip _ _).symm

namespace FloerSlice

open SliceDatum

variable (N : FloerSlice) {B : QuaternionBundle N.frame} {U : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : B.IsTurn N.bundle U b) {P : SliceTerm B}

/-- **The data of instanton homology for an isomorphic bundle.** The perturbation `P` has the same
values at corresponding connections. -/
def carry (hPs : P.IsSmoothTerm)
    (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.datum.term.function A) :
    FloerSlice where
  datum := N.datum.withBundle B P
  connectedSpace := N.connectedSpace
  isLocallyDouble := N.isLocallyDouble
  isSmoothTerm_term := hPs
  isRegular := h.isRegular (N := N.datum) hP N.isRegular
  isRegularTo := h.isRegularTo (N := N.datum) hP N.isRegularTo
  exists_isSmoothTerm_detects := by
    obtain ⟨𝓣, h1, h2, h3⟩ := N.exists_isSmoothTerm_detects
    obtain ⟨K, hK⟩ := h.exists_sliceTerm
    choose f hf using hK
    refine ⟨f '' 𝓣, h1.image f, ?_, h.detects_image h3 fun S => (hf S).2.2.2⟩
    rintro _ ⟨S, hS, rfl⟩
    exact (hf S).1 (h2 S hS)
  exists_isSmoothTerm_isClock := (h.classes (N := N.datum) hP).surjective.forall.2 fun s => by
    obtain ⟨S, hS, hs⟩ := N.exists_isSmoothTerm_isClock s
    obtain ⟨K, hK⟩ := h.exists_sliceTerm
    obtain ⟨S', h1, -, h2, -⟩ := hK S
    exact ⟨S', h1 hS, (h.isClock_classes (N := N.datum) hP h2).2 hs⟩
  unitForm := (N.exists_carriesSigns h hP).choose
  isSmooth_unitForm := by
    obtain ⟨_, hu, -⟩ := (N.exists_carriesSigns h hP).choose_spec
    rw [UnitForm.IsSmooth, hu]
    exact N.isSmooth_unitForm
  degree s := N.degree ((h.classes (N := N.datum) hP).symm s)
  hasParity_cylinder := h.hasParity_cylinder (N := N.datum) hP N.hasParity_cylinder
  signs := (N.exists_carriesSigns h hP).choose_spec.choose
  isNormal := (N.exists_carriesSigns h hP).choose_spec.choose_spec.2.1
  isCoherent := (N.exists_carriesSigns h hP).choose_spec.choose_spec.2.2.1
  differential s t := N.differential ((h.classes (N := N.datum) hP).symm s)
    ((h.classes (N := N.datum) hP).symm t)
  differential_self s := N.differential_self _
  isCount := by
    obtain ⟨-, -, ho, h1⟩ := (N.exists_carriesSigns h hP).choose_spec.choose_spec
    exact h1.isCount (QuaternionBundle.Ends.IsCoherent.isInvariant ho) N.isCount

/-- The orientations of the linearised equations over the cylinder correspond. -/
theorem carriesSigns_carry (hPs : P.IsSmoothTerm)
    (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.datum.term.function A) :
    h.CarriesSigns (N := N.datum) hP N.signs (N.carry h hPs hP).signs :=
  (N.exists_carriesSigns h hP).choose_spec.choose_spec.2.2.2

end FloerSlice

end FurtherProofs.Orbifold
