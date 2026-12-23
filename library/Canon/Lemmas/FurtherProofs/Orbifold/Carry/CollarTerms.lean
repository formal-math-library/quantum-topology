/-
Detection of obstructions in a collar for isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Gradients
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Terms
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Obstructions

/-!
# Detection in a collar for isomorphic bundles

An isomorphism of two bundles over a closed orbifold of dimension three carries the obstructions in
a collar of one to those of the other.  So slice terms detect them if they correspond to slice terms
which do.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.detectsInCollar`: the slice terms.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply pathVelocity
  re_apply_of_map_mul)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F F' : QuaternionBundle T}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F'.IsTurn F U b)

include h in
omit [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- Paths of one-forms come from such paths. -/
private theorem exists_formMap_eq {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F'.IsConnectionPath a) : ∃ a', F.IsConnectionPath a' ∧
      (fun t x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a' t x)) = a := by
  refine ⟨fun t x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a t x),
    ⟨MetricBundle.isSmooth_iff.2 fun p => h.symm.isBundleMap.isFibreMap_forms.cylinder.isSmoothAt
      (s := fun p : ℝ × N => a p.1 p.2) ⟨trivial, trivial⟩ (ha.isSmooth.isSmoothAt _),
        fun _ x _ => ?_⟩, ?_⟩
  · rw [formMap_one_apply]
    exact (re_apply_of_map_mul (h.symm.symm_mul x) _).trans (ha.re_eq_zero _ _ _)
  · funext t x
    simp [formMap_formMap]

/-- **Slice terms which detect the obstructions in a collar** correspond to such terms. -/
theorem detectsInCollar {𝓣 : Set (SliceTerm F)} {𝓣' : Set (SliceTerm F')}
    (h𝓣 : SliceTerm.DetectsInCollar 𝓣) (h' : ∀ S ∈ 𝓣, ∃ S' ∈ 𝓣', ∀ A, F.IsConnection A → ∀ x,
      S'.toFun (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun A x)) :
    SliceTerm.DetectsInCollar 𝓣' := by
  intro P Q φ β ε α δ γ η a w hb hε ho hg h0 t ht
  obtain ⟨a, ha, rfl⟩ := h.exists_carry_eq ho.isConnectionPath
  obtain ⟨w, hw, rfl⟩ := h.exists_formMap_eq ho.isConnectionPath_form
  have hA := ha.isConnection
  let L : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗ[ℝ] N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    LinearMap.pi fun x => (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).toLinearMap ∘ₗ LinearMap.proj x
  have hU (x : N) (v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v) = v := by simp [formMap_formMap]
  -- the perturbations and the curvatures correspond
  obtain ⟨K, hK⟩ := h.symm.exists_sliceTerm
  have hK' (P : SliceTerm F') : ∃ P' : SliceTerm F, ∀ A, P.toFun (h.carry A) = L (P'.toFun A) := by
    obtain ⟨P', -, -, -, hP⟩ := hK P
    refine ⟨P', fun A => funext fun x => ?_⟩
    have h1 : h.symm.carry (h.carry A) = A := funext fun x => by
      simp [carry_apply, formMap_formMap]
    have h2 := hP (h.carry A) x
    rw [h1] at h2
    simp [L, h2, formMap_formMap]
  obtain ⟨P', hP⟩ := hK' P
  obtain ⟨Q', hQ⟩ := hK' Q
  have hG (t : ℝ) : F'.starCurvature (h.carry (a t)) = L (F.starCurvature (a t)) :=
    funext (h.starCurvature_carry (hA t))
  have h1 := h𝓣 (P := P') (Q := Q') (a := a) (w := w) hb hε ?_ ?_ ?_ t ht
  · simp only [h1]
    exact funext fun x => map_zero _
  · have hPQ (t : ℝ) : (φ (ε * t) • P + β (ε * t) • Q).gradient (h.carry (a t)) =
        L ((φ (ε * t) • P' + β (ε * t) • Q').gradient (a t)) := by
      refine Eq.trans ?_ ((map_add L _ _).trans (congrArg₂ (· + ·) (hG t).symm
        ((map_add L _ _).trans (congrArg₂ (· + ·) (map_smul L _ _) (map_smul L _ _))))).symm
      rw [← hP, ← hQ]
      rfl
    refine ⟨ha, hw, fun t x ht => ?_, fun t x ht => ?_, fun t ht => ?_, fun t ht f hf hf0 h0 => ?_⟩
    · have h1 := ho.velocity_eq t x ht
      rw [h.pathVelocity_carry ha, hPQ] at h1
      rw [← hU x (pathVelocity a t x), h1, map_neg]
      exact congrArg (-·) (hU x _)
    · have h1 := (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
        (ho.hasDerivAt t x ht)
      simp only [Function.comp_def, hU] at h1
      refine h1.congr_deriv ((congrArg _ (PiLp.ext fun i => ?_)).trans (hU x _))
      have h2 := h.deriv_carry (S := Q') (S' := Q) (fun A _ x => congrFun (hQ A) x) (hA t)
        (hw.isConnection t) x
      refine (congrArg₂ (fun u v => u + β (ε * t) • v) (h.covExtDeriv_carry _
        ((hw.isConnection t).1.isDiffAt x) _ _) ((congrArg (fun v : PiLp 2 _ => v i) h2).trans
          (formMap_one_apply _ _ i))).trans ?_
      rw [formMap_one_apply, PiLp.toLp_apply, map_add, map_smul]
    · have h1 := ho.covDivergence_eq_zero t ht
      funext x
      have h2 := (h.covDivergence_carry (a t) (hw.isConnection t) x).symm.trans (congrFun h1 x)
      exact (map_eq_zero_iff _ (U x).symm.injective).1 h2
    · have h2 : F.IsTest f := ⟨hf, .of_compactSpace _, hf0⟩
      have h3 := h.isTest_symm_apply h2
      have h4 := ho.eq_zero_of_covForm t ht _ h3.isSmooth h3.re_eq_zero (by
        rw [h.covForm_carry_eq h2, h0]
        exact funext fun x => map_zero _)
      exact funext fun x => (map_eq_zero_iff _ (U x).symm.injective).1 (congrFun h4 x)
  · refine ⟨fun t ht => (hg.frequently_starCurvature t ht).mono fun s hs h1 => hs ?_,
      fun t ht => (hg.frequently_toFun t ht).mono fun s hs h1 => hs ?_, fun h1 => ?_⟩
    · rw [hG, hP, ← Set.image_singleton, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem h1
    · rw [hG, hP, hQ, ← Set.image_pair, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem h1
    · obtain ⟨x, i, hx⟩ := hg.exists_covExtDeriv_ne_zero (by rw [hG, h1, map_zero])
      refine ⟨x, i, fun h2 => hx ?_⟩
      rw [hQ]
      exact (h.covExtDeriv_carry _ ((Q'.isConnection (hA _)).1.isDiffAt x) _ _).trans (by
        rw [h2, map_zero])
  · intro S hS
    obtain ⟨S', hS', h1⟩ := h' S hS
    rw [← h0 S' hS']
    refine integral_congr_ae (.of_forall fun t => congrArg (β (ε * t) * ·)
      (integral_congr_ae (.of_forall fun x => ?_)))
    simp only [h1 _ (hA t), PiLp.inner_apply, formMap_one_apply]
    exact Finset.sum_congr rfl fun i _ => ((U x).symm.inner_map_map _ _).symm

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
