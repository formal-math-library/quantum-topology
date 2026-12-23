/-
The parity of the circle tube about the core of an annular chart.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.AnnularFrames

/-!
# The parity of a circle tube, read in an annular chart

Let no turn bound in a connected closed four-manifold, and let the closed curves of a surface with a
tube be contractible.  A class modulo two on the frames over the tube then gives the parities of the
circle tubes about closed curves of the surface.

## Main results

* `HandleCalculus.Gompf.exists_turnClass_range`: the class.
* `HandleCalculus.Gompf.tubeParity_annulusTube_eq`: the parity of the tube about the core.
-/

open Set Function Filter Topology Module Canon
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {M : ClosedFour}
  {t : S × EuclideanSpace ℝ (Fin 2) → M.carrier} {P : Circle × ℝ → S}

/-- The core of an annular chart. -/
def coreCurve (hP : ∀ θ, (θ, 0) ∈ chartSet o P) : C(Circle, ↥(chartSet o P)) :=
  ⟨fun θ => ⟨(θ, 0), hP θ⟩, (by fun_prop : Continuous fun θ : Circle => (θ, (0 : ℝ))).subtype_mk _⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- **The class of the frames over a surface** whose closed curves are contractible. -/
theorem exists_turnClass_range [ConnectedSpace M.carrier] [ConnectedSpace S]
    (hM : ∀ x : M.carrier, ¬TurnBounds univ x)
    (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
    (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, γ θ ∈ range fun p => t (p, 0)) → γ.Nullhomotopic) :
    ∃ w : singularHomology 1 ↥(framesOn M.orientation (range t)) →+ ZMod 2, IsTurnOdd w ∧
      ∀ γ, w (closedCurveClass γ) = 0 ↔
        ((frameIncl M.orientation (range t)).comp γ).Nullhomotopic := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 2) S
  have hto : IsOpenEmbedding t := ht.isLocalHomeomorph.isOpenEmbedding_of_injective hti
  have : PathConnectedSpace ↥(range t) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_range hto.continuous)
  refine exists_isTurnOdd_nullhomotopic (fun γ => ?_) (hM (t (x, 0)))
  let e := hto.isEmbedding.toHomeomorph
  let c : C(Circle, S × EuclideanSpace ℝ (Fin 2)) := ⟨fun θ => e.symm (γ θ), by fun_prop⟩
  have hc : ∀ θ, t (c θ) = γ θ := fun θ => congrArg Subtype.val (e.apply_symm_apply (γ θ))
  obtain ⟨y, hy⟩ := hn ⟨fun θ => t ((c θ).1, 0), hto.continuous.comp (by fun_prop)⟩
    fun θ => ⟨(c θ).1, rfl⟩
  refine ⟨y, .trans ⟨⟨⟨fun p => t ((c p.2).1, (1 - p.1 : ℝ) • (c p.2).2),
    hto.continuous.comp (by fun_prop)⟩, fun θ => ?_, fun θ => ?_⟩⟩ hy⟩
  · show t ((c θ).1, (1 - ((0 : unitInterval) : ℝ)) • (c θ).2) = _
    rw [Icc.coe_zero, sub_zero, one_smul]
    exact hc θ
  · show t ((c θ).1, (1 - ((1 : unitInterval) : ℝ)) • (c θ).2) = _
    rw [Icc.coe_one, sub_self, zero_smul]
    rfl

variable (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
  (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)

include ht hto in
/-- The differential of the thin tube about the core of a chart. -/
private theorem mfderiv_thinCircle (hP : ∀ θ, (θ, 0) ∈ chartSet o P) {r : ℝ}
    (h : IsCircleTube M (thinCircle r (annulusTube t P))) (θ : Circle)
    {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {α : ℝ → ℝ} {w : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hκ : HasDerivAt κ w 0) (hκ0 : κ 0 = 0) (hα : HasDerivAt α a 0) (hα0 : Circle.exp (α 0) = θ) :
    (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (thinCircle r (annulusTube t P)) ((0, θ) : CircleModel)
      ((w, a • Surface.circleTangent θ) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 4)) =
      mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (annulusTube t P) (corePoint (θ, 0))
        ((r • w, a • Surface.circleTangent θ) :
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) := by
  have h1 : HasDerivAt (fun s => squash r (κ s)) (r • w) 0 := by
    have h2 := hasFDerivAt_squash_zero (E := EuclideanSpace ℝ (Fin 3)) r
    rw [← hκ0] at h2
    exact h2.comp_hasDerivAt (0 : ℝ) hκ
  have h3 : corePoint (θ, 0) = ((0, θ) : CircleModel) := Prod.ext (by
    ext i; fin_cases i <;> simp [corePoint]) rfl
  refine (mfderiv_modelCurve (T := thinCircle r (annulusTube t P)) hκ hα (p := (0, θ))
    (Prod.ext hκ0.symm hα0.symm) ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))).trans
    (mfderiv_modelCurve (T := annulusTube t P) h1 hα (p := corePoint (θ, 0)) ?_
      (mdifferentiableAt_annulusTube ht hto ⟨(θ, 0), hP θ⟩)).symm
  rw [h3, hκ0, squash_zero, hα0]

/-- **The parity of the circle tube about the core of a chart**, by the frames in the chart. -/
theorem tubeParity_annulusTube_eq (hti : Injective t)
    (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, γ θ ∈ range fun p => t (p, 0)) → γ.Nullhomotopic)
    {w : singularHomology 1 ↥(framesOn M.orientation (range t)) →+ ZMod 2}
    (hw : ∀ γ, w (closedCurveClass γ) = 0 ↔
      ((frameIncl M.orientation (range t)).comp γ).Nullhomotopic)
    (hP : ∀ θ, (θ, 0) ∈ chartSet o P) (hPi : Injective fun θ => P (θ, 0)) :
    tubeParity (annulusTube t P) = 1 + w (closedCurveClass
      ((chartFrame ht hto P).comp ((coreCurve hP).prodMk (.const _ 1)))) := by
  have h3 : ∀ θ : Circle, corePoint (θ, 0) = ((0, θ) : CircleModel) := fun θ => Prod.ext (by
    ext i; fin_cases i <;> simp [corePoint]) rfl
  have h4 : ∀ θ : Circle, annulusTube t P (0, θ) = t (P (θ, 0), 0) := annulusTube_zero t P
  have h5 := fun θ => annulusTube_positive ht hto (corePoint_mem (hP θ))
  simp only [h3] at h5
  obtain ⟨r, h, hr⟩ := ((eventually_isCircleTube (fun θ => (h5 θ).1) (fun θ => (h5 θ).2)
    fun θ θ' h => hPi (congrArg Prod.fst (hti ((h4 θ).symm.trans (Eq.trans h (h4 θ')))))).and
      self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  have hc : ∀ θ : Circle, thinCircle r (annulusTube t P) (0, θ) = t (P (θ, 0), 0) := fun θ => by
    rw [thinCircle, squash_zero, h4]
  have hB : ∀ θ, thinCircle r (annulusTube t P) (0, θ) ∈ range t := fun θ => ⟨_, (hc θ).symm⟩
  have h6 : (h.frameLoop hB).Homotopic
      ((chartFrame ht hto P).comp ((coreCurve hP).prodMk (.const _ 1))) := by
    refine (homotopic_of_isMixable fun θ i => ⟨?_, fun hi => ?_⟩).symm
    · exact (hc θ).trans (annulusTube_corePoint (t := t) (P := P) (θ, 0)).symm
    obtain ⟨a, rfl⟩ := Circle.exp_surjective θ
    have h8 : comps ((h.frameLoop hB (Circle.exp a)).1.1 i) =
        (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (thinCircle r (annulusTube t P))
          ((0, Circle.exp a) : CircleModel) (coreBasis (Circle.exp a)
            (Fin.cast finrank_circleModel.symm i)) : EuclideanSpace ℝ (Fin 4)) := rfl
    have h9 : ∀ w : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun s : ℝ => s • w) w 0 := fun w => by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    rw [coreBasis_cast] at h8
    have hL : ∀ (L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 3)), L (r • u, 0) = r • L (u, 0) :=
      fun L u => by rw [← L.map_smul]; simp
    have h10 : ∀ u : EuclideanSpace ℝ (Fin 3), _ = _ := fun u => mfderiv_thinCircle ht hto hP h
      (Circle.exp a) (h9 u) (zero_smul _ _) (hasDerivAt_const (0 : ℝ) a) rfl
    have hi' : i = 0 ∨ i = 1 ∨ i = 3 := by omega
    rcases hi' with rfl | rfl | rfl
    · refine ⟨r, hr, h8.trans (Eq.trans ?_ (congrArg (r • ·)
        (comps_chartFrame ht hto (coreCurve hP (Circle.exp a)) 1 0)).symm)⟩
      have h11 := h10 (EuclideanSpace.single 0 1)
      rw [zero_smul] at h11
      exact h11.trans (hL _ _)
    · refine ⟨r, hr, h8.trans (Eq.trans ?_ (congrArg (r • ·)
        (comps_chartFrame ht hto (coreCurve hP (Circle.exp a)) 1 1)).symm)⟩
      have h11 := h10 (EuclideanSpace.single 1 1)
      rw [zero_smul] at h11
      exact h11.trans (hL _ _)
    · refine ⟨1, one_pos, h8.trans (Eq.trans ?_ (Eq.trans (one_smul ℝ _)
        (comps_chartFrame ht hto (coreCurve hP (Circle.exp a)) 1 3)).symm)⟩
      have h11 := mfderiv_thinCircle ht hto hP h (Circle.exp a) (hasDerivAt_const (0 : ℝ) 0) rfl
        ((hasDerivAt_id (0 : ℝ)).const_add a) (by simp)
      rw [one_smul, smul_zero] at h11
      refine h11.trans (congrArg (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (annulusTube t P)
        (corePoint (Circle.exp a, 0))) (Prod.ext ?_ ?_))
      · show (0 : EuclideanSpace ℝ (Fin 3)) = -((1 : Circle) : ℂ).im • EuclideanSpace.single 2 1
        simp
      · show (Surface.circleTangent (Circle.exp a) : EuclideanSpace ℝ (Fin 1)) =
          ((1 : Circle) : ℂ).re • Surface.circleTangent (Circle.exp a)
        simp
  have h7 := (tubeParity_eq_zero_iff hr h).trans
    (h.isGoodNull_iff_of_forall (hn _ fun θ => ⟨P (θ, 0), (hc θ).symm⟩) hB hw)
  rw [closedCurveClass_eq_of_homotopic h6] at h7
  generalize tubeParity (annulusTube t P) = a at h7 ⊢
  generalize w _ = b at h7 ⊢
  revert a b
  decide

end HandleCalculus.Gompf
