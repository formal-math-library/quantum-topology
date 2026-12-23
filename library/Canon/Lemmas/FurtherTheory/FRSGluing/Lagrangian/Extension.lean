/-
Classes that come from a space below, carried over to a cut surface.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Vertical
import Canon.Lemmas.SingularCohomology.MayerVietoris

/-!
# Extension of a class over the caps of a cut surface

Let a surface and the surface cut along circles lie over two spaces `X` and `Y`, of which `Y` is
covered by a part of `X` and by two further parts over which there are lifts to the hemispheres of
one circle.  If a class of the cut surface has the same restriction to what is left as a class from
`X`, it comes from `Y`.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.mem_range_map`.
-/

open AlgebraicTopology BordismB Set Topology
open DefectTQFT.FRS (side)
open DefectTQFT.RoundSphere

noncomputable section

namespace FurtherTheory.FRSGluing

variable {M N : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A class of the cut surface that agrees with one from `X` on what is left comes from `Y`.** -/
theorem CutPieces.mem_range_map (K : CutPieces f ε N) {q : C(M.carrier, X)} {q' : C(N.carrier, Y)}
    (P : OpenPartialHomeomorph X Y)
    (hP : ∀ s ∉ equators f, q s ∈ P.source ∧ q' (K.rest s) = P (q s)) (i : ι) {V : Bool → Set Y}
    (hV : ∀ b, IsOpen (V b)) (hVd : Disjoint (V true) (V false))
    (hcov : ∀ y ∉ P.target, ∃ b, y ∈ V b) {σ : Bool → Y → S2} (hσ : ∀ b, ContinuousOn (σ b) (V b))
    (hcap : ∀ b, ∀ y ∈ V b, σ b y ∈ polarCap ε b ∧ q' (K.cap i b (σ b y)) = y)
    (hneg : ∀ b, ∀ y ∈ V b, y ∈ P.target → side b * height (σ b y) < 0)
    {ξ : singularCohomologyB ℝ X ℝ 1} {x : singularCohomologyB ℝ N.carrier ℝ 1}
    (hx : singularCohomologyB.map ℝ ℝ 1 K.restMap x =
      singularCohomologyB.map ℝ ℝ 1 (offCircles f) (singularCohomologyB.map ℝ ℝ 1 q ξ)) :
    x ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 q') := by
  let back : C(P.target, X) :=
    ⟨fun y => P.symm y, continuousOn_iff_continuous_domRestrict.1 P.continuousOn_symm⟩
  -- the class on the part of `X` vanishes where this part meets the caps
  have h0 : ∀ (y : ↥(P.target ∩ (V true ∪ V false))) (γ : Path y y),
      singularCohomologyB.evalLoop ℝ ℝ γ (singularCohomologyB.map ℝ ℝ 1
        (inclusionMap inter_subset_left) (singularCohomologyB.map ℝ ℝ 1 back ξ)) = 0 := by
    intro y γ
    obtain ⟨b, hb⟩ : ∃ b, ∀ t, (γ t).1 ∈ V b := by
      have h := (isPreconnected_range (continuous_subtype_val.comp γ.continuous)
        ).subset_or_subset (hV true) (hV false) hVd (by rintro _ ⟨t, rfl⟩; exact (γ t).2.2)
      rcases h with h | h
      exacts [⟨true, fun t => h ⟨t, rfl⟩⟩, ⟨false, fun t => h ⟨t, rfl⟩⟩]
    let δ : C(unitInterval, S2) := ⟨fun t => σ b (γ t).1,
      (hσ b).comp_continuous (continuous_subtype_val.comp γ.continuous) hb⟩
    have hδ : ∀ t, δ t ∈ polarCap ε b := fun t => (hcap b _ (hb t)).1
    have hn : ∀ t, side b * height (δ t) < 0 := fun t => hneg b _ (hb t) (γ t).2.1
    have ha : ∀ t, |height (δ t)| < ε := fun t => abs_height_lt K.width.1 (hδ t) (hn t).le
    have hm : ∀ t, f i (δ t) ∈ (equators f)ᶜ := fun t => K.collar_notMem (ha t) fun h => by
      have := hn t
      simp [h] at this
    have h01 : δ 1 = δ 0 := congrArg (fun y => σ b y.1) (γ.target.trans γ.source.symm)
    let η : C(unitInterval, ↥(equators f)ᶜ) := ⟨fun t => ⟨f i (δ t), hm t⟩,
      (continuous_iff_continuousAt.2 fun t => (K.isLocalDiffeomorphAt_collar
        (ha t)).contMDiffAt.continuousAt.comp δ.continuous.continuousAt).subtype_mk _⟩
    let η' : Path (η 0) (η 0) := ⟨η, rfl, Subtype.ext (congrArg (f i) h01)⟩
    have e1 : ∀ t, back ⟨(γ t).1, (γ t).2.1⟩ = q (f i (δ t)) := fun t => by
      have h1 : q' (K.cap i b (δ t)) = (γ t).1 := (hcap b _ (hb t)).2
      rw [K.cap_eq_rest (hδ t) (hn t), (hP _ (hm t)).2] at h1
      exact (congrArg P.symm h1.symm).trans (P.left_inv (hP _ (hm t)).1)
    have e2 := evalLoop_eq_zero_of_lift (K.capMap i b) (K.map_capMap i b x)
      (η'.map K.restMap.continuous) ⟨fun t => ⟨δ t, hδ t⟩, δ.continuous.subtype_mk _⟩
      (Subtype.ext h01) fun t => K.cap_eq_rest (hδ t) (hn t)
    rw [← singularCohomologyB.evalLoop_map, hx, singularCohomologyB.evalLoop_map,
      singularCohomologyB.evalLoop_map] at e2
    rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map, ← e2]
    exact singularCohomologyB.evalLoop_congr _ _ e1 _
  obtain ⟨ξ', h1, -⟩ := singularCohomologyB.exists_map_eq_of_openCover (R := ℝ) (A := ℝ)
    P.open_target ((hV true).union (hV false)) (eq_univ_of_forall fun y => by
      by_cases hy : y ∈ P.target
      · exact Or.inl hy
      · obtain ⟨b, hb⟩ := hcov y hy
        cases b
        exacts [Or.inr (Or.inr hb), Or.inr (Or.inl hb)])
    (singularCohomologyB.map ℝ ℝ 1 back ξ) 0 (by
      rw [map_zero]
      exact singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℝ _ ℝ _ h0)
  refine ⟨ξ', K.map_restMap_injective ?_⟩
  let g : C(↥(equators f)ᶜ, P.target) :=
    ⟨fun s => ⟨q' (K.restMap s), (hP s s.2).2 ▸ P.map_source (hP s s.2).1⟩, by fun_prop⟩
  have e1 : q'.comp K.restMap = (subsetInclusion P.target).comp g := rfl
  have e2 : back.comp g = q.comp (offCircles f) := ContinuousMap.ext fun s =>
    (congrArg P.symm (hP s s.2).2).trans (P.left_inv (hP s s.2).1)
  rw [hx, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e1, singularCohomologyB.map_comp,
    LinearMap.comp_apply, h1, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e2,
    singularCohomologyB.map_comp, LinearMap.comp_apply]

end FurtherTheory.FRSGluing
