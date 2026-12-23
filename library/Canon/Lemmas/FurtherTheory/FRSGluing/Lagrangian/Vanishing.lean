/-
Classes of first cohomology of a cut surface are determined off the hemispheres.
-/
import Canon.Lemmas.DefectTQFT.Manifold.InjOnPart
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Caps
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Parts
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# The first cohomology of a surface cut along circles

A class of first cohomology of a surface that is cut along circles and closed with hemispheres
vanishes on the hemispheres, which are simply connected, so it is determined by its restriction to
what is left of the old surface.

## Main definitions

* `FurtherTheory.FRSGluing.CutPieces.restMap`, `FurtherTheory.FRSGluing.CutPieces.capMap`: the maps
  of what is left of the old surface and of the continued hemispheres.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.map_capMap`: a class is zero on a hemisphere.
* `FurtherTheory.FRSGluing.CutPieces.map_restMap_injective`: a class is determined by its
  restriction to what is left.
-/

open AlgebraicTopology BordismB Manifold Set Topology
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FRSGluing

/-- A class whose pull-back along a map is zero vanishes on the loops that lift. -/
theorem evalLoop_eq_zero_of_lift {S B : Type} [TopologicalSpace S] [TopologicalSpace B]
    (g : C(S, B)) {c : singularCohomologyB ℝ B ℝ 1} (hc : singularCohomologyB.map ℝ ℝ 1 g c = 0)
    {x : B} (γ : Path x x) (δ : C(unitInterval, S)) (h01 : δ 1 = δ 0) (h : ∀ t, g (δ t) = γ t) :
    singularCohomologyB.evalLoop ℝ ℝ γ c = 0 := by
  let δ' : Path (δ 0) (δ 0) := ⟨δ, rfl, h01⟩
  rw [singularCohomologyB.evalLoop_congr γ (δ'.map g.continuous) (fun t => (h t).symm),
    ← singularCohomologyB.evalLoop_map, hc, map_zero]

variable {M N : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier} {ε : ℝ}

namespace CutPieces

variable (K : CutPieces f ε N)

/-- The map of what is left of the old surface. -/
def restMap : C(↥(equators f)ᶜ, N.carrier) :=
  ⟨fun x => K.rest x, continuous_iff_continuousAt.2 fun x =>
    (K.isLocalDiffeomorphAt_rest x.2).contMDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt⟩

/-- The map of a continued hemisphere. -/
def capMap (i : ι) (b : Bool) : C(↥(polarCap ε b), N.carrier) :=
  ⟨fun u => K.cap i b u, continuous_iff_continuousAt.2 fun u =>
    (K.isLocalDiffeomorphAt_cap u.2).contMDiffAt.continuousAt.comp
      continuous_subtype_val.continuousAt⟩

/-- A class of first cohomology is zero on a hemisphere. -/
theorem map_capMap (i : ι) (b : Bool) (c : singularCohomologyB ℝ N.carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 (K.capMap i b) c = 0 := by
  have := contractibleSpace_polarCap K.width.1 K.width.2 b
  have := subsingleton_singularCohomology_one (R := ℝ) (X := ↥(polarCap ε b)) (A := ℝ)
  exact Subsingleton.elim _ _

/-- **A class is determined by its restriction to what is left of the old surface.** -/
theorem eq_zero_of_map_restMap {c : singularCohomologyB ℝ N.carrier ℝ 1}
    (hc : singularCohomologyB.map ℝ ℝ 1 K.restMap c = 0) : c = 0 := by
  rcases isEmpty_or_nonempty M.carrier with hM | hM
  · refine singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℝ _ ℝ _ fun y γ => ?_
    rcases K.cover y with ⟨x, -⟩ | ⟨i, -, u, -⟩
    exacts [isEmptyElim x, isEmptyElim (f i u)]
  obtain ⟨P, hPs, hPt, hPe, -⟩ := DefectTQFT.exists_openPartialHomeomorph_of_injOn
    K.isClosed_equators.isOpen_compl (fun x hx => K.isLocalDiffeomorphAt_rest hx) K.rest_injOn
  have hN : Nonempty S2 := ⟨ofSpace (pole true)⟩
  choose Q hQs hQt hQe _ using fun k : ι × Bool =>
    DefectTQFT.exists_openPartialHomeomorph_of_injOn (f := K.cap k.1 k.2) (isOpen_polarCap ε k.2)
      (fun u hu => K.isLocalDiffeomorphAt_cap hu)
      fun u hu v hv e => (K.cap_injective _ _ _ _ u hu v hv e).2.2
  refine eq_zero_of_parts P.open_target (fun k => (Q k).open_target) (fun y => ?_)
    (fun k l y hk hl => ?_) (fun k => ?_) c (fun x γ hγ => ?_) fun k x γ hγ => ?_
  · rw [hPt]
    rcases K.cover y with ⟨x, hx, h⟩ | ⟨i, b, u, hu, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨(i, b), (hQt (i, b)).ge ⟨u, hu, h⟩⟩
  · rw [hQt] at hk hl
    obtain ⟨u, hu, rfl⟩ := hk
    obtain ⟨v, hv, e⟩ := hl
    obtain ⟨h1, h2, -⟩ := K.cap_injective _ _ _ _ v hv u hu e
    exact (Prod.ext h1 h2).symm
  · have e : P.target ∩ (Q k).target = K.cap k.1 k.2 '' halfAnnulus ε k.2 := by
      rw [hPt, hQt]
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, u, hu, e⟩
        exact ⟨u, ⟨hu, ((K.overlap x hx _ _ u hu).1 e.symm).1⟩, e⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨f k.1 u, K.collar_notMem (abs_height_lt K.width.1 hu.1 hu.2.le)
          fun h0 => ?_, (K.cap_eq_rest hu.1 hu.2).symm⟩, u, hu.1, rfl⟩
        have := hu.2
        simp [h0] at this
    rw [e]
    exact (isPathConnected_halfAnnulus K.width.1 K.width.2 k.2).image' fun u hu =>
      (K.isLocalDiffeomorphAt_cap hu.1).contMDiffAt.continuousAt.continuousWithinAt
  · have hm : ∀ t, P.symm (γ t) ∈ (equators f)ᶜ := fun t => hPs ▸ P.map_target (hγ t)
    refine evalLoop_eq_zero_of_lift K.restMap hc γ ⟨fun t => ⟨P.symm (γ t), hm t⟩, ?_⟩ ?_
      fun t => ?_
    · exact (P.continuousOn_symm.comp_continuous γ.continuous hγ).subtype_mk _
    · exact Subtype.ext (congrArg P.symm (γ.target.trans γ.source.symm))
    · exact (congrFun hPe _).symm.trans (P.right_inv (hγ t))
  · have hm : ∀ t, (Q k).symm (γ t) ∈ polarCap ε k.2 := fun t => hQs k ▸ (Q k).map_target (hγ t)
    refine evalLoop_eq_zero_of_lift (K.capMap k.1 k.2) (K.map_capMap k.1 k.2 c) γ
      ⟨fun t => ⟨(Q k).symm (γ t), hm t⟩, ?_⟩ ?_ fun t => ?_
    · exact ((Q k).continuousOn_symm.comp_continuous γ.continuous hγ).subtype_mk _
    · exact Subtype.ext (congrArg (Q k).symm (γ.target.trans γ.source.symm))
    · exact (congrFun (hQe k) _).symm.trans ((Q k).right_inv (hγ t))

/-- Two classes with the same restriction to what is left of the old surface are equal. -/
theorem map_restMap_injective :
    Function.Injective (singularCohomologyB.map ℝ ℝ 1 K.restMap) :=
  (injective_iff_map_eq_zero _).2 fun _ => K.eq_zero_of_map_restMap

end CutPieces

end FurtherTheory.FRSGluing
