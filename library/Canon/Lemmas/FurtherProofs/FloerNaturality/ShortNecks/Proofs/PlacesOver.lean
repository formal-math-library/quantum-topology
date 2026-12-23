/-
Discs over the disc of a neck on marked surfaces, and what is carried along them.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.JoinedThrough
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNecksOver

/-!
# Discs over the disc of a neck

A marked surface that carries the disc of a neck to a disc has necks of all small sizes there. Their
surfaces are marked by one surface, so that paths whose discs have positive index, and curves of
them, are read there.

## Main definitions

* `FurtherProofs.FloerNaturality.PlaceOver`: the disc and the size.
* `FurtherProofs.FloerNaturality.PlaceOver.surface`: the surface of the neck, marked.

## Main results

* `FurtherProofs.FloerNaturality.PlaceOver.isPositivePath`: the paths.
* `FurtherProofs.FloerNaturality.PlaceOver.isJoined`: the curves.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.SymFamily
open FloerTheory.BorderedUniqueness FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram}

/-- A disc of the marked surface `Z` to which the disc of the neck is carried, and its coordinate
divided by `exp (-length) / 2`. -/
structure PlaceOver (N : NeckPlace D) (Z : MarkedSurface D.Surface) where
  /-- The disc. -/
  place : NeckPlace (markedDiagram D Z)
  isMatched : IsMatched N.coord place.coord Z.map
  /-- The length of the neck. -/
  length : ℝ
  length_nonneg : 0 ≤ length
  /-- The coordinate of the neck. -/
  coord : BoundaryCoordinates Z.Carrier 1
  isShrunkCoordinate : IsShrunkCoordinate coord place.coord (Real.exp (-length) / 2)

namespace PlaceOver

variable {N : NeckPlace D} {Z : MarkedSurface D.Surface} (M : PlaceOver N Z)
  {c : BoundaryCoordinates D.Surface 1} (hc : IsShrunkCoordinate c N.coord (1 / 2))

/-- The diagram of the neck. -/
abbrev model : PointedDiagram := M.place.model M.isShrunkCoordinate

include hc in
/-- The coordinate of size `1 / 2` is carried to it. -/
theorem isMatched_coord : IsMatched c M.coord (stretchedSurface N.coord N.target Z M.length).map :=
  M.isMatched.stretched hc M.length_nonneg M.isShrunkCoordinate

/-- The surface of the neck, marked by the one of size `1 / 2`. -/
def surface : MarkedSurface (N.model hc).Surface :=
  sewnMarking (stretchedSurface N.coord N.target Z M.length) (M.isMatched_coord hc)

/-- The plain path of the neck. -/
abbrev plainPath (χ : AngleTorus → ℝ)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)) :
    M.model.target.Path (D.d + 1) :=
  M.place.plainPath χ J (.refl (ModelSurface M.coord))

/-- The circles and basepoints are carried. -/
theorem surface_comp : (∀ i, (M.surface hc).map ∘ (N.model hc).lower i = M.model.lower i) ∧
    (∀ i, (M.surface hc).map ∘ (N.model hc).upper i = M.model.upper i) ∧
      ∀ m, (M.surface hc).map ((N.model hc).w m) = M.model.w m :=
  N.sewnDiffeomorph_comp hc M.isShrunkCoordinate (M.isMatched_coord hc)
    fun _ hx => stretchedSurface_map Z _ (.inl hx)

variable {S : Set D.Generator}

/-- The generators are carried. -/
theorem exists_carries : ∀ x ∈ N.generators hc S,
    ∃ y ∈ M.place.generators M.isShrunkCoordinate (markedGenerator D Z '' S),
      Carries (M.surface hc).map x.1 y.1 := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hx), ?_⟩
  obtain ⟨p, hp, hpx⟩ := x.2.1
  have hps : ∀ k, p k ∉ (N.coord.coord 0).source := fun k hk => disjoint_left.1 N.disjoint hk
    (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hp k⟩)))
  refine ⟨Fin.cons (newMap c (AngleTorus.mk 1 1)) (oldMap c ∘ p), Equiv.refl _,
    (gluePoint_mk (e := oldMap c) p _).symm.trans
      (congrArg (fun q => gluePoint (oldMap c) (q, _)) hpx),
    Eq.trans ?_ ((gluePoint_mk (e := oldMap M.coord) (Z.map ∘ p) _).symm.trans
      (congrArg (fun q => gluePoint (oldMap M.coord) (q, newMap M.coord (AngleTorus.mk 1 1)))
        ((symmetricMap_mk Z.map p).symm.trans (congrArg _ hpx))))⟩
  refine congrArg SymmetricProductSpace.mk (funext fun i => Fin.cases ?_ (fun k => ?_) i)
  · exact sewnDiffeomorph_newMap (M.isMatched_coord hc) (newMap_source c hc.target ▸
      notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source 1).1)
  · exact (sewnDiffeomorph_oldMap (M.isMatched_coord hc) (oldMap_source c ▸
      notMem_small_disc c fun h' => hps k ((hc.mem_source _).1 h').1)).trans
        (congrArg _ (stretchedSurface_map Z _ (.inl (hps k))))

variable (hS : ∀ x ∈ S, ∀ y : D.Generator,
  Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S)

include hS

/-- **Paths whose discs have positive index** on a neck are read on the one of size `1 / 2`. -/
theorem isPositivePath {Y : MarkedSurface (ModelSurface M.coord)}
    {Q : (markedDiagram M.model Y).target.Path (D.d + 1)}
    (hQ : IsPositivePath (D := markedDiagram M.model Y) (markedGenerator M.model Y ''
      M.place.generators M.isShrunkCoordinate (markedGenerator D Z '' S)) Q) :
    IsPositivePath (D := markedDiagram (N.model hc) (markedThrough (M.surface hc) Y))
      (markedGenerator (N.model hc) _ '' N.generators hc S) Q :=
  isPositivePath_through (P := N.model hc) (Q := M.model) (M.surface hc).isOrientationPreservingOn
    rfl (congrArg range (funext fun i => congrArg range ((M.surface_comp hc).1 i)))
    (congrArg range (funext fun i => congrArg range ((M.surface_comp hc).2.1 i)))
    (mem_image_modelGenerator hS) (M.exists_carries hc) hQ

/-- **Joined paths** on a neck are joined on the one of size `1 / 2`. -/
theorem isJoined {p q : PositiveDatum (D := M.model)
      (M.place.generators M.isShrunkCoordinate (markedGenerator D Z '' S))} (h : p.IsJoined q)
    {B B' : AnalyticData (N.model hc)}
    (hB : (markedData (D := N.model hc) (markedThrough (M.surface hc) p.surface) B).IsPath p.path)
    (hB' : (markedData (D := N.model hc) (markedThrough (M.surface hc) q.surface) B').IsPath
      q.path) :
    PositiveDatum.IsJoined (D := N.model hc) (S := N.generators hc S)
      ⟨_, B, p.path, hB, M.isPositivePath hc hS p.isPositive⟩
      ⟨_, B', q.path, hB', M.isPositivePath hc hS q.isPositive⟩ :=
  h.through (P := N.model hc) (Q := M.model) (M.surface hc).isOrientationPreservingOn rfl
    (congrArg range (funext fun i => congrArg range ((M.surface_comp hc).1 i)))
    (congrArg range (funext fun i => congrArg range ((M.surface_comp hc).2.1 i)))
    (mem_image_modelGenerator hS) (M.exists_carries hc)
    (fun m => ⟨m, ((M.surface_comp hc).2.2 m).symm⟩) hB hB'

end PlaceOver

end FurtherProofs.FloerNaturality

end
