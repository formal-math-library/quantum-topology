/-
Bigger colours of graphs along the dual of a triangulation.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Colours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Coupons
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.FilledSurface
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.ReadsGraphs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Ends
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Legs

/-!
# Bigger colours of graphs along the dual of a triangulation

A ribbon graph may lie along some of the lines dual to a triangulation of a bordism.  In a
Reshetikhin–Turaev theory the colours of its lines may be replaced by objects that contain them,
also at the ends, and a missing line by one whose colour contains the unit.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsRecoloured`: a coupon with such colours.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_recolourMaps`.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR FieldTheoryResults.Orbifold Set
open Supplements (surfaceWithPunctures)
open MonoidalCategory hiding tensorList
open RibbonGraphB (tensorList openCube level)
open DefectTQFT.RT.Recolour (mark)
open LatticeConjectures.Skein (IsStrictOnObjects)
open scoped Manifold ContDiff

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

section Coupons

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- At a tetrahedron of sign `ε` whose lines have the colours `x`, some of them missing, `f` is the
coupon between these colours, and `g` is the coupon between the colours `Y` that `f` becomes when
the colours are included by `h` and `p`, with missing colours drawn as the unit. -/
def IsRecoloured (ε : ℤˣ) (x : Fin 4 → Option V) (Y : Fin 4 → V)
    (h : ∀ i, (x i).getD (𝟙_ V) ⟶ Y i) (p : ∀ i, Y i ⟶ (x i).getD (𝟙_ V)) (f g : Arrow V) : Prop :=
  let meet (i j i' j' : Fin 4) : Prop :=
    ∃ f₀ : (x i).getD (𝟙_ V) ⊗ (x j).getD (𝟙_ V) ⟶ (x i').getD (𝟙_ V) ⊗ (x j').getD (𝟙_ V),
      f = Arrow.mk ((mergeUnits (x i) (x j)).inv ≫ f₀ ≫ (mergeUnits (x i') (x j')).hom) ∧
      g = Arrow.mk ((p i ⊗ₘ p j) ≫ f₀ ≫ (h i' ⊗ₘ h j'))
  if ε = 1 then meet 2 0 1 3 else meet 1 3 2 0

/-- The colours, with missing ones as the unit, as retracts of the others. -/
def recolourPair {ι : Type*} (x : ι → Option V) (Y : ι → V) (h : ∀ i, (x i).getD (𝟙_ V) ⟶ Y i)
    (p : ∀ i, Y i ⟶ (x i).getD (𝟙_ V)) (hp : ∀ i, h i ≫ p i = 𝟙 _) (i : ι) : RetractPair V :=
  ⟨(x i).getD (𝟙_ V), Y i, ⟨h i, p i, hp i⟩⟩

/-- The two coupons are the two parts of an extended one between pairs. -/
theorem IsRecoloured.exists_isExtended {ε : ℤˣ} {x : Fin 4 → Option V} {Y : Fin 4 → V}
    {h : ∀ i, (x i).getD (𝟙_ V) ⟶ Y i} {p : ∀ i, Y i ⟶ (x i).getD (𝟙_ V)} {f g : Arrow V}
    (H : IsRecoloured ε x Y h p f g) (hp : ∀ i, h i ≫ p i = 𝟙 _) :
    ∃ (F : tensorList ((legFaces ε false).map (recolourPair x Y h p hp)) ⟶
        tensorList ((legFaces ε true).map (recolourPair x Y h p hp)))
      (g₀ : tensorList ((legFaces ε false).map Y) ⟶ tensorList ((legFaces ε true).map Y)),
      RetractPair.IsExtended F ∧ IsUnitFilling ε x f (RetractPair.small.mapArrow.obj (Arrow.mk F)) ∧
        g = Arrow.mk g₀ ∧ RetractPair.big.mapArrow.obj (Arrow.mk F) = Arrow.mk g₀ := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨f₀, hf, hg⟩ := H
    exact ⟨(f₀, (p 2 ⊗ₘ p 0) ≫ f₀ ≫ (h 1 ⊗ₘ h 3)), _, rfl, ⟨f₀, rfl, hf⟩, hg, rfl⟩
  · obtain ⟨f₀, hf, hg⟩ := H
    exact ⟨(f₀, (p 1 ⊗ₘ p 3) ≫ f₀ ≫ (h 2 ⊗ₘ h 0)), _, rfl, ⟨f₀, rfl, hf⟩, hg, rfl⟩

omit [MonoidalCategory V] in
/-- Equal inclusions and projections give equal pairs. -/
theorem RetractPair.mk_eq {X Y X' Y' : V} {e : Retract X Y} {e' : Retract X' Y'}
    (hi : Arrow.mk e.i = Arrow.mk e'.i) (hr : Arrow.mk e.r = Arrow.mk e'.r) :
    (⟨X, Y, e⟩ : RetractPair V) = ⟨X', Y', e'⟩ := by
  obtain ⟨rfl, rfl, hi⟩ := (Arrow.mk_eq_mk_iff _ _).1 hi
  obtain ⟨_, _, hr⟩ := (Arrow.mk_eq_mk_iff _ _).1 hr
  exact ext_retract (by simpa using hi) (by simpa using hr)

omit [MonoidalCategory V] in
/-- A projection stays one if it and its inclusion are replaced by equal arrows. -/
theorem comp_eq_id_of_mk_eq {X Y X' Y' : V} {h : X ⟶ Y} {p : Y ⟶ X} {h' : X' ⟶ Y'} {p' : Y' ⟶ X'}
    (hh : Arrow.mk h = Arrow.mk h') (hp : Arrow.mk p = Arrow.mk p') (H : h ≫ p = 𝟙 X) :
    h' ≫ p' = 𝟙 X' := by
  obtain ⟨rfl, rfl, hh⟩ := (Arrow.mk_eq_mk_iff _ _).1 hh
  obtain ⟨_, _, hp⟩ := (Arrow.mk_eq_mk_iff _ _).1 hp
  simp_all

end Coupons

section Legs

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {G : CobordismGraph W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- Every ribbon along the dual of a triangulation ends at a coupon. -/
theorem exists_mem_legs_of_isAlongDual (hG : IsAlongDual t G line point)
    (hline : Function.Injective line) (ρ : Fin G.diagram.graph.ribbons) :
    ∃ e c top, (ρ, e) ∈ G.diagram.graph.legs c top := by
  obtain ⟨φ, r, -, -, -, hl, -, hs⟩ := hG
  have hu : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hcube : G.diagram.strand ρ (1 / 2) ∈ openCube :=
    G.diagram.strand_mem_openCube ρ _ hu fun e _ h => by cases e <;> norm_num [level] at h
  obtain ⟨s, i, hi, -⟩ := hs ⟨_, G.support_subset_nhd
    ⟨Or.inl (mem_iUnion.2 ⟨ρ, _, hu, rfl⟩), hcube⟩⟩ ρ _ hu hcube
  obtain ⟨top, htop⟩ : ∃ top, i ∈ legFaces (t.sign s) top := by
    rcases Int.units_eq_one_or (t.sign s) with h | h <;> rw [h] <;> fin_cases i <;> decide
  obtain ⟨c, rfl⟩ := point.surjective s
  have hmem : line ρ ∈ (G.diagram.graph.legs c top).map fun b => line b.1 := by
    rw [(hl c top).1, ← hi]
    exact List.mem_filter.2 ⟨List.mem_map_of_mem htop, by simp [hi]⟩
  obtain ⟨⟨ρ', e⟩, hb, hρ⟩ := List.mem_map.1 hmem
  obtain rfl : ρ' = ρ := hline hρ
  exact ⟨e, c, top, hb⟩

end Legs

section Carried

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {D : Type u'}
  [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D] {F : C ⥤ D}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {K₀ : τ.toTriangulation.Simplex 2 → C} {K₁ : τ'.toTriangulation.Simplex 2 → C}

/-- A graph between surfaces with dual points, with the colours carried along. -/
def dualGraph (hF : IsStrictOnObjects F) (G : CobordismGraph (S := surfaceWithPunctures S τ K₀)
      (S' := surfaceWithPunctures S' τ' K₁) W) :
    CobordismGraph (S := surfaceWithPunctures S τ fun s => F.obj (K₀ s))
      (S' := surfaceWithPunctures S' τ' fun s => F.obj (K₁ s)) W :=
  DefectTQFT.RT.Recolour.graph hF G (range_comp (mark F) _) (range_comp (mark F) _)

/-- Its coupons are carried along. -/
theorem mk_coupon_dualGraph (hF : IsStrictOnObjects F)
    (G : CobordismGraph (S := surfaceWithPunctures S τ K₀)
      (S' := surfaceWithPunctures S' τ' K₁) W) (c : Fin G.diagram.graph.coupons) :
    Arrow.mk ((dualGraph hF G).diagram.colouring.coupon c) =
      F.mapArrow.obj (Arrow.mk (G.diagram.colouring.coupon c)) :=
  LatticeConjectures.Skein.mapColouring_arrow hF _ c

end Carried

section Maps

variable {k : Type v} [Field k] [IsAlgClosed k] {V : Type u} [Category.{v} V] [Preadditive V]
  [Linear k V] [MonoidalCategory V] [BraidedCategory V] [RigidCategory V] [MonoidalPreadditive V]
  [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V} {r : k} (hθ : TensorCat.IsModular k θ)
  (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)

section Complete

variable {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
  {t : BordismTriangulation W τ τ'} {M₀ : τ.toTriangulation.Simplex 2 → V}
  {M₁ : τ'.toTriangulation.Simplex 2 → V}
  {G G' : CobordismGraph (S := surfaceWithPunctures S τ M₀)
    (S' := surfaceWithPunctures S' τ' M₁) W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {line' : Fin G'.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point' : Fin G'.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

include hθ hr in
/-- Two graphs along all lines dual to a triangulation with the same colours have the same map. -/
theorem map_eq_of_colours {M : t.toTriangulation.Simplex 2 → V}
    (f : ∀ s, tensorList ((legFaces (t.sign s) false).map fun i => M (s.face i)) ⟶
      tensorList ((legFaces (t.sign s) true).map fun i => M (s.face i)))
    (h₀ : ∀ F G, F.1 = G.1.image t.inVertex → M F = M₀ G)
    (h₁ : ∀ F G, F.1 = G.1.image t.outVertex → M F = M₁ G)
    (hG : IsAlongDual (R := surfaceWithPunctures S τ M₀) (R' := surfaceWithPunctures S' τ' M₁)
      t G line point) (hline : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ))
    (hpoint : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (f (point c)))
    (hG' : IsAlongDual (R := surfaceWithPunctures S τ M₀) (R' := surfaceWithPunctures S' τ' M₁)
      t G' line' point') (hline' : ∀ ρ, G'.diagram.colouring.ribbon ρ = M (line' ρ))
    (hpoint' : ∀ c, Arrow.mk (G'.diagram.colouring.coupon c) = Arrow.mk (f (point' c))) (n : ℤ) :
    Z.map (⟨W, G, n⟩ : DecoratedCobordism (surfaceWithPunctures S τ M₀)
        (surfaceWithPunctures S' τ' M₁)) =
      Z.map (⟨W, G', n⟩ : DecoratedCobordism (surfaceWithPunctures S τ M₀)
        (surfaceWithPunctures S' τ' M₁)) := by
  obtain ⟨Θ, -, hΘ⟩ := exists_readsGraphs Z hθ hr
  obtain ⟨c, hc⟩ := exists_coupons t M f
  obtain ⟨g, hg, e⟩ := hΘ t h₀ h₁ c G line point n hG hline fun p a hpa =>
    (hpoint p).trans ((congrArg (fun s => Arrow.mk (f s)) hpa).trans (hc a))
  obtain ⟨g', hg', e'⟩ := hΘ t h₀ h₁ c G' line' point' n hG' hline' fun p a hpa =>
    (hpoint' p).trans ((congrArg (fun s => Arrow.mk (f s)) hpa).trans (hc a))
  rw [e, e', hg.eq Z.isGraphTQFT.1 hg']

end Complete

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
include hθ hr in
/-- The maps between the spaces of a surface with two colourings of the dual points. -/
theorem exists_dualMaps :
    ∃ (up : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
        (K : τ.toTriangulation.Simplex 2 → RetractPair V),
          Z.obj (surfaceWithPunctures S τ fun F => (K F).fst) ⟶
            Z.obj (surfaceWithPunctures S τ fun F => (K F).snd))
      (down : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
        (K : τ.toTriangulation.Simplex 2 → RetractPair V),
          Z.obj (surfaceWithPunctures S τ fun F => (K F).snd) ⟶
            Z.obj (surfaceWithPunctures S τ fun F => (K F).fst)),
      (∀ S τ K, up S τ K ≫ down S τ K = 𝟙 _ ∧
        ((∀ F, IsIso (K F).retract.i) → down S τ K ≫ up S τ K = 𝟙 _)) ∧
      ∀ {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
        {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
        {K₀ : τ.toTriangulation.Simplex 2 → RetractPair V}
        {K₁ : τ'.toTriangulation.Simplex 2 → RetractPair V}
        (G : CobordismGraph (S := surfaceWithPunctures S τ K₀)
          (S' := surfaceWithPunctures S' τ' K₁) W) (n : ℤ),
        RetractPair.IsRecoloured G.figure →
        Z.map (⟨W, dualGraph (RetractPair.isStrictOnObjects_big V) G, n⟩ :
            DecoratedCobordism (surfaceWithPunctures S τ fun F => (K₀ F).snd)
              (surfaceWithPunctures S' τ' fun F => (K₁ F).snd)) =
          down S τ K₀ ≫ Z.map (⟨W, dualGraph (RetractPair.isStrictOnObjects_small V) G, n⟩ :
            DecoratedCobordism (surfaceWithPunctures S τ fun F => (K₀ F).fst)
              (surfaceWithPunctures S' τ' fun F => (K₁ F).fst)) ≫ up S' τ' K₁ := by
  obtain ⟨up, down, hud, hmap⟩ := RetractPair.exists_retractMaps hθ hr Z
  have hs (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
      (K : τ.toTriangulation.Simplex 2 → RetractPair V) :=
    range_comp (mark RetractPair.small) fun F => dualPuncture τ F (K F)
  have hb (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
      (K : τ.toTriangulation.Simplex 2 → RetractPair V) :=
    range_comp (mark RetractPair.big) fun F => dualPuncture τ F (K F)
  refine ⟨fun S τ K => up (surfaceWithPunctures S τ K) (hs S τ K) (hb S τ K),
    fun S τ K => down (surfaceWithPunctures S τ K) (hs S τ K) (hb S τ K),
    fun S τ K => ⟨(hud _ _ _).1, fun h => (hud _ _ _).2 ?_⟩,
    fun {S S' τ τ' W K₀ K₁} G n hG => hmap (S := surfaceWithPunctures S τ K₀)
      (S' := surfaceWithPunctures S' τ' K₁) ⟨W, G, n⟩ (hs S τ K₀) (hb S τ K₀) (hs S' τ' K₁)
      (hb S' τ' K₁) hG⟩
  rintro _ ⟨s, rfl⟩
  exact h s

end Maps

section Main

variable {k : Type v} [Field k] [IsAlgClosed k] {V : Type u} [Category.{v} V] [Preadditive V]
  [Linear k V] [MonoidalCategory V] [BraidedCategory V] [RigidCategory V] [MonoidalPreadditive V]
  [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V} {r : k}

/-- **Colours may be replaced by bigger ones**, also at the ends, and a missing line by one of any
colour that contains the unit. -/
theorem exists_recolourMaps (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) :
    ∃ (i : ∀ (S : DecoratedSurface V) (τ : OrderedTriangulation S.surface)
          {x : τ.toTriangulation.Simplex 2 → Option V} {Y : τ.toTriangulation.Simplex 2 → V}
          (_ : ∀ F, (x F).getD (𝟙_ V) ⟶ Y F) (_ : ∀ F, Y F ⟶ (x F).getD (𝟙_ V)),
          S.marks = {p | ∃ F, ∃ X ∈ x F, p = dualPuncture τ F X} →
            (Z.obj S ⟶ Z.obj (surfaceWithPunctures S.toExtendedSurface τ Y)))
      (q : ∀ (S : DecoratedSurface V) (τ : OrderedTriangulation S.surface)
          {x : τ.toTriangulation.Simplex 2 → Option V} {Y : τ.toTriangulation.Simplex 2 → V}
          (_ : ∀ F, (x F).getD (𝟙_ V) ⟶ Y F) (_ : ∀ F, Y F ⟶ (x F).getD (𝟙_ V)),
          S.marks = {p | ∃ F, ∃ X ∈ x F, p = dualPuncture τ F X} →
            (Z.obj (surfaceWithPunctures S.toExtendedSurface τ Y) ⟶ Z.obj S)),
      (∀ (S : DecoratedSurface V) (τ : OrderedTriangulation S.surface)
          {x : τ.toTriangulation.Simplex 2 → Option V} {Y : τ.toTriangulation.Simplex 2 → V}
          (h : ∀ F, (x F).getD (𝟙_ V) ⟶ Y F) (p : ∀ F, Y F ⟶ (x F).getD (𝟙_ V)) (hS : S.marks = _),
          ((∀ F, h F ≫ p F = 𝟙 _) → i S τ h p hS ≫ q S τ h p hS = 𝟙 _) ∧
          ((∀ F, p F ≫ h F = 𝟙 _) → q S τ h p hS ≫ i S τ h p hS = 𝟙 _)) ∧
      ∀ {S S' : DecoratedSurface V} {τ : OrderedTriangulation S.surface}
        {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
        (t : BordismTriangulation W τ τ') {x : t.toTriangulation.Simplex 2 → Option V}
        {Y : t.toTriangulation.Simplex 2 → V} {x₀ : τ.toTriangulation.Simplex 2 → Option V}
        {Y₀ : τ.toTriangulation.Simplex 2 → V} {x₁ : τ'.toTriangulation.Simplex 2 → Option V}
        {Y₁ : τ'.toTriangulation.Simplex 2 → V}
        (h : ∀ F, (x F).getD (𝟙_ V) ⟶ Y F) (p : ∀ F, Y F ⟶ (x F).getD (𝟙_ V))
        (h₀ : ∀ F, (x₀ F).getD (𝟙_ V) ⟶ Y₀ F) (p₀ : ∀ F, Y₀ F ⟶ (x₀ F).getD (𝟙_ V))
        (h₁ : ∀ F, (x₁ F).getD (𝟙_ V) ⟶ Y₁ F) (p₁ : ∀ F, Y₁ F ⟶ (x₁ F).getD (𝟙_ V))
        (hS : S.marks = {p | ∃ F, ∃ X ∈ x₀ F, p = dualPuncture τ F X})
        (hS' : S'.marks = {p | ∃ F, ∃ X ∈ x₁ F, p = dualPuncture τ' F X})
        (R : CobordismGraph (S := S) (S' := S') W)
        (line : Fin R.diagram.graph.ribbons ↪ t.toTriangulation.Simplex 2)
        (point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
        (R' : CobordismGraph (S := surfaceWithPunctures S.toExtendedSurface τ Y₀)
          (S' := surfaceWithPunctures S'.toExtendedSurface τ' Y₁) W)
        (line' : Fin R'.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
        (point' : Fin R'.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) (n : ℤ),
        (∀ F, h F ≫ p F = 𝟙 _) →
        (∀ F G, F.1 = G.1.image t.inVertex → x F = x₀ G ∧
          Arrow.mk (h F) = Arrow.mk (h₀ G) ∧ Arrow.mk (p F) = Arrow.mk (p₀ G)) →
        (∀ F G, F.1 = G.1.image t.outVertex → x F = x₁ G ∧
          Arrow.mk (h F) = Arrow.mk (h₁ G) ∧ Arrow.mk (p F) = Arrow.mk (p₁ G)) →
        IsAlongDual t R line point →
        IsAlongDual (R := surfaceWithPunctures S.toExtendedSurface τ Y₀)
          (R' := surfaceWithPunctures S'.toExtendedSurface τ' Y₁) t R' line' point' →
        (∀ ρ, x (line ρ) = some (R.diagram.colouring.ribbon ρ)) →
        (∀ F ∉ Set.range line, x F = none) →
        (∀ ρ, R'.diagram.colouring.ribbon ρ = Y (line' ρ)) →
        (∀ c c', point c = point' c' → IsRecoloured (t.sign (point c))
          (fun i => x ((point c).face i)) (fun i => Y ((point c).face i))
          (fun i => h ((point c).face i)) (fun i => p ((point c).face i))
          (Arrow.mk (R.diagram.colouring.coupon c)) (Arrow.mk (R'.diagram.colouring.coupon c'))) →
        Z.map (⟨W, R', n⟩ : DecoratedCobordism (surfaceWithPunctures S.toExtendedSurface τ Y₀)
            (surfaceWithPunctures S'.toExtendedSurface τ' Y₁)) =
          q S τ h₀ p₀ hS ≫ Z.map (⟨W, R, n⟩ : DecoratedCobordism S S') ≫ i S' τ' h₁ p₁ hS' := by
  obtain ⟨u, hu⟩ := exists_filledSurface_iso hθ hr Z
  obtain ⟨up, down, hud, hmap⟩ := exists_dualMaps hθ hr Z
  have key {A B C : ModuleCat.{v} k} (u : A ≅ B) (i : B ⟶ C) (q : C ⟶ B) :
      (i ≫ q = 𝟙 _ → (u.hom ≫ i) ≫ q ≫ u.inv = 𝟙 _) ∧
        (q ≫ i = 𝟙 _ → (q ≫ u.inv) ≫ u.hom ≫ i = 𝟙 _) :=
    ⟨fun h => by simp [reassoc_of% h], fun h => by simp [h]⟩
  have key' {A A' B B' C C' : ModuleCat.{v} k} (u : A ≅ B) (u' : A' ≅ B') {f : A ⟶ A'} {g : B ⟶ B'}
      (h : f ≫ u'.hom = u.hom ≫ g) (d : C ⟶ B) (s : B' ⟶ C') :
      d ≫ g ≫ s = (d ≫ u.inv) ≫ f ≫ u'.hom ≫ s := by
    simp [reassoc_of% h]
  have hex (S : DecoratedSurface V) (τ : OrderedTriangulation S.surface)
      {x : τ.toTriangulation.Simplex 2 → Option V} {Y : τ.toTriangulation.Simplex 2 → V}
      (h : ∀ F, (x F).getD (𝟙_ V) ⟶ Y F) (p : ∀ F, Y F ⟶ (x F).getD (𝟙_ V))
      (hS : S.marks = {p | ∃ F, ∃ X ∈ x F, p = dualPuncture τ F X}) :
      ∃ (i : Z.obj S ⟶ Z.obj (surfaceWithPunctures S.toExtendedSurface τ Y))
        (q : Z.obj (surfaceWithPunctures S.toExtendedSurface τ Y) ⟶ Z.obj S),
        ((∀ F, h F ≫ p F = 𝟙 _) → i ≫ q = 𝟙 _) ∧ ((∀ F, p F ≫ h F = 𝟙 _) → q ≫ i = 𝟙 _) ∧
        ∀ hp : ∀ F, h F ≫ p F = 𝟙 _,
          i = (u S τ x hS).hom ≫ up S.toExtendedSurface τ (recolourPair x Y h p hp) ∧
          q = down S.toExtendedSurface τ (recolourPair x Y h p hp) ≫ (u S τ x hS).inv := by
    by_cases hp : ∀ F, h F ≫ p F = 𝟙 _
    · let K := recolourPair x Y h p hp
      obtain ⟨e₁, e₂⟩ := hud S.toExtendedSurface τ K
      exact ⟨(u S τ x hS).hom ≫ up S.toExtendedSurface τ K,
        down S.toExtendedSurface τ K ≫ (u S τ x hS).inv, fun _ => (key _ _ _).1 e₁,
        fun hp' => (key _ _ _).2 (e₂ fun F => ⟨p F, hp F, hp' F⟩), fun _ => ⟨rfl, rfl⟩⟩
    by_cases hp' : ∀ F, p F ≫ h F = 𝟙 _
    · let K (F) : RetractPair V := ⟨Y F, (x F).getD (𝟙_ V), ⟨p F, h F, hp' F⟩⟩
      exact ⟨(u S τ x hS).hom ≫ down S.toExtendedSurface τ K,
        up S.toExtendedSurface τ K ≫ (u S τ x hS).inv, fun h => (hp h).elim,
        fun _ => (key _ _ _).2 (hud S.toExtendedSurface τ K).1, fun h => (hp h).elim⟩
    · exact ⟨0, 0, fun h => (hp h).elim, fun h => (hp' h).elim, fun h => (hp h).elim⟩
  choose i q hiq hqi hi using hex
  refine ⟨i, q, fun S τ _ _ h p hS => ⟨hiq S τ h p hS, hqi S τ h p hS⟩, ?_⟩
  intro S S' τ τ' W t x Y x₀ Y₀ x₁ Y₁ h p h₀ p₀ h₁ p₁ hS hS' R line point R' line' point' n hp hin
    hout hR hR' hx hx' hY hcoupon
  have hp₀ : ∀ G, h₀ G ≫ p₀ G = 𝟙 _ := fun G => by
    obtain ⟨-, e, e'⟩ := hin ⟨_, t.inVertex_mem _ G.2.1, (Finset.card_image_of_injective _
      t.strictMono_inVertex.injective).trans G.2.2⟩ G rfl
    exact comp_eq_id_of_mk_eq e e' (hp _)
  have hp₁ : ∀ G, h₁ G ≫ p₁ G = 𝟙 _ := fun G => by
    obtain ⟨-, e, e'⟩ := hout ⟨_, t.outVertex_mem _ G.2.1, (Finset.card_image_of_injective _
      t.strictMono_outVertex.injective).trans G.2.2⟩ G rfl
    exact comp_eq_id_of_mk_eq e e' (hp _)
  have hc (s) := by
    have h := hcoupon (point.symm s) (point'.symm s) (by simp)
    rw [point.apply_symm_apply] at h
    exact h.exists_isExtended fun i => hp (s.face i)
  choose F f hF hfill hf hbig using hc
  obtain ⟨H, lineH, pointH, hH, hlineH, hpointH⟩ := exists_isAlongDual_of_colours hR'
    (recolourPair x Y h p hp) F (m := recolourPair x₀ Y₀ h₀ p₀ hp₀)
    (m' := recolourPair x₁ Y₁ h₁ p₁ hp₁)
    (fun G F e => (RetractPair.mk_eq (hin F G e).2.1 (hin F G e).2.2).symm)
    (fun G F e => (RetractPair.mk_eq (hout F G e).2.1 (hout F G e).2.2).symm)
  have hrec : RetractPair.IsRecoloured H.figure := RetractPair.isRecoloured_of_legs H
    (fun c => (congrArg (fun a : Arrow _ => RetractPair.IsExtended a.hom) (hpointH c)).mpr (hF _))
    (exists_mem_legs_of_isAlongDual hH lineH.injective)
  have hB := map_eq_of_colours hθ hr Z f (fun F G e => congrArg Comma.right (hin F G e).2.1)
    (fun F G e => congrArg Comma.right (hout F G e).2.1) hR' hY
    (fun c => by have h := hf (point' c); rwa [point'.symm_apply_apply] at h)
    (G' := dualGraph (RetractPair.isStrictOnObjects_big V) H) hH
    (fun ρ => congrArg RetractPair.snd (hlineH ρ))
    (fun c => (mk_coupon_dualGraph _ H c).trans
      ((congrArg RetractPair.big.mapArrow.obj (hpointH c)).trans (hbig _))) n
  have hA := hu hS hS' t x R line point (dualGraph (RetractPair.isStrictOnObjects_small V) H) lineH
    pointH n hR hH hx hx' (fun ρ => congrArg RetractPair.fst (hlineH ρ)) fun c c' e => by
      have h := hfill (point c)
      rw [point.symm_apply_apply] at h
      exact (congrArg (IsUnitFilling _ _ _) ((mk_coupon_dualGraph _ H c').trans (congrArg
        RetractPair.small.mapArrow.obj ((hpointH c').trans
          (congrArg (fun s => Arrow.mk (F s)) e.symm))))).mpr h
  rw [(hi S τ h₀ p₀ hS hp₀).2, (hi S' τ' h₁ p₁ hS' hp₁).1]
  exact hB.trans ((hmap H n hrec).trans (key' _ _ hA _ _))

end Main

end FurtherTheorems.GeneralisedOrbifolds

end
