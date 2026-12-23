/-
Ribbons of the unit colour along dual lines may be left out.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Completion
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Coupons
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.UnitRibbons
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Ribbon

/-!
# Ribbons of the unit colour along dual lines

A ribbon graph along some of the lines dual to a triangulated bordism has in a Reshetikhin–Turaev
theory the map of a graph along all of them, in which the other lines have the unit colour.  The
ends of the latter have marked points at all triangles.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.filledSurface`: a surface with more marked points of the unit
  colour.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_coupons_of_isAlongDual`: the coupons of a graph along
  all dual lines.
* `FurtherTheorems.GeneralisedOrbifolds.exists_filledSurface_iso`: the isomorphisms of the state
  spaces.
-/

open BordismB CategoryTheory RibbonGraphB Set DGGPR DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open Supplements (surfaceWithPunctures)
open FurtherNotions.DualGraph RelationModel FieldTheoryResults.Orbifold FieldTheoryResults.Orbifold.Dual
open MonoidalCategory hiding tensorList

attribute [local instance] RelationModel.braided RelationModel.rightRigid

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Coupons

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {S S' : DecoratedSurface V} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {M : t.toTriangulation.Simplex 2 → V}
  {R : CobordismGraph (S := S) (S' := S') W}
  {line : Fin R.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- The coupons of a graph along all dual lines are those of a coloured system. -/
theorem exists_coupons_of_isAlongDual (hR : IsAlongDual t R line point)
    (hline : ∀ ρ, R.diagram.colouring.ribbon ρ = M (line ρ)) :
    ∃ c : Coupons t M, ∀ p a, point p = orbifoldTet t a →
      Arrow.mk (R.diagram.colouring.coupon p) = Arrow.mk (c a) := by
  obtain ⟨-, -, -, -, -, hlegs, -⟩ := hR
  have hbase : ∀ s top, R.diagram.graph.baseColour R.diagram.colouring.ribbon (point.symm s) top =
      tensorList ((legFaces (t.sign s) top).map fun i => M (s.face i)) := fun s top => by
    have h1 := (hlegs (point.symm s) top).1.trans
      (List.filter_eq_self.2 fun F _ => decide_eq_true (line.surjective F))
    rw [Equiv.apply_symm_apply] at h1
    rw [funext hline, baseColour_eq_of_upward (hlegs _ top).2 h1, List.map_map]
    rfl
  have key : ∀ {A B A' B' : V} (h : A' = A) (h' : B = B') (f : A ⟶ B),
      Arrow.mk f = Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') := by
    rintro A B A' B' rfl rfl f
    simp
  obtain ⟨c, hc⟩ := exists_coupons t M fun s => eqToHom (hbase s false).symm ≫
    R.diagram.colouring.coupon (point.symm s) ≫ eqToHom (hbase s true)
  refine ⟨c, fun p a h => ?_⟩
  obtain rfl : p = point.symm (orbifoldTet t a) := (point.symm_apply_eq.2 h.symm).symm
  exact (key _ _ _).trans (hc a)

end Coupons

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The surface `S` with a marked point at every point dual to a triangle, of the unit colour where
`x` gives none. -/
abbrev filledSurface (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (x : τ.toTriangulation.Simplex 2 → Option V) : DecoratedSurface V :=
  surfaceWithPunctures S τ fun F => (x F).getD (𝟙_ V)

variable {k : Type v} [Field k] [IsAlgClosed k] [BraidedCategory V] [RigidCategory V]
  [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V} {r : k}

/-- **Ribbons of the unit colour may be left out**, also at the ends. -/
theorem exists_filledSurface_iso (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) :
    ∃ u : ∀ (S : DecoratedSurface V) (τ : OrderedTriangulation S.surface)
        (x : τ.toTriangulation.Simplex 2 → Option V),
        S.marks = {p | ∃ F, ∃ X ∈ x F, p = dualPuncture τ F X} →
          (Z.obj S ≅ Z.obj (filledSurface S.toExtendedSurface τ x)),
      ∀ {S S' : DecoratedSurface V} {τ : OrderedTriangulation S.surface}
        {τ' : OrderedTriangulation S'.surface} {x₀ x₁} (h₀ : S.marks = _) (h₁ : S'.marks = _)
        {W : BordismB S.surface S'.surface} (t : BordismTriangulation W τ τ')
        (x : t.toTriangulation.Simplex 2 → Option V)
        (R : CobordismGraph (S := S) (S' := S') W)
        (line : Fin R.diagram.graph.ribbons ↪ t.toTriangulation.Simplex 2)
        (point : Fin R.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
        (R' : CobordismGraph (S := filledSurface S.toExtendedSurface τ x₀)
          (S' := filledSurface S'.toExtendedSurface τ' x₁) W)
        (line' : Fin R'.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
        (point' : Fin R'.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) (n : ℤ),
        IsAlongDual t R line point → IsAlongDual (R := filledSurface S.toExtendedSurface τ x₀)
          (R' := filledSurface S'.toExtendedSurface τ' x₁) t R' line' point' →
        (∀ ρ, x (line ρ) = some (R.diagram.colouring.ribbon ρ)) →
        (∀ F ∉ Set.range line, x F = none) →
        (∀ ρ, R'.diagram.colouring.ribbon ρ = (x (line' ρ)).getD (𝟙_ V)) →
        (∀ c c', point c = point' c' → IsUnitFilling (t.sign (point c))
          (fun i => x ((point c).face i)) (Arrow.mk (R.diagram.colouring.coupon c))
          (Arrow.mk (R'.diagram.colouring.coupon c'))) →
        Z.map (⟨W, R, n⟩ : DecoratedCobordism S S') ≫ (u S' τ' x₁ h₁).hom =
          (u S τ x₀ h₀).hom ≫ Z.map (⟨W, R', n⟩ : DecoratedCobordism
            (filledSurface S.toExtendedSurface τ x₀)
            (filledSurface S'.toExtendedSurface τ' x₁)) := by
  obtain ⟨u, hu⟩ := exists_carriesFilledGraphs hθ hr Z
  obtain ⟨Θ, hΘ, hread⟩ := exists_readsGraphs Z hθ hr
  have hsub : ∀ {S : DecoratedSurface V} {τ : OrderedTriangulation S.surface}
      {x : τ.toTriangulation.Simplex 2 → Option V},
      S.marks = {p | ∃ F, ∃ X ∈ x F, p = dualPuncture τ F X} →
        S.marks ⊆ (filledSurface S.toExtendedSurface τ x).marks := fun {S τ x} h p hp => by
    obtain ⟨F, X, hX, rfl⟩ := h.le hp
    exact ⟨F, congrArg (fun y => dualPuncture τ F (y.getD (𝟙_ V))) hX⟩
  have hunit : ∀ {S : DecoratedSurface V} {τ : OrderedTriangulation S.surface}
      {x : τ.toTriangulation.Simplex 2 → Option V},
      S.marks = {p | ∃ F, ∃ X ∈ x F, p = dualPuncture τ F X} →
        ∀ p ∈ (filledSurface S.toExtendedSurface τ x).marks \ S.marks, p.colour = 𝟙_ V := by
    rintro S τ x h _ ⟨⟨F, rfl⟩, hn⟩
    show (x F).getD (𝟙_ V) = 𝟙_ V
    cases hF : x F with
    | none => rfl
    | some X =>
      exact absurd (h.ge ⟨F, X, hF, congrArg (fun y => dualPuncture τ F (y.getD (𝟙_ V))) hF⟩) hn
  refine ⟨fun S τ x h => u (filledSurface S.toExtendedSurface τ x) S.marks (hsub h) (hunit h), ?_⟩
  intro S S' τ τ' x₀ x₁ h₀ h₁ W t x R line point R' line' point' n hR hR' hx hx' hcol hfill
  by_cases h : R.nhd.Nonempty
  swap
  · have hE : IsEmpty (Fin R.diagram.graph.coupons) :=
      ⟨fun c => h ⟨_, plaque_mem_nhd R c (q := (0, 0)) ⟨by simp, by simp⟩⟩⟩
    have hW : IsEmpty W.carrier := ⟨fun y => by
      obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 (t.toTriangulation.toHomeomorph.symm y).2
      obtain ⟨q, -⟩ := t.exists_tetrahedron hs
      exact hE.elim (point.symm q)⟩
    exact hu (hA := hsub h₀) (hA' := hsub h₁) (hunit h₀) (hunit h₁) n
      ⟨fun z => hW.elim z.1, point.trans point'.symm, fun c => hE.elim c⟩
  have ha : ∀ f r, f.1 = r.1.image t.inVertex → (x f).getD (𝟙_ V) = (x₀ r).getD (𝟙_ V) :=
    fun f r hf => by
      obtain ⟨ρ, hρ⟩ := exists_endsAt_in R' (p := dualPuncture τ r ((x₀ r).getD (𝟙_ V))) ⟨r, rfl⟩
      rw [← line_eq_of_endsAt_in hR' hf hρ rfl, ← hcol]
      exact hρ.colour_eq
  have hb : ∀ f r, f.1 = r.1.image t.outVertex → (x f).getD (𝟙_ V) = (x₁ r).getD (𝟙_ V) :=
    fun f r hf => by
      obtain ⟨ρ, hρ⟩ := exists_endsAt_out R' (p := dualPuncture τ' r ((x₁ r).getD (𝟙_ V))) ⟨r, rfl⟩
      rw [← line_eq_of_endsAt_out hR' hf hρ rfl, ← hcol]
      exact hρ.colour_eq
  obtain ⟨c, hc⟩ := exists_coupons_of_isAlongDual (S := filledSurface S.toExtendedSurface τ x₀)
    (S' := filledSurface S'.toExtendedSurface τ' x₁) (M := fun f => (x f).getD (𝟙_ V)) hR' hcol
  obtain ⟨φ, hφ, ε, hdraw⟩ := exists_isDrawn line.injective hR
  obtain ⟨c₁, hc₁⟩ := exists_movedCoupons hφ c
  obtain ⟨Q, A, hQ, hA, hd, hcurve⟩ := hdraw.exists_dualRibbons h
    (fun p hp => (h₀.le hp).imp fun F ⟨X, _, hX⟩ => ⟨X, hX⟩)
    (fun p hp => (h₁.le hp).imp fun F ⟨X, _, hX⟩ => ⟨X, hX⟩)
  obtain ⟨F⟩ := (dualRibbons pointDatum hA 0).exists_reading
  have hG := isFilledGraph_curvesGraph (t := moved t hφ) h hdraw.legs hQ hd hcurve hx hx' F ha hb c₁
    (fun p a hp => by
      have h1 : point' (point'.symm (point p)) = point p := point'.apply_symm_apply _
      have h2 := hc _ _ (h1.trans (hp.trans (orbifoldTet_movedTet hφ a).symm))
      exact (congrArg (IsUnitFilling _ _ _) ((hc₁ a).trans h2.symm)).mpr (hfill p _ h1.symm))
    (hsub h₀) (hsub h₁)
  obtain ⟨g, hg, e⟩ := hread t ha hb c R' line' point' n hR' hcol hc
  obtain ⟨g', hg', e'⟩ := exists_map_eq_of_moved (t := t) Z hθ hr hΘ hφ ha hb c
    (G := curvesGraph (t := moved t hφ) F ha hb c₁) (line := curveLine (moved t hφ))
    (point := orbifoldTet (moved t hφ)) (isDualShape_curvesGraph F ha hb c₁ hd) (fun _ => rfl)
    (fun p a hp => (mk_coupon_curvesGraph F ha hb c₁ p).trans ((hc₁ p).trans (by
      rw [(orbifoldTet t).injective ((orbifoldTet_movedTet hφ p).trans hp)]))) n
  refine (hu (hunit h₀) (hunit h₁) n hG).trans (congrArg (_ ≫ ·) (e'.trans (Eq.trans ?_ e.symm)))
  rw [TetraSystem.DualData.IsGraphMap.eq Z.isGraphTQFT.1 hg' hg]

end FurtherTheorems.GeneralisedOrbifolds

end
