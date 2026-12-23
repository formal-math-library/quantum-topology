/-
The maps of ribbon graphs in a triangulated bordism are those of coloured systems.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.FoamGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Ends
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Labels
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Recolour
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Spanning

/-!
# Ribbon graphs and the coloured systems of a triangulated bordism

Every ribbon graph in a triangulated bordism that ends at all points dual to the triangles of the
ends can be drawn along the dual of the triangulation, and with the missing lines drawn as ribbons
of the unit colour it becomes a coloured system.

## Main result

* `FurtherTheorems.GeneralisedOrbifolds.exists_systemMap`: the map of a graph is that of a system.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR FieldTheoryResults.Orbifold
open Supplements (surfaceWithPunctures)
open MonoidalCategory hiding tensorList
open RibbonGraphB (tensorList)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Coupon

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- A coupon with the missing colours drawn as the unit is included by identities. -/
theorem IsUnitFilling.isRecoloured {ε : ℤˣ} {x : Fin 4 → Option V} {f g : Arrow V}
    (h : IsUnitFilling ε x f g) : IsRecoloured ε x (fun i => (x i).getD (𝟙_ V)) (fun _ => 𝟙 _)
      (fun _ => 𝟙 _) f g := by
  unfold IsUnitFilling at h
  unfold IsRecoloured
  dsimp only at h ⊢
  split_ifs at h ⊢ <;>
  · obtain ⟨f₀, hg, hf⟩ := h
    exact ⟨f₀, hf, by simpa using hg⟩

end Coupon

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (hθ : TensorCat.IsModular k θ)
  (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) {S S' : BordismB.ExtendedSurface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {W : BordismB S.surface S'.surface} (t : BordismTriangulation W τ τ')
  (M₀ : τ.toTriangulation.Simplex 2 → C) (M₁ : τ'.toTriangulation.Simplex 2 → C) (n : ℤ)

attribute [local instance] RelationModel.braided RelationModel.rightRigid

include hθ hr

/-- **Every graph in a triangulated bordism has the map of a coloured system**, up to isomorphisms
of the spaces of the ends, which do not depend on the graph. -/
theorem exists_systemMap :
    ∃ (e : Z.obj (halfMarked S τ M₀) ≅ Z.obj (surfaceWithPunctures S τ M₀))
      (e' : Z.obj (halfMarked S' τ' M₁) ≅ Z.obj (surfaceWithPunctures S' τ' M₁)),
      ∀ T : CobordismGraph (S := surfaceWithPunctures S τ M₀)
          (S' := surfaceWithPunctures S' τ' M₁) W,
        ∃ (M : t.toTriangulation.Simplex 2 → C) (c : Coupons t M),
          (∀ F G, F.1 = G.1.image t.inVertex → M F = M₀ G) ∧
          (∀ F G, F.1 = G.1.image t.outVertex → M F = M₁ G) ∧
          (facesData t M c).IsGraphMap (S := halfMarked S τ M₀) (S' := halfMarked S' τ' M₁)
            Z.map n (e.hom ≫ Z.map (⟨W, T, n⟩ : DecoratedCobordism (surfaceWithPunctures S τ M₀)
              (surfaceWithPunctures S' τ' M₁)) ≫ e'.inv) := by
  classical
  obtain ⟨Θ, -, hΘ⟩ := exists_readsGraphs Z hθ hr
  obtain ⟨i, q, hiq, hmap⟩ := exists_recolourMaps hθ hr Z
  obtain ⟨R₀, line₀, point₀, hR₀, -⟩ :=
    FurtherNotions.DualGraph.exists_isAlongDual RelationModel.pointDatum t
  -- the colours at the ends stay as they are
  have hmarks {S : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
      (M : τ.toTriangulation.Simplex 2 → C) : (surfaceWithPunctures S τ M).marks =
        {p | ∃ F, ∃ X ∈ some (M F), p = dualPuncture τ F X} := Set.ext fun p =>
    ⟨fun ⟨s, hs⟩ => ⟨s, M s, rfl, hs.symm⟩, by rintro ⟨s, _, ⟨⟩, rfl⟩; exact ⟨s, rfl⟩⟩
  let e {S : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
      (M : τ.toTriangulation.Simplex 2 → C) :
      Z.obj (surfaceWithPunctures S τ M) ≅ Z.obj (surfaceWithPunctures S τ M) :=
    have h := hiq (surfaceWithPunctures S τ M) τ (x := fun F => some (M F)) (Y := M)
      (fun F => 𝟙 (M F)) (fun F => 𝟙 (M F)) (hmarks M)
    ⟨_, _, h.2 fun _ => Category.comp_id _, h.1 fun _ => Category.comp_id _⟩
  refine ⟨Θ S τ M₀ ≪≫ e M₀, Θ S' τ' M₁ ≪≫ e M₁, fun T => ?_⟩
  -- the graph is drawn along the dual
  obtain ⟨G, line, point, hG, hTG⟩ := exists_foamGraph (k := k) (θ := θ)
    (S := surfaceWithPunctures S τ M₀) (S' := surfaceWithPunctures S' τ' M₁) line₀ point₀ hR₀
    (by rintro _ ⟨s, rfl⟩; exact ⟨_, ⟨s, rfl⟩, M₀ s, rfl⟩)
    (by rintro _ ⟨s, rfl⟩; exact ⟨_, ⟨s, rfl⟩, M₁ s, rfl⟩)
    (by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩) (by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩) T n
  let x (F : t.toTriangulation.Simplex 2) : Option C :=
    if h : ∃ ρ, line ρ = F then some (G.diagram.colouring.ribbon h.choose) else none
  have hx : ∀ ρ, x (line ρ) = some (G.diagram.colouring.ribbon ρ) := fun ρ => by
    have h : ∃ ρ', line ρ' = line ρ := ⟨ρ, rfl⟩
    exact (dif_pos h).trans (by rw [line.injective h.choose_spec])
  have hx' : ∀ F ∉ Set.range line, x F = none := fun F hF => dif_neg hF
  obtain ⟨hin, hout⟩ := colour_eq_of_marks hG line.injective (hmarks M₀) (hmarks M₁) hx hx'
  -- missing lines become ribbons of the unit colour
  choose f hf using exists_coupon_eq hG hx hx'
  choose g hg using fun s => exists_isUnitFilling (t.sign s) (fun i => x (s.face i)) (f s)
  let Y (F : t.toTriangulation.Simplex 2) : C := (x F).getD (𝟙_ C)
  have hYin : ∀ s F, F.1 = s.1.image t.inVertex → M₀ s = Y F := fun s F h =>
    congrArg (fun o => o.getD (𝟙_ C)) (hin s F h)
  have hYout : ∀ s F, F.1 = s.1.image t.outVertex → M₁ s = Y F := fun s F h =>
    congrArg (fun o => o.getD (𝟙_ C)) (hout s F h)
  obtain ⟨R, line', point', hR, hRline, hRpoint⟩ :=
    exists_isAlongDual_of_colours (m₀ := fun _ => RelationModel.pointDatum.T)
      (m₀' := fun _ => RelationModel.pointDatum.T) hR₀ Y g hYin hYout
  obtain ⟨c, hc⟩ := exists_coupons t Y g
  obtain ⟨φ, hφ, hZ⟩ := hΘ t (fun F s h => (hYin s F h).symm) (fun F s h => (hYout s F h).symm) c R
    line' point' n hR hRline fun p a hpa => (hRpoint p).trans
      ((congrArg (fun s => Arrow.mk (g s)) hpa).trans (hc a))
  refine ⟨Y, c, fun F s h => (hYin s F h).symm, fun F s h => (hYout s F h).symm, ?_⟩
  have key := hmap t (x := x) (Y := Y) (fun F => 𝟙 (Y F)) (fun F => 𝟙 (Y F)) (fun F => 𝟙 (M₀ F))
    (fun F => 𝟙 (M₀ F)) (fun F => 𝟙 (M₁ F)) (fun F => 𝟙 (M₁ F)) (hmarks M₀) (hmarks M₁) G line point
    R line' point' n (fun F => Category.comp_id _)
    (fun F s h => ⟨(hin s F h).symm, congrArg (fun X => Arrow.mk (𝟙 X)) (hYin s F h).symm,
      congrArg (fun X => Arrow.mk (𝟙 X)) (hYin s F h).symm⟩)
    (fun F s h => ⟨(hout s F h).symm, congrArg (fun X => Arrow.mk (𝟙 X)) (hYout s F h).symm,
      congrArg (fun X => Arrow.mk (𝟙 X)) (hYout s F h).symm⟩)
    hG hR hx hx' hRline fun p p' hp => by
      have h := hf (point p)
      rw [point.symm_apply_apply] at h
      rw [h, hRpoint p', ← hp]
      exact (hg (point p)).isRecoloured
  have h : (Θ S τ M₀).inv ≫ φ ≫ (Θ S' τ' M₁).hom = (e M₀).hom ≫ Z.map (⟨W, T, n⟩ :
      DecoratedCobordism (surfaceWithPunctures S τ M₀) (surfaceWithPunctures S' τ' M₁)) ≫
        (e M₁).inv := by
    rw [← hZ, Z.map_eq_of_isEqualInCalculus hθ hr hTG]
    exact key
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  simpa using h ▸ hφ

end FurtherTheorems.GeneralisedOrbifolds

end
