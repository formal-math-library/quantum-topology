/-
The map of a foam with a ribbon graph.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.LineWeights
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.ReadsGraphs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Weighting
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Pairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.ColouredSystem
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Removal
import Canon.FurtherTheorems.GeneralisedOrbifolds.Foam

/-!
# The map of a foam with a ribbon graph

A foam dual to a triangulation with a ribbon graph of bimodules with crossings becomes a ribbon
graph in `C`, its ribbonisation.  The weights of the discs move to the coupons.  So its map is that
of the system of tetrahedra with strands, some of them in the unit colour and left out at the lines.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_systems_of_foam`: the map of a foam.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject DGGPR FurtherTheory.Orbifold MonoidalCategory
  FurtherNotions.DualGraph RibbonGraphB Set FieldTheoryResults.Orbifold
open Supplements (surfaceWithPunctures)
open scoped Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

attribute [local instance] CrossingObject.monoidalCategory

/-- **A coupon with two legs on either side takes the automorphisms of its legs**, those below
inverted. -/
theorem arrow_snd_map_pair {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {Γ : RibbonGraphB} {K : Fin Γ.ribbons → IsoGraph (𝟭 C)}
    {c : Fin Γ.coupons} {X₀ X₁ Y₀ Y₁ : C} {a : X₀ ≅ X₀} {b : X₁ ≅ X₁} {a' : Y₀ ≅ Y₀} {b' : Y₁ ≅ Y₁}
    (h : Γ.baseColour K c false = (⟨X₀, X₀, a.symm⟩ : IsoGraph (𝟭 C)) ⊗ ⟨X₁, X₁, b.symm⟩)
    (h' : Γ.baseColour K c true = (⟨Y₀, Y₀, a'⟩ : IsoGraph (𝟭 C)) ⊗ ⟨Y₁, Y₁, b'⟩)
    (g : Γ.baseColour K c false ⟶ Γ.baseColour K c true) {f : X₀ ⊗ X₁ ⟶ Y₀ ⊗ Y₁}
    (hg : Arrow.mk (IsoGraph.fst.map g) = Arrow.mk f) :
    Arrow.mk (IsoGraph.snd.map g) = Arrow.mk ((a.hom ⊗ₘ b.hom) ≫ f ≫ (a'.hom ⊗ₘ b'.hom)) := by
  have h₁ := Gauge.arrow_mk_map_eqToHom (IsoGraph.fst (F := 𝟭 C)) h h' g
  have h₂ := Gauge.arrow_mk_map_eqToHom (IsoGraph.snd (F := 𝟭 C)) h h' g
  exact h₂.symm.trans (congrArg Arrow.mk
    (Gauge.snd_map_pair _ _ _ _ _ (Arrow.mk_injective _ _ (h₁.trans hg))))

section Legs

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {Γ : RibbonGraphB}
  {line : Fin Γ.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin Γ.coupons ≃ t.toTriangulation.Simplex 3}

/-- The objects at the bases of the coupon of a tetrahedron of the system. -/
theorem baseColour_eq {V : Type*} [Category* V] [MonoidalCategory V] [RightRigidCategory V]
    (hl : ∀ c top, (Γ.legs c top).map (fun b => line b.1) =
        (legFaces (t.sign (point c)) top).map (point c).face ∧
      ∀ b ∈ Γ.legs c top, Γ.upward b (!top) = true) {c : Fin Γ.coupons}
    {s : Fin (orbifoldSystem t).card} (hs : orbifoldTet t s = point c) (top : Bool)
    {X : Fin Γ.ribbons → V} {K : t.toTriangulation.Simplex 2 → V}
    (hX : ∀ b ∈ Γ.legs c top, X b.1 = K (line b.1)) :
    Γ.baseColour X c top =
      K ((orbifoldTet t s).face ((orbifoldSystem t).port s top 0).rev) ⊗
        K ((orbifoldTet t s).face ((orbifoldSystem t).port s top 1).rev) := by
  have h := congrArg (List.map K) (hl c top).1
  rw [List.map_map, List.map_map, ← hs] at h
  have h' : legFaces (t.sign (orbifoldTet t s)) top =
      [((orbifoldSystem t).port s top 0).rev, ((orbifoldSystem t).port s top 1).rev] := by
    rw [rev_port, rev_port]
    obtain h | h := Int.units_eq_one_or (t.sign (orbifoldTet t s)) <;> rw [h] <;> cases top <;> rfl
  rw [h'] at h
  refine congrArg RibbonGraphB.tensorList (Eq.trans (List.map_congr_left fun b hb => ?_) h)
  exact (if_pos ((hl c top).2 b hb)).trans (hX b hb)

end Legs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ}

variable {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
  {t : BordismTriangulation W τ τ'} {x : t.toTriangulation.Simplex 2 → Option D.CrossingObject}
  {x₀ : τ.toTriangulation.Simplex 2 → Option D.CrossingObject}
  {x₁ : τ'.toTriangulation.Simplex 2 → Option D.CrossingObject}
  {f : t.toTriangulation.Simplex 3 → Arrow D.CrossingObject}
  {a : t.toTriangulation.Simplex 3 → Arrow C}
  {Γ : CobordismGraph (S := surfaceWithPunctures S τ fun F => lineWith (x₀ F))
    (S' := surfaceWithPunctures S' τ' fun F => lineWith (x₁ F)) W}

/-- **The weights of the discs of a foam move to the points**, and missing strands are read as those
of the unit colour, left out again at the lines. -/
theorem exists_graph_of_foam (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    (hlabel : ∀ s, IsPointLabel laxForget (t.sign s) (fun i => x (s.face i)) (f s) (a s))
    (hΓ : D.IsRibbonisation (R := surfaceWithPunctures S τ fun F => lineWith (x₀ F))
      (R' := surfaceWithPunctures S' τ' fun F => lineWith (x₁ F)) t (fun F => lineLabel (x F))
      (D.discLabel t) a Γ)
    (n : ℤ) :
    ∃ (c : Coupons t fun F => (x F).getD (𝟙_ D.CrossingObject))
      (b : Coupons t fun F => lineWith (x F)) (w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ)
      (G : CobordismGraph (S := surfaceWithPunctures S τ fun F => lineWith (x₀ F))
        (S' := surfaceWithPunctures S' τ' fun F => lineWith (x₁ F)) W)
      (line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      (∀ s, IsUnitFilling (t.sign (orbifoldTet t s)) (fun i => x ((orbifoldTet t s).face i))
        (f (orbifoldTet t s)) (Arrow.mk (c s))) ∧
      IsCentreWeighting (orbifoldSystem t) w ∧
      (∀ s, (strandData (facesData t _ c) w).coupon s =
        (dropStrand _ ⊗ₘ dropStrand _) ≫ b s ≫ (addStrand laxForget _ ⊗ₘ addStrand laxForget _)) ∧
      IsAlongDual (R := surfaceWithPunctures S τ fun F => lineWith (x₀ F))
        (R' := surfaceWithPunctures S' τ' fun F => lineWith (x₁ F)) t G line point ∧
      (∀ ρ, G.diagram.colouring.ribbon ρ = lineWith (x (line ρ))) ∧
      (∀ p s, point p = orbifoldTet t s →
        Arrow.mk (G.diagram.colouring.coupon p) = Arrow.mk (b s)) ∧
      Z.map (⟨W, Γ, n⟩ : DecoratedCobordism (surfaceWithPunctures S τ fun F => lineWith (x₀ F))
        (surfaceWithPunctures S' τ' fun F => lineWith (x₁ F))) = Z.map ⟨W, G, n⟩ := by
  classical
  obtain ⟨G, line, point, f', N, β, hG, hT, hα, hf, hβ, hd, hout⟩ := hΓ
  have hl : ∀ c top, (G.diagram.graph.legs c top).map (fun b => line b.1) =
        (legFaces (t.sign (point c)) top).map (point c).face ∧
      ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true := by
    obtain ⟨φ, r, -, -, -, hl, -⟩ := hG
    exact fun c top => ⟨(hl c top).1.trans (List.filter_eq_self.2 fun _ _ => by simp), (hl c top).2⟩
  choose A e top hA hleg using exists_mem_legs hl
  choose E φ hE hv hφ using fun F =>
    exists_eval_lineWithNetworks_eq (D := D) t f' F (fun e => (hf e).2) (x F)
  -- the automorphisms and exponents at the tetrahedra
  let φ' (s : t.toTriangulation.Simplex 3) (F : t.toTriangulation.Simplex 2) :
    Aut (lineWith (x F)) := if A F = s then φ F else 1
  let X (s : t.toTriangulation.Simplex 3) (i : Fin 4) : Fin 3 → ℕ :=
    if A (s.face i) = s then lineExponent t f' (s.face i) else 0
  have hpt := fun s => exists_strandPoint_eq (hlabel (orbifoldTet t s))
    (φ := fun i => φ' (orbifoldTet t s) ((orbifoldTet t s).face i))
    (n := fun j b => X (orbifoldTet t s) j.rev (![0, 2, 1] b)) fun i => by
      dsimp only [φ', X]
      rw [Fin.rev_rev]
      split_ifs
      · exact hφ _
      · have h := one_mem (lineAut (x ((orbifoldTet t s).face i)))
        rw [show (1 : Aut _ × Aut _) = (1, strandWeight _ 0) from
          Prod.ext rfl (strandWeight_zero _).symm] at h
        exact h
  choose c a₀ hc ha hw using hpt
  let b : Coupons t fun F => lineWith (x F) := fun s =>
    ((φ' (orbifoldTet t s) _).hom ⊗ₘ (φ' (orbifoldTet t s) _).hom) ≫ a₀ s ≫
      ((φ' (orbifoldTet t s) _).hom ⊗ₘ (φ' (orbifoldTet t s) _).hom)
  -- the coupons of the graph
  choose s hs using fun p => (orbifoldTet t).surjective (point p)
  have hbase := fun p top => baseColour_eq hl (hs p) top (K := fun F => lineWith (x F))
    fun b _ => hT b.1
  let g (p) : G.diagram.graph.baseColour G.diagram.colouring.ribbon p false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon p true :=
    eqToHom (hbase p false) ≫ b (s p) ≫ eqToHom (hbase p true).symm
  have hg : ∀ p, Arrow.mk (g p) = Arrow.mk (b (s p)) := fun p =>
    (Arrow.mk_eq_mk_iff _ _).2 ⟨hbase p false, hbase p true, rfl⟩
  refine ⟨c, b, fun s => reversedExponent (ownerExponent t (fun e => A (f' e)) (orbifoldTet t s)),
    ((⟨W, G, n⟩ : DecoratedCobordism (surfaceWithPunctures S τ fun F => lineWith (x₀ F))
      (surfaceWithPunctures S' τ' fun F => lineWith (x₁ F))).recolour
        ⟨G.diagram.colouring.ribbon, g⟩ fun _ _ => rfl).graph, line, point, hc,
    isCentreWeighting_orbifoldSystem t (hasDualWeights_ownerExponent t fun e =>
      (hf e).1.trans (hA _)), fun s => ?_, hG, hT, fun p s' hs' => ?_, ?_⟩
  · have e : ∀ p q, p < q → ((reversedExponent (ownerExponent t (fun e => A (f' e))
        (orbifoldTet t s)) p q : ℕ) : ℤ) =
          legTotal (fun j b => X (orbifoldTet t s) j.rev (![0, 2, 1] b)) p q := fun p q _ => by
      rw [ownerExponent_eq t (fun e => (hf e).1) hA]
      exact (legTotal_eq_reversedExponent (X (orbifoldTet t s)) p q).symm
    exact (strandPoint_congr (c s) _ e).trans (hw s)
  · obtain rfl : s p = s' := (orbifoldTet t).injective ((hs p).trans hs')
    exact hg p
  refine map_eq_recolour hθ hr Z (G := G) (H := Γ) (β := fun r => β (line r))
    (fun r => ?_) (fun r p top top' h => Bool.false_ne_true (eq_of_mem_legs hl h.2 h.1))
    ⟨fun r => (hβ _).1, fun r r' h => hd (line.injective.ne h), fun r => ?_, fun r => ?_⟩
    (X := fun r => lineWith (x (line r))) (funext hT) (fun r => φ (line r)) (fun r => e (line r))
    (fun r h => h.2 _ _ (by simpa using hleg (line r))) g (fun p u hu => Eq.trans ?_ (hg p).symm)
    (E := fun r => E (line r)) (fun r => hv _)
    ⟨fun r => (hβ (line r)).2.2.2.trans
      (congrArg (Figure.image _ _) (congrArg RibbonDiagramB.figure (hE (line r)))), ?_⟩ n
  · have h := hleg (line r)
    rw [Equiv.symm_apply_apply] at h
    exact G.diagram.annular_eq_false_of_mem_legs h
  · have h := (hβ (line r)).2.1
    rwa [Equiv.symm_apply_apply] at h
  · rw [hT]
    exact (hβ _).2.2.1
  · have key : ∀ tp, _ := fun tp => baseColour_eq hl (hs p) tp
      (K := fun F => (⟨lineWith (x F), lineWith (x F), if tp then φ' (orbifoldTet t (s p)) F
        else (φ' (orbifoldTet t (s p)) F).symm⟩ : IsoGraph (𝟭 C))) fun b hb =>
          (absorbed_eq hl (fun r => φ (line r)) hleg hb).trans (by
            dsimp only [φ']
            rw [hs p]
            cases tp <;> split_ifs <;> rfl)
    exact arrow_snd_map_pair (key false) (key true) u
      (hu.trans ((hα p).trans ((congrArg a (hs p).symm).trans (ha (s p)))))
  · rw [show (⋃ r, β (line r) '' Icc 0 1) = ⋃ F, β F '' Icc 0 1 from
      line.surjective.iUnion_comp fun F => β F '' Icc 0 1]
    exact hout

/-- **The value of a foam** is that of a system with strands, in which missing strands have been
left out. -/
theorem exists_systems_of_foam (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) {Z : RTTheory k θ r} {Θ} (hΘ : ReadsGraphs Z Θ)
    (h₀ : ∀ F G, F.1 = G.1.image t.inVertex → x F = x₀ G)
    (h₁ : ∀ F G, F.1 = G.1.image t.outVertex → x F = x₁ G)
    (hlabel : ∀ s, IsPointLabel laxForget (t.sign s) (fun i => x (s.face i)) (f s) (a s))
    (hΓ : D.IsRibbonisation (R := surfaceWithPunctures S τ fun F => lineWith (x₀ F))
      (R' := surfaceWithPunctures S' τ' fun F => lineWith (x₁ F)) t (fun F => lineLabel (x F))
      (D.discLabel t) a Γ)
    (n : ℤ) :
    ∃ (c : Coupons t fun F => (x F).getD (𝟙_ D.CrossingObject))
      (b : Coupons t fun F => lineWith (x F)) (w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ)
      (g : Z.obj (halfMarked S τ fun F => lineWith (x₀ F)) ⟶
        Z.obj (halfMarked S' τ' fun F => lineWith (x₁ F))),
      (∀ s, IsUnitFilling (t.sign (orbifoldTet t s)) (fun i => x ((orbifoldTet t s).face i))
        (f (orbifoldTet t s)) (Arrow.mk (c s))) ∧
      IsCentreWeighting (orbifoldSystem t) w ∧
      (∀ s, (strandData (facesData t _ c) w).coupon s =
        (dropStrand _ ⊗ₘ dropStrand _) ≫ b s ≫ (addStrand laxForget _ ⊗ₘ addStrand laxForget _)) ∧
      (facesData t _ b).IsGraphMap (S := halfMarked S τ fun F => lineWith (x₀ F))
        (S' := halfMarked S' τ' fun F => lineWith (x₁ F)) Z.map n g ∧
      Z.map (⟨W, Γ, n⟩ : DecoratedCobordism (surfaceWithPunctures S τ fun F => lineWith (x₀ F))
        (surfaceWithPunctures S' τ' fun F => lineWith (x₁ F))) =
          (Θ S τ _).inv ≫ g ≫ (Θ S' τ' _).hom := by
  obtain ⟨c, b, w, G, line, point, hc, hw, hb, hG, hT, hp, hmap⟩ :=
    exists_graph_of_foam hθ hr Z hlabel hΓ n
  obtain ⟨g, hg, h⟩ := hΘ t (M := fun F => lineWith (x F)) (M₀ := fun F => lineWith (x₀ F))
    (M₁ := fun F => lineWith (x₁ F)) (fun F F' h => congrArg lineWith (h₀ F F' h))
    (fun F F' h => congrArg lineWith (h₁ F F' h)) b G line point n hG hT hp
  exact ⟨c, b, w, g, hc, hw, hb, hg, hmap.trans h⟩

end FurtherTheorems.GeneralisedOrbifolds

end
