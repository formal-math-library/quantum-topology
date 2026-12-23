/-
Ribbonisations of the foam dual to a triangulation have the map of a dual graph.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Absorb
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Shape
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Labels
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Existence

/-!
# Ribbonisations of foams and dual graphs

In a ribbonisation of the foam dual to a triangulation the weight of every disc is on a network that
ends on a line.  In a dual graph it is part of the colour of a coupon at a tetrahedron.  In a
Reshetikhin–Turaev theory both have one map.

## Main results

* `FurtherNotions.DualGraph.exists_isDualGraph_map_eq`: a ribbonisation has the map of a dual graph.
* `FurtherNotions.DualGraph.reducesFoams`: a theory gives it the value of a dual graph.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold FurtherTheory.Orbifold

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : BordismB.ExtendedSurface}
  {W : BordismB S.surface S'.surface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface} {t : BordismTriangulation W τ τ'} {Γ : RibbonGraphB}
  {line : Fin Γ.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin Γ.coupons ≃ t.toTriangulation.Simplex 3}
  (hl : ∀ c top, (Γ.legs c top).map (fun b => line b.1) =
      (legFaces (t.sign (point c)) top).map (point c).face ∧
    ∀ b ∈ Γ.legs c top, Γ.upward b (!top) = true)

include hl

/-- The two ends of a line are not at one coupon. -/
theorem eq_of_mem_legs {r : Fin Γ.ribbons} {c : Fin Γ.coupons} {e e' top top' : Bool}
    (h : (r, e) ∈ Γ.legs c top) (h' : (r, e') ∈ Γ.legs c top') : e = e' := by
  have hmem : ∀ {e top}, (r, e) ∈ Γ.legs c top →
      ∃ i ∈ legFaces (t.sign (point c)) top, (point c).face i = line r := fun {e top} he => by
    have := List.mem_map_of_mem (f := fun b => line b.1) he
    rw [(hl c top).1] at this
    exact List.mem_map.1 this
  obtain ⟨i, hi, hir⟩ := hmem h
  obtain ⟨j, hj, hjr⟩ := hmem h'
  obtain rfl : i = j := (point c).face_injective (hir.trans hjr.symm)
  have hd : ∀ (i : Fin 4) (top top' : Bool), (i ∈ legFaces 1 top → i ∈ legFaces 1 top' →
      top = top') ∧ (i ∈ legFaces (-1) top → i ∈ legFaces (-1) top' → top = top') := by decide
  obtain rfl : top = top' := by
    rcases Int.units_eq_one_or (t.sign (point c)) with hε | hε <;> rw [hε] at hi hj
    exacts [(hd i top top').1 hi hj, (hd i top top').2 hi hj]
  have h1 := (hl c top).2 _ h
  have h2 := (hl c top).2 _ h'
  unfold upward at h1 h2
  cases e <;> cases e' <;> simp_all

/-- Every line has an end at a tetrahedron. -/
theorem exists_mem_legs (F : t.toTriangulation.Simplex 2) :
    ∃ (s : t.toTriangulation.Simplex 3) (e top : Bool), F.1 ⊆ s.1 ∧
      (line.symm F, e) ∈ Γ.legs (point.symm s) top := by
  obtain ⟨s, hs⟩ := t.exists_tetrahedron F.2.1
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hs
  obtain ⟨top, htop⟩ : ∃ top, i ∈ legFaces (t.sign s) top := by
    rcases Int.units_eq_one_or (t.sign s) with h | h <;> rw [h] <;> fin_cases i <;> decide
  have : F ∈ (Γ.legs (point.symm s) top).map fun b => line b.1 := by
    rw [(hl _ top).1, Equiv.apply_symm_apply, ← hi]
    exact List.mem_map_of_mem htop
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 this
  exact ⟨s, b.2, top, hs, by rwa [Equiv.symm_apply_apply]⟩

open Classical in
/-- When the automorphism of every line `F` moves to its end `e F` at the tetrahedron `a F`, a leg
of a coupon carries it exactly there, inverted below the coupon. -/
theorem absorbed_eq {X : Fin Γ.ribbons → C} (w : ∀ r, X r ≅ X r)
    {a : t.toTriangulation.Simplex 2 → t.toTriangulation.Simplex 3}
    {e top : t.toTriangulation.Simplex 2 → Bool}
    (hleg : ∀ F, (line.symm F, e F) ∈ Γ.legs (point.symm (a F)) (top F)) {c : Fin Γ.coupons}
    {tp : Bool} {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c tp) :
    absorbed Γ w (fun r => e (line r)) c b.1 = ⟨X b.1, X b.1,
      if a (line b.1) = point c then if tp then w b.1 else (w b.1).symm else Iso.refl _⟩ := by
  have h1 := hleg (line b.1)
  rw [Equiv.symm_apply_apply] at h1
  have hiff : (∃ top, (b.1, e (line b.1)) ∈ Γ.legs c top) ↔ a (line b.1) = point c := by
    refine ⟨fun ⟨top', h2⟩ => by_contra fun hne => ?_, fun h2 => ?_⟩
    · exact Γ.legs_disjoint c top' _ (top (line b.1)) (fun e => hne
        ((congrArg point (congrArg Prod.fst e)).trans (point.apply_symm_apply _)).symm) h2 h1
    · rw [h2, Equiv.symm_apply_apply] at h1
      exact ⟨_, h1⟩
  simp only [absorbed, hiff]
  by_cases h2 : a (line b.1) = point c
  · obtain ⟨top', h3⟩ := hiff.2 h2
    have h5 : (e (line b.1) = Γ.dir b.1) ↔ tp = false := by
      have hup := (hl c tp).2 b hb
      rw [← eq_of_mem_legs hl hb h3]
      unfold upward at hup
      cases tp <;> cases hb2 : b.2 <;> cases hd2 : Γ.dir b.1 <;> simp [hb2, hd2] at hup ⊢
    cases tp <;> simp [h2, h5]
  · simp only [h2, if_false]

end Legs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface}

/-- The weights of the discs may be moved away from the lines of a graph of the shape of a dual
graph: each goes from its line to a coupon at an end of this line. -/
theorem exists_isDualGraph_map_eq_of_isDualShape (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {W : BordismB S.surface S'.surface} {t : BordismTriangulation W τ τ'}
    {G R : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
    {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
    {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
    (hG : IsDualShape t G line point)
    (hα : ∀ c, Arrow.mk (G.diagram.colouring.coupon c) = D.pointLabel t (point c))
    {f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2}
    {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hf : ∀ e, e.1 ⊆ (f e).1 ∧ IsNetwork (D.discLabel t e) (N e) 1)
    {β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier} (hβ : HasCubes G β)
    (hR : ∀ r, ManifoldFigure.part R.figure (β r '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) (β r)
      (D.lineWithNetworks t f N ⟨D.T, D.bimodule⟩ (line r)).figure)
    (hout : ManifoldFigure.part R.figure (⋃ r, β r '' Icc 0 1)ᶜ =
      ManifoldFigure.part G.figure (⋃ r, β r '' Icc 0 1)ᶜ) (n : ℤ) :
    ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
      D.IsDualGraph t G ∧
        Z.map (⟨W, R, n⟩ : DecoratedCobordism (D.dualSurface S τ) (D.dualSurface S' τ')) =
          Z.map (⟨W, G, n⟩ : DecoratedCobordism (D.dualSurface S τ) (D.dualSurface S' τ')) := by
  classical
  choose a e top ha hleg using exists_mem_legs hG.legs
  choose E hE hv using fun F => exists_lineWithNetworks_eq_lineWeight D t f F fun e => (hf e).2
  -- the colours of the coupons of the dual graph
  have hcol : ∀ c, ∃ g : G.diagram.graph.baseColour G.diagram.colouring.ribbon c false ⟶
      G.diagram.graph.baseColour G.diagram.colouring.ribbon c true,
      Arrow.mk g = D.tetrahedronLabel t (fun e => a (f e)) (point c) := fun c => by
    have h : (Arrow.mk (G.diagram.colouring.coupon c)).left = D.T ⊗ D.T ∧
        (Arrow.mk (G.diagram.colouring.coupon c)).right = D.T ⊗ D.T := by
      rw [hα c, pointLabel]
      split_ifs <;> exact ⟨rfl, rfl⟩
    obtain ⟨h, h'⟩ := h
    dsimp only [Arrow.mk_left, Arrow.mk_right] at h h'
    rw [h, h', tetrahedronLabel_eq]
    exact ⟨_, rfl⟩
  choose g hg using hcol
  let M : DecoratedCobordism (D.dualSurface S τ) (D.dualSurface S' τ') := ⟨W, G, n⟩
  refine ⟨(M.recolour ⟨G.diagram.colouring.ribbon, g⟩ fun _ _ => rfl).graph,
    isDualGraph_iff.2 ⟨line, point, ⟨hG.colour, hG.legs, hG.across, hG.inStar, hG.strand⟩,
      fun e => a (f e), fun e => (hf e).1.trans (ha _), hg⟩, ?_⟩
  refine map_eq_recolour hθ hr Z hG.annular_eq_false
    (fun r c top top' h => Bool.false_ne_true (eq_of_mem_legs hG.legs h.2 h.1)) hβ
    (X := fun _ => D.T) (funext hG.colour)
    (fun r => asIso (lineWeight D (lineExponent t f (line r)) : D.T ⟶ D.T)) (fun r => e (line r))
    (fun r h => h.2 _ _ (by simpa using hleg (line r))) g
    (fun c φ hφ => (?_ : _ = _).trans (hg c).symm) (E := fun r => E (line r)) (fun r => hv _)
    ⟨fun r => (hR r).trans (congrArg (fun X => Figure.image (𝓡∂ (2 + 1)) (β r) X.figure) (hE _)),
      hout⟩ n
  refine arrow_snd_map_eq_tetrahedronLabel hG (fun e => (hf e).1) ha (fun tp b hb => ?_) φ
    (hφ.trans (hα c))
  exact absorbed_eq hG.legs _ hleg hb

/-- **A ribbonisation has the map of a dual graph**, one of a triangulation with the same simplices
in which its lines and points are those dual to the triangles and tetrahedra. -/
theorem exists_isDualGraph_map_eq (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {W : BordismB S.surface S'.surface} {t : BordismTriangulation W τ τ'}
    {R : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
    (hR : D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) R)
    (n : ℤ) :
    ∃ (φ : _) (hφ : IsMove t φ)
      (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W),
      D.IsDualGraph (moved t hφ) G ∧
        Z.map (⟨W, R, n⟩ : DecoratedCobordism (D.dualSurface S τ) (D.dualSurface S' τ')) =
          Z.map (⟨W, G, n⟩ : DecoratedCobordism (D.dualSurface S τ) (D.dualSurface S' τ')) := by
  obtain ⟨G, line, point, f, N, β, hs, hT, hα, hf, hβ, hd, hout⟩ := hR
  obtain ⟨φ, hφ, hG⟩ := exists_isDualShape line point hT hs
  refine ⟨φ, hφ, exists_isDualGraph_map_eq_of_isDualShape (t := moved t hφ) (line := line)
    (point := point) hθ hr Z hG hα (f := f) hf (β := fun r => β (line r))
    ⟨fun r => (hβ _).1, fun r r' h => hd (line.injective.ne h), fun r => ?_, fun r => ?_⟩
    (fun r => (hβ (line r)).2.2.2) ?_ n⟩
  · have h := (hβ (line r)).2.1
    rwa [Equiv.symm_apply_apply] at h
  · rw [hT]
    exact (hβ _).2.2.1
  · rw [show (⋃ r, β (line r) '' Icc 0 1) = ⋃ F, β F '' Icc 0 1 from
      line.surjective.iUnion_comp fun F => β F '' Icc 0 1]
    exact hout

/-- **The weights of the discs may be moved to the points** of the foam dual to a triangulation: a
Reshetikhin–Turaev theory gives its ribbonisations the value of a dual graph. -/
theorem reducesFoams (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ r) : ReducesFoams D Z := fun W τ τ' t R hR => by
  obtain ⟨φ, hφ, G, hG, h⟩ := exists_isDualGraph_map_eq hθ hr Z hR W.weight
  exact ⟨moved t hφ, G, hG, congrArg (D.volumeFactor t • ·) h⟩

end FurtherNotions.DualGraph

end
