import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LegsCongr
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Columns
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation

/-!
# The value of a square is linear in that of a disc inside

Graphs that agree outside a disc inside a square and have values on the same legs there have values
on the same sides of the square, and these depend linearly on those.

## Main results

* `FurtherTheorems.AnnularNets.exists_linear_squareValue`: the linear dependence.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S} {U : Set S}
  {h g : ℂ → S}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A graph with given legs on a disc has a value on them. -/
theorem exists_value_of_hasLegs (G : ColouredGraph C σ U) {U' : Set S} (hd : IsEmbeddedDisc σ U' h)
    {L : List (Leg C)} (H : HasLegs G.toGraphData h unitSquare L) :
    ∃ c, HasValue G.toGraphData h unitSquare L c := by
  obtain ⟨L', c', hv⟩ := exists_hasValue G hd isPiece_unitSquare
    (isTransverse_of_hasLegs G hd isPiece_unitSquare ⟨_, squareCentre_mem_interior⟩ H)
  have hrot := HasLegs.isRotated G ⟨_, squareCentre_mem_interior⟩
    (hasLegs_of_hasValue G hd hv isPiece_unitSquare) H
  obtain ⟨c, ht⟩ := exists_turned hrot c'
  exact ⟨c, ht.hasValue hv⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **Common legs.** The values of a square on its sides for graphs that agree on its boundary are
values on the same legs. -/
theorem exists_common_legs (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) {ι : Type*}
    (G : ι → ColouredGraph C σ U) {K : Set S} (hK : IsClosed K)
    (hfr : Disjoint (h '' frontier unitSquare) K)
    (hag : ∀ i j, (G i).AgreeOutside (G j).toGraphData K) {b r t l : List (C × Bool)}
    {c : ι → (𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l))))}
    (H : ∀ i, IsSquareValue (G i).toGraphData h b r t l (c i)) (i₀ : ι) :
    ∃ (L : List (Leg C)) (e : b ++ (r ++ (t ++ l)) = L.map Leg.colour), ∀ i,
      HasValue (G i).toGraphData h unitSquare L (c i ≫ castLine e) := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := H i₀
  have e : (Lb ++ (Lr ++ (Lt ++ Ll))).map Leg.colour = b ++ (r ++ (t ++ l)) := by
    simp [eb, er, et, el]
  refine ⟨_, e.symm, fun i => ?_⟩
  obtain ⟨c', hc'⟩ := exists_value_of_hasLegs (G i) hd
    ((hasLegs_of_hasValue (G i₀) hd hv isPiece_unitSquare).of_agreeOutside (G i) hK (hag i₀ i) hfr)
  have H' : IsSquareValue (G i).toGraphData h b r t l (c' ≫ castLine e) :=
    ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hasValue_congr hc' rfl _ _ (comp_castLine_heq _ _).symm⟩
  rw [← eq_of_heq (H'.eq hC (G i) hd (H i)).2.2.2.2]
  exact hasValue_congr hc' rfl _ _ (comp_castLine_heq _ _).symm

/-- **The value of a square is linear in the value in a disc inside it**, for graphs that agree
outside this disc. -/
theorem exists_linear_squareValue (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h)
    (hg : IsEmbeddedDisc σ U g) (hsub : g '' unitSquare ⊆ h '' openUnitSquare) {ι : Type*}
    (G : ι → ColouredGraph C σ U) {L : List (Leg C)} {y : ι → (𝟙_ C ⟶ legsObj L)}
    (hy : ∀ i, HasValue (G i).toGraphData g unitSquare L (y i))
    (hag : ∀ i j, (G i).AgreeOutside (G j).toGraphData (g '' unitSquare)) {i₀ : ι}
    {b r t l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))}
    (H : IsSquareValue (G i₀).toGraphData h b r t l c) :
    ∃ f : (𝟙_ C ⟶ legsObj L) →ₗ[k] (𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))),
      ∀ i, IsSquareValue (G i).toGraphData h b r t l (f (y i)) := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, rfl, rfl, rfl, rfl, hv⟩ := H
  have hK : IsClosed (g '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hg)).isClosed
  have hfr : Disjoint (h '' frontier unitSquare) (g '' unitSquare) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzg
    obtain ⟨w, hw, hwz⟩ := hsub hzg
    obtain ⟨h1, h2⟩ := frontier_unitSquare_subset hz
    exact h2 (hd.injOn (openUnitSquare_subset hw) h1 hwz ▸ hw)
  choose c' hc' using fun i => exists_value_of_hasLegs (G i) hd
    ((hasLegs_of_hasValue (G i₀) hd hv isPiece_unitSquare).of_agreeOutside (G i) hK (hag i₀ i) hfr)
  obtain ⟨f, hf⟩ := exists_linear_value_of_agreeOutside (k := k) hC hd hg
    (hsub.trans (image_mono openUnitSquare_subset)) ((image_mono openUnitSquare_subset).trans hsub)
    G hy hag hc'
  refine ⟨Linear.rightComp k _ (castLine (by simp)) ∘ₗ f, fun i => ⟨Lb, Lr, Lt, Ll, hs, rfl, rfl,
    rfl, rfl, ?_⟩⟩
  refine hasValue_congr (hc' i) rfl _ _ ?_
  rw [hf i]
  exact (comp_castLine_heq (f (y i)) _).symm

end FurtherTheorems.AnnularNets
