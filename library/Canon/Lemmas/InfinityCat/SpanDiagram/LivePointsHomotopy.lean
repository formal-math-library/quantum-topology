import Canon.Lemmas.InfinityCat.SpanDiagram.LivePoints

/-!
# Maps and homotopies of live points

A functor of the shapes of chains that only lets live indices stay live gives a map of live
points, a natural transformation of two such functors a homotopy of the maps.

## Main definitions

* `InfinityCat.livePoints.map G`, `InfinityCat.livePoints.homotopy θ`.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat.livePoints

variable {B : SSet.{w}} {L : Type w} [Category.{0} L] {ι : Type} {live : ι → L → Prop}
  {P : ι → Over B} {L' : Type w} [Category.{0} L'] {ι' : Type} {live' : ι' → L' → Prop}
  {P' : ι' → Over B}

/-- The map of live points of a functor of shapes. -/
def map (G : L ⥤ L') (e : ι' → Option ι) (g : ∀ i' i, e i' = some i → (P i ⟶ P' i'))
    (hG : ∀ i' c, live' i' (G.obj c) → ∃ i, e i' = some i ∧ live i c) :
    livePoints live P ⟶ livePoints live' P' :=
  lift (𝟙 _) (chainMap live P ≫ nerveMap G) e g fun _ i' _ h => hG i' _ h

/-- A functor that keeps shapes keeps the chains. -/
theorem map_chainMap (G : L ⥤ L') (e : ι' → Option ι)
    (g : ∀ i' i, e i' = some i → (P i ⟶ P' i'))
    (hG : ∀ i' c, live' i' (G.obj c) → ∃ i, e i' = some i ∧ live i c) :
    map G e g hG ≫ chainMap live' P' = chainMap live P ≫ nerveMap G :=
  rfl

variable {G H : L ⥤ L'} (θ : G ⟶ H) (e : ι' → Option ι)
  (g : ∀ i' i, e i' = some i → (P i ⟶ P' i'))
  (hG : ∀ i' c, live' i' (G.obj c) → ∃ i, e i' = some i ∧ live i c)
  (hH : ∀ i' c, live' i' (H.obj c) → ∃ i, e i' = some i ∧ live i c)

include hG hH in
/-- The indices live at a stage of the homotopy are live at the start. -/
theorem exists_live_homotopy {d : SimplexCategoryᵒᵖ}
    (z : (livePoints live P ⊗ Δ[1] : SSet.{w}).obj d) (i' : ι') (k : Fin (d.unop.len + 1))
    (h : live' i' ((show ComposableArrows L' _ from
      ((chainMap live P ▷ Δ[1]) ≫ nerveHomotopy θ).app d z).obj k)) :
    ∃ i, e i' = some i ∧ live i ((toPoint z.1).chain.obj k) := by
  change live' i' (((ComposableArrows.mk₁ θ).obj ((stdSimplex.objEquiv z.2).toOrderHom k)).obj
    ((toPoint z.1).chain.obj k)) at h
  generalize (stdSimplex.objEquiv z.2).toOrderHom k = b at h
  fin_cases b
  · exact hG i' _ h
  · exact hH i' _ h

/-- The homotopy of live points of a natural transformation of shapes. -/
def homotopy : livePoints live P ⊗ Δ[1] ⟶ livePoints live' P' :=
  lift (fst _ _) ((chainMap live P ▷ Δ[1]) ≫ nerveHomotopy θ) e g
    fun z i' k h => exists_live_homotopy θ e hG hH z i' k h

/-- The chains of the homotopy. -/
theorem homotopy_chainMap :
    homotopy θ e g hG hH ≫ chainMap live' P' = (chainMap live P ▷ Δ[1]) ≫ nerveHomotopy θ :=
  rfl

/-- The base of the homotopy stays. -/
theorem homotopy_baseMap :
    homotopy θ e g hG hH ≫ baseMap live' P' = fst _ _ ≫ baseMap live P :=
  rfl

/-- The homotopy starts at the map of the first functor. -/
theorem ι₀_homotopy : ι₀ ≫ homotopy θ e g hG hH = map G e g hG := by
  refine hom_ext ?_ rfl fun {d m} z i' ψ h h' => ?_
  · rw [Category.assoc, homotopy_chainMap, map_chainMap, ι₀_comp_assoc, ι₀_nerveHomotopy]
  · obtain ⟨i, hi, -⟩ := hG i' _ (h' 0)
    have hl := live_of_live (𝟙 _) (chainMap live P ≫ nerveMap G) e
      (fun _ i' _ h => hG i' _ h) z hi ψ h'
    exact (liftValue_point (fst _ _) _ e g (fun z i' k h => exists_live_homotopy θ e hG hH z i' k h)
      (ι₀.app d z) hi ψ h hl).trans
      (liftValue_point (𝟙 _) _ e g (fun _ i' _ h => hG i' _ h) z hi ψ h' hl).symm

/-- The homotopy ends at the map of the second functor. -/
theorem ι₁_homotopy : ι₁ ≫ homotopy θ e g hG hH = map H e g hH := by
  refine hom_ext ?_ rfl fun {d m} z i' ψ h h' => ?_
  · rw [Category.assoc, homotopy_chainMap, map_chainMap, ι₁_comp_assoc, ι₁_nerveHomotopy]
  · obtain ⟨i, hi, -⟩ := hH i' _ (h' 0)
    have hl := live_of_live (𝟙 _) (chainMap live P ≫ nerveMap H) e
      (fun _ i' _ h => hH i' _ h) z hi ψ h'
    exact (liftValue_point (fst _ _) _ e g (fun z i' k h => exists_live_homotopy θ e hG hH z i' k h)
      (ι₁.app d z) hi ψ h hl).trans
      (liftValue_point (𝟙 _) _ e g (fun _ i' _ h => hH i' _ h) z hi ψ h' hl).symm

end InfinityCat.livePoints
