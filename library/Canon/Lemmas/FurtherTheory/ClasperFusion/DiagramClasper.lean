/-
The graph clasper of the shape of a Jacobi diagram, from star charts of its vertices and legs.
-/
import Canon.Jacobi.Diagram
import Canon.Lemmas.FurtherTheory.ClasperFusion.SurfaceAtlas

/-!
# Graph claspers of the shape of a diagram

A Jacobi diagram with numbered vertices and legs has numbered edges.  Star charts of an annulus for
each leg and a disc for each vertex which fit together along these edges give a graph clasper, the
oriented thickening of the diagram.

## Main definitions and results

* `FurtherTheory.ClasperFusion.exists_diagramEnds`: the edges of a diagram, numbered.
* `FurtherTheory.HomologyCylinders.IsStarAtlas.clasper`: the graph clasper with given star charts.
* `FurtherTheory.HomologyCylinders.IsStarAtlas.carrier_clasper`: its surface.
-/

open Set Clasper FurtherTheory.HomologyCylinders
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace ClasperFusion

/-- A finite type with an involution without fixed points is made of the two ends of finitely many
edges. -/
theorem exists_ends_of_involutive {X : Type*} [Finite X] {σ : X → X}
    (hσ : Function.Involutive σ) (hne : ∀ x, σ x ≠ x) :
    ∃ (k : ℕ) (e : X ≃ Fin k × Bool), ∀ x y, (e x).1 = (e y).1 ↔ x = y ∨ x = σ y := by
  let r := Finite.equivFin X
  let F := {x : X // r x < r (σ x)}
  let f : F × Bool → X := fun z => if z.2 then σ z.1 else z.1
  have hF : ∀ z w : F, (z : X) ≠ σ w := fun z w h => by
    have h1 := z.2
    rw [h, hσ] at h1
    exact lt_asymm h1 w.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨z, a⟩ ⟨w, b⟩ h
      cases a <;> cases b
      · exact congrArg (·, false) (Subtype.ext h)
      · exact absurd h (hF z w)
      · exact absurd h.symm (hF w z)
      · exact congrArg (·, true) (Subtype.ext (hσ.injective h))
    · intro x
      rcases lt_or_gt_of_ne (r.injective.ne (hne x)) with h | h
      · exact ⟨(⟨σ x, by rwa [hσ]⟩, true), hσ x⟩
      · exact ⟨(⟨x, h⟩, false), rfl⟩
  let e := (Equiv.ofBijective f hf).symm
  refine ⟨Nat.card F, e.trans ((Finite.equivFin F).prodCongr (Equiv.refl _)), fun x y => ?_⟩
  show Finite.equivFin F (e x).1 = Finite.equivFin F (e y).1 ↔ _
  rw [(Finite.equivFin F).injective.eq_iff]
  obtain ⟨⟨z, a⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨w, b⟩, rfl⟩ := e.symm.surjective y
  rw [e.apply_symm_apply, e.apply_symm_apply]
  show z = w ↔ f (z, a) = f (w, b) ∨ f (z, a) = σ (f (w, b))
  rw [Subtype.ext_iff]
  cases a <;> cases b <;> simp [f, hσ.injective.eq_iff, hσ _, hF z w, (hF w z).symm]

/-- The edges of a diagram, numbered: the places for their ends are those of a graph clasper with a
leaf for each leg and a node for each vertex. -/
theorem exists_diagramEnds {n m : ℕ} (D : Jacobi.Diagram (Fin n) (Fin m)) :
    ∃ (k : ℕ) (ends : Fin m ⊕ Fin n × Fin 3 ≃ Fin k × Bool),
      ∀ x y, (ends x.swap).1 = (ends y.swap).1 ↔ x = y ∨ x = D.pair y := by
  obtain ⟨k, e, he⟩ := exists_ends_of_involutive D.pair_pair D.pair_ne
  exact ⟨k, (Equiv.sumComm _ _).trans e, fun x y => by simpa using he x y⟩

end ClasperFusion

namespace HomologyCylinders

open ClasperFusion

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {nl nn ne : ℕ}
  {ends : Fin nl ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nn → ℝ × ℂ → M}

/-- The graph clasper without disk-leaves that has the star charts `χ`. -/
def IsStarAtlas.clasper (h : IsStarAtlas o ends twist χ) : GraphClasper o (∅ : Set M) :=
  ⟨nl, 0, nn, ne, _, _, _, _, _, _, _, h.isAtlas (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)⟩

theorem IsStarAtlas.edge_clasper (h : IsStarAtlas o ends twist χ) (x : Fin nl ⊕ Fin nn × Fin 3) :
    h.clasper.edge (ends x).1 = χ (placeStar x) '' (slotRot (placeSlot x) '' stdBand) := by
  refine h.image_band_eq ?_
  rw [Equiv.apply_symm_apply]
  rfl

/-- The surface of the clasper with star charts `χ`. -/
theorem IsStarAtlas.carrier_clasper (h : IsStarAtlas o ends twist χ) :
    h.clasper.carrier = ⋃ c, χ c '' closedStar c := by
  have hpiece : ∀ c, χ c '' starPiece c ⊆ ⋃ c, χ c '' closedStar c := fun c =>
    (image_mono subset_union_left).trans (subset_iUnion (fun c => χ c '' closedStar c) c)
  refine subset_antisymm (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_)
    (iUnion_subset fun c => ?_)
  · exact iUnion_subset fun l => hpiece (.inl l)
  · exact iUnion_subset fun d => d.elim0
  · exact iUnion_subset fun v => hpiece (.inr v)
  · refine iUnion_subset fun e => ?_
    obtain ⟨x, rfl⟩ : ∃ x, (ends x).1 = e := ⟨ends.symm (e, false),
      congrArg Prod.fst (ends.apply_symm_apply _)⟩
    rw [h.edge_clasper]
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨placeStar x, p, .inr (mem_iUnion₂.2 ⟨x, rfl, hp⟩), rfl⟩
  · rw [closedStar, image_union, image_iUnion₂]
    refine union_subset ?_ (iUnion₂_subset ?_)
    · rcases c with l | v
      · exact fun p hp => .inl (.inl (.inl (mem_iUnion.2 ⟨l, hp⟩)))
      · exact fun p hp => .inl (.inr (mem_iUnion.2 ⟨v, hp⟩))
    · rintro x rfl
      rw [← h.edge_clasper]
      exact fun p hp => .inr (mem_iUnion.2 ⟨_, hp⟩)

end HomologyCylinders

end FurtherTheory

end
