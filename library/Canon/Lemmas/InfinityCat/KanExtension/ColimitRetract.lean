import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransport
import Canon.Lemmas.InfinityCat.KanExtension.JoinChains

/-!
# Colimit cones along functors with a section, and in a fibre

A cone on `K` is a colimit cone if its pullback along a functor to `K` with a section is one:
rims pull back, and their fillers restrict along the section.  A colimit cone relative to a map
whose values lie in one fibre is a colimit cone in that fibre over the point.

## Main results

* `InfinityCat.NerveCone.IsColimitOver.of_section`
* `InfinityCat.NerveCone.IsColimitOver.of_fibre`
-/

universe v u

open CategoryTheory SSet Simplicial Opposite InfinityCat.JoinChains

namespace InfinityCat.NerveCone

variable {K K' : Type (max u v)} [Category.{v} K] [Category.{v} K'] {X S : SSet.{max u v}}
  {q : X ⟶ S}

/-- A pullback along a functor of the index categories keeps rims. -/
theorem mapPair_mem_rim (Φ : K' ⥤ K) {r : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Join K' (Fin (r + 1)))).obj d) (hx : x ∈ (rim K' r).obj d) :
    (nerveMap (Join.mapPair Φ (𝟭 (Fin (r + 1))))).app d x ∈ (rim K r).obj d := by
  obtain ⟨l, hl⟩ := hx
  refine ⟨l, fun i h ↦ hl i ?_⟩
  change (Join.mapPair Φ (𝟭 (Fin (r + 1)))).obj
    ((x : ComposableArrows _ d.unop.len).obj i) = _ at h
  rcases ex : (x : ComposableArrows _ d.unop.len).obj i with a | b <;> rw [ex] at h
  · cases h
  · exact congrArg Join.right (Join.right.inj h)

/-- **A cone is a colimit cone if its pullback along a functor with a section is one.** -/
theorem IsColimitOver.of_section (Φ : K' ⥤ K) (L : K ⥤ K') (hL : L ⋙ Φ = 𝟭 K)
    {F : nerve (Join K (Fin 1)) ⟶ X}
    (h : IsColimitOver q (nerveMap (Join.mapPair Φ (𝟭 (Fin 1))) ≫ F)) : IsColimitOver q F := by
  intro r f w hfw hf
  let P : nerve (Join K' (Fin (r + 2))) ⟶ nerve (Join K (Fin (r + 2))) :=
    nerveMap (Join.mapPair Φ (𝟭 _))
  let P' : (rim K' (r + 1) : SSet.{max u v}) ⟶ (rim K (r + 1) : SSet.{max u v}) :=
    Subcomplex.lift ((rim K' (r + 1)).ι ≫ P)
      (by rintro d _ ⟨x, rfl⟩; exact mapPair_mem_rim Φ x.1 x.2)
  obtain ⟨G, hG, hGq⟩ := h r (P' ≫ f) (P ≫ w) (by rw [Category.assoc, hfw]; rfl) (by
    rw [← hf]
    ext d x
    refine congrArg (f.app d) (Subtype.ext ?_)
    let x' : ComposableArrows (Join K' (Fin 1)) d.unop.len := x
    change (x' ⋙ inclZero K' (r + 1)) ⋙ Join.mapPair Φ (𝟭 _) =
      (x' ⋙ Join.mapPair Φ (𝟭 _)) ⋙ inclZero K (r + 1)
    exact congrArg (x' ⋙ ·) (inclZero_comp_mapPair Φ))
  refine ⟨nerveMap (Join.mapPair L (𝟭 _)) ≫ G, ?_, ?_⟩
  · ext d ⟨x, hx⟩
    let x' : ComposableArrows (Join K (Fin (r + 2))) d.unop.len := x
    refine (congrArg (fun ψ ↦ ψ.app d ⟨_, mapPair_mem_rim L x hx⟩) hG).trans
      (congrArg (f.app d) (Subtype.ext ?_))
    change (x' ⋙ Join.mapPair L (𝟭 _)) ⋙ Join.mapPair Φ (𝟭 _) = x'
    rw [Functor.assoc x', mapPair_comp, hL, Functor.comp_id, mapPair_id, Functor.comp_id]
  · rw [Category.assoc, hGq]
    ext d x
    let x' : ComposableArrows (Join K (Fin (r + 2))) d.unop.len := x
    refine congrArg (w.app d) ?_
    change (x' ⋙ Join.mapPair L (𝟭 _)) ⋙ Join.mapPair Φ (𝟭 _) = x'
    rw [Functor.assoc x', mapPair_comp, hL, Functor.comp_id, mapPair_id, Functor.comp_id]

/-- **A colimit cone with values in a fibre is a colimit cone in that fibre.** -/
theorem IsColimitOver.of_fibre {T : SSet.{max u v}} (p : X ⟶ T) {s : T _⦋0⦌}
    (t : (fibre p s : SSet.{max u v}) ⟶ Limits.terminal _)
    {F : nerve (Join K (Fin 1)) ⟶ (fibre p s : SSet.{max u v})}
    (h : IsColimitOver p (F ≫ (fibre p s).ι)) : IsColimitOver t F := by
  intro r f w _ hf
  obtain ⟨G, hG, hGq⟩ := h r (f ≫ (fibre p s).ι) (const s)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
    (by rw [← Category.assoc, hf])
  refine ⟨Subcomplex.lift G (range_le_fibre p s _ hGq), ?_, Limits.terminal.hom_ext _ _⟩
  rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, hG]

end InfinityCat.NerveCone
