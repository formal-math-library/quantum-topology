/-
Maps of orbifolds from maps of the manifolds over them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift

/-!
# Maps of orbifolds from their covers

A partial diffeomorphism of the manifolds over two orbifolds which carries fibres to fibres gives a
partial homeomorphism of the orbifolds.  If the orbifolds have all regular points, then this lifts
near each point.

## Main result

* `FurtherProofs.Orbifold.OrbifoldSpace.IsSharp.exists_openPartialHomeomorph`
-/

open scoped ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

/-- **Partial diffeomorphisms of the manifolds which respect the fibres** are lifts. -/
theorem IsSharp.exists_openPartialHomeomorph {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace J Y]
    (hX : IsSharp I X) (hY : IsSharp J Y) {φ : OpenPartialHomeomorph (Cover I X) (Cover J Y)}
    (hφ : ContMDiffOn I J ∞ φ φ.source) (hφ' : ContMDiffOn J I ∞ φ.symm φ.target)
    (h : ∀ u ∈ φ.source, ∀ v ∈ φ.source, proj (φ u) = proj (φ v) ↔ proj u = proj v) :
    ∃ j : OpenPartialHomeomorph X Y, j.source = proj '' φ.source ∧
      (∀ u ∈ φ.source, j (proj u) = proj (φ u)) ∧
        ∀ x ∈ j.source, ∃ e, IsLift (I := J) (I' := I) j x e := by
  classical
  have hm {u : Cover I X} : map (proj : Cover I X → X) (𝓝 u) = 𝓝 (proj u) :=
    isOpenMap_proj.map_nhds_eq continuous_proj.continuousAt
  have hm' {u : Cover J Y} : map (proj : Cover J Y → Y) (𝓝 u) = 𝓝 (proj u) :=
    isOpenMap_proj.map_nhds_eq continuous_proj.continuousAt
  obtain ⟨f, hf⟩ : ∃ f : X → Y, ∀ u ∈ φ.source, f (proj u) = proj (φ u) := by
    refine ⟨fun x => proj (φ (if hx : ∃ u ∈ φ.source, proj u = x then hx.choose else lift x)),
      fun u hu => ?_⟩
    have hx : ∃ v ∈ φ.source, proj v = proj u := ⟨u, hu, rfl⟩
    dsimp only
    rw [dif_pos hx]
    exact (h _ hx.choose_spec.1 u hu).2 hx.choose_spec.2
  have hi : InjOn f (proj '' φ.source) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    rw [hf u hu, hf v hv] at huv
    exact (h u hu v hv).1 huv
  have hU : IsOpen (proj '' φ.source) := isOpenMap_proj _ φ.open_source
  have hfm {u : Cover I X} (hu : u ∈ φ.source) : map f (𝓝 (proj u)) = 𝓝 (f (proj u)) := by
    rw [← hm, Filter.map_map, hf u hu, ← hm', ← φ.map_nhds_eq hu, Filter.map_map]
    exact map_congr (by filter_upwards [φ.open_source.mem_nhds hu] with v hv using hf v hv)
  rcases isEmpty_or_nonempty X with h0 | h0
  · have : IsEmpty Y := ⟨fun y => h0.false (proj (φ.symm (lift y)))⟩
    exact ⟨(Homeomorph.empty : X ≃ₜ Y).toOpenPartialHomeomorph, Subsingleton.elim _ _,
      fun u _ => h0.elim (proj u), fun x => h0.elim x⟩
  have ho : IsOpenMap ((proj '' φ.source).domRestrict f) := fun V hV => isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨⟨_, u, hu, rfl⟩, hxV, rfl⟩
    have h1 := image_mem_map (m := f) ((hU.isOpenMap_subtype_val V hV).mem_nhds ⟨_, hxV, rfl⟩)
    rwa [hfm hu, image_image] at h1)
  let j : OpenPartialHomeomorph X Y := .ofContinuousOpenRestrict hi.toPartialEquiv (by
    rintro _ ⟨u, hu, rfl⟩
    exact ContinuousAt.continuousWithinAt (hfm hu).le) ho hU
  obtain ⟨i, h1, -, h2, h3⟩ := exists_openPartialHomeomorph_of_injOn hU hi (I := I) (J := J) (by
    rintro _ ⟨u, hu, rfl⟩
    set a := move (base u)
    set b := move (base (φ u))
    have ha : a (lift (proj u)) = u := move_base u
    have hb : b (lift (proj (φ u))) = φ u := move_base (φ u)
    have hb' : lift (proj (φ u)) ∈ b.source := lift_mem_source (φ u)
    have hau : a (lift (proj u)) ∈ φ.source := by rwa [ha]
    refine hX.isLocalDiffeomorphAt hY (j := j) (φ := (a.trans φ).trans b.symm)
      ((contMDiffOn_move_symm _).comp' (hφ.comp' (contMDiffOn_move _)))
      (((contMDiffOn_move_symm _).comp' hφ').comp' (contMDiffOn_move _))
      ⟨⟨lift_mem_source u, hau⟩, ?_⟩ ?_ fun v hv => ?_
    · show φ (a (lift (proj u))) ∈ b.target
      rw [ha, ← hb]
      exact b.map_source hb'
    · show b.symm (φ (a (lift (proj u)))) = lift (f (proj u))
      rw [ha, hf u hu, ← hb, b.left_inv hb', hb]
    · have h1 : proj (a v) = proj v := proj_move _ hv.1.1
      have h2 : proj (b.symm (φ (a v))) = proj (φ (a v)) :=
        (proj_move _ (b.map_target hv.2)).symm.trans (congrArg proj (b.right_inv hv.2))
      exact ⟨h1 ▸ mem_image_of_mem proj hv.1.2, h2.trans ((hf _ hv.1.2).symm.trans
        (congrArg f h1))⟩)
  exact ⟨i, h1, fun u hu => h2 ▸ hf u hu, h3⟩

end FurtherProofs.Orbifold.OrbifoldSpace
