/-
Dragging a point along a path and pushing a point along a path.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.PathPush

/-!
# Dragging a point along a path

The proofs about isotopies of Heegaard diagrams drag a point along a path by diffeomorphisms that
fix the points outside a set `W`.  The official pushes are the drags that fix the points outside
some compact subset of `W`.

## Main results

* `Published2.Links.PathPush.dragEquiv`: the drags with compact support are the official pushes.
* `Published2.Links.PathPush.dragEquiv_congr`, `Published2.Links.PathPush.dragEquiv_refl`: the
  changes of the path and the constant drags agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.PathPush

open FloerAnalysis.Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {W : Set M}
  {x y : M} {γ γ' : Path x y}

/-- The drag fixes every point outside some compact subset of `W`. -/
def IsCompactDrag (F : Drag I W γ) : Prop :=
  ∃ K ⊆ W, IsCompact K ∧ ∀ t, ∀ z ∉ K, F.map t z = z

/-- A drag is determined by its diffeomorphisms. -/
theorem drag_ext {F G : Drag I W γ} (h : F.map = G.map) : F = G := by
  have ht : F.track = G.track := Path.ext (funext fun t => by rw [F.track_eq, G.track_eq, h])
  cases F
  cases G
  cases h
  cases ht
  rfl

/-- A push is determined by its diffeomorphisms. -/
theorem push_ext {P Q : PathPush I W γ} (h : ∀ t z, P.isotopy.stage t z = Q.isotopy.stage t z) :
    P = Q := by
  have hi := AmbientIsotopy.ext_stage h
  cases P
  cases Q
  cases hi
  rfl

/-- **The official pushes along a path are the drags with compact support.** -/
def dragEquiv : {F : Drag I W γ // IsCompactDrag F} ≃ PathPush I W γ where
  toFun F :=
    { isotopy :=
        { track :=
            { toFun := fun p => (p.1, F.1.map p.1 p.2)
              invFun := fun p => (p.1, (F.1.map p.1).symm p.2)
              left_inv := fun p => by simp
              right_inv := fun p => by simp
              contMDiff_toFun := contMDiff_fst.prodMk F.1.contMDiff_map
              contMDiff_invFun := contMDiff_fst.prodMk F.1.contMDiff_symm }
          fst_track := fun _ => rfl
          track_zero := fun z => Prod.ext rfl (F.1.map_zero z) }
      isCompactlySupportedIn := F.2
      exists_trace := ⟨F.1.track, F.1.track_eq, F.1.homotopic⟩ }
  invFun P :=
    ⟨{ map := P.isotopy.stage
       contMDiff_map := P.isotopy.contMDiff_stage
       contMDiff_symm := P.isotopy.contMDiff_stage_symm
       map_zero := fun z => by rw [P.isotopy.stage_zero]; rfl
       map_of_notMem := fun t z hz =>
         let ⟨_, hK, _, h⟩ := P.isCompactlySupportedIn
         h t z fun hz' => hz (hK hz')
       track := P.exists_trace.choose
       track_eq := P.exists_trace.choose_spec.1
       homotopic := P.exists_trace.choose_spec.2 }, P.isCompactlySupportedIn⟩
  left_inv _ := Subtype.ext (drag_ext rfl)
  right_inv _ := push_ext fun _ _ => rfl

/-- The push of a drag has the same diffeomorphisms. -/
theorem stage_dragEquiv (F : {F : Drag I W γ // IsCompactDrag F}) (t : ℝ) :
    (dragEquiv F).isotopy.stage t = F.1.map t :=
  rfl

/-- The changes to a homotopic path agree. -/
theorem dragEquiv_congr (F : {F : Drag I W γ // IsCompactDrag F}) (h : γ.Homotopic γ') :
    dragEquiv ⟨F.1.congr h, F.2⟩ = (dragEquiv F).congr h :=
  rfl

/-- The constant drag is the constant push. -/
theorem dragEquiv_refl : dragEquiv ⟨Drag.refl W x, ∅, Set.empty_subset W, isCompact_empty,
    fun _ _ _ => rfl⟩ = Published2.PathPush.refl I W x :=
  rfl

end Published2.Links.PathPush
