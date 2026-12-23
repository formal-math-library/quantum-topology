/-
The knot of a link, with all its handles at once.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.AllAtOnce
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Stepwise

/-!
# The knot of a link with all its handles

In `IsKnotification` the one-handles are attached one after another, each at two components of the
link reached so far.  Equally, all of them are attached at once, at pairs of points of the given
link that connect its components.

## Main results

* `FurtherNotions.KnotFloer.isKnotification_iff_exists_handles`.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

universe u

/-- **The knot `κ(L)`, with all its handles at once**, for a link `L` with `n + 2` components.
The `n + 1` one-handles are attached along disjoint balls about points `pⱼ` and `qⱼ` of `L`, such
that `L` with each `pⱼ` identified with `qⱼ` is connected, and `L` is continued through the handles,
twice through each. -/
theorem isKnotification_iff_exists_handles {Y Y' : Type u} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y']
    [T2Space Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] {n : ℕ}
    (o : Manifold.Orientation (𝓡 3) Y) (L : Knot.Link (𝓡 3) Y (n + 2))
    (o' : Manifold.Orientation (𝓡 3) Y') (K' : Knot.Link (𝓡 3) Y' 1) :
    IsKnotification o' K' o L ↔ ∃ (S : Fin (n + 1) → Manifold.FramedSphere.Embedding o 0 3)
      (i : Y' → Y) (B : Fin (n + 1) → Set Y'),
      (∀ j, JoinsComponents.IsOnLink (S j) L ∧ (S j).IsBeltSphere i (B j)) ∧
      Pairwise (Disjoint on fun j => range (S j).toFun) ∧
      ConnectedSpace (Quot fun x y : L.carrier => ∃ j, {(x : Y), (y : Y)} ⊆ (S j).core) ∧
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ i (⋃ j, B j)ᶜ ∧ InjOn i (⋃ j, B j)ᶜ ∧
      (∀ y ∈ (⋃ j, B j)ᶜ, o'.PreservesAt o i y) ∧ i '' (⋃ j, B j)ᶜ = (⋃ j, (S j).core)ᶜ ∧
      K'.carrier = closure (i ⁻¹' L.carrier \ ⋃ j, B j) ∧
      ∀ s, K' 0 s ∉ ⋃ j, B j → ∃ (a : Fin (n + 2)) (φ : ℝ → ℝ),
        0 < deriv φ s ∧ ∀ᶠ t in 𝓝 s, i (K' 0 t) = L a (φ t) := by
  constructor
  · intro h
    obtain ⟨ι, _, i, G, b, hcard, h⟩ := h.exists_isOrientedNecks
    have h' := h.reindex (Fintype.equivOfCardEq (α := Fin (n + 1)) (by simp; omega))
    obtain ⟨S, hS, hSb⟩ := h'.exists_framedSphere h'.preservesAt_ball h'.notMem_range
    have hw : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, (1 / 4 : ℝ) • w ∈ ball 0 1 := by
      intro w hw
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hw]
    refine ⟨S, i, _, fun j => ⟨(hS j).2.1, (hS j).1⟩, fun j j' hj => disjoint_left.2 ?_,
      connectedSpace_quot fun f hf c => iff_of_eq (h'.eq_of_forall_joined ?_ 0 c),
      fun x => h'.isLocalDiffeomorphAt x x.2, h'.injOn, h'.preservesAt, ?_, h'.carrier_eq,
      h'.runsAlong 0⟩
    · rintro _ ⟨⟨u, w⟩, rfl⟩ ⟨⟨u', w'⟩, e'⟩
      rw [hSb, hSb] at e'
      exact hj (h'.eq_of_ball_eq _ _ _ _ _ (hw w' w'.2) _ (hw w w.2) e').1.symm
    · rintro j c c' ⟨s, hs⟩ ⟨s', hs'⟩
      refine propext (hf j c c' s s' ?_ ?_) <;> rw [(hS j).2.2]
      exacts [⟨true, hs.symm⟩, ⟨false, hs'.symm⟩]
    · refine h'.image.trans (congrArg compl ?_)
      rw [centres, range_eq_iUnion, iUnion_prod']
      simp only [(hS _).2.2, range_eq_iUnion]
  · rintro ⟨S, i, B, hS, hd, -, hil, hii, hio, him, hcar, hdir⟩
    obtain ⟨G, b, h, hm, hb⟩ := exists_isLinkNecks_of_isBeltSphere hS hd (fun x hx => hil ⟨x, hx⟩)
      hii him hcar fun c s => by rw [Subsingleton.elim c 0]; exact hdir s
    exact IsOrientedNecks.isKnotification ⟨h, hm ▸ hio, hb⟩

end FurtherNotions.KnotFloer
