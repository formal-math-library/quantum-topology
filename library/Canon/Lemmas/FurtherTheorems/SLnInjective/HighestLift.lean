/-
The lift to the faces with the highest states.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopPart
import Canon.Lemmas.QuantumTrace.SLn.CutTraceExistence

/-!
# The lift with the highest states

Every web transverse to the interior edges has lifts to the faces.  If its ends have the highest
state, one of the lifts has only highest states.

## Main results

* `FurtherTheorems.SLnInjective.faceLifts_nonempty`: lifts to the faces exist.
* `FurtherTheorems.SLnInjective.exists_mem_faceLifts_hasHighestStates`: the highest lift.
-/

open scoped Manifold ContDiff
open Set Skein Surface SLnTriangle

universe u v w

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {F : Type v} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)} {E : Type w} {lam : IdealTriangulation S F E}
  {χ : F → D → S}

/-- A web transverse to the interior edges has lifts to the faces. -/
theorem faceLifts_nonempty (hn : 0 < n) (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily τ χ) {W : FramedWeb (𝓡∂ 2) S n}
    (hW : W.IsTransverse lam.interiorEdgeSet) : (W.faceLifts χ).Nonempty := by
  refine IdealTriangulation.induction_selfGluing_faceMap_eq_id (F := F)
    (P := fun S _ _ _ o E lam _ => ∀ (χ : F → D → S), lam.IsFaceMapFamily τ χ →
      ∀ W : FramedWeb (𝓡∂ 2) S n, W.IsTransverse lam.interiorEdgeSet → (W.faceLifts χ).Nonempty)
    (fun S _ _ _ o E lam h hinj χ hχ W hW => ?_)
    (fun S₁ S _ _ _ _ _ _ o₁ o E₁ E lam₁ lam h₁ h G hG hG' hid ih χ hχ W hW => ?_)
    S o E lam h χ hχ W hW
  · obtain ⟨c, hc⟩ := lam.exists_forall_faceMap_eq_of_injective τ hinj
    rw [faceLifts_eq_singleton (fun f => hχ.isSummand_of_injective h hτ hinj hc f)
      (disjoint_range_of_injective hχ hinj).1]
    exact singleton_nonempty _
  · obtain ⟨χ₁, hχ₁⟩ := lam₁.exists_isFaceMapFamily τ
    obtain ⟨f, -, -⟩ := lam₁.side_surjective G.edge₁
    have : Nonempty F := ⟨f⟩
    have hpr : ∀ f x, G.map (lam₁.faceMap f x) = lam.faceMap f x := fun f x => by
      simpa [hid] using G.map_faceMap f x
    have hg := G.isEdgeGluing hG hG' h₁.isPuncturedBordered
    have hj := hg.isCutMap
    obtain ⟨U, hU⟩ := IdealTriangulation.lifts_nonempty_of_isEdgeGluing hg hpr hn hW
    obtain ⟨L, hL⟩ := ih χ₁ hχ₁ U
      (IdealTriangulation.isTransverse_of_mem_lifts_of_isEdgeGluing hg hpr hW hU)
    refine ⟨L, FramedWeb.mem_faceLifts_of_mem (χ₁ := χ₁) (fun f d => ?_)
      (fun y => hj.contMDiff.mdifferentiableAt (by simp))
      (fun f d => (hχ₁.contMDiff hτ h₁ f).mdifferentiableAt (by simp))
      (fun y hy => hj.mem_boundary y hy) (fun x y hxy => ?_) hU hL⟩
    · obtain ⟨x, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective d
      rw [hχ₁, hpr, hχ]
    · rcases hj.eq_of_eq x y hxy with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(hj.mem_boundary_iff x).2 (Or.inr h),
          (hj.mem_boundary_iff y).2 (Or.inr (hxy ▸ h))⟩

/-- **The highest lift.**  A web with the highest states, transverse to the interior edges, has a
lift to the faces with the highest states. -/
theorem exists_mem_faceLifts_hasHighestStates (hn : 0 < n) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (h : lam.IsSmooth (𝓡∂ 2) o) (hχ : lam.IsFaceMapFamily τ χ) {W : FramedWeb (𝓡∂ 2) S n}
    (hW : W.IsTransverse lam.interiorEdgeSet) (hhigh : HasHighestStates W) :
    ∃ L ∈ W.faceLifts χ, ∀ f, HasHighestStates (L f) := by
  obtain ⟨L₀, hL₀⟩ := faceLifts_nonempty hn hτ h hχ hW
  have htop : ∀ {k : Fin n}, (k : ℕ) + 1 = n ↔ k = ⟨n - 1, by omega⟩ := fun {k} => by
    rw [Fin.ext_iff]
    have := k.2
    dsimp only
    omega
  have hex := fun f => (L₀ f).exists_withStates
    (T := fun k => {p | (k : ℕ) + 1 = n ∧ p ∈ (L₀ f).carrier ∧ p.1 ∈ (𝓡∂ 2).boundary D})
    (fun k p hp => hp.2) fun p hp hb =>
      ⟨⟨n - 1, by omega⟩, ⟨by simp; omega, hp, hb⟩, fun k hk => htop.1 hk.1⟩
  choose L hf hv hs using hex
  have hmem : ∀ f k p, p ∈ (L f).states k ↔ (k : ℕ) + 1 = n ∧ ∃ l, p ∈ (L₀ f).states l :=
    fun f k p => by
      rw [hs]
      exact and_congr_right fun _ => ⟨fun hp => ((L₀ f).existsUnique_states hp.1 hp.2).exists,
        fun ⟨l, hl⟩ => (L₀ f).states_subset hl⟩
  have hWs : ∀ {k p}, p ∈ W.states k → (k : ℕ) + 1 = n := fun {k p} hp => by
    by_contra hk
    rw [hhigh k hk] at hp
    exact hp
  refine ⟨L, ⟨fun f => ⟨(hf f).trans (hL₀.1 f).1, (hv f).trans (hL₀.1 f).2.1, fun k p hp => ?_⟩,
    fun k f g x y t he => ?_⟩, fun f k hk => ?_⟩
  · rw [hmem]
    constructor
    · rintro ⟨hk, l, hl⟩
      have hl' := ((hL₀.1 f).2.2 l p hp).1 hl
      rwa [show k = l from (htop.1 hk).trans (htop.1 (hWs hl')).symm]
    · exact fun hk => ⟨hWs hk, k, ((hL₀.1 f).2.2 k p hp).2 hk⟩
  · rw [hmem, hmem]
    exact and_congr_right fun _ => exists_congr fun l => hL₀.2 l f g x y t he
  · exact eq_empty_iff_forall_notMem.2 fun p hp => hk ((hmem f k p).1 hp).1

end FurtherTheorems.SLnInjective
