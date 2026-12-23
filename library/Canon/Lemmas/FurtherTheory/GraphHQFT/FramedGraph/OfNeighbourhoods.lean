/-
Thickened graphs from boxes with disjoint neighbourhoods of their middle lines.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.ArcBox
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Thickening

/-!
# Thickened graphs from disjoint neighbourhoods

If the arcs of a framed graph in standard position have boxes, and parts of these boxes around the
middle lines are disjoint, then the boxes can be squeezed into these parts.  This thickens the
strata of the graph.

## Main result

* `FurtherTheory.GraphHQFT.FramedGraph.IsThickNormal.exists_thickens_of_neighbourhoods`
-/

open Set Filter RibbonGraphB
open FurtherTheorems.GraphHQFT (IsThickOn)
open FurtherTheorems.GraphHQFT.Thickening (derivUpTo)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff Topology

namespace FurtherTheory.GraphHQFT.FramedGraph

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type} {Ω : FramedGraph W ι κ}
  {F : κ → ℝ × ℝ × ℝ → W.W} {legs : κ → Bool → List (ι × Bool)}

/-- The velocity of a curve in a box that runs upwards from its middle line. -/
theorem mfderiv_comp_box {A : Set Bool} {T : ℝ × ℝ × ℝ → W.W} {N : Set (ℝ × ℝ × ℝ)}
    (h : IsThickOn W A T N) (hN : IsOpen N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : (1 / 2, t, 0) ∈ N) {g : ℝ → ℝ × ℝ × ℝ} (hg : g 0 = (1 / 2, t, 0))
    (hg' : HasDerivAt g (0, 0, 1) 0) (hgt : ∀ z, (g z).2.1 = t) :
    (show EuclideanSpace ℝ (Fin (2 + 1)) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => T (g z)) 0 (1 : ℝ)) =
      derivUpTo A T (1 / 2, t, 0) (0, 0, 1) := by
  have h1 : (1 / 2, t, 0) ∈ N ∩ within A := ⟨hp, fun _ => ht.1, fun _ => ht.2⟩
  have h2 := RibbonGraph.mfderivWithin_comp_thick (S := univ) h hN (hg ▸ h1)
    hg'.hasFDerivAt.hasFDerivWithinAt uniqueDiffWithinAt_univ
    (fun z _ => ⟨fun _ => (hgt z).symm ▸ ht.1, fun _ => (hgt z).symm ▸ ht.2⟩) (1 : ℝ)
  rw [mfderivWithin_univ, hg] at h2
  exact h2.trans (congrArg _ (by simp))

/-- **Squeezing the boxes of the arcs** into disjoint neighbourhoods of the arcs thickens the
graph. -/
theorem IsThickNormal.exists_thickens_of_neighbourhoods [Finite ι] [Finite κ]
    (h : Ω.IsThickNormal F legs) {T : ι → ℝ × ℝ × ℝ → W.W} (hT : ∀ r, Ω.IsArcBox F legs r (T r))
    {N : ι → Set (ℝ × ℝ × ℝ)} (hN : ∀ r, IsOpen (N r)) (hs : ∀ r, spine (freeEnds legs r)ᶜ ⊆ N r)
    (hi : ∀ r, IsThickOn W (freeEnds legs r) (T r) (N r))
    (hd : ∀ r r', ∀ p ∈ N r ∩ box, ∀ p' ∈ N r' ∩ box, T r p = T r' p' → r = r')
    (hc : ∀ r c, ∀ p ∈ N r ∩ box, ∀ q ∈ box, T r p = F c q →
      ∃ e top, (r, e) ∈ legs c top ∧ p.2.1 = level e) :
    ∃ Γ : RibbonGraph W, Γ.Thickens Ω := by
  choose Φ hΦs hΦi hΦd hΦt hΦN hΦl hΦz δ hδ hΦe using fun r =>
    exists_squeeze (freeEnds legs r)ᶜ (hN r) (hs r)
  obtain ⟨m, ⟨a⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨n, ⟨b⟩⟩ := Finite.exists_equiv_fin κ
  let legs' : Fin n → Bool → List (Fin m × Bool) := fun c top =>
    (legs (b.symm c) top).map (Prod.map a id)
  have hl (r : Fin m) (e : Bool) (c : Fin n) (top : Bool) :
      (r, e) ∈ legs' c top ↔ (a.symm r, e) ∈ legs (b.symm c) top := by
    simp [legs', ← Equiv.eq_symm_apply]
  have hf (r : Fin m) : {e | ∀ c top, (r, e) ∉ legs' c top} = freeEnds legs (a.symm r) := by
    ext e
    simp only [hl]
    exact (b.symm.surjective.forall (p := fun c => ∀ top, (a.symm r, e) ∉ legs c top)).symm
  have hline (r : Fin m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      T (a.symm r) (Φ (a.symm r) (1 / 2, t, 0)) = Ω.arc (a.symm r) (1 - t) := by
    rw [hΦl, (hT _).apply_line t ht]
  let Γ : RibbonGraph W :=
    { arcs := m
      coupons := n
      legs := legs'
      arc := fun r p => T (a.symm r) (Φ (a.symm r) p)
      coupon := fun c => F (b.symm c)
      isThick_arc := fun r => by
        rw [hf]
        exact ⟨_, isOpen_univ.inter ((hN _).preimage (hΦs (a.symm r)).continuous),
          fun p hp => ⟨trivial, (hΦN _ hp).1⟩, (hi (a.symm r)).comp (hN _) isOpen_univ
            (hΦs (a.symm r)).contDiffOn (hΦi (a.symm r)).injOn (fun p _ => hΦd _ p) fun p hp =>
              ⟨by simpa only [within, mem_ofPred_eq, hΦt] using hp.2, by rw [hΦt]⟩⟩
      isThick_coupon := fun c => h.isThick _
      arc_eq_coupon := fun c top i => by
        have hn : (legs' c top).length = (legs (b.symm c) top).length := List.length_map _
        obtain ⟨j, hj⟩ : ∃ j : Fin (legs (b.symm c) top).length, (j : ℕ) = i := ⟨i.cast hn, rfl⟩
        have hi : (legs' c top).get i = Prod.map a id ((legs (b.symm c) top).get j) := by
          simp [legs', hj]
        obtain ⟨ε, hε, h1⟩ := (hT _).eq_coupon (b.symm c) top j _ rfl
        refine ⟨min ε (δ ((legs (b.symm c) top).get j).1), lt_min hε (hδ _),
          fun s _ z _ t ht => ?_⟩
        obtain ⟨h2, h3⟩ := lt_min_iff.1 ht
        rw [hi, Prod.map_fst, Prod.map_snd, id, a.symm_apply_apply, hΦe _ _ (fun h4 =>
          h4 (b.symm c) top (List.get_mem _ _)), h1, ← hj, hn, add_sub_cancel_left]
        · rwa [add_sub_cancel_left]
        · rwa [add_sub_cancel_left]
      coupon_disjoint := fun c c' hcc => h.disjoint _ _ fun he => hcc (b.symm.injective he)
      arc_disjoint := fun r r' hr => Set.disjoint_left.2 <| by
        rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
        exact hr (a.symm.injective (hd _ _ _ (hΦN _ hp) _ (hΦN _ hp') he.symm))
      arc_coupon := fun r c p hp q hq he => by
        obtain ⟨e, top, h1, h2⟩ := hc _ _ _ (hΦN _ hp) q hq he
        exact ⟨e, top, (hl r e c top).2 h1, (hΦt _ p).symm.trans h2⟩
      end_notMem := fun r e _ => by
        rw [hline r _ (RibbonGraph.level_mem e)]
        exact Ω.arc_notMem_boundaryPoints _ _ (by cases e <;> simp [level]) }
  refine ⟨Γ, a.symm, b.symm, fun r τ hτ => ?_, fun c q hq =>
    ⟨(h.hasBoxes.apply_zero _ q hq).symm, ?_⟩⟩
  · have ht : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hp : (1 / 2, 1 - τ, 0) ∈ N (a.symm r) := hs _ (.inl ⟨rfl, ht, rfl⟩)
    have h1 := hline r (1 - τ) ht
    have h2 := (hT (a.symm r)).framing (1 - τ) ht
    rw [sub_sub_cancel] at h1 h2
    refine ⟨h1.symm, h2.symm.trans ?_⟩
    exact (mfderiv_comp_box (hi _) (hN _) ht hp rfl ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))) fun _ => rfl).trans
        (mfderiv_comp_box (hi _) (hN _) ht hp (hΦl _ _) (hΦz _ _) fun _ => hΦt _ _).symm
  · have h1 := (h.hasBoxes.isMIntegralCurve (b.symm c) q.1 q.2 0).mfderiv
    refine (congrArg (fun x => chartCoords (Ω.framing x))
      (h.hasBoxes.apply_zero _ q hq)).symm.trans ?_
    change _ = chartCoords (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun z : ℝ => F (b.symm c) (q.1, q.2, z)) 0 (1 : ℝ))
    rw [h1]
    exact congrArg chartCoords (one_smul ℝ _).symm

end FurtherTheory.GraphHQFT.FramedGraph
