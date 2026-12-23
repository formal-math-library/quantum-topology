/-
The boundaries that a surface caps are alone on their boundary circles.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Precaps
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Annuli

/-!
# Rims of capped surfaces

Gluing annuli to the outgoing closed boundaries of a surface makes them rims: open boundaries that
are alone on their boundary circles, with a free boundary elsewhere on each component.

## Main results

* `FurtherNotions.CircleCapping.IsCapping.hasRims`
-/

open Set Function Topology Manifold StatementNotions.OpenModuli ChainFactorization
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α : OpenClosedBoundary L} {β γ : OpenBoundary L} {n : ℕ}
  {A : OpenClosedFamily α β.1 0} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier}

/-- The real line does not meet the disc about `9 i`. -/
theorem le_norm_of_real {x : EuclideanHalfSpace 2} (h : x.1 0 = 0) : 9 ≤ ‖x.1 - !₂[9, 0]‖ := by
  refine (le_abs_self (9 : ℝ)).trans (le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ 0))
  simp [h]

/-- The points of a closed collar lie in the annulus. -/
theorem mem_annulus_of_collar {k : Fin α.numClosed} (z : collar (o := α.numOpen) (.inl k)) :
    z.1 ∈ annulus 1 := by
  refine ⟨z.2.1, ?_⟩
  have h : ‖z.1.1 - !₂[9, 0]‖ < 8 := z.2.2
  have h1 : ‖!₂[(9 : ℝ), 0]‖ = 9 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have h2 := norm_sub_norm_le z.1.1 !₂[9, 0]
  linarith

/-- An open boundary whose collar lies in an annulus is alone on its boundary circle. -/
theorem next_eq_of_annulus {δ δ' : OpenClosedBoundary L} {X : SurfaceFamily δ δ' n}
    {b : ExtendedSimplex n} {i : Fin δ.numOpen ⊕ Fin δ'.numOpen}
    {G : EuclideanHalfSpace 2 → X.carrier}
    (hG : ∀ x ∈ annulus 1, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ G x)
    (h : ∀ z, ∃ x ∈ annulus 1, G x = (X.collarStrip b i).toFun z) : X.next i = i := by
  obtain ⟨z, y, hy, -, h1⟩ := X.exists_mk_eq_side b i i.isRight
  obtain ⟨z', y', hy', -, h2⟩ := X.exists_mk_eq_side b i i.isLeft
  obtain ⟨x, hx, e⟩ := h z
  obtain ⟨x', hx', e'⟩ := h z'
  exact SurfaceFamily.next_eq_iff.2 (h1.symm.trans
    ((mk_eq_mk_of_annulus hG hx hx' (e.trans hy) (e'.trans hy')).trans h2))

/-- The capped boundaries are alone on their boundary circles. -/
theorem IsCapping.hasRims (hA : IsCapping A e g) (θ : Fin (n + 1) → Fin (0 + 1))
    {X : OpenClosedFamily γ.1 α n} {Z : OpenClosedFamily γ.1 β.1 n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → A.carrier → Z.carrier}
    (h : OpenClosedFamily.IsComposite X (A.comap θ) Z i j) :
    Z.toOpen.HasRims (range fun k => e (.inl k)) := by
  have b : ExtendedSimplex n := Classical.arbitrary _
  let a := ExtendedSimplex.map θ b
  have hi : IsEmbeddingFamily i := h.left.1.1
  have hj : IsEmbeddingFamily (M := A.carrier) j := h.right.1.1
  have hbd : ∀ k, ∀ x ∈ annulus 1, j b (g k x) ∈ (𝓡∂ 2).boundary Z.carrier ↔ x.1 0 = 0 :=
    fun k x hx => (hj.mem_boundary_iff b).trans
      (((hA.isLocalDiffeomorphAt k x hx).isBoundaryPoint_iff (by simp)).symm.trans
        (euclideanHalfSpace_mem_boundary_iff x))
  have hX : ∀ k, ∀ x ∈ annulus 1, x.1 0 = 0 → ∀ p, i b p ≠ j b (g k x) := by
    intro k x hx h0 p hp
    obtain ⟨k', z, -, hz⟩ := (h.eq_iff b p (g k x)).1 hp
    rcases k' with k' | k'
    · obtain ⟨-, hzx⟩ := hA.eq_of_eq _ _ _ (mem_annulus_of_collar z) _ hx
        ((hA.incoming_closed k' a z).symm.trans hz)
      have h1 : ‖z.1.1 - !₂[9, 0]‖ < 8 := z.2.2
      have := le_norm_of_real (hzx ▸ h0 : z.1.1 0 = 0)
      linarith
    · exact hA.ne_incoming k x hx k' a z hz.symm
  -- the free boundary of an annulus is open and closed
  let V (k : Fin α.numClosed) : Set Z.carrier := (fun x => j b (g k x)) '' annulus 1
  have hV : ∀ k, IsOpen (V k) := fun k => by
    rw [show V k = j b '' (g k '' annulus 1) from image_comp (j b) (g k) _]
    exact (hj.isOpenEmbedding b).isOpenMap _ (isOpen_image_of_forall_isLocalDiffeomorphAt
      (isOpen_annulus 1) (hA.isLocalDiffeomorphAt k))
  have hcover : ∀ z, z ∈ range (i b) ∨ ∃ k, z ∈ V k := fun z => by
    rcases h.mem_range b z with hz | ⟨q, rfl⟩
    · exact .inl hz
    · rcases hA.mem_range a q with ⟨k, x, hx, rfl⟩ | ⟨k, w, rfl⟩
      · exact .inr ⟨k, x, hx, rfl⟩
      · exact .inl ⟨X.outgoing (.inr k) b w, (h.eq_iff b _ _).2 ⟨.inr k, w, rfl, rfl⟩⟩
  have hC : ∀ k, IsClopen (Subtype.val ⁻¹' V k : Set ((𝓡∂ 2).boundary Z.carrier)) := fun k => by
    refine ⟨⟨?_⟩, (hV k).preimage continuous_subtype_val⟩
    have : (Subtype.val ⁻¹' V k : Set ((𝓡∂ 2).boundary Z.carrier))ᶜ =
        Subtype.val ⁻¹' (range (i b) ∪ ⋃ k' ≠ k, V k') := by
      ext y
      refine ⟨fun hy => ?_, ?_⟩
      · rcases hcover y with h' | ⟨k', h'⟩
        · exact .inl h'
        · exact .inr (mem_iUnion₂.2 ⟨k', fun e => hy (e ▸ h'), h'⟩)
      · rintro (⟨p, hp⟩ | h') ⟨x, hx, hxy⟩
        · exact hX k x hx ((hbd k x hx).1 (mem_of_eq_of_mem hxy y.2)) p (hp.trans hxy.symm)
        · obtain ⟨k', hk, x', hx', e'⟩ := mem_iUnion₂.1 h'
          exact hk (hA.eq_of_eq _ _ _ hx' _ hx (hj.injective b (e'.trans hxy.symm))).1
    rw [this]
    exact (((hi.isOpenEmbedding b).isOpen_range).union (isOpen_biUnion fun k' _ => hV k')).preimage
      continuous_subtype_val
  have hc : ∀ k w, (Z.toOpen.collarStrip b (.inr (e (.inl k)))).toFun w =
      j b (g k (dilate w.1)) := fun k w =>
    (h.outgoing (.inr (e (.inl k))) b w).trans (congrArg (j b) (hA.outgoing_closed k a w))
  refine ⟨?_, fun z => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact next_eq_of_annulus (G := fun x => j b (g k x)) (fun x hx => IsLocalDiffeomorphAt.comp _ _
      (hA.isLocalDiffeomorphAt k x hx) (hj.isLocalDiffeomorph_apply b _)) fun w =>
        ⟨_, dilate_mem_annulus (by norm_num) w, (hc k w).symm⟩
  · -- a point of `X` on the component
    obtain ⟨p, hp⟩ : ∃ p, i b p ∈ connectedComponent z := by
      rcases hcover z with ⟨p, rfl⟩ | ⟨k, x, hx, rfl⟩
      · exact ⟨p, mem_connectedComponent⟩
      · let w : collar (o := α.numOpen) (.inl k) := ⟨⟨!₂[11, 0], by norm_num⟩, by
          have : ‖!₂[(11 : ℝ), 0] - !₂[9, 0]‖ = 2 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            norm_num
          show 1 < ‖!₂[(11 : ℝ), 0] - !₂[9, 0]‖ ∧ ‖!₂[(11 : ℝ), 0] - !₂[9, 0]‖ < 8
          norm_num [this]⟩
        refine ⟨X.outgoing (.inl k) b w, ?_⟩
        rw [(h.eq_iff b _ _).2 ⟨.inl k, w, rfl, hA.incoming_closed k a w⟩]
        refine ((isPreconnected_annulus (by norm_num)).image (fun x => j b (g k x)) ?_
          ).subset_connectedComponent ⟨x, hx, rfl⟩ ⟨w, mem_annulus_of_collar w, rfl⟩
        exact fun x hx => ((hj.isOpenEmbedding b).continuous.continuousAt.comp
          (hA.isLocalDiffeomorphAt k x hx).contMDiffAt.continuousAt).continuousWithinAt
    obtain ⟨q, hq, hq'⟩ := (X.nonempty_boundary b p).resolve_right fun ⟨k, _⟩ =>
      (OpenClosedFamily.isEmpty_closed γ).elim k
    refine ⟨⟨i b q, (hi.mem_boundary_iff b).2 hq'⟩, ?_, ?_⟩
    · rw [connectedComponent_eq hp]
      exact (hi.isOpenEmbedding b).continuous.image_connectedComponent_subset p ⟨q, hq, rfl⟩
    · rintro _ ⟨k, rfl⟩ e'
      obtain ⟨w, y, hy, -, h1⟩ := Z.toOpen.exists_mk_eq_side b (.inr (e (.inl k))) false
      rw [← h1, ConnectedComponents.coe_eq_coe'] at e'
      obtain ⟨x, hx, hxq⟩ := (hC k).connectedComponent_subset
        ⟨_, dilate_mem_annulus (by norm_num) w, (hc k w).symm.trans hy⟩ e'
      exact hX k x hx ((hbd k x hx).1 (mem_of_eq_of_mem hxq ((hi.mem_boundary_iff b).2 hq'))) q
        hxq.symm

/-- The capped incoming boundaries are alone on their boundary circles. -/
theorem IsPrecapping.next_eq {δ : OpenClosedBoundary L} {W : OpenClosedFamily γ.1 δ 0}
    {e₀ : Fin δ.numClosed ⊕ Fin δ.numOpen ≃ Fin γ.1.numOpen}
    {g₀ : Fin δ.numClosed → EuclideanHalfSpace 2 → W.carrier} (hW : IsPrecapping W e₀ g₀)
    (θ : Fin (n + 1) → Fin (0 + 1)) {Z : OpenClosedFamily γ.1 β.1 n}
    {F : ExtendedSimplex n → W.carrier → Z.carrier} (hF : IsEmbeddingFamily F)
    (h : ∀ k b z, Z.incoming k b z = F b (W.incoming k (ExtendedSimplex.map θ b) z))
    (k : Fin δ.numClosed) : Z.toOpen.next (.inl (e₀ (.inl k))) = .inl (e₀ (.inl k)) := by
  obtain ⟨h₀, hW⟩ := hW
  have b : ExtendedSimplex n := Classical.arbitrary _
  let l : Fin γ.1.numClosed ⊕ Fin γ.1.numOpen := .inr (e₀ (.inl k))
  let t : halfAnnulus → halfAnnulus := turnCollar (k := l)
  refine next_eq_of_annulus (b := b) (G := fun x => F b (g₀ k x)) (fun x hx =>
    IsLocalDiffeomorphAt.comp _ _ (hW.isLocalDiffeomorphAt k x hx)
      (hF.isLocalDiffeomorph_apply b _)) fun w => ⟨_, dilate_mem_annulus (by norm_num) (t w), ?_⟩
  exact (congrArg (F b) ((hW.outgoing_closed k _ (t w)).symm.trans
    (congrArg (W.incoming l _) (turnCollar_turnCollar (k := l) w)))).trans (h l b w).symm

end FurtherNotions.CircleCapping
