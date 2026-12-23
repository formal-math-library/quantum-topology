/-
Trisections from straight walls whose softened pieces are models.
-/
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.Straight
import Canon.Lemmas.HandleCalculus.Model.Basic

/-!
# Softened pieces

Each piece of straight walls is where two functions are not positive.  Their smooth maximum cuts
out the softened piece; if it is diffeomorphic to a model, and the faces are handlebodies, the
pieces are a trisection.

## Main definitions and results

* `HandleCalculus.Trisect.WallTriple.pieceForm`, `HandleCalculus.Trisect.WallTriple.softPiece`.
* `HandleCalculus.Trisect.WallTriple.IsRegular.exists_sectorTube`: the tube of straight walls.
* `HandleCalculus.Trisect.WallTriple.IsRegular.exists_isTrisection`, `isTrisection`: trisections
  from softened pieces and faces.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

namespace WallTriple

variable {M : Type*} (W : WallTriple M)

/-- The two functions which are not positive exactly on the piece `c`. -/
def pieceForm : Fin 3 → M → ℝ × ℝ :=
  ![fun x => (W.left x, W.right x), fun x => (-W.right x, W.top x),
    fun x => (-W.top x, -W.left x)]

/-- The piece `c` with the maximum of its two functions smoothed at the scale `ε`. -/
def softPiece (c : Fin 3) (ε : ℝ) : Set M :=
  {x | softMax ε (W.pieceForm c x).1 (W.pieceForm c x).2 ≤ 0}

/-- A piece is where its two functions are not positive. -/
theorem piece_eq (c : Fin 3) :
    W.piece c = {x | (W.pieceForm c x).1 ≤ 0 ∧ (W.pieceForm c x).2 ≤ 0} := by
  fin_cases c <;> ext x <;> simp [piece, pieceForm, and_comm]

end WallTriple

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {W : WallTriple M}

/-- **The tube of straight walls**: a sector tube of the pieces in which the functions of each
piece are a positive multiple, constant near the surface, of the forms of its sector. -/
theorem WallTriple.IsRegular.exists_sectorTube (h : W.IsRegular) (hW : W.IsStraight) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
      (Φ : S × EuclideanSpace ℝ (Fin 2) → M) (ρ : ℝ),
      0 < ρ ∧ IsSectorTube W.piece Φ ∧
      ∀ c y w, W.pieceForm c (Φ (y, w)) = softFactor ρ w • sectorForm c w := by
  obtain ⟨N, hN, hSN, hNe⟩ := eventually_nhdsSet_iff_exists.1 hW
  have hreg : ∀ x, W.left x = 0 → W.right x = 0 → ∀ a b : ℝ, ∃ v : TangentSpace (𝓡 4) x,
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) W.left x v = a ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) W.right x v = b := by
    intro x hx hx'
    set A := differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x
    set B := differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x
    obtain ⟨v, hv⟩ : ∃ v, A v = 1 := by
      obtain ⟨u, hu⟩ : ∃ u, A u ≠ 0 := by
        by_contra! hA
        exact h.left_ne_zero x hx hx'.le (ContinuousLinearMap.ext hA)
      exact ⟨(A u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    obtain ⟨w, hwA, hwB⟩ : ∃ w, A w = 0 ∧ B w = 1 := by
      obtain ⟨u, hu⟩ : ∃ u, B u - A u * B v ≠ 0 := by
        by_contra! hu
        have := (LinearIndependent.pair_iff.1 (h.indep_left_right x hx hx') (-(B v)) 1
          (ContinuousLinearMap.ext fun u => by
            show -(B v) * A u + 1 * B u = 0
            linarith [hu u])).2
        exact one_ne_zero this
      refine ⟨(B u - A u * B v)⁻¹ • (u - A u • v), ?_, ?_⟩ <;>
        simp only [map_smul, map_sub, smul_eq_mul, hv]
      · ring
      · field_simp
    intro a b
    refine ⟨a • v + (b - a * B v) • w, ?_, ?_⟩
    · show A (a • v + (b - a * B v) • w) = a
      simp [hv, hwA]
    · show B (a • v + (b - a * B v) • w) = b
      simp only [map_add, map_smul, smul_eq_mul, hwB]
      ring
  have he : ∀ x ∈ N, W.top x = W.left x - W.right x := fun x hx => by linarith [hNe x hx]
  obtain ⟨S, i1, i2, i3, i4, i5, Φ, ρ, hρ, hΦ, hrange, hform⟩ :=
    HandleCalculus.exists_sectorTube h.contMDiff_left h.contMDiff_right hreg hN
      (fun x hx hy => hSN ⟨hx, hy⟩) (T := W.piece) (fun x _ => Iff.rfl)
      (fun x hx => by
        show 0 ≤ W.right x ∧ W.top x ≤ 0 ↔ _
        rw [he x hx, sub_nonpos])
      (fun x hx => by
        show 0 ≤ W.left x ∧ 0 ≤ W.top x ↔ _
        rw [he x hx, sub_nonneg])
      (fun x => by
        rw [h.iInter_piece]
        exact ⟨fun hx => ⟨hSN hx, hx.1, hx.2⟩, fun hx => hx.2⟩)
  refine ⟨S, i1, i2, i3, i4, i5, Φ, ρ, hρ, hΦ, fun c y w => ?_⟩
  obtain ⟨hp, hq⟩ : W.left (Φ (y, w)) = softFactor ρ w * pairEquiv w 0 ∧
      W.right (Φ (y, w)) = softFactor ρ w * pairEquiv w 1 := by
    have := hform y w
    rw [(sectorForm_eq w).1, Prod.ext_iff] at this
    simpa using this
  have ht := he _ (hrange (mem_range_self (y, w)))
  obtain ⟨s0, s1, s2⟩ := sectorForm_eq w
  fin_cases c <;> simp [WallTriple.pieceForm, s0, s1, s2, hp, hq, ht] <;> ring_nf

namespace WallTriple.IsRegular

variable (h : W.IsRegular) (hlast : ∀ x, W.right x = 0 → W.top x = 0 → W.left x = 0)
include h hlast

omit [T2Space M] [CompactSpace M] in
/-- The two functions of a piece vanish together only on the surface, if the last two walls meet
only there. -/
theorem mem_surface_of_pieceForm_eq_zero {c : Fin 3} {x : M}
    (h1 : (W.pieceForm c x).1 = 0) (h2 : (W.pieceForm c x).2 = 0) : x ∈ W.surface := by
  fin_cases c <;> simp [WallTriple.pieceForm] at h1 h2
  · exact ⟨h1, h2⟩
  · exact ⟨hlast x h1 h2, h1⟩
  · exact ⟨h2, (h.top_eq_zero_iff h2).1 h1⟩

/-- Straight regular walls whose faces are handlebodies and whose pieces, softened at arbitrarily
small scales, are models with numbers of handles in `K`, give a trisection with such numbers. -/
theorem exists_isTrisection (hW : W.IsStraight) {g : ℕ} {K : Fin 3 → Set ℕ}
    (hface : ∀ c : Fin 3, ∃ (f : EuclideanSpace ℝ (Fin 3) → M)
      (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U ∧ Manifold3.smoothHandlebody g ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 4) ∞ f U ∧
        (∀ x ∈ Manifold3.smoothHandlebody g, Function.Injective (mfderiv (𝓡 3) (𝓡 4) f x)) ∧
        InjOn f (Manifold3.smoothHandlebody g) ∧
        f '' Manifold3.smoothHandlebody g = W.piece (c + 2) ∩ W.piece c ∧
        f '' frontier (Manifold3.smoothHandlebody g) = W.surface)
    (hpiece : ∀ c, ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ k ∈ K c, ∃ G : EuclideanSpace ℝ (Fin 4) → M,
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ G (Trisection.model k) ∧
        InjOn G (Trisection.model k) ∧ G '' Trisection.model k = W.softPiece c ε) :
    ∃ k : Fin 3 → ℕ, (∀ c, k c ∈ K c) ∧ IsTrisection g k W.piece := by
  obtain ⟨S, _, _, _, _, _, Φ, ρ, hρ, hΦ, hform⟩ := h.exists_sectorTube hW
  have hscale : ∀ c, ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      {x | softMax ε (W.pieceForm c x).1 (W.pieceForm c x).2 ≤ 0} =
        softenedPiece Φ W.piece c (ε / ρ) := fun c => by
    have hc : Continuous fun x => W.pieceForm c x := by
      have := h.contMDiff_left.continuous
      have := h.contMDiff_right.continuous
      have := h.contMDiff_top.continuous
      fin_cases c <;> simp [WallTriple.pieceForm] <;> constructor <;> fun_prop
    exact hΦ.exists_setOf_softMax_eq (c := c)
      (F := fun x => (W.pieceForm c x).1) (G := fun x => (W.pieceForm c x).2)
      (continuous_fst.comp hc) (continuous_snd.comp hc) (W.piece_eq c)
      (fun x h1 h2 => by
        rw [h.iInter_piece]; exact h.mem_surface_of_pieceForm_eq_zero hlast h1 h2)
      hρ (hform c)
  choose ε₀ hε₀ heq using hscale
  choose ε hεG using fun c => ((hpiece c).and_eventually (Ioc_mem_nhdsGT (hε₀ c))).exists
  choose k hk G hG hGi hGs using fun c => (hεG c).1
  refine ⟨k, hk, h.iUnion_piece, fun c => ?_, fun c => ?_⟩
  · obtain ⟨e, he⟩ := hΦ.exists_diffeomorph_softenedPiece c (div_pos (hεG c).2.1 hρ)
    refine ⟨_, hΦ.piece_map_spec c (Model.isCompact_model _) (g := e ∘ G c)
      (fun x => IsLocalDiffeomorphAt.comp (𝓡 4) M (hG c x) (e.isLocalDiffeomorph _))
      (fun x hx y hy exy => hGi c hx hy (e.injective exy)) ?_⟩
    rw [image_comp, hGs c, WallTriple.softPiece, heq c (ε c) (hεG c).2, he]
  · obtain ⟨f, U, h1, h2, h3, h4, h5, h6, h7⟩ := hface c
    exact ⟨f, U, h1, h2, h3, h4, h5, h6, h7.trans h.iInter_piece.symm⟩

/-- **Trisections from straight walls**: straight regular walls whose faces are handlebodies and
whose pieces, softened at arbitrarily small scales, are models give a trisection. -/
theorem isTrisection (hW : W.IsStraight) {g : ℕ} {k : Fin 3 → ℕ}
    (hface : ∀ c : Fin 3, ∃ (f : EuclideanSpace ℝ (Fin 3) → M)
      (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U ∧ Manifold3.smoothHandlebody g ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 4) ∞ f U ∧
        (∀ x ∈ Manifold3.smoothHandlebody g, Function.Injective (mfderiv (𝓡 3) (𝓡 4) f x)) ∧
        InjOn f (Manifold3.smoothHandlebody g) ∧
        f '' Manifold3.smoothHandlebody g = W.piece (c + 2) ∩ W.piece c ∧
        f '' frontier (Manifold3.smoothHandlebody g) = W.surface)
    (hpiece : ∀ c, ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ G : EuclideanSpace ℝ (Fin 4) → M,
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ G (Trisection.model (k c)) ∧
        InjOn G (Trisection.model (k c)) ∧ G '' Trisection.model (k c) = W.softPiece c ε) :
    IsTrisection g k W.piece := by
  obtain ⟨k', hk', hT⟩ := h.exists_isTrisection hlast hW (K := fun c => {k c}) hface
    fun c => (hpiece c).mono fun ε ⟨G, hG⟩ => ⟨k c, rfl, G, hG⟩
  rwa [show k' = k from funext hk'] at hT

end WallTriple.IsRegular

end HandleCalculus.Trisect

end
