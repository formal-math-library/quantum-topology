import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Linking
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Numbering
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.TrivialSurgery
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Presentations of plumbed knots

Every tree has a chained link of unknots, grown from one vertex by meridians in the order of the
distance from it.  With the weights as framings and a surgery along all components but one it
presents the plumbed knot of the weighted tree at any vertex.

## Main results

* `FurtherTheory.exists_isChainedLink`: the chained link of a tree.
* `FurtherTheory.exists_isKnotPresentation`: the knot of a vertex of a weighted tree.
* `FurtherTheory.isKnotPresentation_id`: the unknot, from a single vertex.
-/

open Metric Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- For every choice of earlier parents there is a link, grown from a great circle, in which each
later component is the meridian of its parent. -/
theorem exists_isMeridianTree {par : ℕ → ℕ} (hpar : ∀ i, i ≠ 0 → par i < i) : ∀ n : ℕ,
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1),
      Plumbing.IsMeridianTree L par ∧ ∀ t, L 0 t = SphereTube.greatCircle 0 t
  | 0 => ⟨SphereTube.greatCircle, fun i hi => absurd (by omega) hi, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨L, hL, h0⟩ := exists_isMeridianTree hpar n
    obtain ⟨T, hT, -⟩ := Tube.exists_preservesOrientation_sphereLinkingNumber_eq L 0
    have hlt := hpar (n + 1) (Nat.succ_ne_zero n)
    refine ⟨T.withMeridianLink ⟨par (n + 1), hlt⟩, fun i hi => ?_,
      fun t => (T.withMeridianLink_castSucc _ 0 t).trans (h0 t)⟩
    induction i using Fin.lastCases with
    | last =>
      exact ⟨hlt, T.copy _ fun a t => T.withMeridianLink_castSucc _ a t, hT,
        fun t => T.withMeridianLink_last _ t⟩
    | cast a =>
      obtain ⟨hp, U, hU, hLa⟩ := hL a hi
      exact ⟨hp, U.copy _ fun c t => T.withMeridianLink_castSucc _ ⟨c.val, by omega⟩ t, hU,
        fun t => (T.withMeridianLink_castSucc _ a t).trans (hLa t)⟩

/-- **The chained link of a tree.**  Every tree has a chained link of unknots, with linking number
`1` for every edge and `0` for all other pairs of vertices. -/
theorem exists_isChainedLink {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.IsTree) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n, Plumbing.IsChainedLink G L ∧
      ∀ i k, i ≠ k → L.sphereLinkingNumber i k = if G.Adj i k then 1 else 0 := by
  obtain ⟨x₀⟩ := hG.connected.nonempty
  obtain _ | n := n
  · exact x₀.elim0
  -- the vertices in the order of their distance from the first one
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort fun v => G.dist 0 v
  have hσ : Monotone fun i => G.dist 0 (σ i) := Tuple.monotone_sort fun v => G.dist 0 v
  have hσ0 : σ 0 = 0 := by
    have h := hσ (Fin.zero_le (σ.symm 0))
    simp only [Equiv.apply_symm_apply, SimpleGraph.dist_self, Nat.le_zero] at h
    exact (hG.connected.dist_eq_zero_iff.1 h).symm
  have hnear : ∀ v : Fin (n + 1), v ≠ 0 → ∃ w, G.Adj v w ∧ G.dist 0 w < G.dist 0 v := by
    intro v hv
    obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist v 0
    cases p with
    | nil => exact absurd rfl hv
    | cons h p =>
      refine ⟨_, h, ?_⟩
      rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := 0) (v := v), ← hp,
        SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_of_le (SimpleGraph.dist_le p)
  have hex : ∀ i : Fin (n + 1), i ≠ 0 → ∃ j : Fin (n + 1), j < i ∧ G.Adj (σ j) (σ i) := by
    intro i hi
    obtain ⟨w, hw, hd⟩ := hnear (σ i) fun e => hi (σ.injective (e.trans hσ0.symm))
    refine ⟨σ.symm w, lt_of_not_ge fun hle => ?_, ?_⟩
    · have h1 := hσ hle
      simp only [Equiv.apply_symm_apply] at h1
      exact absurd h1 (not_le.2 hd)
    · rw [Equiv.apply_symm_apply]
      exact hw.symm
  choose! p hlt hadj using hex
  let par : ℕ → ℕ := fun i => if h : i < n + 1 then (p ⟨i, h⟩).val else 0
  have hpar : ∀ i : Fin (n + 1), par i = p i := fun i => dif_pos i.isLt
  obtain ⟨L, hL, h0⟩ := exists_isMeridianTree (par := par) (fun i hi => by
    by_cases h : i < n + 1
    · rw [hpar ⟨i, h⟩]
      exact hlt ⟨i, h⟩ fun e => hi (congrArg Fin.val e)
    · simp only [par, dif_neg h]
      omega) n
  have hchain : Plumbing.IsChainedLink G (L.reindex σ.symm) :=
    hL.isChainedLink (Function.Embedding.refl _) strictMono_id
      (fun i _ => ⟨p i, (hpar i).symm⟩)
      (fun i hi t => by obtain rfl : i = 0 := Fin.ext hi; exact h0 t) σ
      (fun i t => by
        change L (σ.symm (σ i)) t = L i t
        rw [Equiv.symm_apply_apply]) hG fun i j hi hj => by
        have e : j = p i := Fin.ext (hj.trans (hpar i))
        rw [e]
        exact hadj i fun e => hi (congrArg Fin.val e)
  refine ⟨_, hchain, fun i k hik => ?_⟩
  obtain ⟨ε, hε, h⟩ := exists_signs_of_isChainedLink hchain
  have hnn : 0 ≤ (L.reindex σ.symm).sphereLinkingNumber i k := by
    rw [Link.sphereLinkingNumber_reindex]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_iff.2 (σ.symm.injective.ne hik)) with hl | hl
    · rw [hL.sphereLinkingNumber_eq hl]
      split_ifs <;> simp
    · rw [Link.sphereLinkingNumber_symm, hL.sphereLinkingNumber_eq hl]
      split_ifs <;> simp
  have h1 := h i k hik
  split_ifs at h1 ⊢ with hadj
  · have hsq : (L.reindex σ.symm).sphereLinkingNumber i k *
        (L.reindex σ.symm).sphereLinkingNumber i k = 1 := by
      rw [h1, mul_one]
      linear_combination (ε k * ε k) * hε i + hε k
    nlinarith
  · rw [h1, mul_zero]

/-- **Every plumbing tree presents a knot at every vertex**, in a closed oriented manifold. -/
theorem exists_isKnotPresentation {s : ℕ} {Γ : Plumbing.Graph (s + 1)} (hΓ : Γ.graph.IsTree)
    (v₀ : Fin (s + 1)) :
    ∃ (N : BordismB.ClosedOrientedManifold 3)
      (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)) (T : Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier),
      Γ.IsKnotPresentation v₀ T N.orientation φ := by
  classical
  obtain ⟨L, hL, hlk⟩ := exists_isChainedLink hΓ
  obtain ⟨T, hT, hf⟩ := Tube.exists_preservesOrientation_sphereLinkingNumber_eq L Γ.weight
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := Manifold.sphereOrientation 3 }
    (T.sublink (Fin.succAboveEmb v₀)) (fun i => hT _) (p := 0) (q := 1)
    fun _ => isCoprime_zero_left.2 isUnit_one
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  refine ⟨N, L, T, φ, ⟨hL, hf⟩, hT, ?_, hφ⟩
  ext i j
  simp only [Link.linkingMatrix, Plumbing.Graph.linkingMatrix, Matrix.of_apply,
    Plumbing.Graph.deleteVertex, Function.comp_apply, SimpleGraph.comap_adj,
    Link.sphereLinkingNumber_sublink, Fin.succAboveEmb_apply]
  split_ifs with h h'
  · rfl
  · rw [hlk _ _ ((Fin.succAbove_right_injective (p := v₀)).ne h), if_pos h']
  · rw [hlk _ _ ((Fin.succAbove_right_injective (p := v₀)).ne h), if_neg h']

/-- **The point.**  An unknot of the 3-sphere with a tube of framing `p` is presented by the point
of weight `p`: there is no surgery. -/
theorem isKnotPresentation_id {Γ : Plumbing.Graph 1}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB unknot.toSphere) {T : Tube K}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hf : (T.corePair 0).sphereLinkingNumber 0 1 = Γ.weight 0) :
    Γ.IsKnotPresentation 0 T (Manifold.sphereOrientation 3) id := by
  have hL : Plumbing.IsChainedLink Γ.graph K :=
    ⟨SimpleGraph.IsTree.of_subsingleton, K, 1, Link.IsotopicB.refl K, fun i =>
      ⟨fun _ => (Link.IsotopicB.of_eq (Link.ext fun k t => by
        rw [Subsingleton.elim k i]
        rfl)).trans hK, fun hi => absurd (by omega) hi⟩⟩
  refine ⟨⟨hL, fun i => ?_⟩, hT, Subsingleton.elim _ _, ?_⟩
  · rw [Fin.fin_one_eq_zero i, hf]
  · have h := Manifold3.isSurgeryMap_id_one_zero (Manifold.sphereOrientation 3)
      (T.sublink (Fin.succAboveEmb 0)) fun i => hT _
    convert h using 1

end FurtherTheory

end
