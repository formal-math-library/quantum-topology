/-
The complement of deep cusps is reached from the slabs below them.
-/
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.Endgame.Cusps
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Mathlib.Analysis.Convex.Topology

/-!
# Below the deep cusps

In a complete structure with horoballs of height one that meet only trivially, a path from a
point outside the closed cusps above a height `h + 2` to such a cusp enters the slab between `h`
and `h + 2`.  So a set that contains every preconnected set through a point of a slab that misses
these cusps contains everything outside them.

## Main results

* `Hyperbolic.CompleteStructure.compl_deep_subset`: this criterion.
-/

noncomputable section

open Set Topology
open scoped MatrixGroups unitInterval

namespace Hyperbolic

open UpperHalfSpace

/-- The point of hyperbolic space with given coordinates, the height raised to at least one. -/
def raisedPoint (x : ℂ × ℝ) : UpperHalfSpace :=
  UpperHalfSpace.mk x.1 (max x.2 1) (one_pos.trans_le (le_max_right _ _))

theorem continuous_raisedPoint : Continuous raisedPoint :=
  isOpenEmbedding_coords.isInducing.continuous_iff.2
    (continuous_fst.prodMk (continuous_snd.max continuous_const))

theorem raisedPoint_z (x : ℂ × ℝ) : (raisedPoint x).z = x.1 := rfl

theorem raisedPoint_t (x : ℂ × ℝ) : (raisedPoint x).t = max x.2 1 := rfl

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The projection is open. -/
theorem isOpenMap_proj_covering : IsOpenMap S.proj :=
  S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.isOpenMap

include S in
/-- A space with a complete structure is path connected, as the image of a convex set. -/
theorem pathConnectedSpace_of_convex : PathConnectedSpace X := by
  have hc : Convex ℝ {q : ℂ × ℝ | 0 < q.2} :=
    convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0
  have : PathConnectedSpace {q : ℂ × ℝ // 0 < q.2} :=
    isPathConnected_iff_pathConnectedSpace.1 (hc.isPathConnected ⟨((0 : ℂ), (1 : ℝ)), by simp⟩)
  have : PathConnectedSpace UpperHalfSpace :=
    homeomorphSubtype.symm.surjective.pathConnectedSpace homeomorphSubtype.symm.continuous
  exact S.proj_isQuotientCoveringMap.surjective.pathConnectedSpace
    S.proj_isQuotientCoveringMap.continuous

variable {n : ℕ} (P : Fin n → SL(2, ℂ))

/-- The closed cusps above the height `h + 2`. -/
def deepPart (h : ℝ) : Set X := ⋃ j, S.proj '' ((fun p => P j • p) '' {p | h + 2 ≤ p.t})

variable {P} (hmeet : ∀ i j, ∀ γ ∈ S.Γ, ∀ p q : UpperHalfSpace, 1 < p.t → 1 < q.t →
  γ (P i • p) = P j • q → i = j ∧ ∀ x : UpperHalfSpace, ((P i)⁻¹ • γ (P i • x)).t = x.t)

include hmeet in
/-- A point of height between one and `h + 2` is not in a closed cusp above `h + 2`. -/
theorem proj_notMem_deepPart {h : ℝ} (hh : 1 ≤ h) {j : Fin n} {p : UpperHalfSpace} (hp : 1 < p.t)
    (hp' : p.t < h + 2) : S.proj (P j • p) ∉ S.deepPart P h := by
  intro hD
  obtain ⟨i, _, ⟨q, hq, rfl⟩, hqp⟩ := mem_iUnion.1 hD
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hqp
  have hq' : h + 2 ≤ q.t := hq
  obtain ⟨rfl, hinv⟩ := hmeet i j γ hγ q p (by linarith) hp hγp
  have h1 := hinv q
  rw [hγp, inv_smul_smul] at h1
  linarith

include hmeet in
/-- **Outside the deep cusps.** A set is everything outside the closed cusps above `h + 2` once it
contains each preconnected set that misses them and passes through one point `w j` of a slab. -/
theorem compl_deep_subset {h : ℝ} (hh : 1 ≤ h) (i₀ : Fin n) {R : Set X} (w : Fin n → UpperHalfSpace)
    (hw : ∀ j, h < (w j).t ∧ (w j).t < h + 2)
    (hR : ∀ j O, IsPreconnected O → Disjoint (S.deepPart P h) O → S.proj (P j • w j) ∈ O → O ⊆ R) :
    (S.deepPart P h)ᶜ ⊆ R := by
  intro x hx
  set D := S.deepPart P h
  have hD : IsClosed D := isClosed_iUnion_of_finite fun j =>
    S.isClosed_proj_image_high (P j) one_pos (by linarith) fun γ hγ p q hp hq hpq =>
      (hmeet j j γ hγ p q hp hq hpq).2
  have := S.pathConnectedSpace_of_convex
  obtain ⟨c⟩ := PathConnectedSpace.joined x (S.proj (P i₀ • w i₀))
  by_cases hne : ({t : I | c t ∈ D}).Nonempty
  swap
  · refine hR i₀ (range c) (isPreconnected_range c.continuous) ?_ ⟨1, c.target⟩ ⟨0, c.source⟩
    rw [Set.disjoint_left]
    rintro _ hy ⟨t, rfl⟩
    exact hne ⟨t, hy⟩
  obtain ⟨t₀, ht₀, hmin⟩ :=
    ((hD.preimage c.continuous).isCompact).exists_isLeast hne
  obtain ⟨j, _, ⟨y, hy, rfl⟩, hyt⟩ := mem_iUnion.1 ht₀
  -- just before, the path is in the slab of this cusp
  have hy' : h + 2 ≤ y.t := hy
  have ht : IsOpen {p : UpperHalfSpace | h < p.t} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_coords)
  have hV : c ⁻¹' (S.proj '' ((fun p => P j • p) '' {p | h < p.t})) ∈ 𝓝 t₀ :=
    ((S.isOpenMap_proj_covering _ ((moebius (P j)).toHomeomorph.isOpenMap _ ht)).preimage
      c.continuous).mem_nhds ⟨_, ⟨y, show h < y.t by linarith, rfl⟩, hyt⟩
  have h0 : (0 : I) < t₀ := lt_of_le_of_ne t₀.2.1 fun h0 => hx (by rw [← c.source, h0]; exact ht₀)
  obtain ⟨t, htV, htlt⟩ := mem_closure_iff_nhds.1 (show t₀ ∈ closure (Iio t₀) by
    rw [closure_Iio' (a := t₀) ⟨0, h0⟩]; exact mem_Iic.2 le_rfl) _ hV
  obtain ⟨_, ⟨y', hy'h, rfl⟩, hy't⟩ := htV
  have hy'h' : h < y'.t := hy'h
  have hlt : y'.t < h + 2 := by
    by_contra hge
    exact absurd (hmin (show c t ∈ D from mem_iUnion.2 ⟨j, _, ⟨y', not_lt.1 hge, rfl⟩, hy't⟩))
      (not_le.2 htlt)
  set slab := (fun z => S.proj (P j • raisedPoint z)) '' ((univ : Set ℂ) ×ˢ Ioo h (h + 2))
  have hslab : ∀ p : UpperHalfSpace, h < p.t → p.t < h + 2 → S.proj (P j • p) ∈ slab :=
    fun p h1 h2 => ⟨(p.z, p.t), ⟨mem_univ _, h1, h2⟩,
      congrArg (fun q => S.proj (P j • q)) (UpperHalfSpace.ext rfl (max_eq_left (by linarith)))⟩
  have hOc : IsPreconnected (c '' Icc 0 t ∪ slab) :=
    (isPreconnected_Icc.image c c.continuous.continuousOn).union (c t)
      (mem_image_of_mem _ ⟨t.2.1, le_rfl⟩) (hy't ▸ hslab y' hy'h' hlt)
      (((convex_univ.prod (convex_Ioo h (h + 2))).isPreconnected).image _
        ((S.proj_isQuotientCoveringMap.continuous.comp
          ((moebius (P j)).continuous.comp continuous_raisedPoint)).continuousOn))
  have hdisj : Disjoint D (c '' Icc 0 t ∪ slab) := by
    rw [Set.disjoint_left]
    rintro z hz (⟨s, hs, rfl⟩ | ⟨q, ⟨-, hq1, hq2⟩, rfl⟩)
    · exact absurd (hmin (show c s ∈ D from hz)) (not_le.2 (hs.2.trans_lt htlt))
    · have hmax : max q.2 1 = q.2 := max_eq_left (by linarith)
      exact S.proj_notMem_deepPart hmeet hh (by rw [raisedPoint_t, hmax]; linarith)
        (by rw [raisedPoint_t, hmax]; exact hq2) hz
  exact hR j _ hOc hdisj (Or.inr (hslab _ (hw j).1 (hw j).2))
    (Or.inl ⟨0, ⟨le_rfl, t.2.1⟩, c.source⟩)

end CompleteStructure

end Hyperbolic

end
