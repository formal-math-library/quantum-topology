/-
Copies of a neck in the cylinders over other slices.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TwoNecks

/-!
# Copies of a neck

A part of the slice `N₀` also lies in the slice `N`.  A neck in the cylinder over this part is then
a neck in the cylinder over `N`, and everything inside it is the same.

## Main definitions

* `FurtherProofs.SkeinTriangle.IsCopy N₀ N κ W K`: the slice `N` contains a copy of `K`.
* `FurtherProofs.SkeinTriangle.copyLevel κ f`: the time on the copy of a neck.

## Main results

* `FurtherProofs.SkeinTriangle.IsInnerNeck.copy`: the copy of a neck.
* `FurtherProofs.Orbifold.Bordism.IsInside.copy`: the inside.
* `FurtherProofs.Orbifold.Bordism.IsPants.copy`: the inside of a longer neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs

open Orbifold OrbifoldSpace SliceType

namespace SkeinTriangle

/-- The slice `N` contains a copy of the set `K` in the slice `N₀`, by the map `κ` near `K`, with
the identifications `W` of the fibres. -/
structure IsCopy (N₀ N : FloerSlice) (κ : OpenPartialHomeomorph N₀.Space N.Space)
    (W : N₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (K : Set N₀.Space) : Prop where
  isPositive : N₀.frame.IsPositive N.frame κ
  map_mul (x : N₀.Space) (p q : ℍ[ℝ]) : W x (p * q) = W x p * W x q
  isCovered : N₀.bundle.IsCovered N.bundle.toMetricBundle κ W
  subset : K ⊆ κ.source

variable {N₀ N J : FloerSlice} {κ : OpenPartialHomeomorph N₀.Space N.Space}
  {W : N₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N₀.Space}

/-- The cylinder over the copy. -/
theorem IsCopy.cylinder (h : IsCopy N₀ N κ W K) :
    N₀.frame.cylinder.IsPositive N.frame.cylinder ((OpenPartialHomeomorph.refl ℝ).prod κ) ∧
      N₀.bundle.cylinder.IsCovered N.bundle.cylinder.toMetricBundle
        ((OpenPartialHomeomorph.refl ℝ).prod κ) fun x => W x.2 :=
  ⟨h.isPositive.prod contDiffOn_id contDiffOn_id fun t _ =>
    (one_pos : (0 : ℝ) < 1).trans_eq (deriv_id t).symm,
    h.isCovered.prod contDiffOn_id contDiffOn_id⟩

open scoped Classical in
/-- The function `f` on the cylinder over the copy, cut off at the height one. -/
def copyLevel (κ : OpenPartialHomeomorph N₀.Space N.Space) (f : ℝ × N₀.Space → ℝ)
    (x : ℝ × N.Space) : ℝ :=
  if x.2 ∈ κ.target then min (f (x.1, κ.symm x.2)) 1 else 1

variable {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N₀.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × N₀.Space → ℝ} {β δ : ℝ}

theorem copyLevel_apply {z : N₀.Space} (hz : z ∈ κ.source) (t : ℝ) :
    copyLevel κ f (t, κ z) = min (f (t, z)) 1 := by
  rw [copyLevel, if_pos (κ.map_source hz), κ.left_inv hz]

theorem exists_of_copyLevel_lt {x : ℝ × N.Space} (hx : copyLevel κ f x < 1) :
    ∃ z ∈ κ.source, κ z = x.2 ∧ f (x.1, z) = copyLevel κ f x := by
  rw [copyLevel] at hx ⊢
  split_ifs at hx ⊢ with h
  · exact ⟨_, κ.map_target h, κ.right_inv h, (min_eq_left ((min_lt_iff.1 hx).resolve_right
      (lt_irrefl _)).le).symm⟩
  · exact (lt_irrefl _ hx).elim

theorem continuous_copyLevel (hK : IsCompact K) (hκ : K ⊆ κ.source) (hf : Continuous f)
    (h : ∀ t, ∀ z ∉ K, 1 ≤ f (t, z)) : Continuous (copyLevel κ f) := by
  have h1 : IsClosed (κ '' K) := (hK.image_of_continuousOn (κ.continuousOn.mono hκ)).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.2 ∈ κ.target
  · have h2 : ContinuousAt (fun x : ℝ × N.Space => min (f (x.1, κ.symm x.2)) 1) x := by
      have h3 : ContinuousAt (fun x : ℝ × N.Space => (x.1, κ.symm x.2)) x :=
        continuousAt_fst.prodMk ((κ.continuousAt_symm hx).comp continuousAt_snd)
      exact Tendsto.min (hf.continuousAt.comp h3) tendsto_const_nhds
    refine h2.congr ?_
    filter_upwards [continuousAt_snd (κ.open_target.mem_nhds hx)] with y hy
    exact (if_pos hy).symm
  · refine continuousAt_const.congr (f := fun _ => 1) ?_
    have hx : x.2 ∉ κ '' K := fun ⟨z, hz, h2⟩ => hx (h2 ▸ κ.map_source (hκ hz))
    filter_upwards [continuousAt_snd (h1.isOpen_compl.mem_nhds hx)] with y hy
    rw [copyLevel]
    split_ifs with h2
    · exact (min_eq_right (h _ _ fun h3 => hy ⟨_, h3, κ.right_inv h2⟩)).symm
    · rfl

namespace IsInnerNeck

private theorem snd_mem (h : IsInnerNeck N₀ J c n f β δ) (hK : ∀ t, ∀ z ∉ K, 1 ≤ f (t, z)) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) (y : J.Space) : (c (t, y)).2 ∈ K := by
  by_contra h1
  have h2 := hK (c (t, y)).1 _ h1
  rw [Prod.mk.eta, h.apply_neck _ _ ht] at h2
  exact h2.not_gt ht.2

/-- **The copy of a neck.** -/
theorem copy (h : IsInnerNeck N₀ J c n f β δ) (hK : IsCompact K) (hκ : IsCopy N₀ N κ W K)
    (hf : ∀ t, ∀ z ∉ K, 1 ≤ f (t, z)) :
    IsInnerNeck N J (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ))
      (fun p => (n p).trans (W (c p).2)) (copyLevel κ f) β δ where
  pos := h.pos
  le := h.le
  isMark := h.isMark.trans hκ.cylinder.1 (fun x => hκ.map_mul x.2) hκ.cylinder.2
  source_eq := by
    rw [OpenPartialHomeomorph.trans_source, inter_eq_left.2, h.source_eq]
    exact fun p hp => ⟨trivial, hκ.subset (h.snd_mem hf (h.source_eq.le hp).1 p.2)⟩
  continuous := continuous_copyLevel hK hκ.subset h.continuous hf
  apply_neck t y ht := by
    refine (copyLevel_apply (hκ.subset (h.snd_mem hf ht y)) (c (t, y)).1).trans ?_
    rw [Prod.mk.eta, h.apply_neck _ _ ht, min_eq_left ht.2.le]
  mem_target x hx := by
    obtain ⟨z, hz, h1, h2⟩ := exists_of_copyLevel_lt hx.2
    have h3 := h.mem_target (x.1, z) (h2 ▸ hx)
    refine ⟨⟨trivial, h1 ▸ κ.map_source hz⟩, ?_⟩
    show (x.1, κ.symm x.2) ∈ c.target
    rwa [← h1, κ.left_inv hz]
  abs_fst_lt x hx := by
    obtain ⟨z, -, -, h2⟩ := exists_of_copyLevel_lt hx
    exact h.abs_fst_lt (x.1, z) (h2 ▸ hx)
  lt_of_abs_le s t z hz hs := by
    obtain ⟨w, hw, h1, h2⟩ := exists_of_copyLevel_lt (hz.trans_lt one_pos)
    obtain rfl : κ w = z := h1
    rw [copyLevel_apply hw]
    exact (min_le_left _ _).trans_lt (h.lt_of_abs_le s t w (h2 ▸ hz) hs)

end IsInnerNeck

end SkeinTriangle

open SkeinTriangle

namespace Orbifold.Bordism

variable {N₀ N J : FloerSlice} {κ : OpenPartialHomeomorph N₀.Space N.Space}
  {W : N₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N₀.Space}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N₀.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × N₀.Space → ℝ} {β : ℝ}

/-- A part of the cylinder over the slice `N₀` also lies in the cylinder over `N`. -/
private theorem IsPart.copy {ι ι' : Type} {P : ι → FloerSlice} {P' : ι' → FloerSlice}
    {X : Bordism P P'} {U e e' m m' a S} (h : X.IsPart N₀.bundle.cylinder U e e' m m' a S)
    (hκ : IsCopy N₀ N κ W K) (hU : ∀ x ∈ U, x.2 ∈ κ.source) {V : Set (ℝ × N.Space)}
    (hV : ∀ x ∈ V, x.2 ∈ κ.target) (hUV : ∀ t, ∀ z ∈ κ.source, (t, z) ∈ U ↔ (t, κ z) ∈ V) :
    ∃ a S, X.IsPart N.bundle.cylinder V (fun i p => ((e i p).1, κ (e i p).2))
      (fun k p => ((e' k p).1, κ (e' k p).2)) (fun i p => (m i p).trans (W (e i p).2))
      (fun k p => (m' k p).trans (W (e' k p).2)) a S := by
  have h1 := h.trans hκ.cylinder.1 (fun x => hκ.map_mul x.2) hκ.cylinder.2
    fun x hx => ⟨trivial, hU x hx⟩
  have h2 : (OpenPartialHomeomorph.refl ℝ).prod κ '' U = V := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => (hUV _ _ (hU x hx)).1 hx) fun x hx =>
      ⟨(x.1, κ.symm x.2), (hUV _ _ (κ.map_target (hV x hx))).2 ?_, ?_⟩
    · rwa [κ.right_inv (hV x hx)]
    · exact Prod.ext rfl (κ.right_inv (hV x hx))
  exact ⟨_, _, h2 ▸ h1⟩

/-- **The inside of a neck** is the same in the cylinder over the other slice. -/
theorem IsInside.copy {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)}
    (hL : L.IsInside c n f) (hκ : IsCopy N₀ N κ W K) (hf : ∀ t, ∀ z ∉ K, 1 ≤ f (t, z)) :
    L.IsInside (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ))
      (fun p => (n p).trans (W (c p).2)) (copyLevel κ f) := by
  obtain ⟨a, S, hL⟩ := hL
  obtain ⟨a, S, h1⟩ := hL.copy hκ (V := {x | copyLevel κ f x < 0})
    (fun x hx => hκ.subset (by_contra fun h => (hf x.1 x.2 h).not_gt (lt_trans hx one_pos)))
    (fun x hx => by
      obtain ⟨z, hz, h1, -⟩ := exists_of_copyLevel_lt (lt_trans hx one_pos)
      exact h1 ▸ κ.map_source hz) fun t z hz => by
    rw [mem_ofPred_eq, mem_ofPred_eq, copyLevel_apply hz, min_lt_iff]
    exact (or_iff_left (by norm_num)).symm
  exact ⟨a, S, h1.of_eqOn (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ _ _ => rfl) (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl)⟩

/-- **The inside of a longer neck without two copies of a neck** is the same in the cylinder over
the other slice. -/
theorem IsPants.copy
    {P : Bordism (Sum.elim (fun _ : Unit ⊕ Unit => J) noSlice) (Sum.elim noSlice fun _ : Unit => J)}
    {g : ℝ ≃ₜ ℝ} (hP : P.IsPants c n f β g) (hκ : IsCopy N₀ N κ W K)
    (hf : ∀ t, ∀ z ∉ K, 1 ≤ f (t, z)) :
    P.IsPants (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ))
      (fun p => (n p).trans (W (c p).2)) (copyLevel κ f) β g := by
  obtain ⟨a, S, hP⟩ := hP
  obtain ⟨a, S, h1⟩ := hP.copy hκ (V := {x | -1 / 2 < twoNecks (copyLevel κ f) β x} ∩
      {x | copyLevel κ f (g.symm x.1, x.2) < 1 / 2})
    (fun x hx => hκ.subset (by_contra fun h => (hf _ x.2 h).not_gt (lt_trans hx.2 (by norm_num))))
    (fun x hx => by
      obtain ⟨z, hz, h1, -⟩ := exists_of_copyLevel_lt (lt_trans hx.2 (by norm_num))
      exact h1 ▸ κ.map_source hz) fun t z hz => by
    have h1 : (-1 / 2 : ℝ) < 1 := by norm_num
    simp only [mem_inter_iff, mem_ofPred_eq, twoNecks, copyLevel_apply hz, lt_min_iff, h1, and_true,
      min_lt_iff]
    exact and_congr Iff.rfl (or_iff_left (by norm_num)).symm
  exact ⟨a, S, h1.of_eqOn (Sum.rec (fun _ _ _ => rfl) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ _ _ => rfl) (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ _ _ _ => rfl)⟩

end Orbifold.Bordism

end FurtherProofs
