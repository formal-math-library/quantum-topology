/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thickening

/-!
# The sides of slits

Two thickenings of the same slits have exteriors that are the manifold cut open along the slits.  A
map between them over the manifold carries the sides of slits to sides of slits.

## Main definitions

* `FieldTheoryResults.CutOpen.Thickening.side`: the side of a slit in a block.

## Main results

* `FieldTheoryResults.CutOpen.Thickening.exists_approach`: the side is approached from its block.
* `FieldTheoryResults.CutOpen.Thickening.apply_side`: maps over the manifold carry sides to sides.
-/

open Set Filter Topology
open FieldTheoryResults.SurgeryHQFT (box)

noncomputable section

namespace FieldTheoryResults.CutOpen

/-- The coordinates along and across a slit. -/
abbrev Slit : Type :=
  ↥(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The inner points of a slit. -/
def Slit.inner : Set Slit :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1}

theorem Slit.image_inner : Subtype.val '' Slit.inner = Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  refine (Subtype.image_preimage_val _ _).trans
    (inter_eq_right.2 (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

theorem Slit.isPreconnected_inner : IsPreconnected Slit.inner := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_inner]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

theorem Slit.dense_inner : Dense Slit.inner := fun p => by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_inner, closure_prod_eq,
    closure_Ioo zero_ne_one, closure_Ioo (by norm_num)]
  exact p.2

/-- The edge is off the slit, except at the ends. -/
theorem edge_fst_ne_zero {ζ : ℝ} (h : ζ ∈ Ioo (-1 : ℝ) 1) : (edge ζ).1 ≠ 0 := by
  rcases edge_cases ζ with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro h₀ <;> simp only at h₀ <;>
    linarith [h.1, h.2]

namespace Thickening

variable {W ι ι' : Type*} [TopologicalSpace W] {T : Thickening W ι} {T' : Thickening W ι'}

variable (T) in
/-- **The side of a slit** in a block. -/
def side (a : ι) (p : Slit) : T.exterior :=
  ⟨T.block a (p.1.1, edge p.1.2), edge_notMem_interior a p.2.1 p.2.2⟩

variable (T) in
theorem continuous_side (a : ι) : Continuous (T.side a) := by
  refine Continuous.subtype_mk ((T.continuousOn a).comp_continuous
    (f := fun p : Slit => (p.1.1, edge p.1.2)) ?_ fun p => edge_mem_box p.2.1 p.2.2) _
  unfold edge
  fun_prop

variable [Finite ι] [T2Space W] [CompactSpace W]

theorem close_side (a : ι) (p : Slit) : T.close (T.side a p) = T.block a (p.1.1, 0, p.1.2) :=
  close_edge _ a p.2.1 p.2.2 rfl

/-- **The middle of a side is approached from its block.** -/
theorem exists_approach (a : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∃ e : ℝ → T.exterior,
    Tendsto e (𝓝[>] 0) (𝓝 (T.side a ⟨(s, 0), hs, by norm_num⟩)) ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, T.close (e u) = T.block a (s, u, 0) := by
  set x := T.side a ⟨(s, 0), hs, by norm_num⟩
  have h₀ : edge 0 = (1, 0) := by
    rw [edge_of_le (by norm_num), mul_zero]
  refine ⟨fun u => T.push (u / 2, x), ?_, fun u hu => ?_⟩
  · have h : Continuous fun u : ℝ => T.push (u / 2, x) := continuous_push.comp (by fun_prop)
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_div, push_zero] at this
  · have hu' : u / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h : T.push (u / 2, x) = ⟨T.pos a s 0 (u / 2), pos_notMem a hs (by norm_num) hu'.1⟩ := by
      refine Subtype.ext ?_
      simp only [push, max_eq_left hu'.1, pos_of_nonneg hu'.1]
      rfl
    change T.close (T.push (u / 2, x)) = _
    rw [h, close_pos a hs (by norm_num) hu', h₀, pos_of_nonpos (by simp [lower]; linarith [hu.2])]
    congr 2
    rw [chord, h₀, lower]
    ext
    · simp only
      ring
    · simp

variable [Finite ι']

/-- A homeomorphism over the manifold carries a point of a side to a point of a side, if of the
blocks around the slit only the first one meets the line to this point in the second block. -/
theorem apply_side_of_eventually {Θ : T.exterior ≃ₜ T'.exterior}
    (hΘ : ∀ x, T'.close (Θ x) = T.close x) {a : ι} {b : ι'} {p : Slit} (hp : |p.1.2| < 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : T.block a (p.1.1, 0, p.1.2) = T'.block b (s, 0, 0))
    (hb : ∀ᶠ u in 𝓝[>] 0, ∀ c, ∀ q : Slit, T.block c (q.1.1, 0, q.1.2) =
      T.block a (p.1.1, 0, p.1.2) → T'.block b (s, u, 0) ∈ T.block c '' box → c = a) :
    Θ (T.side a p) = T'.side b ⟨(s, 0), hs, by norm_num⟩ := by
  obtain ⟨y, hy, hy'⟩ := exists_approach (T := T') b hs
  obtain ⟨x, hx⟩ := Θ.surjective (T'.side b ⟨(s, 0), hs, by norm_num⟩)
  rw [← hx] at hy ⊢
  have hm : (p.1.1, 0, p.1.2) ∈ box := ⟨p.2.1, by norm_num, p.2.2⟩
  have hcx : T.close x = T.block a (p.1.1, 0, p.1.2) := by rw [← hΘ, hx, close_side, h]
  have hbody : (x : W) ∈ T.body := (close_mem_slits_iff x).1 (hcx ▸
    mem_iUnion.2 ⟨a, mem_image_of_mem _ ⟨p.2.1, rfl, p.2.2⟩⟩)
  have hslits : (x : W) ∉ T.slits := fun h => x.2 (by
    rw [← press_of_mem_slits h 1]
    exact hcx ▸ (T.mem_interior_iff hm).2 ⟨one_pos, hp⟩)
  have ht := ((Θ.symm.continuous.tendsto _).comp hy).eventually (by
    rw [Θ.symm_apply_apply]
    exact eventually_close hbody hslits)
  obtain ⟨u, ⟨⟨c, ⟨z, hz, e⟩, hc⟩, hu⟩, hb⟩ := ((ht.and (Ioc_mem_nhdsGT one_pos)).and hb).exists
  obtain ⟨ζ, hζ, e'⟩ := exists_edge_eq hz.2 (by
    by_contra! h
    exact x.2 (e ▸ (T.mem_interior_iff hz).2
      ⟨lt_of_le_of_ne hz.2.1.2 h.1, lt_of_le_of_ne (abs_le.2 hz.2.2) h.2⟩))
  have hx' : (x : W) = T.block c (z.1, edge ζ) := by rw [e', e]
  have hcx' := (close_edge x c hz.1 hζ hx').symm.trans hcx
  obtain rfl := hb c ⟨(z.1, ζ), hz.1, hζ⟩ hcx' (by
    rwa [← hy' u hu, ← Θ.apply_symm_apply (y u), hΘ])
  have := T.injOn c (x₁ := (z.1, 0, ζ)) ⟨hz.1, by norm_num, hζ⟩ hm hcx'
  simp only [Prod.mk.injEq] at this
  exact congrArg Θ (Subtype.ext (by rw [hx', this.1, this.2.2]; rfl))

/-- **Maps over the manifold carry sides to sides**, if they do so at one inner point and the inner
points of the second side are in no other block. -/
theorem apply_side (θ : C(T.exterior, T'.exterior)) (hθ : ∀ x, T'.close (θ x) = T.close x) {a : ι}
    {b : ι'} (α β : C(Slit, Slit)) (h : ∀ p, T.block a ((α p).1.1, 0, (α p).1.2) =
      T'.block b ((β p).1.1, 0, (β p).1.2))
    (hb : ∀ p ∈ Slit.inner, ∀ b', (T'.side b (β p) : W) ∈ T'.block b' '' box → b' = b) {p₀ : Slit}
    (hp₀ : p₀ ∈ Slit.inner) (h₀ : θ (T.side a (α p₀)) = T'.side b (β p₀)) (p : Slit) :
    θ (T.side a (α p)) = T'.side b (β p) := by
  have hA : IsClosed {p | θ (T.side a (α p)) = T'.side b (β p)} :=
    isClosed_eq (θ.continuous.comp ((T.continuous_side a).comp α.continuous))
      ((T'.continuous_side b).comp β.continuous)
  have hC : IsClosed {p | ∃ b' ≠ b, (θ (T.side a (α p)) : W) ∈ T'.block b' '' box} := by
    have : {p | ∃ b' ≠ b, (θ (T.side a (α p)) : W) ∈ T'.block b' '' box} =
        ⋃ b' ∈ {b' | b' ≠ b}, {p | (θ (T.side a (α p)) : W) ∈ T'.block b' '' box} := by
      ext
      simp
    rw [this]
    exact (toFinite _).isClosed_biUnion fun b' _ =>
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
        (T'.continuousOn b')).isClosed.preimage (continuous_subtype_val.comp
          (θ.continuous.comp ((T.continuous_side a).comp α.continuous)))
  have hcov : ∀ p, θ (T.side a (α p)) = T'.side b (β p) ∨
      ∃ b' ≠ b, (θ (T.side a (α p)) : W) ∈ T'.block b' '' box := by
    intro p
    have hx : T'.close (θ (T.side a (α p))) = T'.block b ((β p).1.1, 0, (β p).1.2) := by
      rw [hθ, close_side, h]
    have hbody : (θ (T.side a (α p)) : W) ∈ T'.body := (close_mem_slits_iff _).1 (by
      rw [hx]
      exact mem_iUnion.2 ⟨b, mem_image_of_mem _ ⟨(β p).2.1, rfl, (β p).2.2⟩⟩)
    obtain ⟨b', s, hs, ζ, hζ, e⟩ := exists_eq_edge _ hbody
    by_cases hb' : b' = b
    · subst hb'
      rw [close_edge _ b' hs hζ e] at hx
      have := T'.injOn b' (x₁ := (s, 0, ζ)) (x₂ := ((β p).1.1, 0, (β p).1.2)) ⟨hs, by norm_num, hζ⟩
        ⟨(β p).2.1, by norm_num, (β p).2.2⟩ hx
      simp only [Prod.mk.injEq] at this
      exact Or.inl (Subtype.ext (by rw [e, this.1, this.2.2]; rfl))
    · exact Or.inr ⟨b', hb', e ▸ mem_image_of_mem _ (edge_mem_box hs hζ)⟩
  suffices H : Slit.inner ⊆ {p | θ (T.side a (α p)) = T'.side b (β p)} from
    closure_minimal H hA (Slit.dense_inner p)
  by_contra hn
  obtain ⟨p₁, hp₁, h₁⟩ := not_subset.1 hn
  obtain ⟨p, hp, h₂, b', hb', h₃⟩ := isPreconnected_closed_iff.1 Slit.isPreconnected_inner _ _ hA hC
    (fun p _ => hcov p) ⟨p₀, hp₀, h₀⟩ ⟨p₁, hp₁, (hcov p₁).resolve_left h₁⟩
  rw [show θ (T.side a (α p)) = T'.side b (β p) from h₂] at h₃
  exact hb' (hb p hp b' h₃)

end Thickening

end FieldTheoryResults.CutOpen

end
