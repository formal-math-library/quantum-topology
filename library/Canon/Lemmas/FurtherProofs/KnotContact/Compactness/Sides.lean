/-
Symmetries between discs with two positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chains
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FixedInfinity
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SplitEdges

/-!
# The sides of discs with two positive ends

At a puncture with a second positive end the boundary of a disc changes from one part of the conical
Lagrangian to another one.  The edges of the cylinders at the ends are in the same parts, and a
Möbius transformation keeps the direction of the boundary, so it does not exchange the two positive
ends.

## Main results

* `KnotContact.Compactness.IsEndDisc.map_neg_one_mem`, `KnotContact.Compactness.IsEndDisc.map_mem`:
  the edges of the cylinders at the ends of a disc.
* `KnotContact.Compactness.HasSides.apply_eq_zero`: symmetries fix infinity.
-/

open Bornology Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {ι κ κ' : Type*} {𝒯 : Set Target} {L L₀ L₁ : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : Target} {b : κ → ℝ} {c : ι} {e : κ → ι} {u : ℂ → Phase}

/-- A point is in a cone if points of the cone are near its multiples. -/
theorem IsLagrangianCone.mem_of_tendsto_relDist (hL : IsLagrangianCone L) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → Phase} {y : Phase} (hy : y.2 ≠ 0) {r : α → ℝ} (hr : ∀ᶠ n in l, 0 < r n)
    (hx : ∀ᶠ n in l, x n ∈ L) (h : Tendsto (fun n => relDist (x n) (scaleFibre (r n) y)) l (𝓝 0)) :
    y ∈ L := by
  refine hL.mem_of_mem_closure _ (mem_closure_of_tendsto (f := fun n => scaleFibre (r n)⁻¹ (x n))
    (tendsto_of_relDist_right hy (h.congr' ?_)) ?_) hy
  · filter_upwards [hr] with n hn
    rw [← relDist_scaleFibre (inv_pos.2 hn), scaleFibre_scaleFibre, inv_mul_cancel₀ hn.ne']
    simp [scaleFibre]
  · filter_upwards [hr, hx] with n hn hx using hL.scale_mem _ hx _ (inv_pos.2 hn)

/-- The left edge of the cylinder at infinity is where the disc has its left edge. -/
theorem IsEndDisc.map_neg_one_mem (h : IsSetting 𝒯 L R V) (hw : IsEndDisc T L R V b c e u)
    (hL₀ : IsLagrangianCone L₀) (hu : ∀ᶠ s : ℝ in atBot, u s ∈ L₀) : V.map c (-1) ∈ L₀ := by
  obtain ⟨r, hr, H⟩ := hw.exists_top
  obtain ⟨κ, hκ⟩ := h.map_mul c
  have h1 : Tendsto (fun s : ℝ => (s : ℂ)) atBot (cobounded ℂ ⊓ 𝓟 upperHalf) :=
    tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atBot_atTop),
      tendsto_principal.2 (.of_forall fun s => by simp [upperHalf])⟩
  refine hL₀.mem_of_tendsto_relDist (r := fun s => r * (-s) ^ κ)
    (h.map_snd_ne_zero c (by simp [upperHalf]) (by simp)) ?_ hu ((H.comp h1).congr' ?_)
  · filter_upwards [eventually_lt_atBot 0] with s hs
      using mul_pos hr (Real.rpow_pos_of_pos (neg_pos.2 hs) κ)
  · filter_upwards [eventually_lt_atBot 0] with s hs
    have h2 : (s : ℂ) = (-s : ℝ) * (-1) := by simp
    rw [Function.comp_apply, ← scaleFibre_scaleFibre, ← hκ _ (neg_pos.2 hs) _ (by simp [upperHalf])
      (by simp), ← h2]

/-- The edges of the cylinder at a puncture are where the disc has its edges. -/
theorem IsEndDisc.map_mem (h : IsSetting 𝒯 L R V) (hw : IsEndDisc T L R V b c e u) (i : κ)
    (hL₀ : IsLagrangianCone L₀) {ε : ℝ} (hε : ε ≠ 0)
    (hu : ∀ᶠ t : ℝ in 𝓝[>] 0, u (b i + t * ε : ℝ) ∈ L₀) : V.map (e i) ε ∈ L₀ := by
  obtain ⟨r, hr, H⟩ := hw.exists_end i
  obtain ⟨κ', hκ⟩ := h.map_mul (e i)
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  have h1 : Tendsto (fun t : ℝ => ((b i + t * ε : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝[upperHalf \ {(b i : ℂ)}] b i) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) =>
      ⟨by simp [upperHalf], by simp [ht.ne', hε]⟩⟩
    have h3 : Continuous fun t : ℝ => ((b i + t * ε : ℝ) : ℂ) := by fun_prop
    simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hL₀.mem_of_tendsto_relDist (r := fun t => r * t ^ κ')
    (h.map_snd_ne_zero _ (by simp [upperHalf]) hε') ?_ hu ((H.comp h1).congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hr (Real.rpow_pos_of_pos ht κ')
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h2 : ((b i + t * ε : ℝ) : ℂ) - b i = t * ε := by simp
    rw [Function.comp_apply, h2, hκ t ht _ (by simp [upperHalf]) hε', scaleFibre_scaleFibre]

/-- **Symmetries keep the sides.**  Let a disc `u` have a second positive end with sides.  If a
Möbius transformation makes it a disc with a positive end at infinity, whose cylinder there has its
left edge on the left side, this transformation fixes infinity. -/
theorem HasSides.apply_eq_zero (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) [Finite κ] [Finite κ']
    (hL₁ : IsLagrangianCone L₁) (hL : Disjoint L₀ L₁) (hu : IsEndDisc T L R V b c e u) {i₀ : κ}
    (hs : HasSides V L₀ L₁ b e i₀ u) {s : ℝ} (hs₀ : 0 < s) {b' : κ' → ℝ} {c' : ι} {e' : κ' → ι}
    {u' : ℂ → Phase} (hu' : IsEndDisc (T.scale s⁻¹) L R V b' c' e' u') (hc' : 0 < V.action c')
    (h₀ : V.map c' (-1) ∈ L₀) {g : SL(2, ℝ)} (hg : ∀ z : ℍ, u' z = scaleFibre s (u ↑(g • z))) :
    g 1 0 = 0 := by
  by_contra hg0
  obtain ⟨i, hi, hact⟩ := hu.exists_action_eq_neg h hT hs₀ hu' hc' hg hg0
  obtain rfl : i = i₀ := by_contra fun h1 => by linarith [hs.action_pos i h1]
  -- the transformation on the far left
  let m : ℝ → ℝ := fun t => (g 0 0 * t + g 0 1) / (g 1 0 * t + g 1 1)
  have h1 : ∀ᶠ t in atBot, g 1 0 * t + g 1 1 ≠ 0 := by
    filter_upwards [eventually_ne_atBot (-g 1 1 / g 1 0)] with t ht h1
    exact ht (by rw [eq_div_iff hg0]; linarith)
  have h2 : Tendsto (fun t => (g 1 0 * (g 1 0 * -t - g 1 1))⁻¹) atBot (𝓝[>] 0) := by
    have h2 := (tendsto_neg_atBot_atTop.const_mul_atTop (mul_self_pos.2 hg0)).atTop_add
      (tendsto_const_nhds (x := -(g 1 0 * g 1 1)))
    exact tendsto_inv_atTop_nhdsGT_zero.comp (h2.congr fun t => by ring)
  have h3 : ∀ᶠ t in atBot, b i < m t ∧ ∀ j, m t ≠ b j := by
    have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, b i + r ≠ b j := by
      filter_upwards [((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _))
        (finite_range fun j => b j - b i).compl_mem_cofinite] with r hr j hj
      exact hr ⟨j, by simp [← hj]⟩
    filter_upwards [h1, h2.eventually h3, h2.eventually self_mem_nhdsWithin] with t ht h4 h5
    have h6 : m t = b i + (g 1 0 * (g 1 0 * -t - g 1 1))⁻¹ := by
      have hdet := g.det_coe
      rw [Matrix.det_fin_two] at hdet
      have h3 : g 1 0 * -t - g 1 1 = -(g 1 0 * t + g 1 1) := by ring
      rw [h3, hi]
      simp only [m]
      generalize hD : g 1 0 * t + g 1 1 = D at ht ⊢
      field_simp
      linear_combination g 0 0 * hD - hdet
    exact h6 ▸ ⟨lt_add_of_pos_right _ h5, h4⟩
  refine disjoint_left.1 hL h₀ (hu'.map_neg_one_mem h hL₁ ?_)
  -- the edges correspond
  filter_upwards [h1, h3, eventually_all.2 fun i => eventually_ne_atBot (b' i)] with t ht hb hb'
  have h5 : u' t = scaleFibre s (u (m t)) := by
    have h6 : (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [Complex.closure_setOfPred_lt_im]
      simp)
    have h7 : Tendsto u' (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)) (𝓝 (u' t)) :=
      (hu'.continuousOn.1 t ⟨by simp [upperHalf], by exact_mod_cast hb'⟩).tendsto.mono_left
        (nhdsWithin_mono _ fun z (hz : 0 < z.im) => ⟨hz.le, fun i => ne_ofReal_of_im_pos hz _⟩)
    have h8 : Tendsto (fun z : ℂ => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1))
        (𝓝[{z | 0 < z.im}] t) (𝓝[{z | z ∈ upperHalf ∧ ∀ i, z ≠ b i}] (m t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => ?_⟩
      · have h9 : (g 1 0 * t + g 1 1 : ℂ) ≠ 0 := by exact_mod_cast ht
        have h10 : ContinuousAt (fun z : ℂ => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) t := by
          fun_prop (disch := exact h9)
        simpa [m] using h10.tendsto.mono_left nhdsWithin_le_nhds
      · have h9 := (g • (⟨z, hz⟩ : ℍ)).im_pos
        rw [← coe_im, coe_specialLinearGroup_apply] at h9
        exact ⟨h9.le, fun i => ne_ofReal_of_im_pos h9 _⟩
    have h9 : Continuous (scaleFibre s) := by
      unfold scaleFibre
      fun_prop
    refine tendsto_nhds_unique_of_eventuallyEq h7 ((h9.tendsto _).comp ((hu.continuousOn.1 (m t)
      ⟨by simp [upperHalf], by exact_mod_cast hb.2⟩).tendsto.comp h8))
        (eventually_mem_nhdsWithin.mono fun z hz => ?_)
    have h10 := hg ⟨z, hz⟩
    rwa [coe_specialLinearGroup_apply] at h10
  rw [h5]
  exact hL₁.scale_mem _ (hs.right _ hb.1 hb.2) _ hs₀

end KnotContact.Compactness
