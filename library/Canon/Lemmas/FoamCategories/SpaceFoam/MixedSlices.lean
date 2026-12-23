/-
Mixed slices.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Rows
import Canon.Lemmas.FoamCategories.SpaceFoam.SliceCuts

/-!
# Mixed slices

Two foams with the same slice at one height have slices at nearby heights that may be mixed.

## Main definition

* `FoamCat.SpaceFoam.mix`: the mixture of two foams.

## Main result

* `FoamCat.SpaceFoam.eventually_isSlice_mix`: the slices of the mixtures near a common slice.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {F : SpaceFoam ι}
  {G : SpaceFoam ι'} {N : ℕ} {x : List ℕ} {c t : ℝ}

/-- The foam without dots whose gaps are those of `F` and `G`, mixed with the weights `1 - c` and
`c`. -/
def mix (c : ℝ) (F : SpaceFoam ι) (G : SpaceFoam ι') : SpaceFoam Empty where
  gap k z := (1 - c) * F.gap k z + c * G.gap k z
  dot := Empty.elim

theorem mix_mem {S : Set ℝ} (hS : Convex ℝ S) {u v : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hu : u ∈ S)
    (hv : v ∈ S) : (1 - c) * u + c * v ∈ S :=
  hS hu hv (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)

/-- Where the gaps of two foams have the same sign, those of the mixtures do not vanish. -/
theorem gap_mix_ne_zero {k : ℕ} {z : ℂ} {u : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hF : 0 < u * F.gap k z)
    (hG : 0 < u * G.gap k z) : (mix c F G).gap k z ≠ 0 := by
  have h := mix_mem (convex_Ioi 0) hc hF hG
  rw [mul_left_comm, mul_left_comm c, ← mul_add, mem_Ioi] at h
  exact right_ne_zero_of_mul h.ne'

/-- The gaps keep their signs at the sides. -/
theorem IsLeftDirected.gap_mul_gap_pos (hF : F.IsLeftDirected κ N) (k : ℕ) {a : ℝ} (ha : 1 ≤ |a|)
    (s t : ℝ) : 0 < F.gap k ⟨a, s⟩ * F.gap k ⟨a, t⟩ :=
  have h : ∀ t : ℝ, F.gap k ⟨a, t⟩ ≠ 0 := fun t => hF.side k ⟨a, t⟩ ha
  (pos_iff_of_isPreconnected (f := fun t : ℝ => F.gap k ⟨a, s⟩ * F.gap k ⟨a, t⟩) isPreconnected_univ
    (continuous_const.mul (continuous_slice (hF.smooth k).continuous a)).continuousOn
    (fun t _ => mul_ne_zero (h s) (h t)) (mem_univ s) (mem_univ t)).1 (mul_self_pos.2 (h s))

/-- If two foams have the same slice at one height, then near this height their slices may be mixed
with any weights. -/
theorem eventually_isSlice_mix (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
    (h : F.IsSlice univ t x) (hFG : ∀ k (a : ℝ), F.gap k ⟨a, t⟩ = G.gap k ⟨a, t⟩) :
    ∀ᶠ s in 𝓝 t, ∀ c ∈ Icc (0 : ℝ) 1, (mix c F G).IsSlice univ s x := by
  have hc : ∀ a, Tendsto (fun p : ℝ × ℝ => (⟨p.2, p.1⟩ : ℂ)) (𝓝 (t, a)) (𝓝 ⟨a, t⟩) := fun a =>
    (Complex.equivRealProdCLM.symm.continuous.comp
      (.prodMk continuous_snd continuous_fst)).tendsto' (t, a) ⟨a, t⟩ rfl
  have hne : ∀ (a : ℝ) (S : Set ℕ), (∀ k ∉ S, F.gap k ⟨a, t⟩ ≠ 0) →
      ∀ᶠ w in 𝓝 (⟨a, t⟩ : ℂ), ∀ c ∈ Icc (0 : ℝ) 1, ∀ k ∉ S, (mix c F G).gap k w ≠ 0 := by
    intro a S hS
    filter_upwards [hF.eventually_pos hS, hG.eventually_pos (S := S) (by simpa only [hFG] using hS)]
      with w h₁ h₂ c hc k hk
    exact gap_mix_ne_zero hc (h₁ k hk) (hFG k a ▸ h₂ k hk)
  have hdx : ∀ k (a : ℝ), dx (G.gap k) ⟨a, t⟩ = dx (F.gap k) ⟨a, t⟩ := fun k a => by
    have h₁ := hasDerivAt_dx (z := ⟨a, t⟩) ((hG.smooth k).differentiable (by simp) _)
    simp only [← hFG] at h₁
    exact h₁.unique (hasDerivAt_dx (z := ⟨a, t⟩) ((hF.smooth k).differentiable (by simp) _))
  have hdm : ∀ c k z, dx ((mix c F G).gap k) z = (1 - c) * dx (F.gap k) z + c * dx (G.gap k) z :=
    fun c k z => by
      have h₁ := (hF.smooth k).differentiable (by simp) z
      have h₂ := (hG.smooth k).differentiable (by simp) z
      change dx (fun z => (1 - c) * F.gap k z + c * G.gap k z) z = _
      simp [dx, fderiv_fun_add (h₁.const_mul _) (h₂.const_mul _), fderiv_const_mul, h₁, h₂]
  obtain ⟨⟨L, rfl, h₁, h₂⟩, h₃, -⟩ := isSlice_iff.1 h
  have key : ∀ᶠ q in 𝓝 t ×ˢ 𝓟 (Icc (0 : ℝ) 1), (mix q.2 F G).IsSlice (Icc (-1) 1) q.1
      ((L.map fun p => (p.1, [p.2])).flatMap Prod.snd) := by
    refine eventually_isSlice_flatMap (by simpa [Function.comp_def] using h₁) (fun p hp => ?_)
      (fun p hp => ?_) fun a b _ hL => ?_
    · obtain ⟨⟨a, k⟩, hak, rfl⟩ := List.mem_map.1 hp
      exact abs_lt.1 (not_le.1 fun ha => hF.side k ⟨a, t⟩ ha ((h₂ a k).2 hak).2)
    · obtain ⟨⟨a, k⟩, hak, rfl⟩ := List.mem_map.1 hp
      have hk := ((h₂ a k).2 hak).2
      have hσ := mul_self_pos.2 (h₃ a (mem_univ a) k hk)
      have e : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → dx f ⟨a, t⟩ = dx (F.gap k) ⟨a, t⟩ →
          ∀ᶠ w in 𝓝 ⟨a, t⟩, dx (F.gap k) ⟨a, t⟩ * dx (F.gap k) ⟨a, t⟩ / 2 <
            dx (F.gap k) ⟨a, t⟩ * dx f w := fun hf h =>
        (continuous_const.mul (contDiff_dx hf).continuous).continuousAt.eventually_const_lt
          (by simpa only [Pi.mul_apply, h] using half_lt_self hσ)
      refine eventually_isSlice_singleton (σ := dx (F.gap k) ⟨a, t⟩) (half_pos hσ) (fun q =>
        (contDiff_const.mul (hF.smooth k)).add (contDiff_const.mul (hG.smooth k))) ?_ ?_
      · refine Metric.tendsto_nhds.2 fun ε hε => eventually_prod_principal_iff.2 ?_
        filter_upwards [((continuous_slice (hF.smooth k).continuous a).tendsto' t 0 hk).eventually
          (Metric.ball_mem_nhds 0 hε), ((continuous_slice (hG.smooth k).continuous a).tendsto' t 0
            (hFG k a ▸ hk)).eventually (Metric.ball_mem_nhds 0 hε)] with s h₁ h₂ c hc
        exact mix_mem (convex_ball 0 ε) hc h₁ h₂
      · filter_upwards [(tendsto_snd.comp tendsto_fst).eventually (mem_principal_self _),
          ((hc a).comp ((tendsto_fst.comp tendsto_fst).prodMk_nhds tendsto_snd)).eventually
            ((e (hF.smooth k) rfl).and ((e (hG.smooth k) (hdx k a)).and (hne a {k}
              fun j hj hj' => hj (h.eq_of_gap_eq_zero (mem_univ a) hj' hk))))] with p hp h
        refine ⟨?_, h.2.2 _ hp, fun i => i.elim⟩
        rw [hdm, mul_add, mul_left_comm, mul_left_comm _ p.1.2]
        exact mix_mem (convex_Ioi _) hp h.1 h.2.1
    · refine eventually_prod_principal_iff.2 ?_
      have h₄ : ∀ᶠ s in 𝓝 t, ∀ y ∈ Icc a b, ∀ c ∈ Icc (0 : ℝ) 1, ∀ k ∉ (∅ : Set ℕ),
          (mix c F G).gap k ⟨y, s⟩ ≠ 0 :=
        isCompact_Icc.eventually_forall_of_forall_eventually fun y hy =>
          (hc y).eventually (hne y ∅ fun k _ hk =>
            hL (y, [k]) (List.mem_map.2 ⟨(y, k), (h₂ y k).1 ⟨mem_univ y, hk⟩, rfl⟩) hy)
      filter_upwards [h₄] with s hs c hc
      exact isSlice_nil (fun y hy k => hs y hy c hc k (notMem_empty k)) fun i => i.elim
  rw [eventually_prod_principal_iff, List.flatMap_map] at key
  filter_upwards [key] with s hs c hc
  have hside : ∀ a, 1 ≤ |a| → ∀ k, (mix c F G).gap k ⟨a, s⟩ ≠ 0 := fun a ha k =>
    gap_mix_ne_zero hc (hF.gap_mul_gap_pos k ha t s) (hFG k a ▸ hG.gap_mul_gap_pos k ha t s)
  have hl := isSlice_nil (F := mix c F G) (I := Iic (-1)) (t := s)
    (fun a ha => hside a (by rw [mem_Iic] at ha; rw [abs_of_neg] <;> linarith)) fun i => i.elim
  have hr := isSlice_nil (F := mix c F G) (I := Ici 1) (t := s)
    (fun a ha => hside a (ha.trans (le_abs_self a))) fun i => i.elim
  have := (hl.union (hs c hc) (fun a ha => ha) (fun a ha => ha.1) (hside _ (by simp))).union hr
    (b := 1) (fun a ha => ha.elim (fun ha => ha.trans (by norm_num)) fun ha => ha.2)
    (fun a ha => ha) (hside _ (by simp))
  rw [Iic_union_Icc_eq_Iic (by norm_num), Iic_union_Ici, List.nil_append, List.append_nil] at this
  exact List.flatMap_pure_eq_map Prod.snd L ▸ this

end FoamCat.SpaceFoam
