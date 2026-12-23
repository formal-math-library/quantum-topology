/-
Embedded ribbon graphs over a surface are isotopic to ribbon diagrams that are vertical near the
unattached bases, after Cooke, Excision of skein categories and factorisation homology,
Definition 1.3.
-/
import Canon.Lemmas.FurtherNotions.SurfaceEmbedding.Framed
import Canon.Lemmas.FurtherNotions.SurfaceEmbedding.Isotopy
import Canon.RibbonGraph.Skein

/-!
# Embedded ribbon graphs and vertical ends

The ribbon diagrams `RibbonGraphB.SurfaceDiagram` are embedded ribbon graphs whose ribbons are
vertical near the bottom and the top. Up to isotopy this is no restriction: every embedded ribbon
graph is isotopic to such a diagram, also if ribbons touch the bottom or the top tangentially, and
any two such diagrams are isomorphic.

## Main statements

* `FurtherNotions.SurfaceEmbedding.exists_upright_end`: one end is made vertical, in a way that does not
  depend on the time of an isotopy.
* `FurtherNotions.SurfaceEmbedding.exists_diagram_family`: an isotopy of embedded ribbon graphs is
  deformed into one through ribbon diagrams.
* `FurtherNotions.SurfaceEmbedding.IsEmbedding.exists_isotopic`.
-/

open FurtherNotions FurtherNotions.SurfaceDeformation
open Set CategoryTheory MonoidalCategory Function Bundle TopologicalSpace RibbonGraphB
open RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceEmbedding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {Γ : RibbonGraphB} {x : Γ.Colouring C} {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ}
  {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

/-- **One end made vertical.** Along an isotopy of embedded ribbon graphs let the ribbon `r₀` have
an unattached base at its end `e`. Near this end its points over the surface are passed at the pace
`l (u, ·)` and the heights are changed by `u * h`, for `u` from `0` to `1`. All these graphs are
embedded, and for `u = 1` the ribbon is vertical near the end. -/
theorem exists_upright_end (hs : IsSmoothFamily univ γ ν κ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ r (t, s)) (fun r s => ν r (t, s))
      fun c q => κ c (t, q)) {r₀ : Fin Γ.ribbons} {e : Bool} (hb : Γ.IsFree (r₀, e)) :
    ∃ (l : ℝ × ℝ → ℝ) (h : ℝ → ℝ), ContDiff ℝ ∞ l ∧ ContDiff ℝ ∞ h ∧ (∀ s, l (0, s) = s) ∧
      (∀ᶠ s in 𝓝 (level e), l (1, s) = level e) ∧
      (∀ s, 1 / 4 ≤ |s - level e| → h s = 0 ∧ ∀ u, l (u, s) = s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s, l (u, s) ∈ uIcc (level e) s) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x
        (update (fun r s => γ r (t, s)) r₀ fun s =>
          ((γ r₀ (t, l (u, s))).1, (γ r₀ (t, l (u, s))).2 + u * h s))
        (update (fun r s => ν r (t, s)) r₀ fun s => ν r₀ (t, l (u, s))) fun c q => κ c (t, q) := by
  obtain ⟨top, a, -, hend⟩ := exists_free_end_of_family hs hE hb
  obtain ⟨m, hm, ε, hε, hframed⟩ := exists_framed_near_end hs hE r₀ hend
  have h1 (r) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p => (γ r p).1 := by
    have h := (hs.strand r).1
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have h2 (r) : ContDiff ℝ ∞ fun p => (γ r p).2 := by
    have h := (hs.strand r).2
    rwa [univ_prod_univ, contDiffOn_univ] at h
  have h3 (r) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p =>
      (⟨(γ r p).1, ((ν r p).1, (ν r p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) := by
    have h := (hs.framing r).1
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have h4 (r) : ContDiff ℝ ∞ fun p => (ν r p).2.2 := by
    have h := (hs.framing r).2
    rwa [univ_prod_univ, contDiffOn_univ] at h
  set w₀ := min (ε / 2) (1 / 4) with hw₀
  have hw₀0 : 0 < w₀ := lt_min (half_pos hε) (by norm_num)
  have hw₀ε : w₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hw₀1 : w₀ ≤ 1 / 4 := min_le_right _ _
  -- a neighbourhood of the end point that meets the graphs only there
  obtain ⟨N, hNo, hyN, hN⟩ := exists_base_neighbourhood hs hE hb
    (y := (a.1.proj, level top)) rfl (fun t ht => (hend t ht).1) hw₀0
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (hNo.mem_nhds hyN)
  obtain ⟨η', hη', hηW⟩ := Metric.mem_nhds_iff.1 hW
  set η := min (η' / 2) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (half_pos hη') (by norm_num)
  have hnear := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (x₀ := level e) (P := fun s t => (γ r₀ (t, s)).1 ∈ V ∧
      (γ r₀ (t, s)).2 ∈ Metric.ball (level top) η) fun t ht => by
    have hc : Filter.Tendsto (fun z : ℝ × ℝ => γ r₀ (z.2, z.1)) (𝓝 (level e, t))
        (𝓝 (a.1.proj, level top)) := by
      rw [← (hend t ht).1]
      exact ((continuous_strand_of_family hs r₀).comp
        (continuous_snd.prodMk continuous_fst)).tendsto (level e, t)
    exact hc.eventually (prod_mem_nhds hV (Metric.ball_mem_nhds _ hη0))
  obtain ⟨ε₁, hε₁, hgood⟩ := Metric.eventually_nhds_iff.1 hnear
  simp only [Real.dist_eq] at hgood
  set w₁ := min (w₀ / 2) (min (ε₁ / 2) (η / 2)) with hw₁
  have hw₁0 : 0 < w₁ := lt_min (half_pos hw₀0) (lt_min (half_pos hε₁) (half_pos hη0))
  have hw₁w : w₁ < w₀ := (min_le_left _ _).trans_lt (half_lt_self hw₀0)
  have hw₁ε : w₁ < ε₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)
  have hw₁η : w₁ < η := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη0)
  obtain ⟨l, h, hl, hh, hl0, hl1, hlw, hhq, hlu⟩ := exists_pace_tilt hm hw₁0 (level e)
  set σ := outward e * outward top with hσ
  have hσ2 : σ * σ = 1 := by
    rw [hσ]
    cases e <;> cases top <;> simp [outward]
  refine ⟨l, fun s => σ * h s, hl, contDiff_const.mul hh, hl0, hl1, fun s hs' => ?_,
    fun u hu s => (hlu u hu s).1, fun t ht u hu => ?_⟩
  · obtain ⟨h3, h4⟩ := hlw s (by linarith)
    exact ⟨by simp [h3], h4⟩
  have hlus : ContDiff ℝ ∞ fun s => l (u, s) := hl.comp (contDiff_prodMk_right u)
  have hpath : ContDiff ℝ ∞ fun s => (t, l (u, s)) := contDiff_const.prodMk hlus
  have hle : l (u, level e) = level e := by
    have := (hlu u hu (level e)).1
    rwa [uIcc_self, mem_singleton_iff] at this
  have hhe : h (level e) = 0 := by
    obtain ⟨q, -, h3⟩ := hhq (level e)
    rw [h3, sub_self, mul_zero]
  obtain ⟨hinj, hind⟩ := hframed t ht (fun s => l (u, s)) (fun s => u * (σ * h s))
    (hlus.differentiable (by simp)) ((contDiff_const.mul (contDiff_const.mul hh)).differentiable
      (by simp)) fun s hs' => by
    obtain ⟨h3, h4, h5, -⟩ := hlu u hu s
    refine ⟨(abs_sub_left_of_mem_uIcc h3).trans_lt hs', h4, ?_⟩
    rw [deriv_const_mul_field, deriv_const_mul_field]
    linear_combination h5 - u * deriv h s * hσ2
  have hlI (s : ℝ) (hs' : s ∈ Icc (0 : ℝ) 1) : l (u, s) ∈ Icc (0 : ℝ) 1 :=
    ordConnected_Icc.uIcc_subset (level_mem_Icc e) hs' (hlu u hu s).1
  have hlw' (s : ℝ) (hsw : |s - level e| ≤ w₁) : |l (u, s) - level e| ≤ w₁ :=
    (abs_sub_left_of_mem_uIcc (hlu u hu s).1).trans hsw
  have hsmall (s : ℝ) (hsw : |s - level e| ≤ w₁) : |u * (σ * h s)| ≤ w₁ := by
    obtain ⟨q, hq, h5⟩ := hhq s
    have : |σ| = 1 := by
      rw [hσ]
      cases e <;> cases top <;> simp [outward]
    rw [h5, abs_mul, abs_mul, this, one_mul, abs_mul, abs_of_nonneg hu.1, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_left (mul_nonneg hq.1 (abs_nonneg _)) hu.2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) hq.2).trans hsw)
  refine (hE t ht).bent hb ⟨(h1 r₀).comp hpath.contMDiff, ((h2 r₀).comp hpath).add
    (contDiff_const.mul (contDiff_const.mul hh))⟩ ⟨(h3 r₀).comp hpath.contMDiff,
      (h4 r₀).comp hpath⟩ hw₁w (hw₀1.trans_lt (by norm_num)) (hN t ht).1 (hN t ht).2
    (by simp only [hle, hhe, mul_zero, add_zero]) (by simp only [hle]) (fun s hs' => ?_)
    (hinj.mono fun s hs' => hs'.2.trans hw₀ε) (fun s hs' hsw => ?_) (fun s hs' hsw hse => ?_)
    fun s hs' hsw => hind s (hsw.trans_lt (hw₁w.trans hw₀ε))
  · obtain ⟨h5, h6⟩ := hlw s hs'
    simp only [h5, h6 u, mul_zero, add_zero, and_self]
  · obtain ⟨h5, h6⟩ := hgood ((hlw' s hsw).trans_lt hw₁ε) t ht
    refine hVW ⟨h5, hηW ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at h6 ⊢
    have h7 := abs_add_le ((γ r₀ (t, l (u, s))).2 - level top) (u * (σ * h s))
    rw [sub_add_eq_add_sub] at h7
    linarith [hsmall s hsw, min_le_left (η' / 2) (1 / 4 : ℝ)]
  · refine ⟨((hE t ht).strand_mem_Icc r₀ (hlI s hs')).1, ?_⟩
    have h5 := (hgood ((hlw' s hsw).trans_lt hw₁ε) t ht).2
    rw [Metric.mem_ball, Real.dist_eq] at h5
    have h6 := hsmall s hsw
    have h7 : 0 ≤ -outward top * (u * (σ * h s)) := by
      obtain ⟨q, hq, h7⟩ := hhq s
      have h8 : 0 ≤ -outward e * (s - level e) := by
        cases e <;> simp [outward, level, hs'.1, hs'.2]
      have h9 : outward top * outward top = 1 := by
        cases top <;> simp [outward]
      rw [h7, hσ]
      linear_combination mul_nonneg (mul_nonneg hu.1 hq.1) h8 -
        (u * q * (-outward e * (s - level e))) * h9
    have h8 : l (u, s) ≠ level e → (γ r₀ (t, l (u, s))).2 ∈ Ioo (0 : ℝ) 1 := fun h8 =>
      ((hE t ht).strand_mem r₀ _ (hlI s hs') fun e' _ he' => by
        have h9 : e' ≠ e := fun h9 => h8 (h9 ▸ he')
        have h10 : |l (u, s) - level e| = 1 := by
          rw [he']
          cases e <;> cases e' <;> simp [level] at h9 ⊢
        linarith [hlw' s hsw]).2
    have h9 : (γ r₀ (t, l (u, s))).2 ∈ Ioo (0 : ℝ) 1 ∨ u * (σ * h s) ≠ 0 := by
      by_cases h9 : l (u, s) = level e
      · refine Or.inr ?_
        rw [mul_left_comm]
        exact mul_ne_zero (left_ne_zero_of_mul_eq_one hσ2) ((hlu u hu s).2.2.2 h9 hse)
      · exact Or.inl (h8 h9)
    have h10 := ((hE t ht).strand_mem_Icc r₀ (hlI s hs')).2
    have h11 : η ≤ 1 / 4 := min_le_right _ _
    rw [abs_le] at h6
    rw [abs_lt] at h5
    cases top
    · simp only [outward, level, Bool.false_eq_true, if_false, neg_neg, one_mul, sub_zero] at h5 h7
      refine ⟨?_, by linarith⟩
      rcases h9 with h9 | h9
      · exact add_pos_of_pos_of_nonneg h9.1 h7
      · exact add_pos_of_nonneg_of_pos h10.1 (lt_of_le_of_ne h7 h9.symm)
    · simp only [outward, level, if_true, neg_mul, one_mul] at h5 h7
      refine ⟨by linarith, ?_⟩
      rcases h9 with h9 | h9
      · linarith [h9.2]
      · have := lt_of_le_of_ne (neg_nonneg.1 h7) h9
        linarith [h10.2]

/-- Along an isotopy of embedded ribbon graphs one unattached base is made vertical. This is a
family of graphs with two parameters: the time `t` of the isotopy and a new time `u`. Bases that are
vertical at the time `t` stay vertical. -/
theorem exists_vertical_end (hs : IsSmoothFamily univ γ ν κ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ r (t, s)) (fun r s => ν r (t, s))
      fun c q => κ c (t, q)) {b₀ : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b₀) :
    ∃ (γ' : Fin Γ.ribbons → ℝ × ℝ × ℝ → M × ℝ) (ν' : Fin Γ.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      (∀ k j : ℝ → ℝ, ContDiff ℝ ∞ k → ContDiff ℝ ∞ j → IsSmoothFamily univ
        (fun r p => γ' r (k p.1, j p.1, p.2)) (fun r p => ν' r (k p.1, j p.1, p.2))
          fun c p => κ c (j p.1, p.2)) ∧
      (∀ r t s, γ' r (0, t, s) = γ r (t, s) ∧ ν' r (0, t, s) = ν r (t, s)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        IsVertical (fun s => γ' b₀.1 (1, t, s)) (fun s => ν' b₀.1 (1, t, s)) b₀.2) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ' r (u, t, s))
        (fun r s => ν' r (u, t, s)) (fun c q => κ c (t, q)) ∧
          ∀ b : Fin Γ.ribbons × Bool,
            IsVertical (fun s => γ b.1 (t, s)) (fun s => ν b.1 (t, s)) b.2 →
              IsVertical (fun s => γ' b.1 (u, t, s)) (fun s => ν' b.1 (u, t, s)) b.2 := by
  obtain ⟨r₀, e⟩ := b₀
  obtain ⟨l, h, hl, hh, hl0, hl1, hlw, hlu, hE'⟩ := exists_upright_end hs hE hb
  set γ' : Fin Γ.ribbons → ℝ × ℝ × ℝ → M × ℝ := update (fun r p => γ r (p.2.1, p.2.2)) r₀ fun p =>
    ((γ r₀ (p.2.1, l (p.1, p.2.2))).1, (γ r₀ (p.2.1, l (p.1, p.2.2))).2 + p.1 * h p.2.2) with hγ'
  set ν' : Fin Γ.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := update (fun r p => ν r (p.2.1, p.2.2)) r₀
    fun p => ν r₀ (p.2.1, l (p.1, p.2.2)) with hν'
  have e1 (u t : ℝ) : (fun r s => γ' r (u, t, s)) = update (fun r s => γ r (t, s)) r₀ fun s =>
      ((γ r₀ (t, l (u, s))).1, (γ r₀ (t, l (u, s))).2 + u * h s) :=
    funext fun r => apply_update (fun _ (k : ℝ × ℝ × ℝ → M × ℝ) s => k (u, t, s)) _ r₀ _ r
  have e2 (u t : ℝ) : (fun r s => ν' r (u, t, s)) = update (fun r s => ν r (t, s)) r₀ fun s =>
      ν r₀ (t, l (u, s)) :=
    funext fun r => apply_update (fun _ (k : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) s => k (u, t, s)) _ r₀ _ r
  refine ⟨γ', ν', fun k j hk hj => ?_, fun r t s => ?_, fun t ht => ?_,
    fun u hu t ht => ⟨?_, fun b hv => ?_⟩⟩
  · have hj' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (j p.1, l (k p.1, p.2)) :=
      (hj.comp contDiff_fst).prodMk (hl.comp ((hk.comp contDiff_fst).prodMk contDiff_snd))
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (γ r₀ (j p.1, l (k p.1, p.2))).2 + k p.1 * h p.2 := by
      have h2 := (hs.strand r₀).2
      rw [univ_prod_univ, contDiffOn_univ] at h2
      exact (h2.comp hj').add ((hk.comp contDiff_fst).mul (hh.comp contDiff_snd))
    have h3 := isSmoothFamily_bent hs hj' ((hj.comp contDiff_fst).prodMk contDiff_snd)
      (j := fun p => (j p.1, p.2)) ((hj.comp contDiff_fst).prodMk contDiff_snd) r₀ h1
    have e3 : (fun r (p : ℝ × ℝ) => γ' r (k p.1, j p.1, p.2)) =
        update (fun r p => γ r (j p.1, p.2)) r₀ fun p => ((γ r₀ (j p.1, l (k p.1, p.2))).1,
          (γ r₀ (j p.1, l (k p.1, p.2))).2 + k p.1 * h p.2) :=
      funext fun r => apply_update
        (fun _ (f : ℝ × ℝ × ℝ → M × ℝ) (p : ℝ × ℝ) => f (k p.1, j p.1, p.2)) _ r₀ _ r
    have e4 : (fun r (p : ℝ × ℝ) => ν' r (k p.1, j p.1, p.2)) =
        update (fun r p => ν r (j p.1, p.2)) r₀ fun p => ν r₀ (j p.1, l (k p.1, p.2)) :=
      funext fun r => apply_update
        (fun _ (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ) => f (k p.1, j p.1, p.2)) _ r₀ _ r
    rwa [e3, e4]
  · by_cases hr : r = r₀
    · subst hr
      simp only [hγ', hν', update_self, hl0, zero_mul, add_zero, and_self]
    · simp only [hγ', hν', update_of_ne hr, and_self]
  · simp only [IsVertical, hγ', hν', update_self]
    have h1 := hl1.self_of_nhds
    exact (hl1.filter_mono nhdsWithin_le_nhds).mono fun s h2 => by simp only [h1, h2, and_self]
  · rw [e1, e2]
    exact hE' t ht u hu
  · by_cases hb' : b = (r₀, e)
    · subst hb'
      simp only [IsVertical, hγ', hν', update_self] at hv ⊢
      have hle : l (u, level e) = level e := by
        have := hlu u hu (level e)
        rwa [uIcc_self, mem_singleton_iff] at this
      have hlt : Filter.Tendsto (fun s => l (u, s)) (𝓝[Icc 0 1] level e) (𝓝[Icc 0 1] level e) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs' =>
          ordConnected_Icc.uIcc_subset (level_mem_Icc e) hs' (hlu u hu s)⟩
        have := (hl.comp (contDiff_prodMk_right u)).continuous.tendsto (level e)
        simp only [Function.comp_apply, hle] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (hlt.eventually hv).mono fun s h1 => by simpa only [hle] using h1
    · have hev : ∀ᶠ s in 𝓝 (level b.2), γ' b.1 (u, t, s) = γ b.1 (t, s) ∧
          ν' b.1 (u, t, s) = ν b.1 (t, s) := by
        by_cases hr : b.1 = r₀
        · have he : b.2 ≠ e := fun he => hb' (Prod.ext hr he)
          have h1 : |level b.2 - level e| = 1 := by
            cases h1 : b.2 <;> cases h2 : e <;> simp [h1, h2, level] at he ⊢
          have h2 : ∀ᶠ s in 𝓝 (level b.2), 1 / 4 < |s - level e| :=
            ((continuous_abs.comp (continuous_sub_right (level e))).tendsto _).eventually
              (lt_mem_nhds (show 1 / 4 < |level b.2 - level e| by rw [h1]; norm_num))
          filter_upwards [h2] with s h3
          obtain ⟨h4, h5⟩ := hlw s h3.le
          simp only [hγ', hν', hr, update_self, h4, h5, mul_zero, add_zero, and_self]
        · exact Filter.Eventually.of_forall fun s => by
            simp only [hγ', hν', update_of_ne hr, and_self]
      obtain ⟨h1, h2⟩ := hev.self_of_nhds
      simp only [IsVertical, h1, h2] at hv ⊢
      filter_upwards [hv, hev.filter_mono nhdsWithin_le_nhds] with s h3 h4
      rw [h4.1, h4.2]
      exact h3

/-- Every isotopy of embedded ribbon graphs is deformed into one through graphs that are vertical
near given bases. -/
theorem exists_vertical_of_finset (hs : IsSmoothFamily univ γ ν κ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ r (t, s)) (fun r s => ν r (t, s))
      fun c q => κ c (t, q)) (F : Finset (Fin Γ.ribbons × Bool)) (hF : ∀ b ∈ F, Γ.IsFree b) :
    ∃ (γ' : Fin Γ.ribbons → ℝ × ℝ → M × ℝ) (ν' : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ),
      IsSmoothFamily univ γ' ν' κ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        IsEmbedding U A B x (fun r s => γ' r (t, s)) (fun r s => ν' r (t, s))
          (fun c q => κ c (t, q)) ∧
        (∀ b ∈ F, IsVertical (fun s => γ' b.1 (t, s)) (fun s => ν' b.1 (t, s)) b.2) ∧
        Isotopic U A B (dataAt x γ ν κ t) (dataAt x γ' ν' κ t) ∧
        ∀ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t →
          ∃ S' : SurfaceDiagram U A B, S'.data = dataAt x γ' ν' κ t ∧
            Relation.EqvGen IsDeformationStep S S' := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨γ, ν, hs, fun t ht => ⟨hE t ht, by simp, ⟨Γ, x, fun r p => γ r (t, p.2),
      fun r p => ν r (t, p.2), fun c p => κ c (t, p.2), isSmoothFamily_clock hs
        contDiff_const (mapsTo_univ _ _),
      fun _ _ => hE t ht, rfl, rfl⟩, fun S hS => ⟨S, hS, .refl _⟩⟩⟩
  | insert b F hbF ih =>
    obtain ⟨γ₁, ν₁, hs₁, H₁⟩ := ih fun b hb => hF b (Finset.mem_insert_of_mem hb)
    obtain ⟨γ₂, ν₂, hs₂, h0, h1, H₂⟩ :=
      exists_vertical_end hs₁ (fun t ht => (H₁ t ht).1) (hF b (Finset.mem_insert_self b F))
    have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have e0 (t : ℝ) : dataAt x γ₁ ν₁ κ t = dataAt x (fun r p => γ₂ r (p.1, t, p.2))
        (fun r p => ν₂ r (p.1, t, p.2)) (fun c p => κ c (t, p.2)) 0 :=
      data_congr (fun r s => (h0 r t s).1.symm) (fun r s => (h0 r t s).2.symm) fun _ _ => rfl
    refine ⟨fun r p => γ₂ r (1, p), fun r p => ν₂ r (1, p),
      hs₂ (fun _ => 1) id contDiff_const contDiff_id,
      fun t ht => ⟨(H₂ 1 hone t ht).1, fun b' hb' => ?_, ?_, ?_⟩⟩
    · rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact h1 t ht
      · exact (H₂ 1 hone t ht).2 b' ((H₁ t ht).2.1 b' hb')
    · exact (H₁ t ht).2.2.1.trans ⟨Γ, x, fun r p => γ₂ r (p.1, t, p.2),
        fun r p => ν₂ r (p.1, t, p.2), fun c p => κ c (t, p.2), isSmoothFamily_clock
          (hs₂ id (fun _ => t) contDiff_id contDiff_const) contDiff_id (mapsTo_univ _ _),
        fun u hu => (H₂ u hu t ht).1, e0 t, rfl⟩
    · intro S hS
      obtain ⟨S₁, hS₁, hiso⟩ := (H₁ t ht).2.2.2 S hS
      have hS₂ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ∃ S : SurfaceDiagram U A B, S.data =
          dataAt x (fun r p => γ₂ r (p.1, t, p.2)) (fun r p => ν₂ r (p.1, t, p.2))
            (fun c p => κ c (t, p.2)) u :=
        exists_data_eq_iff.2 ⟨(H₂ u hu t ht).1, fun b hb =>
          (H₂ u hu t ht).2 b ((exists_data_eq_iff.1 ⟨S₁, hS₁⟩).2 b hb)⟩
      obtain ⟨S', hS'⟩ := hS₂ 1 hone
      refine ⟨S', hS', hiso.trans _ _ _ (.rel _ _ ?_)⟩
      have e1 : S₁ = ofData _ ⟨S₁, hS₁⟩ := data_injective hS₁
      rw [e1]
      exact ⟨fun r p => γ₂ r (p.1, t, p.2), fun r p => ν₂ r (p.1, t, p.2), fun c p => κ c (t, p.2),
        isSmoothFamily_clock (hs₂ id (fun _ => t) contDiff_id contDiff_const) contDiff_id
          (mapsTo_univ _ _), hS₂,
        e0 t, hS'⟩

/-- Every isotopy of embedded ribbon graphs is deformed into one through ribbon diagrams that are
vertical near the unattached bases. -/
theorem exists_diagram_family (hs : IsSmoothFamily univ γ ν κ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ r (t, s)) (fun r s => ν r (t, s))
      fun c q => κ c (t, q)) :
    ∃ (γ' : Fin Γ.ribbons → ℝ × ℝ → M × ℝ) (ν' : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ),
      IsSmoothFamily univ γ' ν' κ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        (∃ S : SurfaceDiagram U A B, S.data = dataAt x γ' ν' κ t) ∧
        Isotopic U A B (dataAt x γ ν κ t) (dataAt x γ' ν' κ t) ∧
        ∀ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t →
          ∃ S' : SurfaceDiagram U A B, S'.data = dataAt x γ' ν' κ t ∧
            Relation.EqvGen IsDeformationStep S S' := by
  classical
  obtain ⟨γ', ν', hs', H⟩ := exists_vertical_of_finset hs hE
    (Finset.univ.filter fun b => Γ.IsFree b) (by simp)
  exact ⟨γ', ν', hs', fun t ht => ⟨exists_data_eq_iff.2 ⟨(H t ht).1, fun b hb =>
    (H t ht).2.1 b (by simpa using hb)⟩, (H t ht).2.2⟩⟩

/-- Ribbon diagrams that are isotopic through embedded ribbon graphs are isotopic through ribbon
diagrams that are vertical near the unattached bases. -/
theorem eqvGen_of_isotopic {S S' : SurfaceDiagram U A B} (h : Isotopic U A B S.data S'.data) :
    Relation.EqvGen IsDeformationStep S S' := by
  obtain ⟨Γ, x, γ, ν, κ, hs, hE, h0, h1⟩ := h
  have hσ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  obtain ⟨γ', ν', hs', H⟩ := exists_diagram_family (isSmoothFamily_clock hs
    Real.smoothTransition.contDiff (T' := univ) fun t _ => hσ t) fun t _ => hE _ (hσ t)
  obtain ⟨T, hT, h2⟩ := (H 0 (left_mem_Icc.2 zero_le_one)).2.2 S
    (by simpa [dataAt, Real.smoothTransition.zero] using h0)
  obtain ⟨T', hT', h3⟩ := (H 1 (right_mem_Icc.2 zero_le_one)).2.2 S'
    (by simpa [dataAt, Real.smoothTransition.one] using h1)
  refine h2.trans _ _ _ (.trans _ _ _ (.rel _ _ ?_) (h3.symm _ _))
  have e1 : T = ofData _ ⟨T, hT⟩ := data_injective hT
  rw [e1]
  exact ⟨γ', ν', _, isSmoothFamily_clock hs' contDiff_id (mapsTo_univ _ _), fun t ht => (H t ht).1,
    rfl, hT'⟩

/-- **Embedded ribbon graphs can be made vertical near the unattached bases.** Every embedded ribbon
graph is isotopic to a ribbon diagram `RibbonGraphB.SurfaceDiagram`, which is vertical there, and
all ribbon diagrams to which it is isotopic are isomorphic. -/
theorem IsEmbedding.exists_isotopic {γ : Fin Γ.ribbons → ℝ → M × ℝ}
    {ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ → M × ℝ}
    (h : IsEmbedding U A B x γ ν κ) :
    ∃ S : SurfaceDiagram U A B, Isotopic U A B ⟨Γ, x, γ, ν, κ⟩ S.data ∧
      ∀ S' : SurfaceDiagram U A B, Isotopic U A B ⟨Γ, x, γ, ν, κ⟩ S'.data → S.Isomorphic S' := by
  have hs : IsSmoothFamily univ (fun r (p : ℝ × ℝ) => γ r p.2) (fun r (p : ℝ × ℝ) => ν r p.2)
      fun c (p : ℝ × ℝ × ℝ) => κ c p.2 :=
    ⟨fun r => ⟨((h.strand_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn,
        ((h.strand_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
      fun r => ⟨((h.framing_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn,
        ((h.framing_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
      fun c => ⟨((h.plaque_contMDiff c).1.comp contDiff_snd.contMDiff).contMDiffOn,
        ((h.plaque_contMDiff c).2.comp contDiff_snd).contDiffOn⟩⟩
  obtain ⟨γ', ν', hs', H⟩ := exists_diagram_family hs fun _ _ => h
  obtain ⟨⟨S, hS⟩, h1, -⟩ := H 0 (left_mem_Icc.2 zero_le_one)
  have h2 : Isotopic U A B ⟨Γ, x, γ, ν, κ⟩ S.data := hS ▸ h1
  exact ⟨S, h2, fun S' h3 => (eqvGen_of_isotopic (h2.symm.trans h3)).mono fun _ _ => Or.inr⟩

end FurtherNotions.SurfaceEmbedding

end
