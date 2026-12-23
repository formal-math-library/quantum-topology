/-
Straightening loose data near a regular level of an edge.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Crossings
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Profiles
import Canon.Lemmas.Manifold.GermExtension

/-!
# Straightening near a level

A family of diffeomorphisms of the chart of an edge makes loose data straight near a regular
level, through given points of the cross section and framed to the top sheet. On the graphs of
the crossings the family is the isotopy that moves each graph to its line along paths of points
and turns its framing.

## Main definitions

* `LatticeConjectures.Skein.slideMap`: the map that slides one graph along a path.

## Main results

* `LatticeConjectures.Skein.exists_slide`: graphs near a level are slid to lines.
* `LatticeConjectures.Skein.exists_straightened`: the straightening.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function Filter RibbonGraphB
open RibbonGraphB.Exists
open scoped ContDiff Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

/-- The injectivity of a slice map from that of its linear part along the cross section. -/
theorem bijective_fderiv_slice {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {y : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F y) (hfst : ∀ᶠ x in 𝓝 y, (F x).1 = x.1)
    {A : ℝ × ℝ → ℝ × ℝ} (hA : ∀ w, A w = 0 → w = 0)
    (hline : ∀ w, fderiv ℝ F y ((0 : ℝ), w) = ((0 : ℝ), A w)) :
    Function.Bijective (fderiv ℝ F y) := by
  have hinj : Function.Injective (fderiv ℝ F y) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : (fderiv ℝ F y v).1 = v.1 := by
      have h : (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ F y) =
          ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) :=
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp y hF.hasFDerivAt) :
          HasFDerivAt (fun x => (F x).1) _ y).unique
          ((hasFDerivAt_fst : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1) _ y).congr_of_eventuallyEq
            hfst)
      exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L v) h
    obtain ⟨v1, v2⟩ := v
    rw [hv] at h1
    obtain rfl : v1 = 0 := h1.symm
    rw [hline] at hv
    exact Prod.ext rfl (hA v2 (congrArg Prod.snd hv))
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ F y : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))).1 hinj⟩

/-- Distinct points have disjoint balls of one radius. -/
theorem exists_separatingRadius {n : ℕ} {p : Fin n → ℝ × ℝ} (hp : Function.Injective p) :
    ∃ ρ > (0 : ℝ), ∀ i j, ∀ w ∈ Metric.ball (p i) ρ, w ∈ Metric.ball (p j) ρ → i = j := by
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ dist (p i) (p j) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 (hp.ne hij)))] with ρ hρ _
    linarith [hρ.2]
  obtain ⟨ρ, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ρ, h2, fun i j w hi hj => ?_⟩
  by_contra hne
  linarith [h1 i j hne, dist_triangle_left (p i) (p j) w, Metric.mem_ball.1 hi,
    Metric.mem_ball.1 hj]

/-- A bump along the edge: one near a level and zero away from it. -/
theorem exists_slabBump (t₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, ρ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, |t - t₀| ≤ η → ρ t = 1) ∧ ∀ t, 2 * η ≤ |t - t₀| → ρ t = 0 := by
  refine ⟨fun t => Real.smoothTransition ((4 * η ^ 2 - (t - t₀) ^ 2) / (3 * η ^ 2)),
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 ?_)
    nlinarith [abs_le.1 ht]
  · refine Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    nlinarith [sq_abs (t - t₀), ht]

/-- The place at the time `σ` of the point at length `t` of the graph of `g`, moved along the
path `γ` from its place `p` at the level. -/
def slidePoint (γ : ℝ → ℝ × ℝ) (p : ℝ × ℝ) (g : ℝ → ℝ × ℝ) (σ t : ℝ) : ℝ × ℝ :=
  γ σ + (1 - σ) • (g t - p)

/-- The map that slides the graph of `g` along the path `γ` as far as the bump `ρ` allows, with
linear part `A` across it. -/
def slideMap (γ : ℝ → ℝ × ℝ) (p : ℝ × ℝ) (g : ℝ → ℝ × ℝ) (A : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ)
    (ρ : ℝ → ℝ) (s : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, slidePoint γ p g (s * ρ x.1) x.1 + A (s * ρ x.1) x.1 (x.2 - g x.1))

section Slide

variable {γ g m : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {A : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ} {ρ : ℝ → ℝ}

/-- The graph slides along the path. -/
theorem slideMap_graph (hA : ∀ s t (c : ℝ) w, A s t (c • w) = c • A s t w) (s t : ℝ) :
    slideMap γ p g A ρ s (t, g t) = (t, slidePoint γ p g (s * ρ t) t) := by
  simp only [slideMap, sub_self]
  rw [show (0 : ℝ × ℝ) = (0 : ℝ) • (0 : ℝ × ℝ) by simp, hA, zero_smul, add_zero]

/-- Sliding is smooth where the graph and the linear part are. -/
theorem contDiffAt_slideMap (hγ : ContDiff ℝ ∞ γ) (hρ : ContDiff ℝ ∞ ρ) {I O : Set ℝ}
    (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I) (hO : IsOpen O)
    (hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2) (univ ×ˢ O ×ˢ univ))
    (s : ℝ) {x : ℝ × ℝ × ℝ} (hx : x.1 ∈ I) (hxO : x.1 ∈ O) :
    ContDiffAt ℝ ∞ (uncurry (slideMap γ p g A ρ)) (s, x) := by
  have hσ : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.1 * ρ y.2.1) (s, x) :=
    (contDiff_fst.mul (hρ.comp contDiff_snd.fst)).contDiffAt
  have hgx : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => g y.2.1) (s, x) :=
    ContDiffAt.comp (g := g) (s, x) (hg.contDiffAt (hI.mem_nhds hx)) contDiff_snd.fst.contDiffAt
  have hAx : ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ × ℝ × ℝ => A (y.1 * ρ y.2.1) y.2.1 (y.2.2 - g y.2.1)) (s, x) :=
    ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2)
      (f := fun y : ℝ × ℝ × ℝ × ℝ => (y.1 * ρ y.2.1, y.2.1, y.2.2 - g y.2.1)) (s, x)
      (hA.contDiffAt ((isOpen_univ.prod (hO.prod isOpen_univ)).mem_nhds
        ⟨mem_univ _, hxO, mem_univ _⟩))
      (hσ.prodMk (contDiff_snd.fst.contDiffAt.prodMk (contDiff_snd.snd.contDiffAt.sub hgx)))
  exact contDiff_snd.fst.contDiffAt.prodMk (((hγ.contDiffAt.comp (s, x) hσ).add
    ((contDiffAt_const.sub hσ).smul (hgx.sub contDiffAt_const))).add hAx)

/-- Across the graph the differential of sliding is the linear part. -/
theorem fderiv_slideMap_across (hA : ∀ s t (c : ℝ) w, A s t (c • w) = c • A s t w) {s t : ℝ}
    (hd : DifferentiableAt ℝ (slideMap γ p g A ρ s) (t, g t)) (w : ℝ × ℝ) :
    fderiv ℝ (slideMap γ p g A ρ s) (t, g t) ((0 : ℝ), w) = ((0 : ℝ), A (s * ρ t) t w) := by
  have hl : HasDerivAt (fun h : ℝ => ((t, g t) : ℝ × ℝ × ℝ) + h • ((0 : ℝ), w))
      ((0 : ℝ), w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), w)).const_add (t, g t)
  have hd' : DifferentiableAt ℝ (slideMap γ p g A ρ s)
      (((t, g t) : ℝ × ℝ × ℝ) + (0 : ℝ) • ((0 : ℝ), w)) := by
    simpa using hd
  have h1 := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun h : ℝ => ((t, slidePoint γ p g (s * ρ t) t) : ℝ × ℝ × ℝ) +
      h • ((0 : ℝ), A (s * ρ t) t w)) ((0 : ℝ), A (s * ρ t) t w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), A (s * ρ t) t w)).const_add
      (t, slidePoint γ p g (s * ρ t) t)
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun h => by
    simp [slideMap, hA]))
  simpa using h3

/-- Where the bump is one the graph becomes the line along the edge. -/
theorem fderiv_slideMap_along (hA : ∀ s t (c : ℝ) w, A s t (c • w) = c • A s t w) {t : ℝ}
    (hρ : ∀ᶠ x in 𝓝 t, ρ x = 1) (hd : DifferentiableAt ℝ (slideMap γ p g A ρ 1) (t, g t))
    (hg : DifferentiableAt ℝ g t) :
    fderiv ℝ (slideMap γ p g A ρ 1) (t, g t) ((1 : ℝ), deriv g t) = (1, 0, 0) := by
  have h1 := hd.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, g x)) t
    ((hasDerivAt_id t).prodMk hg.hasDerivAt)
  have h2 : HasDerivAt (fun x : ℝ => ((x, γ 1) : ℝ × ℝ × ℝ)) (1, 0, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (γ 1))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [hρ] with x hx
  simp [slideMap_graph hA, slidePoint, hx]

end Slide

/-- A window round the level on which sliding graphs stay apart inside the cross section. -/
theorem exists_slideWindow {n : ℕ} {p : Fin n → ℝ × ℝ} {g γ : Fin n → ℝ → ℝ × ℝ}
    {O' : Fin n → Set ℝ} {t₀ δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hgc : ∀ i, ContDiffOn ℝ ∞ (g i) (Ioo (t₀ - δ) (t₀ + δ))) (hg0 : ∀ i, g i t₀ = p i)
    (hγc : ∀ i, ContDiff ℝ ∞ (γ i))
    (hγ : ∀ σ, (Function.Injective fun i => γ i σ) ∧ ∀ i, γ i σ ∈ crossSection)
    (hO' : ∀ i, IsOpen (O' i)) (htO' : ∀ i, t₀ ∈ O' i) :
    ∃ η' > (0 : ℝ), ∀ t ∈ Ioo (t₀ - η') (t₀ + η'),
      t ∈ Ioo (t₀ - δ) (t₀ + δ) ∧ (∀ i, t ∈ O' i ∧ g i t ∈ Metric.ball (p i) ρ) ∧
        ∀ σ ∈ Icc (0 : ℝ) 1,
          (∀ i j, i ≠ j → slidePoint (γ i) (p i) (g i) σ t ≠ slidePoint (γ j) (p j) (g j) σ t) ∧
          ∀ i, slidePoint (γ i) (p i) (g i) σ t ∈ crossSection := by
  have hd : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hgat : ∀ i, ContinuousAt (g i) t₀ := fun i =>
    (hgc i).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hd)
  set P : Fin n → ℝ → ℝ → ℝ × ℝ := fun i => slidePoint (γ i) (p i) (g i) with hP
  have hPat : ∀ i σ, ContinuousAt (fun x : ℝ × ℝ => P i x.2 x.1) (t₀, σ) := fun i σ => by
    have h1 : ContinuousAt (fun x : ℝ × ℝ => g i x.1) (t₀, σ) :=
      ContinuousAt.comp' (g := g i) (hgat i) continuousAt_fst
    exact (((hγc i).continuous.comp continuous_snd).continuousAt).add
      (((continuous_const.sub continuous_snd).continuousAt).smul (h1.sub continuousAt_const))
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ) (t₀ + δ) ∧
      (∀ i, t ∈ O' i ∧ g i t ∈ Metric.ball (p i) ρ) ∧
        ∀ σ ∈ Icc (0 : ℝ) 1, (∀ i j, i ≠ j → P i σ t ≠ P j σ t) ∧
          ∀ i, P i σ t ∈ crossSection := by
    refine (isOpen_Ioo.eventually_mem hd).and ((eventually_all.2 fun i =>
      ((hO' i).eventually_mem (htO' i)).and ((hgat i).eventually_mem
        (Metric.isOpen_ball.mem_nhds (by rw [hg0]; exact Metric.mem_ball_self hρ)))).and ?_)
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ _ => ?_
    have e0 : ∀ i, P i σ t₀ = γ i σ := fun i => by simp [hP, slidePoint, hg0]
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      (eventually_all.2 fun i => (hPat i σ).eventually_mem
        (isOpen_crossSection.mem_nhds (by simp only [e0]; exact (hγ σ).2 i)))
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    filter_upwards [((hPat i σ).sub (hPat j σ)).eventually_ne
      (show P i σ t₀ - P j σ t₀ ≠ 0 by rw [e0, e0, sub_ne_zero]; exact (hγ σ).1.ne hij)]
      with x hx _ h using hx (sub_eq_zero.2 h)
  obtain ⟨η', hη', hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  exact ⟨η', hη', fun t ht => hb t (by rwa [Real.ball_eq_Ioo])⟩

/-- The sliding maps of graphs, each given on the ball round its place at the level. -/
theorem exists_slideField {n : ℕ} {p : Fin n → ℝ × ℝ} {r η : ℝ} {t₀ : ℝ}
    (huniq : ∀ i j, ∀ w ∈ Metric.ball (p i) r, w ∈ Metric.ball (p j) r → i = j)
    (F : Fin n → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hF : ∀ i s x, x.1 ∈ Ioo (t₀ - η) (t₀ + η) → ContDiffAt ℝ ∞ (uncurry (F i)) (s, x)) :
    ∃ f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ i s x, x.2 ∈ Metric.ball (p i) r → f s x = F i s x ∧ f s =ᶠ[𝓝 x] F i s) ∧
      ContDiffOn ℝ ∞ (uncurry f)
        (univ ×ˢ Ioo (t₀ - η) (t₀ + η) ×ˢ ⋃ i, Metric.ball (p i) r) := by
  classical
  set f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s x =>
    if h : ∃ i, x.2 ∈ Metric.ball (p i) r then F h.choose s x else x with hf
  have hfi : ∀ i s x, x.2 ∈ Metric.ball (p i) r → f s x = F i s x := fun i s x hx => by
    have h : ∃ j, x.2 ∈ Metric.ball (p j) r := ⟨i, hx⟩
    simp only [hf, dif_pos h, huniq _ _ _ h.choose_spec hx]
  refine ⟨f, fun i s x hx => ⟨hfi i s x hx, ?_⟩, ?_⟩
  · filter_upwards [(Metric.isOpen_ball.preimage continuous_snd).mem_nhds
      (show x ∈ Prod.snd ⁻¹' Metric.ball (p i) r from hx)] with y hy using hfi i s y hy
  · rintro ⟨s, x⟩ ⟨-, hxt, hxw⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxw
    refine ((hF i s x hxt).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(Metric.isOpen_ball.preimage continuous_snd.snd).mem_nhds
      (show (s, x) ∈ (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2) ⁻¹' Metric.ball (p i) r from hi)] with q hq
    exact hfi i q.1 q.2 hq

/-- Maps given near graphs over an interval of lengths, that keep the lengths on the graphs and
are the identity at the start and away from the level, extend to a supported family. -/
theorem exists_graphExtension {n : ℕ} {g : Fin n → ℝ → ℝ × ℝ} {t₀ η η' r : ℝ} (hη : 0 < η)
    (hηη' : 4 * η < η') (hgc : ∀ i, ContinuousOn (g i) (Icc (t₀ - 4 * η) (t₀ + 4 * η)))
    (hball : ∀ i, ∀ t ∈ Icc (t₀ - 4 * η) (t₀ + 4 * η), g i t ∈ Metric.ball (g i t₀) r)
    (huniq : ∀ i j, ∀ w ∈ Metric.ball (g i t₀) r, w ∈ Metric.ball (g j t₀) r → i = j)
    (F : Fin n → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (P : Fin n → ℝ → ℝ → ℝ × ℝ)
    (hF : ∀ i s x, x.1 ∈ Ioo (t₀ - η') (t₀ + η') → ContDiffAt ℝ ∞ (uncurry (F i)) (s, x))
    (hF0 : ∀ i x, F i 0 x = x) (hFfix : ∀ i s x, 2 * η ≤ |x.1 - t₀| → F i s x = x)
    (hgraph : ∀ i s t, F i s (t, g i t) = (t, P i s t))
    (hder : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (t₀ - 4 * η) (t₀ + 4 * η),
      Bijective (fderiv ℝ (F i s) (t, g i t)))
    (hP : ∀ t ∈ Icc (t₀ - 4 * η) (t₀ + 4 * η), ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ i j, i ≠ j → P i s t ≠ P j s t) ∧ ∀ i, P i s t ∈ crossSection) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      Manifold.IsSupportedFamily (Ioo (t₀ - 3 * η) (t₀ + 3 * η) ×ˢ crossSection) Θ ∧
      ∀ i, ∀ t ∈ Icc (t₀ - 4 * η) (t₀ + 4 * η),
        Θ 1 (t, g i t) = (t, P i 1 t) ∧ Θ 1 =ᶠ[𝓝 (t, g i t)] F i 1 := by
  obtain ⟨f, hf, hfc⟩ := exists_slideField huniq F hF
  set K : Set (ℝ × ℝ × ℝ) := ⋃ i, (fun t => (t, g i t)) '' Icc (t₀ - 4 * η) (t₀ + 4 * η) with hK
  have hKc : IsCompact K := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk (hgc i))
  have hKW : K ⊆ Ioo (t₀ - η') (t₀ + η') ×ˢ ⋃ i, Metric.ball (g i t₀) r := by
    rintro x hx
    simp only [hK, mem_iUnion, mem_image] at hx
    obtain ⟨i, t, ht, rfl⟩ := hx
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_iUnion.2 ⟨i, hball i t ht⟩⟩
  have hfg : ∀ i s, ∀ t ∈ Icc (t₀ - 4 * η) (t₀ + 4 * η), f s (t, g i t) = (t, P i s t) :=
    fun i s t ht => (hf i s (t, g i t) (hball i t ht)).1.trans (hgraph i s t)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (O := Ioo (t₀ - 3 * η) (t₀ + 3 * η) ×ˢ crossSection) (V := {x | 2 * η < |x.1 - t₀|})
    hKc (isOpen_Ioo.prod (isOpen_iUnion fun _ => Metric.isOpen_ball)) hKW hfc
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
      rw [(hf i 0 x hi).1, hF0])
    (isOpen_Ioo.prod isOpen_crossSection)
    (isOpen_lt continuous_const ((continuous_fst.sub continuous_const).abs))
    (fun s x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2.2
      rw [(hf i s x hi).1, hFfix i s x (le_of_lt hx.1)])
    (fun s hs x hx y hy he => by
      simp only [hK, mem_iUnion, mem_image] at hx hy
      obtain ⟨i, t, ht, rfl⟩ := hx
      obtain ⟨j, t', ht', rfl⟩ := hy
      rw [hfg i s t ht, hfg j s t' ht', Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      by_cases hij : i = j
      · rw [hij]
      · exact absurd he ((hP t ht s hs).1 i j hij))
    (fun s hs x hx => by
      simp only [hK, mem_iUnion, mem_image] at hx
      obtain ⟨i, t, ht, rfl⟩ := hx
      rw [(hf i s (t, g i t) (hball i t ht)).2.fderiv_eq]
      exact hder i s hs t ht)
    (fun s hs x hx => by
      simp only [hK, mem_iUnion, mem_image] at hx
      obtain ⟨i, t, ht, rfl⟩ := hx
      by_cases h : |t - t₀| ≤ 2 * η
      · left
        rw [hfg i s t ht]
        obtain ⟨ha, hb⟩ := abs_le.1 h
        exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, (hP t ht s hs).2 i⟩
      · exact Or.inr (not_le.1 h))
  refine ⟨Θ, hΘ, fun i t ht => ?_⟩
  have hmem : (t, g i t) ∈ K := mem_iUnion.2 ⟨i, t, ht, rfl⟩
  refine ⟨by rw [hev.self_of_nhdsSet _ hmem 1, hτ1, hfg i 1 t ht], ?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.1 hev _ hmem,
    (hf i 1 (t, g i t) (hball i t ht)).2] with x hx hx'
  rw [hx 1, hτ1, hx']

/-- **Sliding graphs to lines.** Graphs over an interval of lengths with different places at a
level, with a vector along each, are slid to given lines near the level, the vectors to the
direction of the top sheet, by a supported family that keeps the lengths on the graphs. -/
theorem exists_slide {n : ℕ} {g m : Fin n → ℝ → ℝ × ℝ} {pos : Fin n → ℝ × ℝ} {t₀ δ : ℝ}
    (hδ : 0 < δ) (hpi : Function.Injective fun i => g i t₀) (hpm : ∀ i, g i t₀ ∈ crossSection)
    (hm0 : ∀ i, m i t₀ ≠ 0) (hgc : ∀ i, ContDiffOn ℝ ∞ (g i) (Ioo (t₀ - δ) (t₀ + δ)))
    (hmc : ∀ i, ContDiffOn ℝ ∞ (m i) (Ioo (t₀ - δ) (t₀ + δ)))
    (hpinj : Function.Injective pos) (hpmem : ∀ i, pos i ∈ crossSection) :
    ∃ (η : ℝ) (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), 0 < η ∧
      Ioo (t₀ - 3 * η) (t₀ + 3 * η) ⊆ Ioo (t₀ - δ) (t₀ + δ) ∧
      Manifold.IsSupportedFamily (Ioo (t₀ - 3 * η) (t₀ + 3 * η) ×ˢ crossSection) Θ ∧
      (∀ i, ∀ t ∈ Ioo (t₀ - 3 * η) (t₀ + 3 * η), (Θ 1 (t, g i t)).1 = t) ∧
      (∀ i j, ∀ t ∈ Ioo (t₀ - 3 * η) (t₀ + 3 * η), g i t = g j t → i = j) ∧
      ∀ i, ∀ t ∈ Icc (t₀ - η / 2) (t₀ + η / 2),
        (t, g i t) ∈ Ioo (t₀ - 3 * η) (t₀ + 3 * η) ×ˢ crossSection ∧
        Θ 1 (t, g i t) = (t, pos i) ∧
        fderiv ℝ (Θ 1) (t, g i t) ((1 : ℝ), deriv (g i) t) = (1, 0, 0) ∧
        ∃ b > (0 : ℝ), fderiv ℝ (Θ 1) (t, g i t) ((0 : ℝ), m i t) = (0, 0, b) := by
  obtain ⟨γ, hγc, hγ0, hγ1, hγ⟩ := exists_crossPaths hpi hpinj hpm hpmem
  have hA := fun i => exists_frameFamily (isOpen_Ioo (a := t₀ - δ) (b := t₀ + δ)) (hmc i)
    ⟨by linarith, by linarith⟩ (hm0 i)
  choose O' A hO' htO' _ hAc hA0 hAsmul hAinj hA1 using hA
  obtain ⟨r, hr, huniq⟩ := exists_separatingRadius hpi
  obtain ⟨η', hη', hgood⟩ := exists_slideWindow hδ hr hgc (fun _ => rfl) hγc hγ hO' htO'
  set η := η' / 5 with hηdef
  have hηpos : 0 < η := by positivity
  obtain ⟨ρ, hρc, hρ01, hρone, hρzero⟩ := exists_slabBump t₀ hηpos
  set F := fun i => slideMap (γ i) (g i t₀) (g i) (A i) ρ
  have hFc : ∀ i s x, x.1 ∈ Ioo (t₀ - η') (t₀ + η') → ContDiffAt ℝ ∞ (uncurry (F i)) (s, x) :=
    fun i s x hx => contDiffAt_slideMap (hγc i) hρc isOpen_Ioo (hgc i) (hO' i) (hAc i) s
      (hgood x.1 hx).1 ((hgood x.1 hx).2.1 i).1
  have hFd : ∀ i s t, t ∈ Ioo (t₀ - η') (t₀ + η') → DifferentiableAt ℝ (F i s) (t, g i t) :=
    fun i s t ht => (((hFc i s (t, g i t) ht).comp (t, g i t)
      (contDiffAt_const.prodMk contDiffAt_id)) :
        ContDiffAt ℝ ∞ (fun x => F i s x) (t, g i t)).differentiableAt (by simp)
  have hI4 : Icc (t₀ - 4 * η) (t₀ + 4 * η) ⊆ Ioo (t₀ - η') (t₀ + η') :=
    Icc_subset_Ioo (by linarith) (by linarith)
  have hI3 : Ioo (t₀ - 3 * η) (t₀ + 3 * η) ⊆ Icc (t₀ - 4 * η) (t₀ + 4 * η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_graphExtension hηpos (by linarith)
    (fun i => (hgc i).continuousOn.mono fun t ht => (hgood t (hI4 ht)).1)
    (fun i t ht => ((hgood t (hI4 ht)).2.1 i).2) huniq F
    (fun i s t => slidePoint (γ i) (g i t₀) (g i) (s * ρ t) t) hFc
    (fun i x => by simp [F, slideMap, slidePoint, hγ0, hA0])
    (fun i s x hx => by simp [F, slideMap, slidePoint, hρzero x.1 hx, hγ0, hA0])
    (fun i s t => slideMap_graph (hAsmul i) s t)
    (fun i s _ t ht => bijective_fderiv_slice (hFd i s t (hI4 ht))
      (Eventually.of_forall fun _ => rfl) (hAinj i _ t)
      (fderiv_slideMap_across (hAsmul i) (hFd i s t (hI4 ht))))
    (fun t ht s hs => (hgood t (hI4 ht)).2.2 _ ⟨mul_nonneg hs.1 (hρ01 t).1,
      mul_le_one₀ hs.2 (hρ01 t).1 (hρ01 t).2⟩)
  have hΘg : ∀ i t, t ∈ Ioo (t₀ - 3 * η) (t₀ + 3 * η) →
      Θ 1 (t, g i t) = (t, slidePoint (γ i) (g i t₀) (g i) (ρ t) t) ∧
        Θ 1 =ᶠ[𝓝 (t, g i t)] F i 1 := fun i t ht =>
    ⟨by rw [(hΘ' i t (hI3 ht)).1, one_mul], (hΘ' i t (hI3 ht)).2⟩
  refine ⟨η, Θ, hηpos, fun t ht => (hgood t (hI4 (hI3 ht))).1, hΘ,
    fun i t ht => by rw [(hΘg i t ht).1], fun i j t ht he => huniq i j _
      ((hgood t (hI4 (hI3 ht))).2.1 i).2 (he ▸ ((hgood t (hI4 (hI3 ht))).2.1 j).2),
    fun i t ht => ?_⟩
  have ht3 : t ∈ Ioo (t₀ - 3 * η) (t₀ + 3 * η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htη := hI4 (hI3 ht3)
  have hρ1 : ρ t = 1 := hρone t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hρev : ∀ᶠ x in 𝓝 t, ρ x = 1 := by
    filter_upwards [Ioo_mem_nhds (show t₀ - η < t by linarith [ht.1])
      (show t < t₀ + η by linarith [ht.2])] with x hx
    exact hρone x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨hval, hevF⟩ := hΘg i t ht3
  have hval' : Θ 1 (t, g i t) = (t, pos i) := by
    rw [hval, hρ1]
    simp [slidePoint, hγ1]
  obtain ⟨b, hb, hAb⟩ := hA1 i t ((hgood t htη).2.1 i).1
  refine ⟨(hΘ.mem_iff 1 _).1 (by rw [hval']; exact ⟨ht3, hpmem i⟩), hval', ?_, b, hb, ?_⟩
  · rw [hevF.fderiv_eq]
    exact fderiv_slideMap_along (hAsmul i) hρev (hFd i 1 t htη)
      (((hgc i).contDiffAt (isOpen_Ioo.mem_nhds (hgood t htη).1)).differentiableAt (by simp))
  · rw [hevF.fderiv_eq, fderiv_slideMap_across (hAsmul i) (hFd i 1 t htη), hρ1, one_mul, hAb]

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {G : ThickGraph Γ} {S : Shape C} {e : E}

/-- **Straightening near a regular level.** -/
theorem exists_straightened (hS : S.IsLoose) (hsub : shapePoints S ⊆ G.trimmedCore) {t₀ : ℝ}
    (hlev : IsRegularLevel (G.bandMap e) S t₀) (pos : ∀ n, Fin n → ℝ × ℝ)
    (hpinj : ∀ n, Function.Injective (pos n)) (hpmem : ∀ n i, pos n i ∈ crossSection) :
    ∃ (n : ℕ) (R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (η : ℝ), 0 < η ∧
      Icc (t₀ - η) (t₀ + η) ⊆ Ioo (1 / 4 : ℝ) (3 / 4) ∧
      Manifold.IsSupportedFamily (G.bandMap e '' bandCoreDom) R ∧
      IsStraightOn G e (Icc (t₀ - η) (t₀ + η)) (range (pos n)) (S.move (R 1)) := by
  obtain ⟨n, _, up, g, m, δ, hδ, hδI, hpi, hdat, hnosq, hcover, hstrand⟩ :=
    exists_crossings (G.bandMap_positive e) hS (fun q hq ht hqS =>
      (G.mem_bandCoreDom_of_mem_trimmedCore hq ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (hsub hqS)).2) hlev
  choose hpm hm0 hgc hmc hgS using hdat
  obtain ⟨η, Θ, hη, hIδ, hΘ, hfst, huniq, hmid⟩ :=
    exists_slide hδ hpi hpm hm0 hgc hmc (hpinj n) (hpmem n)
  set O : Set (ℝ × ℝ × ℝ) := Ioo (t₀ - 3 * η) (t₀ + 3 * η) ×ˢ crossSection with hOdef
  have hI01 : ∀ t ∈ Ioo (t₀ - 3 * η) (t₀ + 3 * η), t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun t ht =>
    hδI (Ioo_subset_Icc_self (hIδ ht))
  have hOcore : O ⊆ bandCoreDom := prod_mono (fun t ht => by
    have := hI01 t ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩) Subset.rfl
  have hOd : O ⊆ bandDom := hOcore.trans bandCoreDom_subset
  obtain ⟨R, hR, hRB⟩ :=
    G.exists_bandFamily e (isOpen_Ioo.prod isOpen_crossSection) hOd hΘ
  have hJ : Icc (t₀ - η / 2) (t₀ + η / 2) ⊆ Ioo (t₀ - 3 * η) (t₀ + 3 * η) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  -- points of the data moved into the slab
  have hback : ∀ x ∈ shapePoints S, ∀ q ∈ Icc (t₀ - η / 2) (t₀ + η / 2) ×ˢ crossSection,
      R 1 x = G.bandMap e q → ∃ i, x = G.bandMap e (q.1, g i q.1) ∧ (q.1, g i q.1) ∈ O ∧
        q.2 = pos n i := by
    intro x hx q hq he
    have hqO : q ∈ O := ⟨hJ hq.1, hq.2⟩
    obtain ⟨p', hp', rfl⟩ : x ∈ G.bandMap e '' O :=
      (hR.mem_iff 1 x).1 (he ▸ mem_image_of_mem _ hqO)
    rw [hRB 1 p' hp'] at he
    have hΘp := (G.bandMap_positive e).injOn (hOd (hΘ.mapsTo 1 hp')) (hOd hqO) he
    obtain ⟨i, hi⟩ := hcover p' (hOd hp') (hIδ hp'.1) hx
    have hpe : p' = (p'.1, g i p'.1) := Prod.ext rfl hi
    have ht : p'.1 = q.1 := by rw [← hΘp, hpe, hfst i p'.1 hp'.1]
    rw [hpe, ht] at hΘp
    refine ⟨i, by rw [← ht, ← hpe], by rw [← ht, ← hpe]; exact hp', ?_⟩
    rw [(hmid i q.1 hq.1).2.1] at hΘp
    exact (congrArg Prod.snd hΘp).symm
  refine ⟨n, R, η / 2, by positivity, fun t ht => hI01 t (hJ ht),
    hR.mono (image_mono hOcore), fun c x hx hm => ?_, ?_, fun r s hs q hq he => ?_⟩
  · obtain ⟨q, hq, he⟩ := hm
    obtain ⟨i, hi, hiO, -⟩ := hback _ (plaque_mem_shapePoints (S := S) c hx) q hq he.symm
    exact hnosq c x hx (q.1, g i q.1) (hOd hiO) (hIδ (hJ hq.1)) hi
  · rw [shapePoints_move]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, q, hq, he⟩
      obtain ⟨i, -, -, hi⟩ := hback x hx q hq he.symm
      exact ⟨q, ⟨hq.1, i, hi.symm⟩, he⟩
    · rintro _ ⟨q, ⟨hq1, i, hi⟩, rfl⟩
      obtain ⟨hiO, hΘi, -⟩ := hmid i q.1 hq1
      refine ⟨⟨G.bandMap e (q.1, g i q.1), hgS i q.1 (hIδ (hJ hq1)), ?_⟩,
        q, ⟨hq1, hi ▸ hpmem n i⟩, rfl⟩
      rw [hRB 1 _ hiO, hΘi, hi]
  · have he' : R 1 (S.strand r s) = G.bandMap e q := he
    obtain ⟨i, hi, hiO, hqi⟩ := hback _ (strand_mem_shapePoints (S := S) r hs) q hq he'
    set t := q.1 with htdef
    obtain ⟨j, -, hj, a, d, ha, hd1, hd2⟩ :=
      hstrand r s hs (t, g i t) (hOd hiO) (hIδ (hJ hq.1)) hi
    obtain rfl : i = j := huniq i j t (hJ hq.1) hj
    obtain ⟨-, hΘi, htan, b, hb, hnorm⟩ := hmid i t hq.1
    have hval : Θ 1 (t, g i t) = q := hΘi.trans (Prod.ext rfl hqi.symm)
    have hconj : R 1 ∘ G.bandMap e =ᶠ[𝓝 (t, g i t)] G.bandMap e ∘ Θ 1 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_crossSection).mem_nhds hiO] with x hxO
      simp only [Function.comp_apply, hRB 1 x hxO]
    have hqd : q ∈ bandDom := hOd ⟨hJ hq.1, hq.2⟩
    have hpush : ∀ w, fderiv ℝ (R 1) (G.bandMap e (t, g i t))
        (fderiv ℝ (G.bandMap e) (t, g i t) w) =
          fderiv ℝ (G.bandMap e) q (fderiv ℝ (Θ 1) (t, g i t) w) := fun w => by
      rw [G.fderiv_bandMap_conj (hOd hiO) (hval.symm ▸ hqd)
        ((hR.contDiff 1).differentiable (by simp) _) ((hΘ.contDiff 1).differentiable (by simp) _)
        hconj w, hval]
    refine ⟨a * outward (up i), b, d, mul_ne_zero ha.ne' (outward_ne_zero _), hb, ?_, ?_⟩
    · rw [show deriv (fun s => R 1 (S.strand r s)) s = _ from
        deriv_comp_space ((hR.contDiff 1).differentiable (by simp) _)
          ((hS.strand_contDiff r).differentiable (by simp) s), hd1, hi, hpush, map_smul, htan]
      simp
    · change fderiv ℝ (R 1) (S.strand r s) (S.framing r s) = _
      rw [hd2, hi, hpush, map_add, map_smul, htan, hnorm]
      simp

end LatticeConjectures.Skein
