/-
Arcs are moved inside a piece of a surface.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatDisks
import Canon.Tangle.Diagram

/-!
# Isotopies of arcs in a piece of a surface

An arc in a piece of a surface, the graph of a function, is moved to the graph of another function
by an isotopy of space.  It is given in coordinates of a slab around the piece.  If the piece
projects without folds to the plane of the diagram, the direction of the blackboard framing gives
such coordinates.

## Main definitions

* `Kirby.IsSlab`: coordinates near a piece of a surface.
* `Kirby.pieceSlab`: the coordinates for a piece that projects without folds.

## Main results

* `Kirby.exists_isSupportedFamily_levels`: the isotopy.
* `Kirby.fderiv_of_eventuallyEq_slab`: it keeps the direction across the piece and the direction of
  the arc.
-/

open Set Function Filter Metric Topology Manifold TangleB
open scoped ContDiff

noncomputable section

namespace Kirby

variable {p : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The slab around a piece of a surface: the point `(x, y, z)` goes to the point at the distance
`y` behind `p (x, z)`. -/
def pieceSlab (p : ℝ × ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p (q.1, q.2.2) + (0, q.2.1, 0)

theorem contDiff_pieceSlab (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (pieceSlab p) := by
  unfold pieceSlab
  exact (hp.comp (contDiff_fst.prodMk contDiff_snd.snd)).add
    (contDiff_const.prodMk (contDiff_snd.fst.prodMk contDiff_const))

theorem fderiv_pieceSlab (hp : ContDiff ℝ ∞ p) (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (pieceSlab p) q v =
      fderiv ℝ p (q.1, q.2.2) (v.1, v.2.2) + (0, v.2.1, 0) := by
  have h1 := (hp.differentiable (by simp) (q.1, q.2.2)).hasFDerivAt.comp q
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt)
  have h2 := ((hasFDerivAt_const (0 : ℝ) q).prodMk (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) q)))
  rw [show fderiv ℝ (pieceSlab p) q = _ from (h1.add h2).fderiv]
  simp

/-- A piece without folds has a slab around it. -/
theorem det_fderiv_pieceSlab_ne_zero (hp : ContDiff ℝ ∞ p) {q : ℝ × ℝ × ℝ}
    (hq : Injective (fderiv ℝ (proj ∘ p) (q.1, q.2.2))) :
    LinearMap.det (fderiv ℝ (pieceSlab p) q : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ≠ 0 := by
  refine fun h0 => ?_
  have hker := (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  refine hker ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
  have hv' : fderiv ℝ p (q.1, q.2.2) (v.1, v.2.2) + (0, v.2.1, 0) = 0 := by
    rw [← fderiv_pieceSlab hp]
    exact hv
  have hpr := (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.comp (q.1, q.2.2)
      (hp.differentiable (by simp) (q.1, q.2.2)).hasFDerivAt).fderiv
  have e : fderiv ℝ (proj ∘ p) (q.1, q.2.2) (v.1, v.2.2) = 0 := by
    refine (congrArg (· (v.1, v.2.2)) hpr).trans (Prod.ext ?_ ?_)
    · simpa using congrArg Prod.fst hv'
    · simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv'
  have e' := hq (e.trans (map_zero _).symm)
  rw [e', map_zero, zero_add] at hv'
  exact Prod.ext (Prod.ext_iff.1 e').1 (Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 hv').2).1
    (Prod.ext_iff.1 e').2)

/-- The strip between the graphs of two functions over an interval. -/
def graphStrip (f g : ℝ → ℝ) (s : Set ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ s ∧ q.2 ∈ uIcc (f q.1) (g q.1)}

theorem isCompact_graphStrip {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {s : Set ℝ}
    (hs : IsCompact s) : IsCompact (graphStrip f g s) := by
  have h : graphStrip f g s =
      (fun q : ℝ × ℝ => (q.1, f q.1 + q.2 * (g q.1 - f q.1))) '' s ×ˢ Icc 0 1 := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      rw [← segment_eq_uIcc, segment_eq_image'] at h2
      obtain ⟨t, ht, e⟩ := h2
      exact ⟨(q.1, t), ⟨h1, ht⟩, Prod.ext rfl e⟩
    · rintro ⟨⟨x, t⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨h1, ?_⟩
      rw [← segment_eq_uIcc, segment_eq_image']
      exact ⟨t, h2, rfl⟩
  rw [h]
  exact (hs.prod isCompact_Icc).image (by fun_prop)

/-- The map `A` gives coordinates `(x, y, z)` near the part `R` of the plane `y = 0`. -/
def IsSlab (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (R : Set (ℝ × ℝ)) : Prop :=
  ContDiff ℝ ∞ A ∧ InjOn (fun q : ℝ × ℝ => A (q.1, 0, q.2)) R ∧ ∀ q ∈ R,
    LinearMap.det (fderiv ℝ A (q.1, 0, q.2) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) ≠ 0

theorem IsSlab.mono {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R R' : Set (ℝ × ℝ)} (h : IsSlab A R)
    (hR : R' ⊆ R) : IsSlab A R' :=
  ⟨h.1, h.2.1.mono hR, fun q hq => h.2.2 q (hR hq)⟩

theorem isSlab_pieceSlab (hp : ContDiff ℝ ∞ p) {R : Set (ℝ × ℝ)} (hinj : InjOn p R)
    (hd : ∀ q ∈ R, Injective (fderiv ℝ (proj ∘ p) q)) : IsSlab (pieceSlab p) R :=
  ⟨contDiff_pieceSlab hp, hinj.congr fun q _ => by simp [pieceSlab],
    fun q hq => det_fderiv_pieceSlab_ne_zero hp (hd q hq)⟩

variable {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {f g : ℝ → ℝ}

/-- **Arcs in a slab.**  In the coordinates `(x, y, z)` near a strip in the plane `y = 0` an arc is
the graph of a function `f`.  It is moved to the graph of the function `g`, along `z`, by an isotopy
of space.  The coordinate `x` is kept, so the isotopy carries sets which consist of levels of this
coordinate to themselves. -/
theorem exists_isSupportedFamily_levels (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {I J : Set ℝ}
    (hI : IsCompact I) (hJ : IsClosed J) (hfg : ∀ x ∉ J, f x = g x)
    (hA : IsSlab A (graphStrip f g I)) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hAN : ∀ q ∈ graphStrip f g (I ∩ J), (q.1, 0, q.2) ∈ N) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily (A '' N) Θ ∧
      (∀ x ∈ I, ∀ᶠ q in 𝓝 (x, 0, f x), Θ 1 (A q) = A (q.1, q.2.1, q.2.2 + (g q.1 - f q.1))) ∧
      ∀ Δ : Set (ℝ × ℝ × ℝ), (∀ q ∈ N, ∀ q' ∈ N, q.1 = q'.1 → A q ∈ Δ → A q' ∈ Δ) →
        Θ 1 '' Δ = Δ := by
  let S : Set (ℝ × ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, 0, q.2)) '' graphStrip f g I
  have hS : IsCompact S := (isCompact_graphStrip hf.continuous hg.continuous hI).image (by fun_prop)
  obtain ⟨Ω, hΩ, hSΩ, hΩinj, -, hΩbij⟩ := exists_isOpen_embedded hA.1 hS isOpen_univ (by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
      rw [hA.2.1 hq hq' h]) (fun _ _ => mem_univ _) (by
      rintro _ ⟨q, hq, rfl⟩
      exact hA.2.2 q hq)
  have hO' : IsOpen (Ω ∩ N) := hΩ.inter hN
  have hK : IsCompact ((fun x => (x, (0 : ℝ), f x)) '' I) :=
    hI.image (continuous_id.prodMk (continuous_const.prodMk hf.continuous))
  have hfg' : ContDiff ℝ ∞ fun x => g x - f x := hg.sub hf
  have hF : ∀ (s : ℝ) (q v : ℝ × ℝ × ℝ),
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + s * (g q.1 - f q.1))) q v =
        (v.1, v.2.1, v.2.2 + s * (deriv (fun x => g x - f x) q.1 * v.1)) := fun s q v => by
    have h1 := (hfg'.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    have h2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := q) |>.prodMk
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.add (h1.const_mul s)))
    refine (congrArg (· v) h2.fderiv).trans ?_
    simp
  obtain ⟨C, τ, hC, hCs, -, -, hτ1, -, hCτ⟩ := exists_supportedFamily_extending hK isOpen_univ
    (subset_univ _) (f := fun s q => (q.1, q.2.1, q.2.2 + s * (g q.1 - f q.1)))
    (O := Ω ∩ N) (V := {q | q.1 ∉ J}) (by
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => g q.2.1 - f q.2.1 :=
        hfg'.comp contDiff_snd.fst
      exact (contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
        (contDiff_snd.snd.snd.add (contDiff_fst.mul h1)))).contDiffOn)
    (fun q _ => by simp) hO' (hJ.isOpen_compl.preimage continuous_fst)
    (fun s q hq => by simp [hfg q.1 hq.1]) (fun s _ q _ q' _ h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [h1] at h3
      exact Prod.ext h1 (Prod.ext h2 (add_right_cancel h3))) (fun s _ q _ => by
      refine ⟨fun v v' h => ?_, fun w => ⟨(w.1, w.2.1, w.2.2 -
        s * (deriv (fun x => g x - f x) q.1 * w.1)), ?_⟩⟩
      · simp only [hF, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        rw [h1] at h3
        exact Prod.ext h1 (Prod.ext h2 (add_right_cancel h3))
      · simp [hF]) (by
      rintro s hs _ ⟨x, hx, rfl⟩
      by_cases hxJ : x ∈ J
      · have hz : f x + s * (g x - f x) ∈ uIcc (f x) (g x) := by
          rw [← segment_eq_uIcc, segment_eq_image']
          exact ⟨s, hs, rfl⟩
        exact Or.inl ⟨hSΩ ⟨(x, f x + s * (g x - f x)), ⟨hx, hz⟩, rfl⟩,
          hAN (x, f x + s * (g x - f x)) ⟨⟨hx, hxJ⟩, hz⟩⟩
      · exact Or.inr hxJ)
  have hC1 : ∀ q, (C 1 q).1 = q.1 := fun q => by
    have h := hCs (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q.1 (1, 0, 0) rfl
      (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) (by simp [Prod.norm_def]))
      (fun _ _ _ _ => Iff.rfl) 1 q
    simp only [ContinuousLinearMap.coe_fst', sub_self, sign_zero, sign_eq_zero_iff] at h
    exact sub_eq_zero.1 h
  obtain ⟨R, hR, hRC⟩ := hC.exists_conj hO' hA.1.contDiffOn
    (hΩinj.mono inter_subset_left) fun q hq => hΩbij q hq.1
  have hRC' : ∀ q ∈ Ω, R 1 (A q) = A (C 1 q) := fun q hq => by
    by_cases hq' : q ∈ Ω ∩ N
    · exact hRC 1 q hq'
    · rw [hC.eq_of_notMem 1 hq', hR.eq_of_notMem 1]
      rintro ⟨q', h', e⟩
      rw [← hΩinj h'.1 hq e] at hq'
      exact hq' h'
  refine ⟨R, hR.mono (image_mono inter_subset_right), fun x hx => ?_, fun Δ hΔ => ?_⟩
  · have hx' : (x, (0 : ℝ), f x) ∈ Ω := hSΩ ⟨(x, f x), ⟨hx, left_mem_uIcc⟩, rfl⟩
    filter_upwards [hΩ.mem_nhds hx', eventually_nhdsSet_iff_forall.1 hCτ _ ⟨x, hx, rfl⟩]
      with q h₁ h₂
    rw [hRC' q h₁, h₂, hτ1, one_mul]
  · have h : ∀ v, R 1 v ∈ Δ ↔ v ∈ Δ := fun v => by
      by_cases hv : v ∈ A '' (Ω ∩ N)
      · obtain ⟨q, hq, rfl⟩ := hv
        have hq' := hC.mapsTo 1 hq
        rw [hRC 1 q hq]
        exact ⟨hΔ _ hq'.2 _ hq.2 (hC1 q), hΔ _ hq.2 _ hq'.2 (hC1 q).symm⟩
      · rw [hR.eq_of_notMem 1 hv]
    refine Subset.antisymm (image_subset_iff.2 fun v hv => (h v).2 hv) fun v hv => ?_
    obtain ⟨w, rfl⟩ := (hR.bijective 1).2 v
    exact mem_image_of_mem _ ((h w).1 hv)

/-- A map that moves a slab along `z` carries the direction `y` at the graph of `f` to that at the
graph of `g`, and the velocity of the first graph to that of the second. -/
theorem fderiv_of_eventuallyEq_slab (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h) {x : ℝ}
    (e : ∀ᶠ q in 𝓝 (x, 0, f x), h (A q) = A (q.1, q.2.1, q.2.2 + (g q.1 - f q.1))) :
    h (A (x, 0, f x)) = A (x, 0, g x) ∧
      fderiv ℝ h (A (x, 0, f x)) (fderiv ℝ A (x, 0, f x) (0, 1, 0)) =
        fderiv ℝ A (x, 0, g x) (0, 1, 0) ∧
      fderiv ℝ h (A (x, 0, f x)) (deriv (fun x => A (x, 0, f x)) x) =
        deriv (fun x => A (x, 0, g x)) x := by
  have e0 := e.self_of_nhds
  simp only [add_sub_cancel] at e0
  have hAd : Differentiable ℝ A := hA.differentiable (by simp)
  refine ⟨e0, ?_, ?_⟩
  · have h1 (z : ℝ) : HasDerivAt (fun y => A (x, y, z)) (fderiv ℝ A (x, 0, z) (0, 1, 0)) 0 :=
      (hAd _).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) x).prodMk
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)))
    refine ((hh _).hasFDerivAt.comp_hasDerivAt 0 (h1 (f x))).unique
      ((h1 (g x)).congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun y : ℝ => (x, y, f x)) (𝓝 0) (𝓝 (x, 0, f x)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [hc.eventually e] with y hy
    simpa using hy
  · have h1 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Differentiable ℝ fun x => A (x, 0, g x) :=
      (hA.comp (contDiff_id.prodMk (contDiff_const.prodMk hg))).differentiable (by simp)
    refine ((hh _).hasFDerivAt.comp_hasDerivAt x (h1 hf x).hasDerivAt).unique
      ((h1 hg x).hasDerivAt.congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun y : ℝ => (y, (0 : ℝ), f y)) (𝓝 x) (𝓝 (x, 0, f x)) :=
      (continuous_id.prodMk (continuous_const.prodMk hf.continuous)).tendsto x
    filter_upwards [hc.eventually e] with y hy
    simpa using hy

end Kirby

end
