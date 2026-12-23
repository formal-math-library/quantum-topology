/-
The zeros of two complex functions are thin.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Arc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Cover
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Branched
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Lift
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The singular points are thin

Two complex functions on a closed manifold of dimension three, without common zeros and with simple
zeros only, make it an orbifold over which their square roots are smooth.  Near a singular point the
zeros of one of the roots are a curve, so the singular points are a thin set.

## Main result

* `FurtherProofs.Orbifold.IsHopfSpace.isThin`: the theorem.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter Function Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- If a linear function tells the critical directions of a function apart, then near a point its
zeros lie on a Lipschitz curve. -/
private theorem exists_curve_of_functional [I.Boundaryless] [IsManifold I ∞ N] {F W : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {b : N → F} {e : N → W} {y : N} (hb : ContMDiffAt I 𝓘(ℝ, F) ∞ b y)
    (he : ContMDiffAt I 𝓘(ℝ, W) ∞ e y) {l : E →L[ℝ] ℝ}
    (hl : ∀ v : E, mvfderiv I b y v = 0 → l v = 0 → v = 0) :
    ∃ U ∈ 𝓝 y, ∃ (c : ℝ → W) (K : ℝ≥0), LipschitzWith K c ∧
      ∀ z ∈ U, b z = 0 → ∃ s ∈ Icc (0 : ℝ) 1, e z = c s := by
  set φ := extChartAt I y
  have hφ : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ y) :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt (extChartAt_target_mem_nhds y)
  have hb' : ContDiffAt ℝ ∞ (b ∘ φ.symm) (φ y) := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (φ y) (by rwa [extChartAt_to_inv]) hφ)
  have he' : ContDiffAt ℝ ∞ (e ∘ φ.symm) (φ y) := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (φ y) (by rwa [extChartAt_to_inv]) hφ)
  have h1 : fderiv ℝ (b ∘ φ.symm) (φ y) = mvfderiv I b y :=
    (hasFDerivAt_comp_extChartAt_symm (hb.mdifferentiableAt (by simp)) rfl).fderiv
  obtain ⟨k, hk, V, hV, hVk⟩ := InstantonKnot.exists_nhds_norm_sub_le
    ((hb'.hasStrictFDerivAt (by simp)).prodMk l.hasStrictFDerivAt)
      ((injective_iff_map_eq_zero _).2 fun v hv =>
        hl v ((congrArg (fun L : E →L[ℝ] F => L v) h1).symm.trans (congrArg Prod.fst hv))
          (congrArg Prod.snd hv))
  obtain ⟨K, V', hV', hK⟩ := (he'.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  set A := {x ∈ V ∩ V' | b (φ.symm x) = 0}
  have hA : ∀ x ∈ A, ∀ x' ∈ A, dist x x' ≤ k * dist (l x) (l x') := fun x hx x' hx' => by
    have h2 := hVk x hx.1.1 x' hx'.1.1
    simpa [hx.2, hx'.2, dist_eq_norm] using h2
  have hAi : InjOn l A := fun x hx x' hx' h => dist_le_zero.1 (by simpa [h] using hA x hx x' hx')
  have hAe (x : E) (hx : x ∈ A) : ((e ∘ φ.symm) ∘ invFunOn l A) (l x) = e (φ.symm x) :=
    congrArg (e ∘ φ.symm) (hAi.leftInvOn_invFunOn hx)
  have h2 : LipschitzOnWith (K * k.toNNReal) ((e ∘ φ.symm) ∘ invFunOn l A) (l '' A) := by
    refine .of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    rw [hAe x hx, hAe x' hx', NNReal.coe_mul, Real.coe_toNNReal k hk.le, mul_assoc]
    exact (hK.dist_le_mul x hx.1.2 x' hx'.1.2).trans
      (mul_le_mul_of_nonneg_left (hA x hx x' hx') K.2)
  obtain ⟨c, hc, hcA⟩ := h2.extend_finite_dimension
  have h3 : ∀ᶠ x in 𝓝 (φ y), x ∈ V ∩ V' ∧ |l x - l (φ y)| < 1 / 2 :=
    Filter.Eventually.and (inter_mem hV hV')
      ((l.continuous.sub continuous_const).abs.continuousAt.eventually_lt_const (by simp))
  refine ⟨_, inter_mem (extChartAt_source_mem_nhds (I := I) y)
    ((continuousAt_extChartAt (I := I) y).eventually h3), fun s => c (s + (l (φ y) - 1 / 2)), _,
    .of_dist_le_mul fun s t => (hc.dist_le_mul _ _).trans_eq (by rw [dist_add_right]),
    fun z hz hbz => ⟨l (φ z) - l (φ y) + 1 / 2, ?_, ?_⟩⟩
  · have h4 := abs_lt.1 hz.2.2
    exact ⟨by linarith, by linarith⟩
  · have h4 : φ z ∈ A := ⟨hz.2.1, by rwa [φ.left_inv hz.1]⟩
    have h5 := (hAe _ h4).symm.trans (hcA (mem_image_of_mem l h4))
    rw [φ.left_inv hz.1] at h5
    exact h5.trans (congrArg c (by ring))

/-- In dimension three a linear function tells the critical directions of a square root apart at a
zero of it, if the zeros of the function are simple. -/
private theorem exists_functional {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {p : N → M}
    {y : N} {b b' : N → ℂ} {f f' : M → ℂ} (hn : finrank ℝ E = 3) (hp : MDifferentiableAt I I p y)
    (hb : MDifferentiableAt I 𝓘(ℝ, ℂ) b y) (hb' : MDifferentiableAt I 𝓘(ℝ, ℂ) b' y)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (p y)) (hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f' (p y))
    (h : ∀ᶠ z in 𝓝 y, b z ^ 2 = f (p z)) (h' : ∀ᶠ z in 𝓝 y, b' z ^ 2 = f' (p z)) (h0 : b y = 0)
    (h0' : b' y ≠ 0) (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) f (p y)))
    (hi : ∀ v : E, mfderiv I I p y v = 0 → mvfderiv I b y v = 0 → mvfderiv I b' y v = 0 → v = 0) :
    ∃ l : E →L[ℝ] ℝ, ∀ v : E, mvfderiv I b y v = 0 → l v = 0 → v = 0 := by
  let A : E →L[ℝ] ℂ := mvfderiv I f (p y)
  let P : E →L[ℝ] E := mfderiv I I p y
  have h1 : finrank ℝ A.toLinearMap.ker = 1 := by
    have := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (show Surjective A.toLinearMap from hs), finrank_top,
      Complex.finrank_real_complex, hn] at this
    omega
  obtain ⟨w, hw, hw'⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨a, ha⟩ := SeparatingDual.exists_eq_one (R := ℝ) (x := (w : E)) (by simpa using hw)
  refine ⟨a.comp P, fun v hv hav => ?_⟩
  have h2 : A (P v) = 0 := (mvfderiv_eq_of_sq hp hb hf h v).trans (by rw [h0, mul_zero, zero_mul])
  obtain ⟨c, hc⟩ := hw' ⟨P v, h2⟩
  have h3 : c • (w : E) = P v := congrArg Subtype.val hc
  have h4 : c = 0 := by
    have h4 : a (P v) = 0 := hav
    rwa [← h3, map_smul, ha, smul_eq_mul, mul_one] at h4
  have h5 : P v = 0 := by rw [← h3, h4, zero_smul]
  refine hi v h5 hv ?_
  have h6 := mvfderiv_eq_of_sq hp hb' hf' h' v
  rw [show mfderiv I I p y v = 0 from h5, map_zero] at h6
  simpa [h0'] using h6.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [OrbifoldSpace I M] [I.Boundaryless]
  {ψ : M → ℂ × ℂ}

/-- Near a zero of one of the two functions the zeros of both lie on a Lipschitz curve. -/
private theorem IsHopfSpace.exists_curve (h : IsHopfSpace I ψ) (hψ : IsHopfMap I ψ)
    (hn : finrank ℝ E = 3) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : Cover I M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {L L' : ℂ × ℂ →L[ℝ] ℂ} (hL : ∀ u, L (u.1 ^ 2, u.2 ^ 2) = L u ^ 2)
    (hL' : ∀ u, L' (u.1 ^ 2, u.2 ^ 2) = L' u ^ 2) (hLL' : ∀ u, L u = 0 → L' u = 0 → u = 0)
    {y : Cover I M} (h0 : L (ψ (proj y)) = 0)
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun x => L (ψ x)) (proj y))) :
    ∃ U ∈ 𝓝 y, ∃ (c : ℝ → W) (K : ℝ≥0), LipschitzWith K c ∧
      ∀ z ∈ U, L (ψ (proj z)) = 0 ∨ L' (ψ (proj z)) = 0 → ∃ s ∈ Icc (0 : ℝ) 1, e z = c s := by
  obtain ⟨W₀, r, hyW, hr, hi⟩ := h.exists_isRoot y
  have hp := h.contMDiff_proj.mdifferentiable (by simp) y
  have hrc := hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hyW)
  have hd (L : ℂ × ℂ →L[ℝ] ℂ) := L.hasMFDerivAt.comp y
    (hrc.mdifferentiableAt (by simp)).hasMFDerivAt
  have hsq {z : Cover I M} (hz : z ∈ W₀) : L (r z) ^ 2 = L (ψ (proj z)) := by
    rw [← hr.sq_eq hz, hL]
  have hsq' {z : Cover I M} (hz : z ∈ W₀) : L' (r z) ^ 2 = L' (ψ (proj z)) := by
    rw [← hr.sq_eq hz, hL']
  have h0' : L' (ψ (proj y)) ≠ 0 := fun h1 => hψ.ne_zero _ (hLL' _ h0 h1)
  have hψ' (L : ℂ × ℂ →L[ℝ] ℂ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => L (ψ x) :=
    L.contMDiff.comp hψ.contMDiff
  have hW : ∀ᶠ z in 𝓝 y, z ∈ W₀ := hr.isOpen.mem_nhds hyW
  have hinj (v : E) (hv : mfderiv I I (proj : Cover I M → M) y v = 0)
      (h1 : mvfderiv I (fun z => L (r z)) y v = 0) (h2 : mvfderiv I (fun z => L' (r z)) y v = 0) :
      v = 0 := by
    refine hi y hyW ((congrArg (fun L : E →L[ℝ] E × ℂ × ℂ => L v)
      (mfderiv_prodMk hp (hrc.mdifferentiableAt (by simp)))).trans ?_)
    refine (Prod.ext hv (hLL' (mfderiv I 𝓘(ℝ, ℂ × ℂ) r y v) ?_ ?_)).trans (map_zero _).symm
    · exact (congrArg (fun L : E →L[ℝ] ℂ => L v) (hd L).mfderiv).symm.trans h1
    · exact (congrArg (fun L : E →L[ℝ] ℂ => L v) (hd L').mfderiv).symm.trans h2
  obtain ⟨l, hl⟩ := exists_functional (b := fun z => L (r z)) (b' := fun z => L' (r z)) hn hp
    (hd L).mdifferentiableAt (hd L').mdifferentiableAt ((hψ' L).mdifferentiable (by simp) _)
    ((hψ' L').mdifferentiable (by simp) _) (hW.mono fun z hz => hsq hz)
    (hW.mono fun z hz => hsq' hz) (pow_eq_zero_iff two_ne_zero |>.1 ((hsq hyW).trans h0))
    (fun h1 => h0' ((hsq' hyW).symm.trans (by rw [h1, zero_pow two_ne_zero]))) hs hinj
  obtain ⟨U, hU, c, K, hc, hcU⟩ := exists_curve_of_functional (b := fun z => L (r z))
    (L.contMDiff.contMDiffAt.comp y hrc) he.contMDiffAt hl
  have h1 : ∀ᶠ z in 𝓝 y, L' (ψ (proj z)) ≠ 0 :=
    ((hψ' L').continuous.comp continuous_proj).continuousAt.eventually_ne h0'
  refine ⟨_, inter_mem hU (hW.and h1), c, K, hc, fun z hz hz' => hcU z hz.1 ?_⟩
  exact pow_eq_zero_iff two_ne_zero |>.1 ((hsq hz.2.1).trans (hz'.resolve_right hz.2.2))

/-- **The singular points are thin**: the square roots of two functions vanish on a thin set. -/
theorem IsHopfSpace.isThin [MeasurableSpace E] [BorelSpace E] [CompactSpace (Cover I M)]
    (h : IsHopfSpace I ψ) (hψ : IsHopfMap I ψ) (T : MetricFrame I M 3) :
    InstantonKnot.IsThin T.cover (regular : Set (Cover I M))ᶜ := by
  obtain ⟨m, e, he, -, hei⟩ := exists_embedding_euclidean_of_compact (I := I) (M := Cover I M)
  have hS : IsClosed (regular : Set (Cover I M))ᶜ := isOpen_regular.isClosed_compl
  have key : ∀ y ∈ (regular : Set (Cover I M))ᶜ, ∃ U ∈ 𝓝 y, ∃ (c : ℝ → _) (K : ℝ≥0),
      LipschitzWith K c ∧ ∀ z ∈ U, z ∈ (regular : Set (Cover I M))ᶜ →
        ∃ s ∈ Icc (0 : ℝ) 1, e z = c s := fun y hy => by
    have : Nonempty (Cover I M) := ⟨y⟩
    have hn : finrank ℝ E = 3 := T.cover.finrank_eq
    have h1 (z : Cover I M) : z ∈ (regular : Set (Cover I M))ᶜ ↔
        (ψ (proj z)).1 = 0 ∨ (ψ (proj z)).2 = 0 := by
      rw [mem_compl_iff, h.mem_regular_iff, not_and_or, not_not, not_not]
    simp only [h1]
    obtain h0 | h0 := (h1 y).1 hy
    · exact h.exists_curve hψ hn he (L := .fst ℝ ℂ ℂ) (L' := .snd ℝ ℂ ℂ) (fun _ => rfl)
        (fun _ => rfl) (fun _ h1 h2 => Prod.ext h1 h2) h0 (hψ.surjective_fst h0)
    · obtain ⟨U, hU, c, K, hc, hcU⟩ := h.exists_curve hψ hn he (L := .snd ℝ ℂ ℂ)
        (L' := .fst ℝ ℂ ℂ) (fun _ => rfl) (fun _ => rfl) (fun _ h1 h2 => Prod.ext h2 h1) h0
        (hψ.surjective_snd h0)
      exact ⟨U, hU, c, K, hc, fun z hz h1 => hcU z hz h1.symm⟩
  choose! U hU c K hc hcU using key
  obtain ⟨t, ht, htS⟩ := hS.isCompact.elim_nhds_subcover U hU
  obtain ⟨C, hC⟩ := InstantonKnot.exists_cover_of_curves (ι := t) (κ := Unit)
    (A := e '' (regular : Set (Cover I M))ᶜ) (fun y _ => c y) (fun y => K y) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (htS hz)
      obtain ⟨s, hs, hsz⟩ := hcU y (ht y hy) z hzy hz
      refine ⟨⟨y, hy⟩, s, hs, fun t _ => ⟨(), ?_⟩⟩
      rw [hsz, ← dist_eq_norm, ← Real.dist_eq]
      exact (hc y (ht y hy)).dist_le_mul s t)
  refine InstantonKnot.isThin_of_cover le_rfl he hei hS (C := C) fun r hr => ?_
  obtain ⟨s, hs, hs'⟩ := hC r hr
  exact ⟨s, hs, fun y hy => hs' _ (mem_image_of_mem e hy)⟩

end FurtherProofs.Orbifold
