/-
Two disjoint crossings of the cores of a framed link, resolved one after the other.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Defs

/-!
# Resolving two crossings

Let the centre lines of a framed link be standard at a crossing in two charts with disjoint cubes.
The skein relation at the first crossing leaves the centre lines in the second cube as they are,
and so it can be applied there again.  The point of the file is that the two strands of the second
crossing are run through at constant speeds also by the new centre lines.

## Main results

* `FurtherProofs.SkeinFloer.exists_affine_piece`: a piece of an old centre line which the
  smoothing does not touch is a piece of a new one, up to one affine change of the parameter.
* `FurtherProofs.SkeinFloer.isCrossing_of_pieces`: the new centre lines are standard at the second
  crossing.
* `FurtherProofs.SkeinFloer.exists_smoothings_pieces`: the skein relation at one crossing,
  together with the pieces which it leaves alone.
* `FurtherProofs.SkeinFloer.exists_two_smoothings`: the two crossings resolved.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein Skein.Homotopy

open Skein.KauffmanSphere (zeroArcs inftyArcs)

section Pieces

variable {M : Type*} [TopologicalSpace M]

/-- **One affine parameter along an arc.**  Let the closed curves `c'` be, outside a set `B`,
locally the closed curves `c` up to affine changes of the parameter, and let them pass through all
points of the curves `c` outside `B`.  A piece of a curve `c i` which misses `B` is a piece of one
of the curves `c'`, up to one affine change of the parameter. -/
theorem exists_affine_piece [T2Space M] {n n' : ℕ} {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M}
    (hc : ∀ i, Continuous (c i)) (hc' : ∀ i, Continuous (c' i))
    (hper : ∀ i s (k : ℤ), c i (s + k) = c i s)
    (hinj : ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k) {B : Set M}
    (hloc : ∀ i s, c' i s ∉ B → ∃ (i₀ : Fin n) (a w : ℝ), w ≠ 0 ∧
      ∀ᶠ u in 𝓝 s, c' i u = c i₀ (a + w * u))
    (hsurj : ∀ i s, c i s ∉ B → ∃ i' s', c' i' s' = c i s) {i : Fin n} {α β : ℝ} (hαβ : α ≤ β)
    (h : ∀ s ∈ Icc α β, c i s ∉ B) :
    ∃ (i' : Fin n') (a w : ℝ), w ≠ 0 ∧ ∀ s ∈ Icc α β, c' i' (a + w * s) = c i s := by
  -- the local statement, with the parameters of one common point
  have key : ∀ (i' : Fin n') (s' s : ℝ), c' i' s' = c i s → c i s ∉ B →
      ∃ w : ℝ, w ≠ 0 ∧ ∀ᶠ u in 𝓝 s', c' i' u = c i (s + w * (u - s')) := by
    intro i' s' s hs hB
    obtain ⟨i₀, a, w, hw, hev⟩ := hloc i' s' (hs ▸ hB)
    obtain ⟨rfl, k, hk⟩ := hinj _ _ _ _ (hev.self_of_nhds.symm.trans hs)
    refine ⟨w, hw, hev.mono fun u hu => ?_⟩
    rw [hu, ← hper _ (a + w * u) k, hk]
    congr 1
    ring
  obtain ⟨i', s', hs'⟩ := hsurj i α (h α ⟨le_rfl, hαβ⟩)
  obtain ⟨w, hw, hev⟩ := key i' s' α hs' (h α ⟨le_rfl, hαβ⟩)
  -- the parameters up to which the two curves agree
  set σ : ℝ → ℝ := fun u => s' + (u - α) / w with hσ
  have hσc : Continuous σ := by fun_prop
  set T : Set ℝ := {s | ∀ᶠ u in 𝓝 s, c' i' (σ u) = c i u} with hT
  have hTo : IsOpen T := isOpen_setOfPred_eventually_nhds
  have hα : α ∈ T := by
    have h1 : Tendsto σ (𝓝 α) (𝓝 s') := by
      have h2 := hσc.tendsto α
      simpa [hσ] using h2
    refine (h1.eventually hev).mono fun u hu => ?_
    rw [hu]
    congr 1
    simp only [hσ]
    field_simp
    ring
  have hsub : Icc α β ⊆ T := by
    refine isPreconnected_Icc.subset_of_closure_inter_subset hTo ⟨α, ⟨le_rfl, hαβ⟩, hα⟩ ?_
    rintro s ⟨hs, hsI⟩
    have heq : c' i' (σ s) = c i s := by
      have hcl : IsClosed {u | c' i' (σ u) = c i u} := isClosed_eq ((hc' i').comp hσc) (hc i)
      have hTcl : T ⊆ {u | c' i' (σ u) = c i u} := fun u hu =>
        (show ∀ᶠ v in 𝓝 u, c' i' (σ v) = c i v from hu).self_of_nhds
      exact closure_minimal hTcl hcl hs
    obtain ⟨w₁, hw₁, hev₁⟩ := key i' (σ s) s heq (h s hsI)
    have hev₂ : ∀ᶠ u in 𝓝 s, c' i' (σ u) = c i (s + w₁ / w * (u - s)) := by
      refine (hσc.tendsto s |>.eventually hev₁).mono fun u hu => ?_
      rw [hu]
      congr 2
      simp only [hσ]
      field_simp
      ring
    have hsmall : ∀ᶠ u in 𝓝 s, |(w₁ / w - 1) * (u - s)| < 1 := by
      have h1 : Continuous fun u : ℝ => |(w₁ / w - 1) * (u - s)| := by fun_prop
      have h2 := h1.tendsto s
      rw [sub_self, mul_zero, abs_zero] at h2
      exact h2.eventually (gt_mem_nhds one_pos)
    obtain ⟨t, ht, hts⟩ := ((mem_closure_iff_frequently.1 hs).and_eventually
      (hev₂.and hsmall).eventually_nhds).exists
    -- near `t` the two affine parameters agree
    have hzero : ∀ᶠ u in 𝓝 t, (w₁ / w - 1) * (u - s) = 0 := by
      have ht' : ∀ᶠ u in 𝓝 t, c' i' (σ u) = c i u := ht
      filter_upwards [ht', hts] with u hu hu'
      obtain ⟨-, k, hk⟩ := hinj _ _ _ _ (hu.symm.trans hu'.1)
      have h1 : (w₁ / w - 1) * (u - s) = k := by linarith
      have h2 := hu'.2
      rw [h1] at h2 ⊢
      have h3 : |k| < 1 := by exact_mod_cast h2
      rw [Int.abs_lt_one_iff.1 h3, Int.cast_zero]
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hzero
    have h1 := hball (y := t) (by simpa using hδ)
    have h2 := hball (y := t + δ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith)
    have h3 : w₁ / w = 1 := by
      have h4 : (w₁ / w - 1) * (δ / 2) = 0 := by linear_combination h2 - h1
      rcases mul_eq_zero.1 h4 with h5 | h5
      · linarith
      · linarith
    refine hev₂.mono fun u hu => ?_
    rw [hu, h3]
    congr 1
    ring
  refine ⟨i', s' - α / w, 1 / w, one_div_ne_zero hw, fun s hs => ?_⟩
  have h1 : ∀ᶠ u in 𝓝 s, c' i' (σ u) = c i u := hsub hs
  rw [← h1.self_of_nhds]
  congr 1
  simp only [hσ]
  ring

omit [TopologicalSpace M] in
/-- **The second crossing after the first smoothing.**  Let the curves `c` be standard at a
crossing in the chart `φ`, and let every piece of a curve `c i` which misses the set `B` be a piece
of one of the curves `c'`, up to one affine change of the parameter.  If the image of the cube
`|x|, |y|, |z| ≤ 4` misses `B` and the curves `c'` have no new point there, then the curves `c'`
are standard at the same crossing. -/
theorem isCrossing_of_pieces {n n' : ℕ} {c : Fin n → ℝ → M} {c' : Fin n' → ℝ → M} {B : Set M}
    (hp : ∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, c i s ∉ B) →
      ∃ (i' : Fin n') (a w : ℝ), w ≠ 0 ∧ ∀ s ∈ Icc α β, c' i' (a + w * s) = c i s)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hB : Disjoint B (φ '' {q | ∀ k, |q k| ≤ 4}))
    (hold : ∀ i s, c' i s ∈ φ '' {q | ∀ k, |q k| ≤ 4} → ∃ i₀ s₀, c i₀ s₀ = c' i s)
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (h : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂) :
    ∃ (j₁ j₂ : Fin n') (s₁ d₁ s₂ d₂ : ℝ), IsCrossing c' φ j₁ j₂ s₁ d₁ s₂ d₂ := by
  have hhill : ∀ x : ℝ, |hill x| ≤ 4 := fun x => by
    rw [abs_of_nonneg (hill_nonneg x)]
    exact (hill_le_one x).trans (by norm_num)
  -- a strand run through at constant speed is an interval of parameters
  have hstr : ∀ (i : Fin n) (t c₀ : ℝ) (S : ℝ → EuclideanSpace ℝ (Fin 3)), c₀ ≠ 0 →
      (∀ x ∈ Icc (-4 : ℝ) 4, ∀ k, |S x k| ≤ 4) →
      (∀ x ∈ Icc (-4 : ℝ) 4, c i (t + c₀ * x) = φ (S x)) →
      ∃ (j : Fin n') (s d : ℝ), d ≠ 0 ∧ ∀ x ∈ Icc (-4 : ℝ) 4, c' j (s + d * x) = φ (S x) := by
    intro i t c₀ S hc₀ hS hcS
    have hpar : ∀ s ∈ Icc (t - 4 * |c₀|) (t + 4 * |c₀|), (s - t) / c₀ ∈ Icc (-4 : ℝ) 4 := by
      intro s hs
      have h1 : |s - t| ≤ 4 * |c₀| := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine abs_le.1 ?_
      rw [abs_div, div_le_iff₀ (abs_pos.2 hc₀)]
      exact h1
    obtain ⟨j, a, w, hw, hj⟩ := hp i (t - 4 * |c₀|) (t + 4 * |c₀|)
      (by linarith [abs_nonneg c₀]) fun s hs hsB => by
        have h1 := hcS _ (hpar s hs)
        rw [mul_div_cancel₀ _ hc₀, add_sub_cancel] at h1
        exact disjoint_left.1 hB hsB ⟨_, hS _ (hpar s hs), h1.symm⟩
    refine ⟨j, a + w * t, w * c₀, mul_ne_zero hw hc₀, fun x hx => ?_⟩
    have h1 : |c₀ * x| ≤ 4 * |c₀| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hx) (abs_nonneg _)
    rw [← hcS x hx, ← hj _ ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩]
    congr 1
    ring
  obtain ⟨j₁, s₁, d₁, hd₁, h₁⟩ := hstr i₁ t₁ c₁ (fun x => !₂[x, 0, hill x]) h.speed_over
    (fun x hx => abs_vec3_le (abs_le.2 hx) (by simp) (hhill x)) h.strand_over
  obtain ⟨j₂, s₂, d₂, hd₂, h₂⟩ := hstr i₂ t₂ c₂ (fun y => !₂[0, y, -hill y]) h.speed_under
    (fun y hy => abs_vec3_le (by simp) (abs_le.2 hy) (by rw [abs_neg]; exact hhill y))
    h.strand_under
  refine ⟨j₁, j₂, s₁, d₁, s₂, d₂, hd₁, hd₂, h₁, h₂, fun i s q hq hqs => ?_⟩
  obtain ⟨i₀, s₀, h0⟩ := hold i s ⟨q, hq, hqs.symm⟩
  exact h.box i₀ s₀ q hq (h0.trans hqs)

end Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The skein relation at a crossing of cores, with the old pieces.**  As
`Skein.Homotopy.IsCrossing.exists_smoothings`; moreover every piece of an old centre line which
misses the image of the standard ball is a piece of a centre line of the `0`-smoothing, up to one
affine change of the parameter. -/
theorem exists_smoothings_pieces [T2Space M] {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Function.Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ) (R : Type*) [CommRing R] (A : Rˣ)
    {n : ℕ} {c : Fin n → ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → M) (L₀ L₁ : FramedLink I M), IsBandFamily I b₀ ∧
      (L₀ : Set M) = bandSet b₀ ∧
      (∀ x, (∃ i s, b₀ i (s, 0) = x) ↔ x ∈ smoothed φ zeroArcs {x | ∃ i s, c i s = x}) ∧
      (∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, c i s ∉ φ '' standardBall) →
        ∃ (i' : Fin n₀) (a w : ℝ), w ≠ 0 ∧ ∀ s ∈ Icc α β, b₀ i' (a + w * s, 0) = c i s) ∧
      HasCoreSet L₁ (smoothed φ inftyArcs {x | ∃ i s, c i s = x}) ∧
      SkeinModule.mk o R A L = (A : R) • SkeinModule.mk o R A L₀ +
        ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A L₁ := by
  have hball : IsOrientedBall o φ := ⟨hφs, hφo, hφi.injOn⟩
  have : FiniteDimensional ℝ E := by
    obtain ⟨B, -, -⟩ := hφo 0
    have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
    exact B'.finiteDimensional
  -- the signs: the same side up at a self-crossing
  obtain ⟨e₂, he₂, hside⟩ : ∃ e₂ : ℝ, |e₂| = 1 ∧ c₁ * 1 * (c₂ * e₂) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hst.speed_over hst.speed_under) with h | h
    · exact ⟨1, abs_one, by simpa using h⟩
    · exact ⟨-1, by simp, by simp only [mul_one, mul_neg]; linarith⟩
  obtain ⟨b', L', hb', hL', hiso, hbc', hover, hunder, hinter⟩ :=
    hst.exists_band hφs hφi hφo hb hbc abs_one he₂ hL
  have hcore' : ∀ x, (∃ i s, b' i (s, 0) = x) ↔ ∃ i s, c i s = x := fun x =>
    ⟨fun ⟨i, s, h⟩ => ⟨i, s, (hbc' i s).symm.trans h⟩, fun ⟨i, s, h⟩ => ⟨i, s, (hbc' i s).trans h⟩⟩
  have hder : ∀ q ∈ standardBall,
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ q) := fun q _ =>
    (StripSurgery.bijective_mfderiv_of_isOrientedBall hball q).1
  have hint : ∀ q ∈ standardBall, I.IsInteriorPoint (φ q) := fun q _ =>
    StripSurgery.isInteriorPoint_of_isOrientedBall hball q
  obtain ⟨n₀, b₀, hb₀, hset₀, hcore₀, hloc₀⟩ := exists_bands_of_smoothing hb' hφs
    hφi.injOn hder hint hst.speed_over hst.speed_under abs_one he₂ hover hunder hinter
    (fun _ => hside) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n₁, b₁, hb₁, hset₁, hcore₁, -⟩ := exists_bands_of_smoothing hb' hφs
    hφi.injOn hder hint hst.speed_over hst.speed_under abs_one he₂ hover hunder hinter
    (fun _ => hside) (Or.inr ⟨rfl, rfl⟩)
  have hpiece : ∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, c i s ∉ φ '' standardBall) →
      ∃ (i' : Fin n₀) (a w : ℝ), w ≠ 0 ∧ ∀ s ∈ Icc α β, b₀ i' (a + w * s, 0) = c i s := by
    intro i α β hαβ hs
    have hcont : ∀ {m : ℕ} {b : Fin m → ℝ × ℝ → M}, IsBandFamily I b → ∀ i,
        Continuous fun s : ℝ => b i (s, 0) := fun hb i =>
      (hb.1 i).continuous.comp (by fun_prop)
    refine exists_affine_piece (c := c) (c' := fun i s => b₀ i (s, 0)) (B := φ '' standardBall)
      (fun i => ?_) (hcont hb₀) (fun i s k => ?_) (fun i j s s' h => ?_) (fun i s h => ?_)
      (fun i s h => ?_) hαβ hs
    · have h1 : c i = fun s => b i (s, 0) := funext fun s => (hbc i s).symm
      rw [h1]
      exact hcont hb i
    · rw [← hbc, ← hbc]
      exact apply_add_int_of_periodic (hb.2.1 i) k s 0
    · rw [← hbc, ← hbc] at h
      obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp) h
      exact ⟨hij, hk⟩
    · rcases hloc₀ i s with ⟨i₀, a, w, e, hw, -, hev⟩ | ⟨d, d', θ, e, -, -, -, -, hbox, hev⟩
      · refine ⟨i₀, a, w, hw, ?_⟩
        have h1 : Tendsto (fun u : ℝ => (u, (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
          (Continuous.prodMk_left (0 : ℝ)).tendsto s
        refine (h1.eventually hev).mono fun u hu => ?_
        rw [hu, mul_zero, hbc']
      · refine absurd ?_ h
        have h1 := hev.self_of_nhds
        rw [mul_zero] at h1
        rw [h1]
        exact ⟨_, KauffmanSphere.crossBox_subset_standardBall hbox, rfl⟩
    · obtain ⟨i', s', h'⟩ := (hcore₀ (c i s)).2 (Or.inl ⟨(hcore' _).2 ⟨i, s, rfl⟩, h⟩)
      exact ⟨i', s', h'⟩
  refine ⟨n₀, b₀, ⟨bandSet b₀, n₀, b₀, hb₀, rfl⟩, ⟨bandSet b₁, n₁, b₁, hb₁, rfl⟩, hb₀, rfl,
    fun x => ?_, hpiece, ⟨n₁, b₁, hb₁, rfl, fun x => ?_⟩, ?_⟩
  · rw [hcore₀ x, hcore' x]
    rfl
  · rw [hcore₁ x, hcore' x]
    rfl
  · rw [SkeinModule.mk_eq_of_isotopic o R A hiso]
    exact SkeinModule.mk_skeinTriple o R A (Fibred.isSkeinTriple_of_smoothings hball hb'
      ⟨i₁, t₁, c₁, 1, hst.speed_over, abs_one, hover⟩
      ⟨i₂, t₂, c₂, e₂, hst.speed_under, he₂, hunder⟩ hinter hL' hset₀ hset₁)

/-- **Resolving two crossings.**  Let the cores `c` of a framed link be standard at a crossing in
two charts whose cubes are disjoint.  The class of the framed link is
`A² [L₀₀] + [L₀₁] + A⁻¹ [L₁]`, where `L₁` is the `∞`-smoothing at the first crossing and `L₀₀`,
`L₀₁` are the two smoothings at the second crossing of the `0`-smoothing at the first; the centre
lines of the three framed links are the old ones outside the cubes and the arcs of the smoothings
inside. -/
theorem exists_two_smoothings [T2Space M] {o : Manifold.Orientation I M}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → M}
    (hφs₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ₁) (hφi₁ : Function.Injective φ₁)
    (hφo₁ : (Manifold.Orientation.euclidean 3).Preserves o φ₁)
    (hφs₂ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ₂) (hφi₂ : Function.Injective φ₂)
    (hφo₂ : (Manifold.Orientation.euclidean 3).Preserves o φ₂)
    (hd : Disjoint (φ₁ '' {q | ∀ k, |q k| ≤ 4}) (φ₂ '' {q | ∀ k, |q k| ≤ 4}))
    (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ} {c : Fin n → ℝ → M} {i₁ i₂ j₁ j₂ : Fin n}
    {t₁ c₁ t₂ c₂ s₁ d₁ s₂ d₂ : ℝ} (h₁ : IsCrossing c φ₁ i₁ i₂ t₁ c₁ t₂ c₂)
    (h₂ : IsCrossing c φ₂ j₁ j₂ s₁ d₁ s₂ d₂) {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hbc : ∀ i s, b i (s, 0) = c i s) {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ L₀₀ L₀₁ L₁ : FramedLink I M,
      HasCoreSet L₀₀ (smoothed φ₂ zeroArcs (smoothed φ₁ zeroArcs {x | ∃ i s, c i s = x})) ∧
      HasCoreSet L₀₁ (smoothed φ₂ inftyArcs (smoothed φ₁ zeroArcs {x | ∃ i s, c i s = x})) ∧
      HasCoreSet L₁ (smoothed φ₁ inftyArcs {x | ∃ i s, c i s = x}) ∧
      SkeinModule.mk o R A L = ((A ^ 2 : Rˣ) : R) • SkeinModule.mk o R A L₀₀ +
        SkeinModule.mk o R A L₀₁ + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A L₁ := by
  have hsub : φ₁ '' standardBall ⊆ φ₁ '' {q | ∀ k, |q k| ≤ 4} :=
    image_mono fun q hq k => (hq k).trans (by norm_num)
  obtain ⟨n₀, b₀, L₀, L₁, hb₀, hL₀, hcore₀, hpiece, hL₁, hrel⟩ :=
    exists_smoothings_pieces hφs₁ hφi₁ hφo₁ R A h₁ hb hbc hL
  obtain ⟨j₁', j₂', s₁', d₁', s₂', d₂', h₂'⟩ := isCrossing_of_pieces
    (c' := fun i s => b₀ i (s, 0)) hpiece (hd.mono_left hsub) (fun i s h => by
      rcases (hcore₀ _).1 ⟨i, s, rfl⟩ with h3 | ⟨q, hq, h3⟩
      · exact h3.1
      · exact absurd h (disjoint_left.1 hd (hsub ⟨q, hq.2, h3⟩))) h₂
  obtain ⟨m, b₀₀, m', b₀₁, L₀₀, L₀₁, hb₀₀, hb₀₁, hL₀₀, hL₀₁, hc₀₀, hc₀₁, hrel'⟩ :=
    h₂'.exists_smoothings hφs₂ hφi₂ hφo₂ R A hb₀ (fun _ _ => rfl) hL₀
  refine ⟨L₀₀, L₀₁, L₁, ⟨m, b₀₀, hb₀₀, hL₀₀, fun x => ?_⟩, ⟨m', b₀₁, hb₀₁, hL₀₁, fun x => ?_⟩,
    hL₁, ?_⟩
  · rw [hc₀₀ x, hcore₀ x]
    rfl
  · rw [hc₀₁ x, hcore₀ x]
    rfl
  · rw [hrel, hrel', smul_add, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul, ← sq]

end FurtherProofs.SkeinFloer
