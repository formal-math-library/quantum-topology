/-
The scalars of the graphs of small functions in bands on the surface of a stage.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.GraphPush
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.MovedPair

/-!
# Scalars of graphs

The circles of one family on the surface of a stage are the graphs of small combinations of two
waves in disjoint bands. While the coefficient of a wave changes that vanishes near some angle, the
points at this angle stay, and the common points with the other family lie in stable blocks. So all
these graphs have the same scalars, whatever the position of the cores may be.

## Main definitions

* `StableBlocks.comap`: stable blocks for the members of a smaller family.

## Main results

* `exists_disjointBands`: disjoint bands round circles, over the real plane.
* `HasPairValue.eventually_graph`: the scalars of graphs.
-/

open Set Function Module Filter Topology CategoryTheory MonoidalCategory Canon
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.MOV FloerAnalysis.SmallTranslate
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

/-- Stable blocks for the members of a smaller family. -/
def StableBlocks.comap {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
    {m m' : ℕ} {P P' : Type*} {f : Fin m → ℝ × ℝ → T} {B : P → Fin m' → SimpleClosedCurve (𝓡 2) T}
    {U : Set P} {c : Fin m → ℝ} {u : Fin m' → ℝ} {K : Type} (S : StableBlocks f B U c u K)
    {e : P' → P} {U' : Set P'} (h : MapsTo e U' U) :
    StableBlocks f (fun q => B (e q)) U' c u K where
  __ := S
  mem p hp := S.mem (e p) (h hp)
  deriv_ne_zero k := (S.deriv_ne_zero k).imp (fun h' p hp => h' (e p) (h hp))
    (Or.imp (fun h' p hp => h' (e p) (h hp)) fun h' p hp => h' (e p) (h hp))
  height_ne_zero p hp := S.height_ne_zero (e p) (h hp)
  signOf_eq p hp q hq := S.signOf_eq (e p) (h hp) (e q) (h hq)
  cover p hp := S.cover (e p) (h hp)

/-- The graphs of a small function with small slopes are disjoint circles in the bands. -/
theorem isCircleSystem_of_lt_one {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {n : Type*} {G : n → ℝ × ℝ → S} {K : Set S} (hG : IsBandFamily K G)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : Periodic g (2 * π)) (h1 : ∀ u, |g u| < 1)
    (h2 : ∀ u, |deriv g u| < 1) : IsCircleSystem K fun i u => G i (u, g u) :=
  hG.isCircleSystem le_rfl fun _ => ⟨id, g, contDiff_id, fun θ => by simp, fun _ => rfl, hg, hp, h1,
    h2, fun _ => rfl⟩

/-- Two waves have small combinations, with bounded coefficients that are sines of parameters. -/
theorem exists_bounded_combination {h₁ h₂ : ℝ → ℝ} (hh₁ : ContDiff ℝ ∞ h₁)
    (hp₁ : Periodic h₁ (2 * π)) (hh₂ : ContDiff ℝ ∞ h₂) (hp₂ : Periodic h₂ (2 * π)) :
    ∃ κ > 0, ∀ x y u : ℝ,
      |κ * Real.sin x * h₁ u + κ * Real.sin y * h₂ u| < 1 / 4 ∧
      |deriv (fun u => κ * Real.sin x * h₁ u + κ * Real.sin y * h₂ u) u| < 1 := by
  have hdp : ∀ {h : ℝ → ℝ}, Periodic h (2 * π) → Periodic (deriv h) (2 * π) := fun {h} hp u => by
    rw [← deriv_comp_add_const, show (fun x => h (x + 2 * π)) = h from funext hp]
  have hbd : ∀ {h : ℝ → ℝ}, Continuous h → Periodic h (2 * π) →
      ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ u, |κ * h u| < 1 / 8 := fun {h} hc hp =>
    nhdsWithin_le_nhds (FarFloer.Signs.eventually_abs_mul_lt hc hp (by norm_num))
  obtain ⟨κ, ⟨⟨hκ1, hκ2⟩, hκ3, hκ4⟩, hκ⟩ := (((hbd hh₁.continuous hp₁).and
    (hbd hh₂.continuous hp₂)).and ((hbd (hh₁.continuous_deriv (by simp)) (hdp hp₁)).and
      (hbd (hh₂.continuous_deriv (by simp)) (hdp hp₂)))).and self_mem_nhdsWithin |>.exists
  have h1 : ∀ s t : ℝ, |κ * t| < 1 / 8 → |κ * Real.sin s * t| < 1 / 8 := fun s t ht => by
    rw [mul_right_comm, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one s)).trans_lt ht
  refine ⟨κ, hκ, fun x y u => ⟨(abs_add_le _ _).trans_lt ?_, ?_⟩⟩
  · linarith [h1 x _ (hκ1 u), h1 y _ (hκ2 u)]
  · rw [HasDerivAt.deriv (((hh₁.differentiable (by simp) u).hasDerivAt.const_mul _).fun_add
      ((hh₂.differentiable (by simp) u).hasDerivAt.const_mul _))]
    exact (abs_add_le _ _).trans_lt (by linarith [h1 x _ (hκ3 u), h1 y _ (hκ4 u)])

/-- **Disjoint bands** round the circles of a system, over the real plane and inside an open set. -/
theorem exists_disjointBands {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    {T : Type*} [TopologicalSpace T] [T2Space T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
    [IsManifold (𝓡 2) ∞ T] (oT : ManifoldOrientation (𝓡 2) T) (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T)
    {K V : Set S} {m : Type*} [Finite m] {a : m → ℝ → S} (ha : IsCircleSystem K a) (hV : IsOpen V)
    (haV : ∀ j s, a j s ∈ V) :
    ∃ (f : m → ℝ × ℝ → T) (hf : ∀ j, IsAnnularBand (𝓡 2) (f j)),
      (∀ j, (hf j).parallel 0 = planeCurve d ha j) ∧
      (Pairwise fun i j => Disjoint (range (f i)) (range (f j))) ∧ ∀ j x, d.symm (f j x) ∈ V := by
  have hcompact : ∀ j, IsCompact (range (a j)) := fun j =>
    (ha.periodic j).compact_of_continuous Real.two_pi_pos.ne' (ha.contMDiff j).continuous
  obtain ⟨W, hW, hWd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j => 𝓝ˢ (range (a j)))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hcompact i) (hcompact j) (ha.disjoint hij))
  have hU : ∀ j, IsOpen (d.symm ⁻¹' (V ∩ interior (W j))) := fun j =>
    (hV.inter isOpen_interior).preimage d.symm.continuous
  choose f hf hf0 hfU using fun j => exists_annularBand_subset oT (hU j) (γ := planeCurve d ha j)
    (by
      rw [range_planeCurve]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [mem_preimage, d.symm_apply_apply]
      exact ⟨haV j s, subset_interior_iff_mem_nhdsSet.2 (hW j) ⟨s, rfl⟩⟩)
  exact ⟨f, hf, hf0, fun i j hij => disjoint_left.2 fun y hi hj => disjoint_left.1 (hWd hij)
    (interior_subset (hfU i hi).2) (interior_subset (hfU j hj).2), fun j x => (hfU j ⟨x, rfl⟩).1⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : Kuperberg.TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A : Stage X}
  {H₁ H₂ : Set X.carrier}

/-- **The scalars of graphs.** In disjoint bands, let the wave `h₁` vanish near the angle `v`, and
let the points of the cores at this angle be off the circles `a`, none of which lies in the cores.
Then the graphs of all small combinations of `h₁` and `h₂` with the same coefficient of `h₂` which
cross the circles `a` transversally have the same scalars. -/
theorem HasPairValue.eventually_graph (hside : IsSide A.side) {n : ℕ}
    {a : Fin n → ℝ → A.diagram.Surface} (ha : IsCircleSystem (range A.diagram.w) a)
    {G : Fin n → ℝ × ℝ → A.diagram.Surface} (hG : IsBandFamily (range A.diagram.w) G)
    {h₁ h₂ : ℝ → ℝ} (hh₁ : ContDiff ℝ ∞ h₁) (hp₁ : Periodic h₁ (2 * π)) (hh₂ : ContDiff ℝ ∞ h₂)
    (hp₂ : Periodic h₂ (2 * π)) {v : ℝ} (hv : ∀ᶠ u in 𝓝 v, h₁ u = 0)
    (hav : ∀ i j s, a j s ≠ G i (v, 0))
    (hno : ∀ j, ¬range (a j) ⊆ ⋃ i, range fun u => G i (u, 0)) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 0, ∀ z : End (𝟙_ C),
      IsTransverse a (fun i u => G i (u, q.1 * h₁ u + q.2.2 * h₂ u)) →
      IsTransverse a (fun i u => G i (u, q.2.1 * h₁ u + q.2.2 * h₂ u)) →
      HasPairValue P F A H₁ H₂ (fun j => range (a j))
        (fun i => range fun u => G i (u, q.1 * h₁ u + q.2.2 * h₂ u)) z →
      HasPairValue P F A H₁ H₂ (fun j => range (a j))
        (fun i => range fun u => G i (u, q.2.1 * h₁ u + q.2.2 * h₂ u)) z := by
  obtain ⟨T, d, -, -⟩ := exists_closedSurface_diffeomorph _ A.diagram.isOfType
  -- the graphs of bounded combinations
  obtain ⟨κ, hκ, hψ1⟩ := exists_bounded_combination hh₁ hp₁ hh₂ hp₂
  set ψ : ℝ × ℝ → ℝ → ℝ := fun q u => κ * Real.sin q.1 * h₁ u + κ * Real.sin q.2 * h₂ u with hψ
  have hψ0 : ψ 0 = 0 := funext fun u => by simp [hψ]
  have hψs : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => ψ z.1 z.2 :=
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_fst))).mul
      (hh₁.comp contDiff_snd)).add ((contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_snd.comp contDiff_fst))).mul (hh₂.comp contDiff_snd))
  have hψq : ∀ q, ContDiff ℝ ∞ (ψ q) := fun q =>
    (contDiff_const.mul hh₁).add (contDiff_const.mul hh₂)
  have hsys : ∀ q, IsCircleSystem (range A.diagram.w) fun i u => G i (u, ψ q u) := fun q =>
    isCircleSystem_of_lt_one hG (hψq q) (fun u => by simp [hψ, hp₁ u, hp₂ u])
      (fun u => (hψ1 q.1 q.2 u).1.trans (by norm_num)) fun u => (hψ1 q.1 q.2 u).2
  obtain ⟨b, hbq⟩ : ∃ b : ℝ × ℝ → Fin n → SimpleClosedCurve (𝓡 2) T.carrier,
    ∀ q i, b q i = planeCurve d (hsys q) i := ⟨_, fun _ _ => rfl⟩
  have hb : ∀ i, ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 2) ∞ fun z : (ℝ × ℝ) × ℝ => b z.1 i z.2 := by
    simp only [hbq, planeCurve_apply]
    have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => 2 * π * z.2 := contDiff_const.mul contDiff_snd
    exact fun i => d.contMDiff.comp ((hG.isBand i).contMDiff.comp
      (h1.prodMk (hψs.comp (contDiff_fst.prodMk h1))).contMDiff)
  -- neighbourhoods of the marked points and of the starting points
  have hcompact : IsCompact (⋃ j, range (a j)) := isCompact_iUnion fun j =>
    (ha.periodic j).compact_of_continuous Real.two_pi_pos.ne' (ha.contMDiff j).continuous
  obtain ⟨O, V₁, hO, hV₁, hwO, hCV₁, hOV₁⟩ : SeparatedNhds (range A.diagram.w)
      ((⋃ j, range (a j)) ∪ ⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) :=
    SeparatedNhds.of_isCompact_isCompact (finite_range _).isCompact
      (hcompact.union (isClosed_middles hG).isCompact) (disjoint_left.2 fun x hx hx' => by
        rcases hx' with hx' | hx'
        · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx'
          exact ha.notMem j s hx
        · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx'
          exact hG.notMem i p ((abs_le.2 hp).trans_lt (by norm_num)) hx)
  obtain ⟨Z, V₂, hZ, hV₂, hBZ, haV₂, hZV₂⟩ : SeparatedNhds (range fun i => G i (v, 0))
      (⋃ j, range (a j)) :=
    SeparatedNhds.of_isCompact_isCompact (finite_range _).isCompact hcompact
      (disjoint_left.2 fun x ⟨i, hi⟩ hx => by
        obtain ⟨j, s, hj⟩ := mem_iUnion.1 hx
        exact hav i j s (hj.trans hi.symm))
  obtain ⟨f, hf, hf0, hfd, hfV⟩ := exists_disjointBands T.orientation d ha (hV₁.inter hV₂)
    fun j s => ⟨hCV₁ (.inl (mem_iUnion.2 ⟨j, s, rfl⟩)), haV₂ (mem_iUnion.2 ⟨j, s, rfl⟩)⟩
  have hdi : Injective d := d.injective
  have hA : ∀ j, d ⁻¹' ((hf j).parallel 0).range = range (a j) := fun j => by
    rw [hf0, range_planeCurve, preimage_image_eq _ hdi]
  have hB : ∀ q i, d ⁻¹' (b q i).range = range fun u => G i (u, ψ q u) := fun q i => by
    rw [hbq, range_planeCurve, preimage_image_eq _ hdi]
  have hbd : ∀ q, Pairwise fun i j => Disjoint (b q i).range (b q j).range := fun q i j hij => by
    simp only [hbq, range_planeCurve]
    exact (disjoint_image_iff hdi).2 ((hsys q).disjoint hij)
  have hbv : ∀ q i, b q i (v / (2 * π)) = d (G i (v, ψ q v)) := fun q i => by
    rw [hbq, planeCurve_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hbf : ∀ q i j, G i (v, ψ q v) ∈ Z → b q i (v / (2 * π)) ∉ range (f j) := by
    rintro q i j hq ⟨x, hx⟩
    refine disjoint_left.1 hZV₂ hq ?_
    rw [← d.symm_apply_apply (G i (v, ψ q v)), ← hbv, ← hx]
    exact (hfV j x).2
  have hbZ : ∀ i, G i (v, ψ 0 v) ∈ Z := fun i => by
    rw [hψ0]
    exact hBZ ⟨i, rfl⟩
  obtain ⟨c, -, K, _, U, hU, ⟨S⟩⟩ := exists_stableBlocks hf hfd b hb 0 (hbd 0) (fun j hj => by
      refine hno j ?_
      have h1 := preimage_mono (f := d) hj
      rw [hA, preimage_iUnion] at h1
      simpa only [hB, hψ0, Pi.zero_apply] using h1)
    (fun _ => v / (2 * π)) fun i j => hbf 0 i j (hbZ i)
  have hZ0 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ i, G i (v, ψ q v) ∈ Z := eventually_all.2 fun i =>
    ((hG.isBand i).contMDiff.continuous.comp (continuous_const.prodMk (hψs.continuous.comp
      (continuous_id.prodMk continuous_const)))).continuousAt.eventually (hZ.mem_nhds (hbZ i))
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hZ0)
  obtain ⟨δ, hδ, hpush⟩ := exists_graphPush hG
  obtain ⟨ε, hε, hvε⟩ := Metric.eventually_nhds_iff.1 hv
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), |Real.arcsin (x / κ)| < ρ ∧
      κ * Real.sin (Real.arcsin (x / κ)) = x := by
    have h1 : Continuous fun x : ℝ => |Real.arcsin (x / κ)| :=
      (Real.continuous_arcsin.comp (continuous_id.div_const κ)).abs
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), |x / κ| < 1 :=
      (continuous_id.div_const κ).abs.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h1.continuousAt.eventually_lt continuousAt_const (by simpa using hρ), h2]
      with x hx hx1
    rw [abs_lt] at hx1
    rw [Real.sin_arcsin hx1.1.le hx1.2.le, mul_div_cancel₀ _ hκ.ne']
    exact ⟨hx, rfl⟩
  have hpr : ∀ f : ℝ × ℝ × ℝ → ℝ, Continuous f → f 0 = 0 → Tendsto f (𝓝 0) (𝓝 0) :=
    fun f hf hf0 => by simpa only [hf0] using hf.tendsto 0
  filter_upwards [(hpr (fun q => q.1) (by fun_prop) rfl).eventually hsmall,
    (hpr (fun q => q.2.1) (by fun_prop) rfl).eventually hsmall,
    (hpr (fun q => q.2.2) (by fun_prop) rfl).eventually hsmall,
    (hpr (fun q => q.2.1 - q.1) (by fun_prop) (by simp)).eventually
      (FarFloer.Signs.eventually_abs_mul_lt hh₁.continuous hp₁ hδ)] with ⟨x, x', y⟩ hx hx' hy hxx
  simp only at hx hx' hy hxx ⊢
  set s := Real.arcsin (x / κ)
  set s' := Real.arcsin (x' / κ)
  set t := Real.arcsin (y / κ)
  intro z htr htr' hz
  have hg : ψ (s, t) = fun u => x * h₁ u + y * h₂ u := by simp only [hψ, hx.2, hy.2]
  have hg' : ψ (s', t) = fun u => x' * h₁ u + y * h₂ u := by simp only [hψ, hx'.2, hy.2]
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, O', hO', hΦfix, hmid, hbase⟩ := hpush (ψ (s, t))
    (fun u => (x' - x) * h₁ u) (fun u => (hψ1 s t u).1.le) (contDiff_const.mul hh₁)
    (fun u => by simp only [hp₁ u]) hxx
  have hmaps : MapsTo (fun r => (r, t)) (Ioo (-ρ) ρ) (U ∩ {q | ∀ i, G i (v, ψ q v) ∈ Z}) :=
    fun r hr => hρU (mem_ball_zero_iff.2 (max_lt (abs_lt.2 hr) hy.1))
  have hdb : ∀ q i r, d.symm (b q i r) = G i (2 * π * r, ψ q (2 * π * r)) := fun q i r => by
    rw [hbq, planeCurve_apply, d.symm_apply_apply]
  have hb' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => b (z.1, t) i z.2 := fun i => by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((z.1, t), z.2) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    exact (hb i).comp h1.contMDiff
  have key := HasPairValue.of_stableBlocks (P := P) (F := F) (A := A) (z := z) (H₁ := H₁)
    (H₂ := H₂) (b := fun r => b (r, t)) (U := Ioo (-ρ) ρ) (t := s) (t' := s') (O := O) (O' := O')
    d hf ?_ hside T.orientation
    (S.comap (e := fun r => (r, t)) fun r hr => (hmaps hr).1) hfd hb' (convex_Ioo _ _)
    isOpen_Ioo (fun q _ => hbd _) (abs_lt.1 hx.1) (abs_lt.1 hx'.1)
    (fun i j => hbf _ i j ((hmaps (abs_lt.1 hx.1)).2 i)) hO hwO
    (fun j p hp => disjoint_left.1 hOV₁ hp (hfV j p).1) (fun q _ i r hr => ?_)
    (ε := ε / (2 * π)) (by positivity) ?_ ?_ ?_ hΦ hΦ' hΦ0 hO' ?_ ?_ hΦfix ?_
  · simpa only [hA, hB, hg'] using key
  · simpa only [hA, hB, hg] using hz
  · rw [hdb] at hr
    exact disjoint_left.1 hOV₁ hr (hCV₁ (.inr (mem_iUnion.2 ⟨i, _, ⟨mem_univ _,
      abs_le.1 ((hψ1 q t _).1.le.trans (by norm_num))⟩, rfl⟩)))
  · intro q _ i τ hτ
    have h1 : h₁ (2 * π * (v / (2 * π) + τ)) = 0 := hvε (by
      rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.dist_eq, add_sub_cancel_left,
        abs_mul, abs_of_pos Real.two_pi_pos]
      exact (lt_div_iff₀' Real.two_pi_pos).1 hτ)
    simp only [hbq, planeCurve_apply, hψ, h1, mul_zero]
  · intro i j
    rw [hf0, hbq]
    exact isTransverse_planeCurve d ha (hsys _) (hg ▸ htr) j i
  · intro i j
    rw [hf0, hbq]
    exact isTransverse_planeCurve d ha (hsys _) (hg' ▸ htr') j i
  · exact fun x hx => hmid fun hx' => disjoint_left.1 hOV₁ hx (hCV₁ (.inr hx'))
  · intro i
    rw [hdb]
    refine hbase i _ _ ((hψ1 s t _).1.trans (by norm_num)) ?_
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact hv.mono fun u hu => by simp only [hu, mul_zero]
  · intro i r
    rw [hdb, hdb, hΦ1, hg, hg']
    congr 2
    ring

end FurtherProofs.KuperbergFramed
