/-
Maps that solve an equation for their differential with convergent coefficients have subsequences
that converge with all derivatives; and convergence is stable under changes of variable.
-/
import Canon.Lemmas.Gauge.Patching.SmoothConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Bootstrapping convergence from an equation for the differential

If `df i = Φ (f i, p i)` for a smooth `Φ`, the coefficients `p i` converge with all derivatives
and the values of `f i` stay in a compact set, then a subsequence of `f i` converges with all
derivatives on a ball.  In Uhlenbeck's compactness theorem this turns the convergence of
connection forms in two local gauges into the convergence of the transition functions, which
satisfy `dg = g b - a g`.  Convergence with all derivatives is also stable under a smooth change
of variable.

## Main results

* `SmoothConvergence.TendstoNear.comp_right`: change of variable.
* `SmoothConvergence.contDiffOn_of_fderiv_eq`: smoothness from the equation.
* `SmoothConvergence.tendstoNear_of_fderiv_eq`: uniform convergence improves to all derivatives.
* `SmoothConvergence.exists_subseq_tendstoNear_of_fderiv_eq`: the subsequence.
-/

open Filter Set Metric
open scoped Topology ContDiff

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- A change of variable preserves convergence of the derivatives. -/
theorem DerivsTendsto.comp_right (k : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {W U K : Set E} {V : Set E₂} {φ : E → E₂} {f : ι → E₂ → F}
    {g : E₂ → F},
    IsOpen W → IsCompact K → W ⊆ K → IsOpen U → K ⊆ U → ContDiffOn ℝ ∞ φ U → IsOpen V →
    MapsTo φ U V → (∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) V) → ContDiffOn ℝ ∞ g V →
    DerivsTendsto l k f g V → DerivsTendsto l k (fun i => f i ∘ φ) (g ∘ φ) W := by
  induction k with
  | zero =>
    intro F _ _ _ W U K V φ f g _ _ hWK _ hKU _ _ hmaps _ _ h
    refine derivsTendsto_zero_iff.2 fun ε hε => ?_
    filter_upwards [h.eventually_norm_sub_lt hε] with i hi x hx
    exact hi _ (hmaps (hKU (hWK hx)))
  | succ k ih =>
    intro F _ _ _ W U K V φ f g hW hK hWK hU hKU hφ hV hmaps hf hg h
    have hWU : W ⊆ U := hWK.trans hKU
    have hfφ : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i ∘ φ) W :=
      hf.mono fun i hi => (hi.comp hφ hmaps).mono hWU
    refine (derivsTendsto_succ_iff hW hfφ ((hg.comp hφ hmaps).mono hWU)).2
      ⟨(ih hW hK hWK hU hKU hφ hV hmaps hf hg (h.of_le k.le_succ)).of_le k.zero_le, ?_⟩
    obtain ⟨-, hd⟩ := (derivsTendsto_succ_iff hV hf hg).1 h
    have hfd : ∀ᶠ i in l, ContDiffOn ℝ ∞ (_root_.fderiv ℝ (f i)) V :=
      hf.mono fun i hi => hi.fderiv_of_isOpen hV (by simp)
    have hgd : ContDiffOn ℝ ∞ (_root_.fderiv ℝ g) V := hg.fderiv_of_isOpen hV (by simp)
    have hφd : ContDiffOn ℝ ∞ (_root_.fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
    have h1 := ih hW hK hWK hU hKU hφ hV hmaps hfd hgd hd
    have h2 : DerivsTendsto l k (fun _ => _root_.fderiv ℝ φ) (_root_.fderiv ℝ φ) W :=
      fun j _ ε hε => Eventually.of_forall fun _ y _ => by
        rw [sub_self, show (0 : E → E →L[ℝ] E₂) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]
        simpa using hε
    have h1s : ∀ᶠ i in l, ContDiffOn ℝ ∞ (_root_.fderiv ℝ (f i) ∘ φ) W :=
      hfd.mono fun i hi => (hi.comp hφ hmaps).mono hWU
    have hpair := h1.prodMk h2 hW h1s ((hgd.comp hφ hmaps).mono hWU)
      (Eventually.of_forall fun _ => hφd.mono hWU) (hφd.mono hWU)
    let Ψ : (E₂ →L[ℝ] F) × (E →L[ℝ] E₂) → (E →L[ℝ] F) := fun p => p.1.comp p.2
    obtain ⟨-, hres⟩ := DerivsTendsto.comp (Φ := Ψ) k hW hK hWK hU hKU
      ((hgd.comp hφ hmaps).prodMk hφd) isOpen_univ
      (contDiff_fst.clm_comp contDiff_snd).contDiffOn (fun _ _ => mem_univ _)
      (by filter_upwards [h1s] with i hi; exact hi.prodMk (hφd.mono hWU)) hpair
    refine hres.congr hW ?_ fun x hx => ?_
    · filter_upwards [hf] with i hi x hx
      exact fderiv_comp x ((hi.contDiffAt (hV.mem_nhds (hmaps (hWU hx)))).differentiableAt
        (by simp)) ((hφ.contDiffAt (hU.mem_nhds (hWU hx))).differentiableAt (by simp))
    · exact fderiv_comp x ((hg.contDiffAt (hV.mem_nhds (hmaps (hWU hx)))).differentiableAt
        (by simp)) ((hφ.contDiffAt (hU.mem_nhds (hWU hx))).differentiableAt (by simp))

/-- A smooth change of variable preserves convergence near a point. -/
theorem TendstoNear.comp_right {f : ι → E₂ → F} {g : E₂ → F} {φ : E → E₂} {O : Set E} {x : E}
    (hO : IsOpen O) (hx : x ∈ O) (hφ : ContDiffOn ℝ ∞ φ O) (h : TendstoNear l f g (φ x)) :
    TendstoNear l (fun i => f i ∘ φ) (g ∘ φ) x := by
  obtain ⟨V, hV, hxV, hfV, hgV, hd⟩ := h
  have hU : IsOpen (O ∩ φ ⁻¹' V) := hφ.continuousOn.isOpen_inter_preimage hO hV
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ⟨hx, hxV⟩)
  have hBU : ball x r ⊆ O ∩ φ ⁻¹' V := ball_subset_closedBall.trans hsub
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr,
    hfV.mono fun i hi => hi.comp (hφ.mono fun y hy => (hBU hy).1) fun y hy => (hBU hy).2,
    hgV.comp (hφ.mono fun y hy => (hBU hy).1) fun y hy => (hBU hy).2,
    fun k => DerivsTendsto.comp_right k isOpen_ball (isCompact_closedBall x r)
      ball_subset_closedBall hU hsub (hφ.mono inter_subset_left) hV (fun _ hy => hy.2) hfV hgV
      (hd k)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ P] in
/-- A solution of `df = Φ (f, p)` with smooth `Φ` and `p` is smooth. -/
theorem contDiffOn_of_fderiv_eq {V : Set E} (hV : IsOpen V) {g : E → F} {p : E → P}
    {Φ : F × P → E →L[ℝ] F} (hΦ : ContDiff ℝ ∞ Φ) (hp : ContDiffOn ℝ ∞ p V)
    (hg : ∀ x ∈ V, HasFDerivAt g (Φ (g x, p x)) x) : ContDiffOn ℝ ∞ g V := by
  have key : ∀ n : ℕ, ContDiffOn ℝ n g V := by
    intro n
    induction n with
    | zero =>
      exact contDiffOn_zero.2 fun x hx => (hg x hx).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hV]
      refine ⟨fun x hx => (hg x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      refine ((hΦ.of_le (by exact_mod_cast le_top)).comp_contDiffOn
        (ih.prodMk (hp.of_le (by exact_mod_cast le_top)))).congr fun x hx => ?_
      exact (hg x hx).fderiv
  exact contDiffOn_infty.2 key

/-- If `df i = Φ (f i, p i)` on an open set, the `p i` converge near a point of it with all
derivatives and the `f i` uniformly, then the `f i` converge with all derivatives near the
point. -/
theorem tendstoNear_of_fderiv_eq [l.NeBot] {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    {f : ι → E → F} {g : E → F} {p : ι → E → P} {q : E → P} {Φ : F × P → E →L[ℝ] F}
    (hΦ : ContDiff ℝ ∞ Φ) (hp : TendstoNear l p q x)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) O ∧ ∀ y ∈ O, _root_.fderiv ℝ (f i) y = Φ (f i y, p i y))
    (hu : TendstoUniformlyOn f g l O) : TendstoNear l f g x := by
  obtain ⟨V₀, hV₀, hxV₀, hpV₀, hqV₀, hpd⟩ := hp
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace (F × P) := FiniteDimensional.proper_real (F × P)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hO.inter hV₀).mem_nhds ⟨hx, hxV₀⟩)
  have hK : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hgc : ContinuousOn g O :=
    hu.continuousOn (hf.mono fun i hi => hi.1.continuousOn).frequently
  have hgq : ContinuousOn (fun y => (g y, q y)) (closedBall x r) :=
    (hgc.mono (hsub.trans inter_subset_left)).prodMk
      (hqV₀.continuousOn.mono (hsub.trans inter_subset_right))
  have hB : IsCompact (cthickening 1 ((fun y => (g y, q y)) '' closedBall x r)) :=
    (hK.image_of_continuousOn hgq).cthickening
  have hpair : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ y ∈ closedBall x r,
      dist (f i y, p i y) (g y, q y) < ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε,
      (hpd 0).eventually_norm_sub_lt hε] with i hi hi' y hy
    rw [Prod.dist_eq]
    exact max_lt (by rw [dist_comm]; exact hi y (hsub hy).1)
      (by rw [dist_eq_norm]; exact hi' y (hsub hy).2)
  have hderiv : TendstoUniformlyOn (fun i y => _root_.fderiv ℝ (f i) y)
      (fun y => Φ (g y, q y)) l (ball x r) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨η, hη, hu'⟩ := Metric.uniformContinuousOn_iff.1
      (hB.uniformContinuousOn_of_continuous hΦ.continuous.continuousOn) ε hε
    filter_upwards [hf, hpair η hη, hpair 1 one_pos] with i hi hi' hi1 y hy
    have hy' : y ∈ closedBall x r := ball_subset_closedBall hy
    rw [hi.2 y (hsub hy').1, dist_comm]
    exact hu' _ (mem_cthickening_of_dist_le _ _ 1 _ (mem_image_of_mem _ hy') (hi1 y hy').le) _
      (self_subset_cthickening _ (mem_image_of_mem _ hy')) (hi' y hy')
  have hg : ∀ y ∈ ball x r, HasFDerivAt g (Φ (g y, q y)) y := by
    intro y hy
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := f)
      ((hderiv.tendstoUniformlyOnFilter).mono_right
        (le_principal_iff.2 (isOpen_ball.mem_nhds hy))) ?_ ?_
    · filter_upwards [prod_mem_prod hf (isOpen_ball.mem_nhds hy)] with z hz
      exact ((hz.1.1.contDiffAt (hO.mem_nhds (hsub (ball_subset_closedBall hz.2)).1)
        ).differentiableAt (by simp)).hasFDerivAt
    · filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hu.tendsto_at (hsub (ball_subset_closedBall hz)).1
  have hsmooth : ContDiffOn ℝ ∞ g (ball x r) := contDiffOn_of_fderiv_eq isOpen_ball hΦ
    (hqV₀.mono (ball_subset_closedBall.trans (hsub.trans inter_subset_right))) hg
  -- the same on a smaller ball, with all derivatives
  set W := ball x (r / 2)
  have hWr : closedBall x (r / 2) ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hW : W ⊆ ball x r := ball_subset_closedBall.trans hWr
  have hfW : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) W := hf.mono fun i hi =>
    hi.1.mono (hW.trans (ball_subset_closedBall.trans (hsub.trans inter_subset_left)))
  have hWV₀ : W ⊆ V₀ := hW.trans (ball_subset_closedBall.trans (hsub.trans inter_subset_right))
  refine ⟨W, isOpen_ball, mem_ball_self (by linarith), hfW, hsmooth.mono hW, fun k => ?_⟩
  induction k with
  | zero =>
    refine derivsTendsto_zero_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with i hi y hy
    rw [← dist_eq_norm, dist_comm]
    exact hi y (hsub (ball_subset_closedBall (hW hy))).1
  | succ k ih =>
    refine (derivsTendsto_succ_iff isOpen_ball hfW (hsmooth.mono hW)).2
      ⟨ih.of_le k.zero_le, ?_⟩
    have hpW : ∀ᶠ i in l, ContDiffOn ℝ ∞ (p i) W := hpV₀.mono fun i hi => hi.mono hWV₀
    obtain ⟨-, hres⟩ := DerivsTendsto.comp (Φ := Φ) k (Metric.isOpen_ball (x := x) (ε := r / 2))
      (isCompact_closedBall x (r / 2)) ball_subset_closedBall isOpen_ball hWr
      (hsmooth.prodMk (hqV₀.mono (ball_subset_closedBall.trans (hsub.trans inter_subset_right))))
      isOpen_univ hΦ.contDiffOn (fun _ _ => mem_univ _)
      (by filter_upwards [hfW, hpW] with i hi hi'; exact hi.prodMk hi')
      (ih.prodMk ((hpd k).mono hWV₀) isOpen_ball hfW (hsmooth.mono hW) hpW (hqV₀.mono hWV₀))
    refine hres.congr isOpen_ball ?_ fun y hy => (hg y (hW hy)).fderiv
    filter_upwards [hf] with i hi y hy
    exact hi.2 y (hsub (ball_subset_closedBall (hW hy))).1

/-- **Compactness from an equation for the differential.**  A subsequence of solutions of
`df n = Φ (f n, p n)` with values in a compact set converges with all derivatives on a ball when
the coefficients do so on a neighbourhood of the closed ball. -/
theorem exists_subseq_tendstoNear_of_fderiv_eq {x : E} {r : ℝ} {O : Set E} (hO : IsOpen O)
    (hrO : closedBall x r ⊆ O) {f : ℕ → E → F} {p : ℕ → E → P} {q : E → P}
    {Φ : F × P → E →L[ℝ] F} (hΦ : ContDiff ℝ ∞ Φ) {S : Set F} (hS : IsCompact S)
    (hp : ∀ y ∈ closedBall x r, TendstoNear atTop p q y)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) O ∧
      ∀ y ∈ O, f n y ∈ S ∧ _root_.fderiv ℝ (f n) y = Φ (f n y, p n y)) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧
      ∀ y ∈ ball x r, TendstoNear atTop (fun n => f (φ n)) g y := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace P := FiniteDimensional.proper_real P
  set K := closedBall x r
  have hK : IsCompact K := isCompact_closedBall x r
  have hqc : ContinuousOn q K := fun y hy => by
    obtain ⟨V, hV, hyV, -, hqV, -⟩ := hp y hy
    exact (hqV.continuousOn.continuousAt (hV.mem_nhds hyV)).continuousWithinAt
  have hpb : ∀ᶠ n in atTop, ∀ y ∈ K, p n y ∈ cthickening 1 (q '' K) := by
    refine hK.induction_on
      (p := fun s => ∀ᶠ n in atTop, ∀ y ∈ s, y ∈ K → p n y ∈ cthickening 1 (q '' K))
      (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
      (fun s t hst ht => ht.mono fun n hn y hy => hn y (hst hy))
      (fun s t hs ht => by
        filter_upwards [hs, ht] with n hn hn' y hy
        exact hy.elim (hn y) (hn' y)) (fun y hy => ?_) |>.mono fun n hn y hy => hn y hy hy
    obtain ⟨V, hV, hyV, -, -, hd⟩ := hp y hy
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV),
      ((hd 0).eventually_norm_sub_lt one_pos).mono fun n hn z hz hzK =>
        mem_cthickening_of_dist_le _ (q z) 1 _ (mem_image_of_mem q hzK)
          (by rw [dist_eq_norm]; exact (hn z hz).le)⟩
  obtain ⟨C, hC⟩ := (hS.prod (hK.image_of_continuousOn hqc).cthickening
    ).exists_bound_of_continuousOn hΦ.continuous.continuousOn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.and hpb)
  let Fn : ℕ → BoundedContinuousFunction K F := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun y : K => f (N + n) y,
      continuousOn_iff_continuous_domRestrict.1
        ((hN (N + n) (Nat.le_add_right N n)).1.1.continuousOn.mono hrO)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hlip : ∀ n, ∀ y z : K, dist (Fn n y) (Fn n z) ≤ |C| * dist y z := by
    intro n y z
    obtain ⟨⟨hfn, hfn'⟩, hpn⟩ := hN (N + n) (Nat.le_add_right N n)
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hfn.contDiffAt (hO.mem_nhds (hrO hw))).differentiableAt (by simp))
      (fun w hw => by
        rw [(hfn' w (hrO hw)).2]
        exact (hC _ ⟨(hfn' w (hrO hw)).1, hpn w hw⟩).trans (le_abs_self C)) z.2 y.2
  have hcomp : IsCompact (closure (range Fn)) := by
    refine BoundedContinuousFunction.arzela_ascoli S hS (range Fn) ?_ ?_
    · rintro h y ⟨n, rfl⟩
      exact ((hN (N + n) (Nat.le_add_right N n)).1.2 y (hrO y.2)).1
    · refine UniformEquicontinuous.equicontinuous
        (uniformEquicontinuous_of_continuity_modulus (fun t => |C| * t) ?_ _ ?_)
      · simpa using (continuous_const.mul continuous_id).tendsto' (f := fun t : ℝ => |C| * t) 0 0
          (by simp)
      · rintro y z ⟨_, n, rfl⟩
        exact hlip n y z
  classical
  obtain ⟨G, -, φ, hφ, hG⟩ := hcomp.tendsto_subseq fun n => subset_closure (mem_range_self n)
  let g : E → F := fun y => if h : y ∈ K then G ⟨y, h⟩ else 0
  have hψ : StrictMono fun n => N + φ n := hφ.const_add N
  have hu : TendstoUniformlyOn (fun n => f (N + φ n)) g atTop (ball x r) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 hG ε hε] with n hn y hy
    have hyK : y ∈ K := ball_subset_closedBall hy
    simp only [g, dif_pos hyK]
    calc dist (G ⟨y, hyK⟩) (f (N + φ n) y) = dist (Fn (φ n) ⟨y, hyK⟩) (G ⟨y, hyK⟩) := dist_comm _ _
      _ ≤ dist (Fn (φ n)) G := BoundedContinuousFunction.dist_coe_le_dist _
      _ < ε := hn
  refine ⟨fun n => N + φ n, g, hψ, fun y hy => ?_⟩
  obtain ⟨V, hV, hyV, hpV, hqV, hd⟩ := hp y (ball_subset_closedBall hy)
  have hsubseq : TendstoNear atTop (fun n => p (N + φ n)) q y :=
    ⟨V, hV, hyV, hψ.tendsto_atTop.eventually hpV, hqV,
      fun k j hj ε hε => hψ.tendsto_atTop.eventually (hd k j hj ε hε)⟩
  exact tendstoNear_of_fderiv_eq isOpen_ball hy hΦ hsubseq
    (Eventually.of_forall fun n =>
      ⟨(hN _ (Nat.le_add_right N _)).1.1.mono (ball_subset_closedBall.trans hrO),
        fun z hz => ((hN _ (Nat.le_add_right N _)).1.2 z
          (hrO (ball_subset_closedBall hz))).2⟩) hu

end SmoothConvergence
