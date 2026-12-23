/-
Lifts to nearby twisted curves across an exceptional point.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.PuncturedLift
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Lifts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.SheetMatching
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.SinglePoints

/-!
# Lifts across an exceptional point

Let a disc of the source be embedded in the limit curve so that off its centre the points are
simple and share their values with no other point of their fibres, and let the late twisted curves
have full fibres over its deformed image but for one point tending to the centre, where the
symmetries of the deformed map are rotations.  Then the single points, followed around the moving
point, close up and give late lifts on a smaller disc, whose values converge to those of the limit.

## Main results

* `BorderedFloer.Isotopy.IsApproximation.exists_puncturedLift`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer Metric FloerAnalysis StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy.IsApproximation

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {b : ℕ → D.Parameter}

/-- **The lift across the centre.** -/
theorem exists_puncturedLift (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    (hb : Tendsto b atTop (𝓝 0)) {p : ℂ → X} {R : ℝ} (hR : 0 < R)
    (hp : ContinuousOn p (closedBall 0 R)) {c : X → ℂ}
    (hc : ContinuousOn c (p '' closedBall 0 R)) (hcp : ∀ z ∈ closedBall (0 : ℂ) R, c (p z) = z)
    (hsimple : ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → IsSimplePoint (completion v Pm Pp) (p z))
    (hsep : ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → ∀ q,
      completion v Pm Pp q = completion v Pm Pp (p z) → u q = u (p z) → q = p z)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0))
    (hfull : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, z ≠ a n →
      (completion (vn n) (Pmn n) (Ppn n) ⁻¹'
        {completion (D.deform (b n)) Pm Pp (p z)}).ncard = H.genus)
    (Ω : Finset ℂ) (hΩ : ∀ ξ ∈ Ω, ξ ≠ 1 ∧ ‖ξ‖ = 1)
    (hsymm : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ∀ ξ ∈ Ω,
      a n + ξ * (z - a n) ∈ closedBall (0 : ℂ) R →
        completion (D.deform (b n)) Pm Pp (p (a n + ξ * (z - a n))) =
          completion (D.deform (b n)) Pm Pp (p z))
    (hfib : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, ∀ z' ∈ closedBall (0 : ℂ) R,
      completion (D.deform (b n)) Pm Pp (p z) = completion (D.deform (b n)) Pm Pp (p z') →
        z' = z ∨ ∃ ξ ∈ Ω, z' - a n = ξ * (z - a n)) :
    ∃ r, 0 < r ∧ r ≤ R ∧ ∃ F : ∀ n, X → Xn n,
      IsLift Pm Pp u D b Pmn Ppn un vn (p '' closedBall 0 r) F := by
  classical
  have := hA.toApproximationOn.borderedRiemannSurface
  have := hA.toApproximationOn.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hv := hA.toApproximationOn.isStripMap
  set f := completion v Pm Pp
  set fn : ∀ n, Xn n → ℂ := fun n => completion (vn n) (Pmn n) (Ppn n)
  set G : ℕ → ℂ → ℂ := fun n z => completion (D.deform (b n)) Pm Pp (p z)
  have hdeg : ∀ n, ∃ hf : IsDiscMap (fn n), IsNowhereConstant (fn n) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → (fn n ⁻¹' {w}).ncard ≤ H.genus := fun n => by
    obtain ⟨hf, hnc, hcount, hcirc⟩ := (hA.curves n).exists_fibre_count
    obtain ⟨d, hd⟩ := hf.exists_degree hnc
    have hdg : d = H.genus := by
      rw [← (hd 1 (by simp)).2 fun q hq => hcirc q (by rw [hq, norm_one]),
        hcount 1 (by simp) fun q hq => hcirc q (by rw [hq, norm_one])]
    subst hdg
    exact ⟨hf, hnc, fun w hw => (hd w hw).1⟩
  have hne : ∀ n, Nonempty (Xn n) := fun n => hA.toApproximationOn.nonempty_source n (p 0)
  have huc : Continuous u := hA.curve.continuous.1
  -- the annuli
  have hann : ∀ r', 0 < r' → IsCompact (p '' (closedBall 0 R ∩ {z : ℂ | r' ≤ ‖z‖})) := fun r' _ =>
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
      continuous_norm)).image_of_continuousOn (hp.mono inter_subset_left)
  have hannsimple : ∀ r', 0 < r' → ∀ r ∈ p '' (closedBall 0 R ∩ {z : ℂ | r' ≤ ‖z‖}),
      IsSimplePoint f r ∧ ∀ q, f q = f r → u q = u r → q = r := by
    rintro r' hr' _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    have hz0 : z ≠ 0 := fun h => (hr'.trans_le hz').ne' (by rw [h, norm_zero])
    exact ⟨hsimple z hz hz0, hsep z hz hz0⟩
  have huniq := fun r' (hr' : 0 < r') => hA.exists_separating hb (hann r' hr')
    (fun r hr => (hannsimple r' hr' r hr).1) fun r hr => (hannsimple r' hr' r hr).2
  have hexist := fun r' (hr' : 0 < r') {W : Set (H.Surface × H.Surface)} (hW : IsOpen W)
      (hWd : ∀ a, (a, a) ∈ W) => hA.eventually_exists_near hb (hann r' hr')
    (fun r hr => (hannsimple r' hr' r hr).1) (fun r hr => (hannsimple r' hr' r hr).2) hW hWd
  obtain ⟨W₁, hW₁, hW₁d, hW₁u⟩ := huniq (R / 8) (by linarith)
  -- the half planes over the moving discs
  set C : Set ℂ := {s | s.re ≤ Real.log (R / 2)}
  set A : ℝ → Set ℂ := fun r' => {s | Real.log (2 * r') ≤ s.re} ∩ C
  have hdef := hb.eventually (D.eventually_continuous_completion_deform hv)
  have hnorm := hb.eventually (D.eventually_norm_completion_deform_le hv)
  have hmoving : ∀ᶠ n in atTop, ∀ z : ℂ, ‖z - a n‖ ≤ R / 2 → z ∈ closedBall (0 : ℂ) R := by
    filter_upwards [ha.norm.eventually
      (gt_mem_nhds (show ‖(0 : ℂ)‖ < R / 2 by simpa using half_pos hR))]
      with n hn z hz
    have := norm_add_le (z - a n) (a n)
    rw [sub_add_cancel] at this
    exact mem_closedBall_zero_iff.2 (by linarith)
  have hexpR : ∀ s ∈ C, ‖Complex.exp s‖ ≤ R / 2 := fun s hs => by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.2 hs).trans_eq (Real.exp_log (half_pos hR))
  -- the index on an annulus
  have hsel : ∀ r', 0 < r' → r' ≤ R / 8 → ∀ {W : Set (H.Surface × H.Surface)}, IsOpen W →
      (∀ a, (a, a) ∈ W) → ∀ᶠ n in atTop,
        (∀ r ∈ p '' (closedBall 0 R ∩ {z : ℂ | r' ≤ ‖z‖}), ∀ q q',
          fn n q = completion (D.deform (b n)) Pm Pp r → (u r, un n q) ∈ W →
          fn n q' = completion (D.deform (b n)) Pm Pp r → (u r, un n q') ∈ W → q = q') →
        ∀ (S : Fin H.genus → ℂ → Xn n), (∀ i, ContinuousOn (S i) C) →
          (∀ i, ∀ s ∈ C, fn n (S i s) = G n (a n + Complex.exp s)) →
          (∀ s ∈ C, Function.Injective fun i => S i s) →
          (∀ s ∈ C, ∀ q, fn n q = G n (a n + Complex.exp s) → ∃ i, S i s = q) →
          ∃ j, ∀ s ∈ A r', (u (p (a n + Complex.exp s)), un n (S j s)) ∈ W := by
    intro r' hr' hr'R W hW hWd
    filter_upwards [hexist r' hr' hW hWd, hmoving,
      ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < r' by simpa using hr'))]
      with n hx hm han hu S hSc hSv hSi hSall
    have hin : ∀ s ∈ A r', a n + Complex.exp s ∈ closedBall (0 : ℂ) R ∩ {z : ℂ | r' ≤ ‖z‖} :=
      fun s hs => by
      refine ⟨hm _ (by rw [add_sub_cancel_left]; exact hexpR s hs.2), ?_⟩
      have h1 : 2 * r' ≤ ‖Complex.exp s‖ := by
        rw [Complex.norm_exp]
        exact (Real.exp_log (by linarith : (0 : ℝ) < 2 * r')).symm.trans_le (Real.exp_le_exp.2 hs.1)
      have h2 := norm_sub_le (a n + Complex.exp s) (a n)
      rw [add_sub_cancel_left] at h2
      show r' ≤ _
      linarith
    have hAc : IsPreconnected (A r') :=
      ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).isPreconnected
    have hAne : (A r').Nonempty := by
      refine ⟨((Real.log (R / 2) : ℝ) : ℂ), ?_, by simp [C]⟩
      show Real.log (2 * r') ≤ _
      rw [Complex.ofReal_re]
      exact Real.log_le_log (by linarith) (by linarith)
    have hval : ∀ i, ContinuousOn (fun s => (u (p (a n + Complex.exp s)), un n (S i s))) (A r') :=
      fun i => (huc.comp_continuousOn (hp.comp (by fun_prop) fun s hs => (hin s hs).1)).prodMk
        ((hA.curves n).continuous.1.comp_continuousOn ((hSc i).mono fun s hs => hs.2))
    refine exists_subset_of_isPreconnected hAc hAne
      (U := fun i => {s | (u (p (a n + Complex.exp s)), un n (S i s)) ∈ W})
      (fun i s hs hsW => (hval i s hs).eventually_mem (hW.mem_nhds hsW)) fun s hs => ?_
    obtain ⟨q, hq, hqW⟩ := hx _ (mem_image_of_mem p (hin s hs))
    obtain ⟨i, rfl⟩ := hSall s hs.2 q hq
    exact ⟨i, hqW, fun i' hi' => hSi s hs.2
      (hu _ (mem_image_of_mem p (hin s hs)) _ _ (hSv i' s hs.2) hi' hq hqW)⟩
  -- the lifts on the moving discs
  set s₀ : ℂ := ((Real.log (R / 4) : ℝ) : ℂ) with hs₀def
  have hs₀ : ∀ r', 0 < r' → r' ≤ R / 8 → s₀ ∈ A r' ∧ s₀ + 2 * π * Complex.I ∈ A r' :=
    fun r' hr' hr'R => by
    have h1 : Real.log (2 * r') ≤ Real.log (R / 4) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (R / 4) ≤ Real.log (R / 2) := Real.log_le_log (by linarith) (by linarith)
    simp [A, C, s₀, h1, h2]
  set good : ∀ n, (ℂ → Xn n) → Prop := fun n Ψ => ContinuousOn Ψ (closedBall (a n) (R / 2)) ∧
    (∀ z ∈ closedBall (a n) (R / 2), fn n (Ψ z) = G n z) ∧
    ∀ z ∈ closedBall (a n) (R / 2), R / 4 ≤ ‖z - a n‖ → (u (p z), un n (Ψ z)) ∈ W₁
  have hCmem : ∀ n, ∀ s ∈ C, a n + Complex.exp s ∈ closedBall (a n) (R / 2) := fun n s hs => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hexpR s hs
  have hsections : ∀ᶠ n in atTop, ContinuousOn (G n) (closedBall (a n) (R / 2)) ∧
      (∀ z ∈ closedBall (a n) (R / 2), ‖G n z‖ ≤ 1) ∧
      (∀ z ∈ closedBall (a n) (R / 2), z ≠ a n → (fn n ⁻¹' {G n z}).ncard = H.genus) ∧
      ∃ S : Fin H.genus → ℂ → Xn n, (∀ i, ContinuousOn (S i) C) ∧
        (∀ i, ∀ s ∈ C, fn n (S i s) = G n (a n + Complex.exp s)) ∧
        (∀ s ∈ C, Function.Injective fun i => S i s) ∧
        ∀ s ∈ C, ∀ q, fn n q = G n (a n + Complex.exp s) → ∃ i, S i s = q := by
    filter_upwards [hdef, hnorm, hmoving, hfull] with n hd hn hm hfulln
    have hsub : closedBall (a n) (R / 2) ⊆ closedBall 0 R := fun z hz =>
      hm z (by rwa [← dist_eq_norm])
    have hGc : ContinuousOn (G n) (closedBall (a n) (R / 2)) :=
      hd.1.comp_continuousOn (hp.mono hsub)
    obtain ⟨hf, hnc, hle⟩ := hdeg n
    refine ⟨hGc, fun z hz => hn _, fun z hz hza => hfulln z (hsub hz) hza, ?_⟩
    exact hf.exists_sections hnc hle (convex_halfSpace_re_le _)
      ⟨s₀, (hs₀ (R / 8) (by linarith) le_rfl).1.2⟩ (hGc.comp (by fun_prop) (hCmem n))
      (fun s hs => hn _) fun s hs => hfulln _ (hsub (hCmem n s hs)) (by simp)
  have hlift : ∀ᶠ n in atTop, ∃ Ψ, good n Ψ := by
    filter_upwards [hsections, hsel (R / 8) (by linarith) le_rfl hW₁ hW₁d, hW₁u, hmoving,
      ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < R / 8 by simpa using by linarith))]
      with n ⟨hGc, hG1, hfulln, S, hSc, hSv, hSi, hSall⟩ hs hu hm han
    obtain ⟨hf, hnc, hle⟩ := hdeg n
    obtain ⟨j, hj⟩ := hs hu S hSc hSv hSi hSall
    obtain ⟨hs₁, hs₂⟩ := hs₀ (R / 8) (by linarith) le_rfl
    have he : Complex.exp (s₀ + 2 * π * Complex.I) = Complex.exp s₀ := by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hper : S j (s₀ + 2 * π * Complex.I) = S j s₀ := by
      refine hu (p (a n + Complex.exp s₀)) (mem_image_of_mem p ⟨hm _ ?_, ?_⟩) _ _ ?_ ?_
        (hSv j _ hs₁.2) (hj _ hs₁)
      · rw [add_sub_cancel_left]; exact hexpR _ hs₁.2
      · have h2 := norm_sub_le (a n + Complex.exp s₀) (a n)
        rw [add_sub_cancel_left, Complex.norm_exp,
          show s₀.re = Real.log (R / 4) from Complex.ofReal_re _, Real.exp_log (by linarith)] at h2
        show R / 8 ≤ _
        linarith
      · exact (hSv j _ hs₂.2).trans (by simp only [G, he])
      · have := hj _ hs₂
        rwa [he] at this
    obtain ⟨Ψ, hΨc, hΨv, hΨ⟩ := hf.exists_lift_of_loop hnc hle (half_pos hR) hGc hG1 hfulln
      (hSc j) (hSv j) hs₁.2 hper
    refine ⟨Ψ, hΨc, hΨv, fun z hz hz4 => ?_⟩
    have hza : z - a n ≠ 0 := norm_pos_iff.1 (by linarith)
    have hmem : Complex.log (z - a n) ∈ A (R / 8) := by
      refine ⟨?_, ?_⟩
      · show Real.log (2 * (R / 8)) ≤ _
        rw [Complex.log_re]
        exact Real.log_le_log (by linarith) (by linarith)
      · show (Complex.log (z - a n)).re ≤ _
        rw [Complex.log_re]
        exact Real.log_le_log (norm_pos_iff.2 hza) (by rwa [← dist_eq_norm])
    have h := hj _ hmem
    rwa [← hΨ _ hmem.2, Complex.exp_log hza, add_sub_cancel] at h
  set Ψ : ∀ n, ℂ → Xn n := fun n => if h : ∃ Ψ, good n Ψ then h.choose else fun _ => (hne n).some
  have hΨ : ∀ᶠ n in atTop, good n (Ψ n) := hlift.mono fun n hn => by
    simp only [Ψ, dif_pos hn]
    exact hn.choose_spec
  -- the values are near on every annulus
  have hnear : ∀ r', 0 < r' → r' ≤ R / 8 → ∀ {W : Set (H.Surface × H.Surface)}, IsOpen W →
      (∀ a, (a, a) ∈ W) → ∀ᶠ n in atTop, ∀ z : ℂ, 2 * r' ≤ ‖z - a n‖ → ‖z - a n‖ ≤ R / 2 →
        (u (p z), un n (Ψ n z)) ∈ W := by
    intro r' hr' hr'R W hW hWd
    obtain ⟨W', hW', hW'd, hW'u⟩ := huniq r' hr'
    filter_upwards [hsections,
      hsel r' hr' hr'R (W := W ∩ (W' ∩ W₁)) (hW.inter (hW'.inter hW₁))
        (fun a => ⟨hWd a, hW'd a, hW₁d a⟩), hW'u, hΨ, hW₁u, hmoving,
      ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < R / 8 by simpa using by linarith))]
      with n ⟨hGc, hG1, hfulln, S, hSc, hSv, hSi, hSall⟩ hs hu hg hu₁ hm han z hz1 hz2
    obtain ⟨j, hj⟩ := hs (fun r hr q q' e hq e' hq' => hu r hr q q' e hq.2.1 e' hq'.2.1)
      S hSc hSv hSi hSall
    obtain ⟨hf, hnc, hle⟩ := hdeg n
    obtain ⟨hs₁, -⟩ := hs₀ r' hr' hr'R
    have hn₀ : ‖a n + Complex.exp s₀ - a n‖ = R / 4 := by
      rw [add_sub_cancel_left, Complex.norm_exp,
        show s₀.re = Real.log (R / 4) from Complex.ofReal_re _, Real.exp_log (by linarith)]
    have heq : EqOn (fun s => Ψ n (a n + Complex.exp s)) (S j) C := by
      refine hf.eqOn_of_lifts hnc hle (convex_halfSpace_re_le _)
        (hGc.comp (by fun_prop) (hCmem n)) (fun s hs => hG1 _ (hCmem n s hs))
        (fun s hs => hfulln _ (hCmem n s hs) (by simp)) (hg.1.comp (by fun_prop) (hCmem n))
        (fun s hs => hg.2.1 _ (hCmem n s hs)) (hSc j) (hSv j) hs₁.2 ?_
      refine hu₁ (p (a n + Complex.exp s₀)) (mem_image_of_mem p
        ⟨hm _ (hn₀.le.trans (by linarith)), ?_⟩) _ _ (hg.2.1 _ (hCmem n _ hs₁.2))
        (hg.2.2 _ (hCmem n _ hs₁.2) hn₀.ge) (hSv j _ hs₁.2) (hj _ hs₁).2.2
      have h2 := norm_sub_le (a n + Complex.exp s₀) (a n)
      rw [hn₀] at h2
      show R / 8 ≤ _
      linarith
    have hza : z - a n ≠ 0 := norm_pos_iff.1 (by linarith)
    have hmem : Complex.log (z - a n) ∈ A r' := by
      refine ⟨?_, ?_⟩
      · show Real.log (2 * r') ≤ _
        rw [Complex.log_re]
        exact Real.log_le_log (by linarith) hz1
      · show (Complex.log (z - a n)).re ≤ _
        rw [Complex.log_re]
        exact Real.log_le_log (norm_pos_iff.2 hza) hz2
    have h := heq hmem.2
    simp only [Complex.exp_log hza, add_sub_cancel] at h
    rw [h]
    have h' := (hj _ hmem).1
    rwa [Complex.exp_log hza, add_sub_cancel] at h'
  -- convergence off the centre
  have htend : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R / 2 →
      Tendsto (fun c : ℕ × ℂ => un c.1 (Ψ c.1 c.2)) (atTop ×ˢ 𝓝 z) (𝓝 (u (p z))) := by
    intro z hz0 hz
    refine tendsto_def.2 fun N hN => ?_
    obtain ⟨W, hW, hWd, hWN⟩ := exists_nhds_diagonal hN
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hd : Tendsto (fun c : ℕ × ℂ => ‖c.2 - a c.1‖) (atTop ×ˢ 𝓝 z) (𝓝 ‖z‖) := by
      simpa using (tendsto_snd.sub (ha.comp tendsto_fst)).norm
    have hup : ContinuousAt (fun z => u (p z)) z :=
      huc.continuousAt.comp (hp.continuousAt (mem_of_superset (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (hz.trans (half_lt_self hR)))) ball_subset_closedBall))
    filter_upwards [tendsto_fst.eventually (hnear (min (R / 8) (‖z‖ / 4))
        (lt_min (by linarith) (by linarith)) (min_le_left _ _) hW hWd),
      hd.eventually (Ioo_mem_nhds (show ‖z‖ / 2 < ‖z‖ by linarith) hz),
      tendsto_snd.eventually (hup.eventually hWN)] with c hc hcd hcN
    exact hcN _ (hc _ (by linarith [hcd.1, min_le_right (R / 8) (‖z‖ / 4)]) hcd.2.le)
  -- convergence at the centre
  have htend0 : Tendsto (fun c : ℕ × ℂ => un c.1 (Ψ c.1 c.2)) (atTop ×ˢ 𝓝 0) (𝓝 (u (p 0))) := by
    refine tendsto_nhds.2 fun M hMo hM => ?_
    obtain ⟨O, hO, hOd⟩ := ((SymmetricProductSpace.points
      (fibreValues H.1.1 w (f (p 0)))).toFinset.finite_toSet).t2_separation
    set U : H.Surface → Set H.Surface := fun b => if b = u (p 0) then O b ∩ M else O b
    have hUo : ∀ b, IsOpen (U b) := fun b => by
      simp only [U]
      split_ifs
      exacts [(hO b).2.inter hMo, (hO b).2]
    have hUmem : ∀ b, b ∈ U b := fun b => by
      simp only [U]
      split_ifs with h
      exacts [⟨(hO b).1, h ▸ hM⟩, (hO b).1]
    have hUO : ∀ b, U b ⊆ O b := fun b => by
      simp only [U]
      split_ifs
      exacts [inter_subset_left, Subset.rfl]
    obtain ⟨wn, hwn, hwlim⟩ := hA.converges
    have hp0 : ContinuousAt p 0 := hp.continuousAt (closedBall_mem_nhds _ hR)
    have hGlim : Tendsto (fun c : ℕ × ℂ => G c.1 c.2) (atTop ×ˢ 𝓝 0) (𝓝 (f (p 0))) ∧
        ∀ᶠ c : ℕ × ℂ in atTop ×ˢ 𝓝 0, ‖G c.1 c.2‖ ≤ 1 := by
      have ht : Tendsto (fun c : ℕ × ℂ => (c.1, p c.2)) (atTop ×ˢ 𝓝 0) (atTop ×ˢ 𝓝 (p 0)) :=
        tendsto_fst.prodMk (hp0.tendsto.comp tendsto_snd)
      obtain ⟨h1, h2⟩ := hA.toApproximationOn.tendsto_completion D hb (p 0)
      exact ⟨h1.comp ht, ht.eventually h2⟩
    have hev := (tendsto_fibreValues (hwlim.comp tendsto_fst) hGlim.1
      (hv.isDiscMap.norm_le _) hGlim.2).eventually
        ((SymmetricProductSpace.isOpen_setOf_forall_mem
          (isOpen_biUnion fun b (_ : b ∈ SymmetricProductSpace.points
            (fibreValues H.1.1 w (f (p 0)))) => hUo b)).mem_nhds
          fun b hb => mem_biUnion hb (hUmem b))
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hev.and (hGlim.2.and
      (tendsto_snd.eventually ((huc.continuousAt.comp hp0).eventually_mem
        ((hUo _).mem_nhds (hUmem (u (p 0))))))))
    obtain ⟨ε₀, hε₀, hε₀b⟩ := Metric.mem_nhds_iff.1 hpb
    obtain ⟨ε, hε, hεε₀, hεR⟩ : ∃ ε > 0, ε < ε₀ ∧ ε ≤ R / 8 :=
      ⟨min (ε₀ / 2) (R / 8), lt_min (half_pos hε₀) (by linarith),
        (min_le_left _ _).trans_lt (half_lt_self hε₀), min_le_right _ _⟩
    have hp0mem : u (p 0) ∈ SymmetricProductSpace.points (fibreValues H.1.1 w (f (p 0))) :=
      (hA.curve.mem_fibreValues_iff hA.tautological (hv.isDiscMap.norm_le _) _).2 ⟨p 0, rfl, rfl⟩
    have hεz : ((ε : ℂ)) ≠ 0 := by exact_mod_cast hε.ne'
    have hone : ∀ᶠ n in atTop, un n (Ψ n ε) ∈ U (u (p 0)) := by
      obtain ⟨n₀, hn₀⟩ := hpa.exists
      have hu : u (p (ε : ℂ)) ∈ U (u (p 0)) :=
        (hab hn₀ (hε₀b (by simp [abs_of_pos hε, hεε₀] : (ε : ℂ) ∈ ball 0 ε₀))).2.2
      obtain ⟨qa, hqa, qb, hqb, hq⟩ := eventually_prod_iff.1
        ((htend ε hεz (by simp [abs_of_pos hε]; linarith)).eventually_mem ((hUo _).mem_nhds hu))
      exact hqa.mono fun n hn => hq hn hqb.self_of_nhds
    have key : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) ε, un n (Ψ n z) ∈ M := by
      filter_upwards [hpa, hΨ, hone,
        ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < R / 8 by simpa using by linarith))]
        with n hn hg h1 han z hz
      have hsub : closedBall (0 : ℂ) ε ⊆ closedBall (a n) (R / 2) := fun z hz => by
        rw [mem_closedBall, dist_eq_norm]
        linarith [norm_sub_le z (a n), mem_closedBall_zero_iff.1 hz]
      have hcont : ContinuousOn (fun z => un n (Ψ n z)) (closedBall 0 ε) :=
        (hA.curves n).continuous.1.comp_continuousOn (hg.1.mono hsub)
      have hin : ∀ z ∈ closedBall (0 : ℂ) ε,
          ∃ b ∈ SymmetricProductSpace.points (fibreValues H.1.1 w (f (p 0))),
            un n (Ψ n z) ∈ U b := fun z hz => by
        obtain ⟨h1, h2, -⟩ := hab hn (hε₀b (closedBall_subset_ball hεε₀ hz))
        obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1
          (h1 _ (((hA.curves n).mem_fibreValues_iff (hwn n) h2 _).2
            ⟨Ψ n z, hg.2.1 z (hsub hz), rfl⟩))
        exact ⟨b, hb, hb'⟩
      by_contra hnot
      obtain ⟨b, hb, hzb⟩ := hin z hz
      have hbne : b ≠ u (p 0) := fun h => hnot (by
        subst h
        simp only [U, if_pos rfl] at hzb
        exact hzb.2)
      obtain ⟨O₁, hO₁, hO₁eq⟩ := continuousOn_iff'.1 hcont (U (u (p 0))) (hUo _)
      obtain ⟨O₂, hO₂, hO₂eq⟩ := continuousOn_iff'.1 hcont
        (⋃ b ∈ {b | b ∈ SymmetricProductSpace.points (fibreValues H.1.1 w (f (p 0))) ∧
          b ≠ u (p 0)}, U b) (isOpen_biUnion fun b _ => hUo b)
      obtain ⟨z', hz', hz1, hz2⟩ := (convex_closedBall (0 : ℂ) ε).isPreconnected O₁ O₂ hO₁ hO₂
        (fun z' hz' => by
          obtain ⟨b', hb', hzb'⟩ := hin z' hz'
          by_cases h : b' = u (p 0)
          · exact .inl ((hO₁eq.subset ⟨h ▸ hzb', hz'⟩).1)
          · exact .inr ((hO₂eq.subset ⟨mem_biUnion (show b' ∈ {b | _ ∧ b ≠ u (p 0)} from ⟨hb', h⟩)
              hzb', hz'⟩).1))
        ⟨ε, by simp [abs_of_pos hε], (hO₁eq.subset ⟨h1, by simp [abs_of_pos hε]⟩).1⟩
        ⟨z, hz, (hO₂eq.subset ⟨mem_biUnion (show b ∈ {b | _ ∧ b ≠ u (p 0)} from ⟨hb, hbne⟩)
          hzb, hz⟩).1⟩
      have e1 := (hO₁eq.superset ⟨hz1, hz'⟩).1
      obtain ⟨b', hb', e2⟩ := mem_iUnion₂.1 (hO₂eq.superset ⟨hz2, hz'⟩).1
      exact disjoint_left.1 (hOd (by simpa using hb'.1) (by simpa using hp0mem) hb'.2)
        (hUO _ e2) (hUO _ e1)
    filter_upwards [tendsto_fst.eventually key,
      tendsto_snd.eventually (closedBall_mem_nhds (0 : ℂ) hε)] with c hc hc2
    exact hc _ hc2
  have htendall : ∀ z : ℂ, ‖z‖ < R / 2 →
      Tendsto (fun c : ℕ × ℂ => un c.1 (Ψ c.1 c.2)) (atTop ×ˢ 𝓝 z) (𝓝 (u (p z))) := fun z hz =>
    (eq_or_ne z 0).elim (fun h => h ▸ htend0) fun h => htend z h hz
  -- different values at the rotated points
  set z₁ : ℂ := ((R / 4 : ℝ) : ℂ)
  have hz₁ : ‖z₁‖ = R / 4 := by
    simp only [z₁, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by linarith)
  have hrot : ∀ᶠ n in atTop, ∀ ξ ∈ Ω,
      un n (Ψ n (a n + z₁)) ≠ un n (Ψ n (a n + ξ * z₁)) := by
    refine (eventually_all_finset Ω).2 fun ξ hξ => ?_
    obtain ⟨hξ1, hξn⟩ := hΩ ξ hξ
    have hξz : ‖ξ * z₁‖ = R / 4 := by rw [norm_mul, hξn, one_mul, hz₁]
    have hadd : ∀ z : ℂ, Tendsto (fun n => a n + z) atTop (𝓝 z) := fun z => by
      simpa using ha.add_const z
    have hval : ∀ z : ℂ, ‖z‖ = R / 4 →
        Tendsto (fun n => un n (Ψ n (a n + z))) atTop (𝓝 (u (p z))) := fun z hz =>
      (htendall z (by linarith)).comp (tendsto_id.prodMk (hadd z))
    have hG : ∀ z : ℂ, ‖z‖ = R / 4 → Tendsto (fun n => G n (a n + z)) atTop (𝓝 (f (p z))) :=
      fun z hz => (hA.toApproximationOn.tendsto_completion D hb (p z)).1.comp (tendsto_id.prodMk
        ((hp.continuousAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (by linarith)))
          ).tendsto.comp (hadd z)))
    have hfeq : f (p (ξ * z₁)) = f (p z₁) := by
      refine tendsto_nhds_unique (hG _ hξz) ((hG _ hz₁).congr' ?_)
      filter_upwards [hsymm, hmoving] with n hs hm
      have h1 := hs (a n + z₁) (hm _ (by rw [add_sub_cancel_left]; linarith)) ξ hξ
        (by rw [add_sub_cancel_left]; exact hm _ (by rw [add_sub_cancel_left]; linarith))
      rw [add_sub_cancel_left] at h1
      exact h1.symm
    have hne' : u (p z₁) ≠ u (p (ξ * z₁)) := fun h => by
      have hmem : ∀ z : ℂ, ‖z‖ = R / 4 → z ∈ closedBall (0 : ℂ) R :=
        fun z hz => mem_closedBall_zero_iff.2 (by linarith)
      have h0 : z₁ ≠ 0 := norm_pos_iff.1 (by linarith)
      have := congrArg c (hsep z₁ (hmem _ hz₁) h0 (p (ξ * z₁)) hfeq h.symm)
      rw [hcp _ (hmem _ hξz), hcp _ (hmem _ hz₁)] at this
      exact hξ1 ((mul_eq_right₀ h0).1 this)
    exact ((hval _ hz₁).prodMk_nhds (hval _ hξz)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
        (show (u (p z₁), u (p (ξ * z₁))) ∈ {q : H.Surface × H.Surface | q.1 ≠ q.2} from hne'))
  -- injectivity
  have hr : closedBall (0 : ℂ) (R / 4) ⊆ closedBall 0 R :=
    closedBall_subset_closedBall (by linarith)
  have hinj : ∀ᶠ n in atTop, InjOn (Ψ n) (closedBall 0 (R / 4)) := by
    filter_upwards [hΨ, hfib, hrot, hsections, hsymm, hmoving,
      ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < R / 8 by simpa using by linarith))]
      with n hg hfb hro ⟨hGc, hG1, hfulln, _⟩ hs hm han z hz z' hz' he
    have hmem : ∀ z ∈ closedBall (0 : ℂ) (R / 4), z ∈ closedBall (a n) (R / 2) := fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le z (a n), mem_closedBall_zero_iff.1 hz]
    have hGeq : G n z = G n z' := by rw [← hg.2.1 z (hmem z hz), ← hg.2.1 z' (hmem z' hz'), he]
    rcases hfb z (hr hz) z' (hr hz') hGeq with h | ⟨ξ, hξ, h⟩
    · exact h.symm
    rcases eq_or_ne z (a n) with hza | hza
    · rw [hza, sub_self, mul_zero, sub_eq_zero] at h
      exact hza.trans h.symm
    exfalso
    obtain ⟨hξ1, hξn⟩ := hΩ ξ hξ
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by rw [hξn]; exact one_pos)
    set lam := Complex.log ξ
    have hlam : lam.re = 0 := by rw [Complex.log_re, hξn, Real.log_one]
    have hshift : ∀ s ∈ C, s + lam ∈ C := fun s hs => by
      show (s + lam).re ≤ _
      rw [Complex.add_re, hlam, add_zero]
      exact hs
    have hexp : ∀ s, a n + Complex.exp (s + lam) = a n + ξ * Complex.exp s := fun s => by
      rw [Complex.exp_add, Complex.exp_log hξ0, mul_comm]
    obtain ⟨hf, hnc, hle⟩ := hdeg n
    have heq : EqOn (fun s => Ψ n (a n + Complex.exp (s + lam)))
        (fun s => Ψ n (a n + Complex.exp s)) C := by
      have hzC : Complex.log (z - a n) ∈ C := by
        show (Complex.log (z - a n)).re ≤ _
        rw [Complex.log_re]
        exact Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hza))
          (by rw [← dist_eq_norm]; exact hmem z hz)
      refine hf.eqOn_of_lifts hnc hle (convex_halfSpace_re_le _)
        (hGc.comp (by fun_prop) (hCmem n)) (fun s hs => hG1 _ (hCmem n s hs))
        (fun s hs => hfulln _ (hCmem n s hs) (by simp))
        ((hg.1.comp (by fun_prop) (hCmem n)).comp (f := fun s => s + lam) (by fun_prop) hshift)
        (fun s hs' => ?_) (hg.1.comp (by fun_prop) (hCmem n))
        (fun s hs => hg.2.1 _ (hCmem n s hs)) hzC ?_
      · rw [hg.2.1 _ (hCmem n _ (hshift s hs')), hexp]
        have h1 := hs (a n + Complex.exp s) (hm _ (by rw [add_sub_cancel_left]; exact hexpR s hs'))
          ξ hξ (by
            rw [add_sub_cancel_left, ← hexp]
            exact hm _ (by rw [add_sub_cancel_left]; exact hexpR _ (hshift s hs')))
        rw [add_sub_cancel_left] at h1
        exact h1
      · simp only [hexp, Complex.exp_log (sub_ne_zero.2 hza), ← h, add_sub_cancel]
        exact he.symm
    have hs₁ := (hs₀ (R / 8) (by linarith) le_rfl).1.2
    have h4 := heq hs₁
    have e : Complex.exp s₀ = z₁ := by
      simp only [s₀, z₁, ← Complex.ofReal_exp, Real.exp_log (show (0 : ℝ) < R / 4 by linarith)]
    simp only [hexp, e] at h4
    exact hro ξ hξ (congrArg (un n) h4.symm)
  -- the piece
  refine ⟨R / 4, by linarith, by linarith, fun n r => Ψ n (c r), ?_, fun r hr' => ?_⟩
  · filter_upwards [hΨ, hinj,
      ha.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < R / 8 by simpa using by linarith))]
      with n hg hi han
    have hmaps : MapsTo c (p '' closedBall 0 (R / 4)) (closedBall 0 (R / 4)) := by
      rintro _ ⟨z, hz, rfl⟩
      rwa [hcp z (hr hz)]
    have hmem : ∀ z ∈ closedBall (0 : ℂ) (R / 4), z ∈ closedBall (a n) (R / 2) := fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le z (a n), mem_closedBall_zero_iff.1 hz]
    refine ⟨(hg.1.mono hmem).comp (hc.mono (image_mono hr)) hmaps,
      hi.comp ?_ hmaps, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
      rw [hcp z (hr hz), hcp z' (hr hz')] at he
      rw [he]
    · rintro _ ⟨z, hz, rfl⟩
      rw [hcp z (hr hz)]
      exact hg.2.1 z (hmem z hz)
  · obtain ⟨z, hz, rfl⟩ := hr'
    have h1 : Tendsto c (𝓝[p '' closedBall 0 (R / 4)] p z) (𝓝 z) := by
      have := ((hc.mono (image_mono hr)) (p z) (mem_image_of_mem p hz)).tendsto
      rwa [hcp z (hr hz)] at this
    exact (htendall z (by linarith [mem_closedBall_zero_iff.1 hz])).comp
      (tendsto_fst.prodMk (h1.comp tendsto_snd))

end BorderedFloer.Isotopy.IsApproximation
