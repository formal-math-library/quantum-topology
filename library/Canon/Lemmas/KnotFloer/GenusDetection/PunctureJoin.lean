/-
Maps to the circle of a punctured surface with the punctures gathered at two points.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SurfaceWindings
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.TietzeExtension

/-!
# Gathering punctures

A map to the circle of a surface without finitely many points is pushed radially out of coordinate
discs, so that points joined inside an open set are replaced by one point of it and nothing changes
outside the set.  On a closed surface a map off two points that does not turn round one of them
does not turn round the other, and extends over both.

## Main results

* `FloerAnalysis.GenusDetection.exists_agree_of_joined`: the punctures gathered at two points.
* `FloerAnalysis.GenusDetection.exists_extension_of_joined`: the map of the whole surface.
-/

open Set Filter Topology Metric
open HeegaardFloer.ModelDisk (HasWinding)
open scoped Real

noncomputable section

namespace FloerAnalysis.GenusDetection

/-- A self-map of the circle winds as often as its degree. -/
theorem hasWinding_degree (f : C(Circle, Circle)) {h : ℂ → ℂ}
    (he : ∀ ζ : Circle, h ζ = f ζ) : HasWinding h (Circle.degree f) := by
  obtain ⟨L, hL⟩ := Circle.exists_lift f
  have hval : ∀ t : ℝ, Complex.exp (L t * Complex.I) =
      h (Complex.exp (t * Complex.I)) / ‖h (Complex.exp (t * Complex.I))‖ := fun t => by
    rw [← Circle.coe_exp t, he, Circle.norm_coe, Complex.ofReal_one, div_one, ← hL t,
      Circle.coe_exp]
  refine ⟨L, L, L.continuous.continuousOn, L.continuous.continuousOn, fun t _ => hval t,
    fun t _ => hval t, ?_⟩
  have h2 := Circle.lift_add_two_pi L.continuous hL (-(π / 2))
  rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at h2
  rw [h2]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

omit [ChartedSpace ℂ S] in
/-- The turns along one period of a closed curve are the degree. -/
theorem displacement_curvePath_eq_degree (u : C(S, Circle)) (c : Circle → S) (hc : Continuous c) :
    Circle.displacement u (curvePath c hc 0 (2 * π)) = Circle.degree (u.comp ⟨c, hc⟩) := by
  obtain ⟨L, hL⟩ := Circle.exists_lift (u.comp ⟨c, hc⟩)
  rw [Circle.displacement_eq u _ (L.comp ⟨fun s : unitInterval => (s : ℝ) * (2 * π), by fun_prop⟩)
    fun s => ?_]
  · have h := Circle.lift_add_two_pi L.continuous hL 0
    rw [zero_add] at h
    simp [h]
  · show Circle.exp (L ((s : ℝ) * (2 * π))) = u (c (Circle.exp ((1 - (s : ℝ)) * 0 + s * (2 * π))))
    rw [hL, mul_zero, zero_add]
    rfl

/-- The radial push out of a coordinate disc: the punctures in it are replaced by its centre. -/
theorem exists_agree_push [T2Space S] {P : Set S} {f : S → Circle} (hf : ContinuousOn f Pᶜ)
    (x : S) {p : S} (hp : p ∈ (chartAt ℂ x).source) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall (chartAt ℂ x p) ρ ⊆ (chartAt ℂ x).target)
    (hP : ∀ y ∈ P, y ∈ (chartAt ℂ x).source → dist (chartAt ℂ x y) (chartAt ℂ x p) ≠ ρ) :
    ∃ g : S → Circle,
      ContinuousOn g (P \ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x p) ρ ∪ {p})ᶜ ∧
      EqOn g f ((chartAt ℂ x).symm '' closedBall (chartAt ℂ x p) ρ)ᶜ := by
  classical
  set φ := chartAt ℂ x
  set a := φ p
  set K := φ.symm '' closedBall a ρ
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hball)).isClosed
  set rad : ℂ → ℂ := fun v => a + (max ‖v - a‖ ρ / ‖v - a‖) • (v - a)
  have hrad : ∀ v, v ≠ a → ContinuousAt rad v := fun v hv => by
    have hc : ContinuousAt (fun w => ‖w - a‖) v := (continuousAt_id.sub continuousAt_const).norm
    exact continuousAt_const.add (((hc.max continuousAt_const).div hc
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hv))).smul (continuousAt_id.sub continuousAt_const))
  have hout : ∀ v, ρ ≤ ‖v - a‖ → rad v = v := fun v hv => by
    show a + (max ‖v - a‖ ρ / ‖v - a‖) • (v - a) = v
    rw [max_eq_left hv, div_self (hρ.trans_le hv).ne', one_smul, add_sub_cancel]
  have hin : ∀ v, v ≠ a → ‖v - a‖ ≤ ρ → dist (rad v) a = ρ := fun v hv hle => by
    have h0 : 0 < ‖v - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
    rw [dist_eq_norm]
    simp [rad, max_eq_right hle, abs_of_pos hρ, h0.ne']
  set r : S → S := fun y => if y ∈ K then φ.symm (rad (φ y)) else y
  have hK : ∀ y ∈ K, y ∈ φ.source ∧ φ y ∈ closedBall a ρ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨φ.map_target (hball hv), by rwa [φ.right_inv (hball hv)]⟩
  have hne : ∀ y ∈ K, y ≠ p → φ y ≠ a := fun y hy hyp e => hyp (φ.injOn (hK y hy).1 hp e)
  have htgt : ∀ y ∈ K, y ≠ p → rad (φ y) ∈ sphere a ρ := fun y hy hyp =>
    hin _ (hne y hy hyp) (by simpa [dist_eq_norm] using mem_closedBall.1 (hK y hy).2)
  have hrc : ∀ y, y ≠ p → ContinuousAt r y := fun y hy => by
    by_cases hyK : y ∈ K
    · obtain ⟨hys, -⟩ := hK y hyK
      have hc : ContinuousAt (φ.symm ∘ rad ∘ φ) y :=
        (φ.continuousAt_symm (hball (sphere_subset_closedBall (htgt y hyK hy)))).comp_of_eq
          ((hrad _ (hne y hyK hy)).comp (φ.continuousAt hys)) rfl
      refine hc.congr (eventually_of_mem (φ.open_source.mem_nhds hys) fun y' hy' => ?_)
      simp only [r, Function.comp_apply]
      split_ifs with h
      · rfl
      · rw [hout, φ.left_inv hy']
        by_contra hlt
        exact h ⟨φ y', mem_closedBall.2 (by rw [dist_eq_norm]; exact (not_le.1 hlt).le),
          φ.left_inv hy'⟩
    · exact continuousAt_id.congr
        (eventually_of_mem (hKc.isOpen_compl.mem_nhds hyK) fun y' hy' => (if_neg hy').symm)
  refine ⟨f ∘ r, hf.comp (fun y hy => (hrc y fun e => hy (Or.inr e)).continuousWithinAt)
    fun y hy => ?_, fun y hy => congrArg f (if_neg hy)⟩
  simp only [r]
  split_ifs with h
  · intro hmem
    have hs := htgt y h fun e => hy (Or.inr e)
    have ht := hball (sphere_subset_closedBall hs)
    refine hP _ hmem (φ.map_target ht) ?_
    rw [φ.right_inv ht]
    exact hs
  · exact fun hmem => hy (Or.inl ⟨hmem, h⟩)

/-- **The punctures gathered at two points.**  If each puncture is joined inside an open set to one
of two points, some map off these two agrees with the given one outside the set. -/
theorem exists_agree_of_joined [T2Space S] {V : Set S} (hV : IsOpen V) {w z : S} {f : S → Circle}
    {Q : Finset S}
    (hjoin : ∀ q ∈ Q, ∃ K : Set S, IsPreconnected K ∧ K ⊆ V ∧ q ∈ K ∧ (w ∈ K ∨ z ∈ K))
    (hf : ContinuousOn f (Q : Set S)ᶜ) :
    ∃ g : S → Circle, ContinuousOn g ({w, z} : Set S)ᶜ ∧ EqOn g f Vᶜ := by
  classical
  let Ok : Finset S → Prop := fun P => ∃ g : S → Circle, ContinuousOn g (P : Set S)ᶜ ∧ EqOn g f Vᶜ
  have hmono : ∀ {P P' : Finset S}, P ⊆ P' → Ok P → Ok P' := fun hs ⟨g, hg, he⟩ =>
    ⟨g, hg.mono (compl_subset_compl.2 (Finset.coe_subset.2 hs)), he⟩
  let R : S → S → Prop := fun q p => ∀ P, Ok P → Ok (insert p (P.erase q))
  have htrans : ∀ a b c, R a b → R b c → R a c := fun a b c h1 h2 P hP =>
    hmono (fun y hy => by simp at hy ⊢; tauto) (h2 _ (h1 P hP))
  have hloc : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, R x y ∧ R y x := fun x hx => by
    set φ := chartAt ℂ x
    obtain ⟨R₀, hR₀, hsub⟩ : ∃ R₀ > 0, closedBall (φ x) R₀ ⊆ φ.target ∩ φ.symm ⁻¹' V :=
      nhds_basis_closedBall.mem_iff.1 (inter_mem (φ.open_target.mem_nhds (mem_chart_target ℂ x))
        ((φ.continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds (hV.mem_nhds (by
          rwa [φ.left_inv (mem_chart_source ℂ x)]))))
    have key : ∀ q ∈ φ.source, ∀ p ∈ φ.source, φ q ∈ ball (φ x) (R₀ / 4) →
        φ p ∈ ball (φ x) (R₀ / 4) → R q p := by
      rintro q hqs p hps hq hp P ⟨g, hg, hgf⟩
      obtain ⟨ρ, hρ, hρP⟩ := (Ioo_infinite (show R₀ / 2 < 3 * R₀ / 4 by linarith))
        |>.exists_notMem_finset
        (P.image fun y => dist (φ y) (φ p))
      have hp' := mem_ball.1 hp
      have hq' : dist (φ q) (φ p) ≤ ρ := by
        linarith [dist_triangle_right (φ q) (φ p) (φ x), mem_ball.1 hq, hρ.1]
      have hsub' : closedBall (φ p) ρ ⊆ φ.target ∩ φ.symm ⁻¹' V :=
        (closedBall_subset_closedBall' (by linarith [hρ.2])).trans hsub
      obtain ⟨g', hg', he⟩ := exists_agree_push hg x hps (by linarith [hρ.1])
        (hsub'.trans inter_subset_left)
        fun y hy _ e => hρP (Finset.mem_image.2 ⟨y, hy, e⟩)
      refine ⟨g', hg'.mono (compl_subset_compl.2 ?_), fun y hy => (he ?_).trans (hgf hy)⟩
      · rintro y (⟨hy, hyK⟩ | rfl)
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hy⟩)
          rintro rfl
          exact hyK ⟨φ y, hq', φ.left_inv hqs⟩
        · exact Finset.mem_insert_self _ _
      · rintro ⟨v, hv, rfl⟩
        exact hy (hsub' hv).2
    have hx' : φ x ∈ ball (φ x) (R₀ / 4) := mem_ball_self (by linarith)
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source ℂ x),
      (φ.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds
        (isOpen_ball.mem_nhds hx')] with y hys hy
    exact ⟨key x (mem_chart_source ℂ x) y hys hx' hy, key y hys x (mem_chart_source ℂ x) hy hx'⟩
  have hall : ∀ Q' : Finset S, Q' ⊆ Q → Ok (Q \ Q' ∪ {w, z}) := by
    intro Q'
    induction Q' using Finset.induction_on with
    | empty => exact fun _ => hmono (by intro y hy; simp [hy]) ⟨f, hf, fun _ _ => rfl⟩
    | insert q Q' _ ih =>
      intro hs
      obtain ⟨K, hK, hKV, hq, hwz⟩ := hjoin q (hs (Finset.mem_insert_self q Q'))
      have hR : ∀ e ∈ K, R q e := fun e he =>
        hK.induction₂' R (fun x hx => (hloc x (hKV hx)).filter_mono nhdsWithin_le_nhds)
          (fun a b c _ _ _ => htrans a b c) hq he
      have hP := ih fun y hy => hs (Finset.mem_insert_of_mem hy)
      rcases hwz with he | he
      · exact hmono (fun y hy => by simp at hy ⊢; tauto) (hR _ he _ hP)
      · exact hmono (fun y hy => by simp at hy ⊢; tauto) (hR _ he _ hP)
  obtain ⟨g, hg, he⟩ := hmono (by simp) (hall Q Finset.Subset.rfl) (P' := {w, z})
  exact ⟨g, by simpa using hg, he⟩

/-- A map that does not turn on a coordinate circle extends over the centre. -/
theorem exists_extend_of_degree_eq_zero [T2Space S] {P : Set S} {q : S} {f : S → Circle}
    (hf : ContinuousOn f (insert q P)ᶜ) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall (chartAt ℂ q q) ρ ⊆ (chartAt ℂ q).target)
    (hc : Continuous fun ζ => f (coordCircle q ρ ζ))
    (hd : Circle.degree ⟨fun ζ => f (coordCircle q ρ ζ), hc⟩ = 0) :
    ∃ g : S → Circle, ContinuousOn g Pᶜ ∧
      EqOn g f ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) ρ)ᶜ := by
  classical
  set φ := chartAt ℂ q
  set a := φ q
  obtain ⟨l, hl⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hd
  have hcoe : Continuous fun ζ : Circle => (ζ : ℂ) := continuous_subtype_val
  obtain ⟨L, hL⟩ := ContinuousMap.exists_extension
    (hcoe.isClosedEmbedding Subtype.val_injective) l
  set K := φ.symm '' closedBall a ρ
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hball)).isClosed
  have hB : φ.symm '' ball a ρ ⊆ interior K :=
    interior_maximal (image_mono ball_subset_closedBall)
      (φ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hball))
  refine ⟨K.piecewise (fun y => Circle.exp (L ((φ y - a) / ρ))) f, ?_,
    fun y hy => piecewise_eq_of_notMem K _ _ hy⟩
  refine ContinuousOn.piecewise ?_ ?_ (hf.mono ?_)
  · rintro y ⟨-, hy⟩
    rw [hKc.frontier_eq] at hy
    obtain ⟨⟨v, hv, rfl⟩, hint⟩ := hy
    have hdist : dist v a = ρ := le_antisymm hv
      (not_lt.1 fun hlt => hint (hB ⟨v, hlt, rfl⟩))
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = (v - a) / ρ := ⟨⟨(v - a) / ρ,
      mem_sphere_zero_iff_norm.2 (by simp [← dist_eq_norm, hdist, abs_of_pos hρ, hρ.ne'])⟩, rfl⟩
    have hv' : v = a + ρ * (ζ : ℂ) := by
      rw [hζ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'), add_sub_cancel]
    rw [φ.right_inv (hball hv), ← hζ, show L (ζ : ℂ) = l ζ from DFunLike.congr_fun hL ζ, ← hl ζ,
      hv']
    rfl
  · rw [hKc.closure_eq]
    intro y hy
    obtain ⟨v, hv, rfl⟩ := hy.2
    exact ((Circle.exp.continuous.comp L.continuous).continuousAt.comp
      (((φ.continuousAt (φ.map_target (hball hv))).sub continuousAt_const).div_const _)
      ).continuousWithinAt
  · rintro y ⟨hy, hcl⟩
    refine fun h => h.elim (fun e => ?_) hy
    subst e
    rw [closure_compl] at hcl
    exact hcl (hB ⟨a, mem_ball_self hρ, φ.left_inv (mem_chart_source ℂ _)⟩)

/-- **The map of the whole surface.**  Let each puncture of a map to the circle be joined outside a
closed set to one of two points, and let a second map off these points turn once round the second.
Then some map of the whole surface is, on the closed set, the first times a power of the
second. -/
theorem exists_extension_of_joined [RiemannSurface S] [CompactSpace S] {A : Set S}
    (hA : IsClosed A) {w z : S} (hwA : w ∉ A) (hzA : z ∉ A) (hwz : w ≠ z) {f g : S → Circle}
    {Q : Set S} (hQ : Q.Finite)
    (hjoin : ∀ q ∈ Q, ∃ K : Set S, IsPreconnected K ∧ K ⊆ Aᶜ ∧ q ∈ K ∧ (w ∈ K ∨ z ∈ K))
    (hf : ContinuousOn f Qᶜ) (hg : ContinuousOn g ({w, z} : Set S)ᶜ)
    (hdeg : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ hc : Continuous fun ζ => g (coordCircle z ε ζ),
      Circle.degree ⟨fun ζ => g (coordCircle z ε ζ), hc⟩ = 1) :
    ∃ (Z : C(S, Circle)) (n : ℤ), ∀ p ∈ A, Z p = f p * g p ^ n := by
  classical
  obtain ⟨f₁, hf₁, hff⟩ := exists_agree_of_joined hA.isOpen_compl (Q := hQ.toFinset)
    (fun q hq => hjoin q (hQ.mem_toFinset.1 hq)) (by simpa using hf)
  rw [compl_compl] at hff
  obtain ⟨Ow, Oz, hOw, hOz, hw, hz, hO⟩ := t2_separation hwz
  have hev : ∀ (q : S) {O : Set S}, IsOpen O → q ∈ O → ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      closedBall (chartAt ℂ q q) ε ⊆ (chartAt ℂ q).target ∧
      (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) ε ⊆ O := fun q O hO hq => by
    obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
      (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds (hO.mem_nhds (by
        rwa [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]))))
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    have hs := (closedBall_subset_closedBall hε.2.le).trans hsub
    exact ⟨hε.1, hs.trans inter_subset_left, image_subset_iff.2 (hs.trans inter_subset_right)⟩
  obtain ⟨ρw, hρw, hbw, hKw⟩ := (hev w (hOw.inter hA.isOpen_compl) ⟨hw, hwA⟩).exists
  obtain ⟨ρz, ⟨hρz, hbz, hKz⟩, hdz⟩ :=
    ((hev z (hOz.inter hA.isOpen_compl) ⟨hz, hzA⟩).and hdeg).exists
  have hcz : ∀ ζ, coordCircle z ρz ζ ∈ ({w, z} : Set S)ᶜ := fun ζ => by
    have hmem := hKz ⟨_, coordCircle_mem_closedBall z hρz.le ζ, rfl⟩
    rintro (e | e)
    · exact disjoint_left.1 hO hw (e ▸ hmem.1)
    · obtain ⟨-, hn⟩ := (mem_range_coordCircle_iff hρz hbz).1 ⟨ζ, e⟩
      simp at hn
      linarith
  have hcw : ∀ ζ, coordCircle w ρw ζ ∈ ({w, z} : Set S)ᶜ := fun ζ => by
    have hmem := hKw ⟨_, coordCircle_mem_closedBall w hρw.le ζ, rfl⟩
    rintro (e | e)
    · obtain ⟨-, hn⟩ := (mem_range_coordCircle_iff hρw hbw).1 ⟨ζ, e⟩
      simp at hn
      linarith
    · exact disjoint_right.1 hO hz (e ▸ hmem.1)
  have hcont : ∀ {F : S → Circle}, ContinuousOn F ({w, z} : Set S)ᶜ → ∀ {c : Circle → S},
      Continuous c → (∀ ζ, c ζ ∈ ({w, z} : Set S)ᶜ) → Continuous fun ζ => F (c ζ) :=
    fun hF _ hc hm => hF.comp_continuous hc hm
  have hCc : ∀ (q : S) (ρ : ℝ), 0 ≤ ρ → closedBall (chartAt ℂ q q) ρ ⊆ (chartAt ℂ q).target →
      Continuous (coordCircle q ρ) := fun q ρ hρ hb =>
    (chartAt ℂ q).continuousOn_symm.comp_continuous (by fun_prop)
      fun ζ => hb (coordCircle_mem_closedBall q hρ ζ)
  have hCz : Continuous (coordCircle z ρz) := hCc z ρz hρz.le hbz
  have hCw : Continuous (coordCircle w ρw) := hCc w ρw hρw.le hbw
  set m := Circle.degree ⟨_, hcont hf₁ hCz hcz⟩
  set H : S → Circle := fun p => f₁ p * g p ^ (-m)
  have hH : ContinuousOn H ({w, z} : Set S)ᶜ := hf₁.mul (hg.zpow (-m))
  have hHz : Circle.degree ⟨_, hcont hH hCz hcz⟩ = 0 := by
    have h := Circle.degree_zpow_mul_zpow ⟨_, hcont hf₁ hCz hcz⟩ ⟨_, hcont hg hCz hcz⟩ 1 (-m)
    rw [hdz] at h
    simpa [H, m] using h
  -- round the other point it does not turn either
  have hHw : Circle.degree ⟨_, hcont hH hCw hcw⟩ = 0 := by
    have hcoe : Continuous fun ζ : Circle => (ζ : ℂ) := continuous_subtype_val
    have h := sum_winding_eq_zero (P := {w, z}) (h := fun p => (H p : ℂ))
      (r := fun p => if p = z then ρz else ρw)
      (n := fun p => if p = z then 0 else Circle.degree ⟨_, hcont hH hCw hcw⟩)
      (hcoe.comp_continuousOn (by simpa using hH))
      (fun p _ => Circle.coe_ne_zero _) ?_ ?_ ?_
    · simpa [Finset.sum_pair hwz, hwz] using h
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · simp only [if_neg hwz]
        exact ⟨hρw, hbw⟩
      · obtain rfl := Finset.mem_singleton.1 hq
        simp only [if_pos]
        exact ⟨hρz, hbz⟩
    · rw [Finset.coe_pair, pairwiseDisjoint_insert]
      refine ⟨pairwiseDisjoint_singleton _ _, fun q hq _ => ?_⟩
      obtain rfl := mem_singleton_iff.1 hq
      simp only [if_neg hwz, if_pos]
      exact hO.mono (hKw.trans inter_subset_left) (hKz.trans inter_subset_left)
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · simp only [if_neg hwz]
        exact hasWinding_degree _ fun ζ => rfl
      · obtain rfl := Finset.mem_singleton.1 hq
        simp only [if_pos]
        exact hHz ▸ hasWinding_degree ⟨_, hcont hH hCz hcz⟩ fun ζ => rfl
  obtain ⟨G₁, hG₁, hG₁e⟩ := exists_extend_of_degree_eq_zero (P := ({w} : Set S))
    (by rwa [pair_comm] at hH) hρz hbz (hcont hH hCz hcz) hHz
  have hwKz : ∀ p, p ∈ Ow → p ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) ρz :=
    fun p hp hK => disjoint_left.1 hO hp (hKz hK).1
  have hCwG : (fun ζ => G₁ (coordCircle w ρw ζ)) = fun ζ => H (coordCircle w ρw ζ) :=
    funext fun ζ => hG₁e (hwKz _ (hKw ⟨_, coordCircle_mem_closedBall w hρw.le ζ, rfl⟩).1)
  obtain ⟨G, hG, hGe⟩ := exists_extend_of_degree_eq_zero (P := (∅ : Set S)) (f := G₁) (q := w)
    (by simpa using hG₁) hρw hbw (hCwG ▸ hcont hH hCw hcw) (by simpa [hCwG] using hHw)
  refine ⟨⟨G, continuousOn_univ.1 (by simpa using hG)⟩, -m, fun p hp => ?_⟩
  show G p = _
  rw [hGe fun h => (hKw h).2 hp, hG₁e fun h => (hKz h).2 hp]
  simp [H, hff hp]

end FloerAnalysis.GenusDetection

end
