/-
A band in a window of a link that is moved by a map that keeps the window.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowStrands
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Skein.Kauffman.Tilt

/-!
# Maps that keep a window

A map of space fixes the points of height zero over the window of a band and carries no other point
of the link over it.  Then the image of the link has the same band window, and the top of the band
of the image is the image of the top.  A small shear is such a map, and it puts the link in general
position.

## Main results

* `FurtherProofs.HaydenSundberg.isBandWindow_map`, `FurtherProofs.HaydenSundberg.isWindowTop_map`
* `FurtherProofs.HaydenSundberg.exists_isProjectionOf_isBandWindow`: a link with a band window and
  the top of its band are isotopic to such links where the first one has a plane diagram.
-/

noncomputable section

open Set Filter Topology FarFloer.HaydenSundberg TopologicalFour.BallSurfaces
open Knot (saddlePlaneCoord)
open Knot.RegularProjection (shear shear_apply shear_injective deriv_shear_comp)
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n m : ℕ} {c : ℝ} {L L' : Knot.Link 𝓘(ℝ, E3) E3 n} {T T' : Knot.Link 𝓘(ℝ, E3) E3 m}
  {f : E3 → E3}

/-- The map `f` fixes the points of height zero over the window, and only points over the window
of the link `L` come to lie over it. -/
structure KeepsWindow (f : E3 → E3) (L : Knot.Link 𝓘(ℝ, E3) E3 n) : Prop where
  /-- The points of height zero over the window are fixed. -/
  apply_eq : ∀ x : E3, x 2 = 0 → |x 0| ≤ 1 → |x 1| ≤ 3 / 2 → f x = x
  /-- No other point of the link comes to lie over the window. -/
  mem : ∀ x ∈ L.carrier, |f x 0| ≤ 1 → |f x 1| ≤ 3 / 2 → |x 0| ≤ 1 ∧ |x 1| ≤ 3 / 2

variable (hf : KeepsWindow f L) (hL : IsBandWindow L c) (hL' : ∀ i t, L' i t = f (L i t))
include hf hL hL'

/-- **The image of a link has the same band window.** -/
theorem isBandWindow_map : IsBandWindow L' c := by
  have hfix : ∀ i t, |L' i t 0| ≤ 1 → |L' i t 1| ≤ 3 / 2 → L' i t = L i t := fun i t h0 h1 => by
    rw [hL'] at h0 h1 ⊢
    obtain ⟨h0', h1'⟩ := hf.mem _ (Knot.Link.apply_mem_carrier L i t) h0 h1
    exact hf.apply_eq _ (hL.window _ (Knot.Link.apply_mem_carrier L i t) h0' h1').1 h0' h1'
  refine ⟨hL.c_pos, hL.c_lt, fun x hx h0 h1 => ?_, fun x h1 h2 h0 => ?_, fun i θ h0 h1 => ?_⟩
  · obtain ⟨i, t, rfl⟩ := (mem_carrier_iff L').1 hx
    have he := hfix i t h0 h1
    rw [he] at h0 h1 ⊢
    exact hL.window _ (Knot.Link.apply_mem_carrier L i t) h0 h1
  · obtain ⟨i, t, rfl⟩ := (mem_carrier_iff L).1 (hL.mem x h1 h2 h0)
    exact (mem_carrier_iff L').2 ⟨i, t, (hL' i t).trans
      (hf.apply_eq _ h2 (h0.le.trans hL.c_lt.le) h1)⟩
  · have he := hfix i θ h0 h1.le
    rw [he] at h0 h1 ⊢
    obtain ⟨h2, hc⟩ := hL.window _ (Knot.Link.apply_mem_carrier L i θ) h0 h1.le
    have hcont : ∀ k : Fin 3, Continuous fun t => |L i t k| := fun k =>
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (L.contDiff i).continuous).abs
    have heq : (L' i : ℝ → E3) =ᶠ[𝓝 θ] L i := by
      filter_upwards [(hcont 0).continuousAt.eventually_lt continuousAt_const
        (show |L i θ 0| < 1 by rw [hc]; exact hL.c_lt),
        (hcont 1).continuousAt.eventually_lt continuousAt_const h1] with t h0 h1
      rw [hL']
      exact hf.apply_eq _ (hL.window _ (Knot.Link.apply_mem_carrier L i t) h0.le h1.le).1 h0.le h1.le
    rw [heq.deriv_eq]
    exact hL.velocity i θ h0 h1

/-- **The image of the top of the band is the top of the band of the image.** -/
theorem isWindowTop_map (hinj : Function.Injective f) (hd : ∀ i t, DifferentiableAt ℝ f (L i t))
    (hT : IsWindowTop L c T) (hT' : ∀ i t, T' i t = f (T i t)) : IsWindowTop L' c T' := by
  -- the points over the window are fixed
  have hturn : ∀ x : E3, x 2 = 0 → bandFun c (saddlePlaneCoord (x, (1 : ℝ))) = 0 → |x 1| ≤ 3 / 5 →
      |x 0| ≤ c ∧ f x = x := fun x h2 hb h1 => by
    have h0 := abs_le_of_bandFun_eq_zero hL.c_pos hb
    exact ⟨h0, hf.apply_eq x h2 (h0.trans hL.c_lt.le) (h1.trans (by norm_num))⟩
  have hfix : ∀ x ∈ T.carrier, |f x 0| ≤ 1 → |f x 1| ≤ 3 / 2 → f x = x := fun x hx h0 h1 => by
    rcases (hT.mem_carrier x).1 hx with ⟨hxL, -⟩ | ⟨h2, hb, hx1⟩
    · obtain ⟨h0', h1'⟩ := hf.mem _ hxL h0 h1
      exact hf.apply_eq _ (hL.window _ hxL h0' h1').1 h0' h1'
    · exact (hturn x h2 hb hx1).2
  have hout : ∀ x ∈ L.carrier, (1 ≤ |x 0| ∨ 3 / 5 ≤ |x 1|) ↔ (1 ≤ |f x 0| ∨ 3 / 5 ≤ |f x 1|) := by
    intro x hx
    by_cases h : |x 0| ≤ 1 ∧ |x 1| ≤ 3 / 2
    · rw [hf.apply_eq _ (hL.window _ hx h.1 h.2).1 h.1 h.2]
    · refine iff_of_true ?_ ?_
      · by_contra! hc
        exact h ⟨hc.1.le, hc.2.le.trans (by norm_num)⟩
      · by_contra! hc
        exact h (hf.mem _ hx hc.1.le (hc.2.le.trans (by norm_num)))
  refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun k s i θ h hs => ?_, fun k s h0 h1 => ?_⟩
  · obtain ⟨k, s, rfl⟩ := (mem_carrier_iff T').1 hx
    rw [hT']
    rcases (hT.mem_carrier _).1 (Knot.Link.apply_mem_carrier T k s) with ⟨hxL, h⟩ | ⟨h2, hb, hx1⟩
    · obtain ⟨i, t, ht⟩ := (mem_carrier_iff L).1 hxL
      exact .inl ⟨(mem_carrier_iff L').2 ⟨i, t, by rw [hL', ht]⟩, (hout _ hxL).1 h⟩
    · rw [(hturn _ h2 hb hx1).2]
      exact .inr ⟨h2, hb, hx1⟩
  · rcases hx with ⟨hxL, h⟩ | ⟨h2, hb, hx1⟩
    · obtain ⟨i, t, rfl⟩ := (mem_carrier_iff L').1 hxL
      simp only [hL'] at h ⊢
      obtain ⟨k, s, hs⟩ := (mem_carrier_iff T).1 ((hT.mem_carrier (L i t)).2
        (.inl ⟨Knot.Link.apply_mem_carrier L i t, (hout _ (Knot.Link.apply_mem_carrier L i t)).2 h⟩))
      exact (mem_carrier_iff T').2 ⟨k, s, by rw [hT', hs]⟩
    · obtain ⟨k, s, hs⟩ := (mem_carrier_iff T).1 ((hT.mem_carrier x).2 (.inr ⟨h2, hb, hx1⟩))
      exact (mem_carrier_iff T').2 ⟨k, s, by rw [hT', hs, (hturn x h2 hb hx1).2]⟩
  · have hTL : T k s = L i θ := hinj (by rw [← hT', ← hL', h])
    have hs' : c < |T k s 0| ∨ 3 / 5 < |T k s 1| := by
      by_contra! hc
      have hx : f (T k s) = T k s := by
        rw [hTL] at hc ⊢
        have h0 := hc.1.trans hL.c_lt.le
        have h1 := hc.2.trans (show (3 : ℝ) / 5 ≤ 3 / 2 by norm_num)
        exact hf.apply_eq _ (hL.window _ (Knot.Link.apply_mem_carrier L i θ) h0 h1).1 h0 h1
      rw [hT', hx] at hs
      exact hs.elim hc.1.not_gt hc.2.not_gt
    obtain ⟨a, ha, had⟩ := hT.outside k s i θ hTL hs'
    have hdL := (hd i θ).hasFDerivAt
    have h1 : deriv (L' i) θ = fderiv ℝ f (L i θ) (deriv (L i) θ) := by
      rw [show (L' i : ℝ → E3) = f ∘ L i from funext (hL' i)]
      exact (hdL.comp_hasDerivAt θ ((L.contDiff i).differentiable (by simp) θ).hasDerivAt).deriv
    have h2 : deriv (T' k) s = fderiv ℝ f (L i θ) (deriv (T k) s) := by
      rw [show (T' k : ℝ → E3) = f ∘ T k from funext (hT' k)]
      exact ((hTL ▸ hdL).comp_hasDerivAt s
        ((T.contDiff k).differentiable (by simp) s).hasDerivAt).deriv.trans (by rw [hTL])
    exact ⟨a, ha, by rw [h1, h2, had, map_smul]⟩
  · have hcont : ∀ k' : Fin 3, Continuous fun t => |T' k t k'| := fun k' =>
      ((EuclideanSpace.proj (𝕜 := ℝ) k').continuous.comp (T'.contDiff k).continuous).abs
    have heq : (T' k : ℝ → E3) =ᶠ[𝓝 s] T k := by
      filter_upwards [(hcont 0).continuousAt.eventually_lt continuousAt_const h0,
        (hcont 1).continuousAt.eventually_lt continuousAt_const h1] with t h0 h1
      rw [hT'] at h0 h1 ⊢
      exact hfix _ (Knot.Link.apply_mem_carrier T k t) h0.le (h1.le.trans (by norm_num))
    rw [heq.deriv_eq]
    rw [heq.eq_of_nhds] at h0 h1 ⊢
    exact hT.inside k s h0 h1

/-! ### General position -/

omit hf hL hL' in
/-- A horizontal shear carries a link to an isotopic link. -/
theorem exists_isotopicB_shear (L : Knot.Link 𝓘(ℝ, E3) E3 n) {w : E3} (hw : w 2 = 0) :
    ∃ L' : Knot.Link 𝓘(ℝ, E3) E3 n, L.IsotopicB L' ∧ ∀ i t, L' i t = shear w 1 (L i t) := by
  have hdiff : ∀ i t, DifferentiableAt ℝ (L i) t := fun i t =>
    (L.contDiff i).differentiable (by simp) t
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => shear w p.1 (L i p.2) := fun i => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp h1
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 - p.1 • (L i p.2 2 • w) :=
      h1.sub (contDiff_fst.smul (h2.smul contDiff_const))
    simpa only [shear_apply] using h3
  have hper : ∀ (u : ℝ) i, Function.Periodic (fun t => shear w u (L i t)) (2 * Real.pi) :=
    fun u i t => congrArg (shear w u) (L.periodic i t)
  have hderiv : ∀ (u : ℝ) i t, deriv (fun x => shear w u (L i x)) t ≠ 0 := fun u i t h => by
    rw [deriv_shear_comp w u (hdiff i t)] at h
    exact L.deriv_ne_zero i t (shear_injective hw u (h.trans (map_zero _).symm))
  have hinj : ∀ (u : ℝ) i j s t, shear w u (L i s) = shear w u (L j t) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun u i j s t h =>
    L.injective (shear_injective hw u h)
  refine ⟨Knot.Link.ofContDiff (fun i t => shear w 1 (L i t))
    (fun i => (shear w 1).contDiff.comp (L.contDiff i)) (hper 1) (hderiv 1) (hinj 1),
    Knot.Link.isotopic_of_curveFamily _ _ (fun u i t => shear w u (L i t)) hsmooth
      (fun u _ => hper u) (fun u _ => hderiv u) (fun u _ => hinj u) (fun i t => ?_)
      fun i t => rfl, fun i t => rfl⟩
  simp [shear_apply]

omit hf hL' in
/-- **General position of a link with a band window.**  If the link is flat near the window, then
it and the top of its band are isotopic to a link with a band window and the top of that band such
that the projection of the first link is a plane diagram. -/
theorem exists_isProjectionOf_isBandWindow (hT : IsWindowTop L c T) {ε : ℝ} (hε : 0 < ε)
    (hflat : ∀ x ∈ L.carrier, |x 0| ≤ 1 + ε → |x 1| ≤ 3 / 2 + ε → x 2 = 0) :
    ∃ (L' : Knot.Link 𝓘(ℝ, E3) E3 n) (T' : Knot.Link 𝓘(ℝ, E3) E3 m), L.IsotopicB L' ∧
      T.IsotopicB T' ∧ (∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf L') ∧ IsBandWindow L' c ∧
      IsWindowTop L' c T' := by
  -- the heights of the link are bounded
  obtain ⟨H, hH0, hH⟩ : ∃ H : ℝ, 0 < H ∧ ∀ x ∈ L.carrier, |x 2| ≤ H := by
    have h : ∀ i, ∃ H : ℝ, ∀ t, |L i t 2| ≤ H := fun i => by
      have hp : Function.Periodic (fun t => L i t 2) (2 * Real.pi) := fun t =>
        congrArg (fun x : E3 => x 2) (L.periodic i t)
      obtain ⟨H, hH⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne'
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (L.contDiff i).continuous)).exists_norm_le
      exact ⟨H, fun t => hH _ (mem_range_self t)⟩
    choose H hH using h
    refine ⟨∑ i, |H i| + 1, by positivity, fun x hx => ?_⟩
    obtain ⟨i, t, rfl⟩ := (mem_carrier_iff L).1 hx
    linarith [hH i t, le_abs_self (H i),
      Finset.single_le_sum (fun j _ => abs_nonneg (H j)) (Finset.mem_univ i)]
  obtain ⟨w, hw, hw0, hw1, h1, h2, h3⟩ := Skein.KauffmanSphere.exists_shear_regular L (div_pos hε hH0)
  obtain ⟨L', hiso, hL'⟩ := exists_isotopicB_shear L hw
  obtain ⟨T', hiso', hT'⟩ := exists_isotopicB_shear T hw
  have hkeep : KeepsWindow (shear w 1) L := by
    refine ⟨fun x h2 _ _ => by simp [shear_apply, h2], fun x hx h0 h1 => ?_⟩
    have hmove : ∀ k : Fin 3, |w k| < ε / H → |x k| ≤ |shear w 1 x k| + ε := fun k hk => by
      have he : x k = shear w 1 x k + x 2 * w k := by simp [shear_apply]
      have hb : |x 2 * w k| ≤ ε := by
        rw [abs_mul]
        calc |x 2| * |w k| ≤ H * (ε / H) :=
              mul_le_mul (hH x hx) hk.le (abs_nonneg _) hH0.le
          _ = ε := mul_div_cancel₀ _ hH0.ne'
      calc |x k| = |shear w 1 x k + x 2 * w k| := by rw [← he]
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have hx2 := hflat x hx (by linarith [hmove 0 hw0]) (by linarith [hmove 1 hw1])
    have he : shear w 1 x = x := by simp [shear_apply, hx2]
    rw [he] at h0 h1
    exact ⟨h0, h1⟩
  have hdiff : ∀ i t, deriv (L' i) t = shear w 1 (deriv (L i) t) := fun i t => by
    rw [show (L' i : ℝ → E3) = fun t => shear w 1 (L i t) from funext (hL' i)]
    exact deriv_shear_comp w 1 ((L.contDiff i).differentiable (by simp) t)
  refine ⟨L', T', hiso, hiso', ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLink L' (fun i t => ?_)
    (fun i j s t h h' => ?_) fun i j k s t u h h' => ?_⟩, isBandWindow_map hkeep hL hL',
    isWindowTop_map hkeep hL hL' (shear_injective hw 1) (fun _ _ => (shear w 1).differentiableAt)
      hT hT'⟩
  · rw [hdiff]
    exact h1 i t
  · rw [hdiff, hdiff]
    rw [hL', hL'] at h
    exact h2 i j s t h h'
  · rw [hL', hL'] at h h'
    exact h3 i j k s t u h h'

end FurtherProofs.HaydenSundberg

end
