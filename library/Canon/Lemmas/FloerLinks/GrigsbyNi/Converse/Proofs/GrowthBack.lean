/-
Lemmas only: from a linear map to the circle off the closed tangle back to a surface of a twisted
closure.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthExterior
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthSheet
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.CoverSheet

/-!
# Back from the untwisted closure to a twisted one

A map to the circle of the complement of the untwisted closure with its axis that is linear in the
tubes, of degree one about every strand, of degree `n` along the axis and `a n + ε` about it, is
carried by the twist to the exterior of the `a` times twisted closure with the axis run in the
direction `ε`, where it gives a link exterior with the same Euler bound.

## Main results

* `FloerLinks.GrigsbyNi.twistMap_axisTube`
* `FloerLinks.GrigsbyNi.IsTwistedClosure.eq`
* `FloerLinks.GrigsbyNi.exists_surface_of_coverMap`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
  Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- A twist moves a point of the tube of the axis along the axis by the angle of its disc. -/
theorem twistMap_axisTube (A s : ℝ) (hA : 0 < A) (hs : 0 ≤ s) (b : ℤ) (θ : ℝ) {w : ℂ} (hw : w ≠ 0)
    {σ : ℝ} (hσ : (Circle.exp σ : ℂ) = w / (‖w‖ : ℂ)) :
    twistMap b (axisTube A s hA hs 0 (θ, w)) = axisTube A s hA hs 0 (θ + b * σ, w) := by
  have ht : (Circle.exp (2 * π * (σ / (2 * π))) : ℂ) = w / (‖w‖ : ℂ) := by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hσ]
  rw [axisTube_eq_torusProj A s hA hs θ hw ht, axisTube_eq_torusProj A s hA hs _ hw ht,
    twistMap_torusProj, ← torusProj_twistCover b 0]
  congr 1
  refine Prod.ext ?_ rfl
  show (Circle.exp (2 * π * (b * (σ / (2 * π)))) : ℂ) * _ = _
  rw [show 2 * π * (b * (σ / (2 * π))) = b * σ by field_simp, Circle.coe_exp, ← mul_assoc,
    mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

variable {n : ℕ} {E : StrandFamily n}

/-- There is only one twisted closure with the axis of given twist and direction. -/
theorem IsTwistedClosure.eq {a : ℤ} {rev : Bool}
    {L L' : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (h : IsTwistedClosure E a rev L)
    (h' : IsTwistedClosure E a rev L') : L = L' :=
  Link.ext <| Fin.cases (fun θ => Subtype.ext ((h.axis θ).trans (h'.axis θ).symm))
    fun j θ => (h.strand j θ).trans (h'.strand j θ).symm

variable {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- The open unit tubes of a dilated tube are the tubes of smaller radius. -/
theorem mem_iUnion_scale_iff {m : ℕ} {K : Link (𝓡 3) SphereThree m} (V : Tube K) {r : ℝ}
    (hr : 0 < r) (x : SphereThree) :
    x ∈ (⋃ i, (V.scale r hr.ne').circleTube i '' (univ ×ˢ ball 0 1)) ↔
      x ∈ ⋃ i, V.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ Iio r}) := by
  simp only [mem_iUnion_circleTube_image_iff, Tube.scale_apply]
  refine exists_congr fun i => exists_congr fun θ => ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(r : ℂ) * w, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hw
    show ‖(r : ℂ) * w‖ < r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw
  · rintro ⟨w, hw : ‖w‖ < r, rfl⟩
    refine ⟨w / (r : ℂ), ?_, by rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    exact hw

/-- A real function with vanishing differential keeps it vanishing under a change of variables. -/
theorem mfderiv_eq_zero_of_eventuallyEq_comp {f f' : SphereThree → ℝ}
    {h : SphereThree → SphereThree}
    {y : SphereThree} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f' (h y))
    (hh : MDifferentiableAt (𝓡 3) (𝓡 3) h y) (he : f =ᶠ[𝓝 y] f' ∘ h)
    (h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f' (h y) = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y = 0 := by
  rw [he.mfderiv_eq, mfderiv_comp y hf hh, h0]
  exact ContinuousLinearMap.zero_comp _

/-- **The map in the coordinates of a twisted tube.**  Carried back by the twist, it is the angle
in the dilated tube of the twisted closure turned by the degrees along the cores. -/
theorem coverMap_twistedTube {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    {L₀ L : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (T₀ : Tube L₀) (T : Tube L)
    (hT₀ : ∀ θ w, T₀ 0 (θ, w) = axisTube A s hA hs 0 (θ, w))
    (hT₀s : ∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) {a : ℤ} {rev : Bool}
    (hT0 : ∀ θ w, T 0 (θ, w) =
      axisTube A s hA hs 0 (bif rev then Tube.halfTurn (θ, w) else (θ, w)))
    (hTs : ∀ j p, T j.succ p = torusProj a (τ j p)) {r : ℝ} (hr : 0 < r) {φ : SphereThree → ℂ}
    {c : Fin (numCycles E.next) → ℤ}
    (hstrand : ∀ j θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 →
      φ (T₀.scale r hr.ne' j.succ (θ, w)) = (Circle.exp (c j * θ) : ℂ) * (w / (‖w‖ : ℂ)))
    (haxis : ∀ θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → φ (T₀.scale r hr.ne' 0 (θ, w)) =
      (Circle.exp (n * θ) : ℂ) *
        (w / (‖w‖ : ℂ)) ^ (a * n + (bif rev then -1 else 1)))
    (i : Fin (numCycles E.next + 1)) (θ : ℝ) {v : ℂ} (hv : v ≠ 0) (hv2 : ‖v‖ < 2) {u : Circle}
    (hu : (u : ℂ) = v / (‖v‖ : ℂ)) :
    φ (twistMap (-a) (T.scale r hr.ne' i (θ, v))) = ((Circle.exp
      ((Fin.cons ((bif rev then -1 else 1) * (n : ℤ)) c : Fin (numCycles E.next + 1) → ℤ) i * θ)
        * u : Circle) : ℂ) := by
  rw [Tube.scale_apply]
  induction i using Fin.cases with
  | zero =>
    have hrd : ∀ z : ℂ, (r : ℂ) * z / (‖(r : ℂ) * z‖ : ℂ) = z / (‖z‖ : ℂ) := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]
    have hax : ∀ (x : ℝ) (z : ℂ) (y : Circle), z ≠ 0 → ‖z‖ < 2 → (y : ℂ) = z / (‖z‖ : ℂ) →
        φ (twistMap (-a) (axisTube A s hA hs 0 (x, (r : ℂ) * z))) =
          ((Circle.exp (n * x) * y ^ (bif rev then (-1 : ℤ) else 1) : Circle) : ℂ) := by
      intro x z y hz hz2 hy
      obtain ⟨σ, rfl⟩ := Circle.exp_surjective y
      rw [twistMap_axisTube A s hA hs _ x
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hz) (hy.trans (hrd z).symm), ← hT₀,
        ← Tube.scale_apply T₀ r hr.ne', haxis _ z hz hz2, ← hy, ← Circle.coe_zpow,
        ← Circle.coe_mul, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add,
        ← Circle.exp_add]
      congr 2
      push_cast
      ring
    rw [hT0, Fin.cons_zero]
    cases rev
    · rw [cond_false, hax θ v u hv hv2 hu]
      simp
    · rw [cond_true, Tube.halfTurn_apply, map_mul, Complex.conj_ofReal,
        hax (-θ) ((starRingEnd ℂ) v) u⁻¹ ((map_ne_zero _).2 hv)
          (by rw [Complex.norm_conj]; exact hv2)
          (by rw [Circle.coe_inv_eq_conj, hu, map_div₀, Complex.conj_ofReal, Complex.norm_conj])]
      simp
  | succ j =>
    rw [hTs, twistMap_torusProj, neg_add_cancel, ← hT₀s, ← Tube.scale_apply T₀ r hr.ne',
      hstrand j θ v hv hv2, Fin.cons_succ, Circle.coe_mul, hu]

/-- **A linear map off the untwisted closure gives a surface of the twisted one.** -/
theorem exists_surface_of_coverMap (hτ : IsLiftedTube E ρ τ) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    (hρ : A * ρ ≤ √s) {L₀ : Link (𝓡 3) SphereThree (numCycles E.next + 1)}
    (hL₀ : IsTwistedClosure E 0 false L₀) (T₀ : Tube L₀)
    (hT₀ : ∀ θ w, T₀ 0 (θ, w) = axisTube A s hA hs 0 (θ, w))
    (hT₀s : ∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) {r : ℝ} (hr : 0 < r) {φ : SphereThree → ℂ}
    (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ (L₀.complement : Set SphereThree))
    (hn : ∀ x ∈ (L₀.complement : Set SphereThree), ‖φ x‖ = 1) (a : ℤ) (rev : Bool)
    {c : Fin (numCycles E.next) → ℤ}
    (hstrand : ∀ j θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 →
      φ (T₀.scale r hr.ne' j.succ (θ, w)) = (Circle.exp (c j * θ) : ℂ) * (w / (‖w‖ : ℂ)))
    (haxis : ∀ θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → φ (T₀.scale r hr.ne' 0 (θ, w)) =
      (Circle.exp (n * θ) : ℂ) *
        (w / (‖w‖ : ℂ)) ^ (a * n + (bif rev then -1 else 1)))
    (hreg : ∀ x ∈ (⋃ i, (T₀.scale r hr.ne').circleTube i '' (univ ×ˢ ball 0 1))ᶜ, φ x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0) {m : ℕ}
    (hm : EulerBound
      {x | x ∈ (⋃ i, (T₀.scale r hr.ne').circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ x = 1} m)
    {L : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (hL : IsTwistedClosure E a rev L) :
    ∃ (T : Tube L) (P : Piece SphereThree) (φ' : SphereThree → ℂ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        Detection.IsLinkExterior L T.circleTube P φ' ∧ EulerBound (sheet P.height φ') m := by
  obtain ⟨L', T, hL', hTo, hT0, hTs⟩ := exists_twistedTube hτ A s hA hs hρ a rev
  obtain rfl := hL.eq hL'
  set d : Fin (numCycles E.next + 1) → ℤ := Fin.cons ((bif rev then -1 else 1) * (n : ℤ)) c
  set k : Fin (numCycles E.next + 1) → ℤ := fun i => -d i
  set U := (T.scale r hr.ne').twist k
  have hdir : ∀ v : ℂ, v ≠ 0 → ∃ u : Circle, (u : ℂ) = v / (‖v‖ : ℂ) := fun v hv =>
    ⟨⟨v / (‖v‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hv])⟩, rfl⟩
  have hoff : ∀ {b : ℤ} {d : Bool} {K : Link (𝓡 3) SphereThree (numCycles E.next + 1)},
      IsTwistedClosure E b d K → (K.complement : Set SphereThree) ⊆ offAxis := fun hK x hx => by
    refine by_contra fun h => ?_
    obtain ⟨θ, hθ⟩ := hK.range_axis.ge h
    exact (Link.mem_complement _ x).1 hx 0 θ hθ
  have hU : ∀ x, x ∈ (⋃ i, U.circleTube i '' (univ ×ˢ ball 0 1)) ↔
      x ∈ ⋃ i, T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ Iio r}) := fun x => by
    rw [← mem_iUnion_scale_iff T hr, ← setOf_norm_mem_Iio, iUnion_circleTube_twist]
  have hmove : ∀ (S : Set ℝ), ∀ x ∈ offAxis,
      (twistMap (-a) x ∈ (⋃ i, T₀.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ S})) ↔
        x ∈ ⋃ i, T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ S})) := by
    intro S x hx
    obtain ⟨p, rfl⟩ := (range_torusProj a).ge hx
    rw [twistMap_torusProj, neg_add_cancel, torusProj_mem_tubes_iff hA hs hL₀ T₀ hT₀ hT₀s,
      torusProj_mem_tubes_iff hA hs hL T hT0 hTs]
  set g : SphereThree → SphereThree := twistMap (-a)
  have hback : ∀ x ∈ offAxis, twistMap a (g x) = x := fun x hx => by
    rw [twistMap_twistMap _ _ hx, add_neg_cancel, twistMap_zero hx]
  have hto : ∀ x ∈ (L.complement : Set SphereThree), g x ∈ (L₀.complement : Set SphereThree) :=
    fun x hx => by
    have h := hmove {0} x (hoff hL hx)
    rw [iUnion_range_eq, iUnion_range_eq, mem_compl_iff, mem_compl_iff, not_iff_not] at h
    exact h.2 hx
  have hext := exterior_subset_complement U
  have hside : ∀ x ∈ offAxis, x ∈ (⋃ i, U.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ↔
      g x ∈ (⋃ i, (T₀.scale r hr.ne').circleTube i '' (univ ×ˢ ball 0 1))ᶜ := fun x hx => by
    rw [mem_compl_iff, mem_compl_iff, hU, mem_iUnion_scale_iff T₀ hr, hmove _ x hx]
  set φ' : SphereThree → ℂ := fun x => φ (g x)
  have hφs : ∀ x ∈ (L.complement : Set SphereThree), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ' x :=
    fun x hx => (hφ.contMDiffAt ((L₀.complement).isOpen.mem_nhds (hto x hx))).comp x
      (contMDiffAt_twistMap (-a) (hoff hL hx))
  -- the angle in the tubes
  have hang : ∀ i θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → φ' (U i (θ, w)) = w / (‖w‖ : ℂ) := by
    intro i θ w hw hw2
    obtain ⟨u, hu⟩ := hdir w hw
    have he : Complex.exp (k i * (θ : ℂ) * Complex.I) = Circle.exp (k i * θ) := by
      rw [Circle.coe_exp]
      push_cast
      ring_nf
    show φ (g (U i (θ, w))) = _
    rw [Tube.twist_apply, he, coverMap_twistedTube hA hs T₀ T hT₀ hT₀s hT0 hTs hr hstrand haxis i θ
      (mul_ne_zero (Circle.coe_ne_zero _) hw) (by rwa [norm_mul, Circle.norm_coe, one_mul])
      (u := Circle.exp (k i * θ) * u) (by
        rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc, ← hu, Circle.coe_mul]),
      ← mul_assoc, ← Circle.exp_add, ← hu]
    simp [k, d]
  -- the sheet
  have hreg' : ∀ x ∈ (⋃ i, U.circleTube i '' (univ ×ˢ ball 0 1))ᶜ, φ' x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ' y).im) x ≠ 0 := fun x hx h1 h0 => by
    have hxc := hext hx
    have hxo := hoff hL hxc
    have hgo : g x ∈ offAxis := mapsTo_twistMap _ hxo
    refine hreg _ ((hside x hxo).1 hx) h1 (mfderiv_eq_zero_of_eventuallyEq_comp
      (f' := fun y => (φ' y).im) (h := twistMap a) ?_
      ((contMDiffAt_twistMap a hgo).mdifferentiableAt (by simp)) ?_ ?_)
    · rw [hback x hxo]
      exact ((Complex.imCLM.contDiff.contMDiff.contMDiffAt).comp x
        (hφs x hxc)).mdifferentiableAt (by simp)
    · filter_upwards [isOpen_offAxis.mem_nhds hgo] with y hy
      show _ = (φ (g (twistMap a y))).im
      rw [show g = twistMap (-a) from rfl, twistMap_twistMap _ _ hy, neg_add_cancel,
        twistMap_zero hy]
    · rw [hback x hxo]
      exact h0
  set Y := {x | x ∈ (⋃ i, (T₀.scale r hr.ne').circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ x = 1}
  set Z := {x | x ∈ (⋃ i, U.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ' x = 1}
  have hXc := isClosed_exterior (T₀.scale r hr.ne')
  have hext₀ := exterior_subset_complement (T₀.scale r hr.ne')
  have hYc : IsCompact Y := ((hφ.continuousOn.mono hext₀).preimage_isClosed_of_isClosed hXc
    (isClosed_singleton (x := (1 : ℂ)))).isCompact
  have hYo : ∀ y ∈ Y, y ∈ offAxis := fun y hy => hoff hL₀ (hext₀ hy.1)
  have hgY : ∀ y ∈ Y, g (twistMap a y) = y := fun y hy => by
    rw [show g = twistMap (-a) from rfl, twistMap_twistMap _ _ (hYo y hy), neg_add_cancel,
      twistMap_zero (hYo y hy)]
  have hYZ : ∀ y ∈ Y, twistMap a y ∈ Z := fun y hy =>
    ⟨(hside _ (mapsTo_twistMap _ (hYo y hy))).2 (by rw [hgY y hy]; exact hy.1),
      show φ (g _) = 1 by rw [hgY y hy]; exact hy.2⟩
  have hZY : ∀ x ∈ Z, g x ∈ Y := fun x hx =>
    ⟨(hside x (hoff hL (hext hx.1))).1 hx.1, hx.2⟩
  obtain ⟨P, ψ, hP, hψm⟩ := exists_isLinkExterior_of_angle U
    (fun x hx => (hφs x hx).contMDiffWithinAt) (fun x hx => hn _ (hto x hx)) hang hreg'
    (hm.of_homeomorph hYc
      { toFun := fun y => ⟨twistMap a y, hYZ y y.2⟩
        invFun := fun x => ⟨g x, hZY x x.2⟩
        left_inv := fun y => Subtype.ext (hgY y y.2)
        right_inv := fun x => Subtype.ext (hback _ (hoff hL (hext x.2.1)))
        continuous_toFun := (continuous_iff_continuousAt.2 fun (y : Y) =>
          (contMDiffAt_twistMap a (hYo y y.2)).continuousAt.comp
            continuous_subtype_val.continuousAt).subtype_mk _
        continuous_invFun := (continuous_iff_continuousAt.2 fun (x : Z) =>
          (contMDiffAt_twistMap (-a) (hoff hL (hext x.2.1))).continuousAt.comp
            continuous_subtype_val.continuousAt).subtype_mk _ })
  exact ⟨U, P, ψ, fun i => Tube.twist_preserves k (Tube.scale_preservesOrientation hTo hr i),
    hP, hψm⟩

end FloerLinks.GrigsbyNi

end
