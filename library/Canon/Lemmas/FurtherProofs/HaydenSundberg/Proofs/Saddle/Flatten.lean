/-
The surface of a saddle of a movie is flat up to a homeomorphism.
-/
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepShape
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.SquareFace
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Flattening
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Profile

/-!
# The surface of a saddle made flat

A homeomorphism of `ℝ³ × ℝ`, the identity at the times `t ≤ 0` and outside a compact set, carries
the surface of a saddle to the product of the first link with the times until `1 / 2`, a strip
between the two arcs of the link in the region of the saddle, and the product of what the strip
makes of the link with the later times.

## Main results

* `exists_flatten_saddle`.
-/

noncomputable section

open Set Topology Knot Diagram
open FurtherProofs.DiscPair (IsSaddleAt stripShape)

namespace FurtherProofs.HaydenSundberg

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : MovieStep X Y}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {h τ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- The region of a saddle in the coordinates of the saddle. -/
theorem mem_region_iff (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (pairConj e).symm (x 0, x 1) = coordPairL (e.symm (vertProj x)) ∧
      (vertProj x ∈ e '' unitSquare ↔ (pairConj e).symm (x 0, x 1) ∈ Canon.profileSquare) := by
  have h : (pairConj e).symm (x 0, x 1) = coordPairL (e.symm (vertProj x)) := by
    rw [← vertProj_coords, pairConj_symm_coordPairL]
  refine ⟨h, ?_⟩
  rw [h, ← AffineEquiv.coe_toEquiv, e.toEquiv.image_eq_preimage_symm]
  exact and_congr abs_le abs_le

/-- The surface of a saddle in its slab, with the coordinates of the saddle. -/
theorem isSaddleShape_toSlab (hE : IsSaddleAt F G E s e h τ γ) :
    ∃ σ, E.toSlab.IsSaddleShape (pairConj e) h τ σ γ := by
  obtain ⟨h0, h1, hout, hin, hlt, hprof, -⟩ := hE
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∀ t ∈ Icc (0 : ℝ) 1, (σ * (t - τ) < 0 → IsThroughProfile fun q => γ q t) ∧
        (0 < σ * (t - τ) → IsCutProfile fun q => γ q t)) →
      E.toSlab.IsSaddleShape (pairConj e) h τ σ γ := fun σ hσ hp =>
    { time_mem := ⟨h0, h1⟩
      sign := hσ
      outside := fun t ht x hx => (and_iff_left ht).trans
        ((hout t ht x fun hm => hx ((mem_region_iff e x).2.1 hm)).trans
          (by rw [F.link.image_toPeriodOne]))
      inside := fun t ht x hx => (and_iff_left ht).trans
        ((hin t ht x ((mem_region_iff e x).2.2 hx)).trans (and_congr_right fun _ => by
          rw [(mem_region_iff e x).1]
          refine ⟨?_, fun hq => ⟨_, e.apply_symm_apply _, hq⟩⟩
          rintro ⟨z, hz, hq⟩
          rwa [← hz, e.symm_apply_apply]))
      lt_one := hlt
      through := fun t ht => (hp t ht).1
      cut := fun t ht => (hp t ht).2 }
  rcases hprof with hp | hp
  · exact ⟨1, key 1 (.inl rfl) fun t ht => ⟨fun h => (hp t ht).1 (by linarith),
      fun h => (hp t ht).2 (by linarith)⟩⟩
  · exact ⟨-1, key (-1) (.inr rfl) fun t ht => ⟨fun h => (hp t ht).2 (by linarith),
      fun h => (hp t ht).1 (by linarith)⟩⟩

/-- The coordinates of a saddle and the height. -/
def saddleChart (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := (e.symm (x 0, x 1), x 2)
  invFun y := Canon.flatPoint y.2 (e y.1)
  left_inv x := by
    simp only [ContinuousAffineEquiv.apply_symm_apply]
    exact (Canon.eq_flatPoint rfl).symm
  right_inv y := by simp
  continuous_toFun := (e.symm.continuous.comp (by fun_prop)).prodMk (by fun_prop)
  continuous_invFun := by
    have h : Continuous fun y : (ℝ × ℝ) × ℝ => e y.1 := e.continuous.comp continuous_fst
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [h.fst, h.snd, continuous_snd]

/-- Outside its region the surface of a saddle is the product with the first link. -/
theorem mem_carrier_of_notMem (hE : IsSaddleAt F G E s e h τ γ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : vertProj x ∉ e '' unitSquare) (t : ℝ) : (x, t) ∈ E.carrier ↔ x ∈ F.link.carrier := by
  obtain ⟨ε, hε, h0⟩ := E.bottom'
  obtain ⟨ε', hε', h1⟩ := E.top'
  rcases lt_or_ge t 0 with ht | ht
  · exact (h0 t (ht.trans hε)).1 x
  rcases le_or_gt t 1 with ht' | ht'
  · exact hE.2.2.1 t ⟨ht, ht'⟩ x hx
  · rw [(h1 t (by linarith)).1 x, ← (h1 1 (by linarith)).1 x]
    exact hE.2.2.1 1 ⟨zero_le_one, le_rfl⟩ x hx

/-- Over its region the surface of a saddle is swept out by a curve with an opening gap, if the time
runs in the right direction. -/
theorem exists_opening (hE : IsSaddleAt F G E s e h τ γ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ O : Opening, ∀ w ∈ Opening.inside,
      (((saddleChart (pairConj e)).symm w.1, orient σ w.2) ∈ E.carrier ↔ w ∈ O.surface h) := by
  obtain ⟨σ, hS⟩ := isSaddleShape_toSlab hE
  obtain ⟨ε, hε, h0⟩ := E.bottom'
  obtain ⟨ε', hε', h1⟩ := E.top'
  have hO := opensAt_of_isSaddleShape hS
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_between (max_lt (max_lt hO.time_mem.2 (by linarith : 1 - ε < 1))
    (by linarith : 1 - ε' < 1))
  obtain ⟨O, hτ, hO₁, hγ⟩ := hO.exists_opening
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht₁, ht₁'⟩
  have hε₁ : 1 - ε < t₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht₁
  have hε₂ : 1 - ε' < t₁ := (le_max_right _ _).trans_lt ht₁
  refine ⟨σ, hS.sign, O, fun w hw => ?_⟩
  obtain ⟨⟨⟨p, q⟩, z⟩, t⟩ := w
  set x := (saddleChart (pairConj e)).symm ((p, q), z) with hx
  have hxc : (pairConj e).symm (x 0, x 1) = (p, q) ∧ x 2 = z :=
    Prod.ext_iff.1 ((saddleChart (pairConj e)).apply_symm_apply ((p, q), z))
  -- the surface rests at the ends
  have hcl : (x, orient σ t) ∈ E.carrier ↔ (x, orient σ (O.clock t)) ∈ E.carrier := by
    have hlow : ∀ {a b}, a < ε → b < ε → ((x, a) ∈ E.carrier ↔ (x, b) ∈ E.carrier) :=
      fun ha hb => ((h0 _ ha).1 x).trans ((h0 _ hb).1 x).symm
    have hhigh : ∀ {a b}, 1 - ε' < a → 1 - ε' < b → ((x, a) ∈ E.carrier ↔ (x, b) ∈ E.carrier) :=
      fun ha hb => ((h1 _ ha).1 x).trans ((h1 _ hb).1 x).symm
    rw [Opening.clock, hO₁]
    unfold orient
    rcases le_total t 0 with ht | ht
    · rw [max_eq_left ((min_le_left _ _).trans ht)]
      rcases hS.sign with rfl | rfl
      exacts [hlow (by linarith) (by linarith), hhigh (by linarith) (by linarith)]
    rcases le_total t t₁ with ht' | ht'
    · rw [min_eq_left ht', max_eq_right ht]
    · rw [min_eq_right ht', max_eq_right (hO₁ ▸ (O.τ_pos.trans O.τ_lt).le)]
      rcases hS.sign with rfl | rfl
      exacts [hhigh (by linarith) (by linarith), hlow (by linarith) (by linarith)]
  have hI : O.clock t ∈ Icc (0 : ℝ) 1 := ⟨(O.clock_mem t).1, (O.clock_mem t).2.trans O.t₁_lt.le⟩
  have hq : q ∈ Icc (-1 : ℝ) 1 := abs_le.1 hw.2
  obtain ⟨h2, h3⟩ := hγ q hq _ hI
  have h4 := hS.inside _ ((orient_mem_iff hS.sign _).2 hI) x
    (by rw [hxc.1]; exact ⟨abs_le.1 hw.1, hq⟩)
  rw [hxc.1, hxc.2] at h4
  have h5 : (x, orient σ (O.clock t)) ∈ E.carrier ↔ (x, orient σ (O.clock t)) ∈ E.toSlab.carrier :=
    (and_iff_left ((orient_mem_iff hS.sign _).2 hI)).symm
  rw [hcl, h5, h4]
  refine and_congr_right fun _ => ?_
  show p ^ 2 = γ q (orient σ (O.clock t)) ↔ |p| = O.α q (O.clock t) ∧ ¬ _
  rw [h2, hτ, h3]
  rcases lt_or_ge (γ q (orient σ (O.clock t))) 0 with h6 | h6
  · exact iff_of_false (fun h => h6.not_ge (h ▸ sq_nonneg p)) fun h => h.2 h6
  · rw [max_eq_left h6, and_iff_left h6.not_gt, ← Real.sqrt_sq_eq_abs,
      Real.sqrt_inj (sq_nonneg p) h6]

/-- The places of the chart. -/
theorem saddleChart_symm (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (y : (ℝ × ℝ) × ℝ) : (saddleChart (pairConj e)).symm y 2 = y.2 ∧
      e.symm (vertProj ((saddleChart (pairConj e)).symm y)) = !₂[y.1.1, y.1.2] ∧
      (vertProj ((saddleChart (pairConj e)).symm y) ∈ e '' unitSquare ↔
        |y.1.1| ≤ 1 ∧ |y.1.2| ≤ 1) := by
  set x := (saddleChart (pairConj e)).symm y with hx
  have h1 : ((pairConj e).symm (x 0, x 1), x 2) = y := (saddleChart (pairConj e)).apply_symm_apply y
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  dsimp only at h2 h3
  obtain ⟨h4, h5⟩ := mem_region_iff e x
  refine ⟨h3, ?_, ?_⟩
  · rw [h4] at h2
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h2, congrArg Prod.snd h2]
  · rw [h5, h2]
    exact (and_congr abs_le abs_le).symm

/-- **The saddle made flat.**  A homeomorphism of space-time, the identity at the times `t ≤ 0` and
outside a compact set, carries the surface of a saddle to the first link, a strip at the time
`1 / 2`, and the link into which the strip turns the first one.  The strip lies in that of the
saddle, and its ends lie on the two arcs, on which the function `u` has different signs. -/
theorem exists_flatten_saddle (hE : IsSaddleAt F G E s e h τ γ) :
    ∃ (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (Ψ : EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) × ℝ)
      (ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (K : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsFlattening E.carrier F.link.carrier b Ψ ψ K ∧ Continuous b ∧ Function.Injective b ∧
      Continuous u ∧ (∀ x ∈ F.link.carrier, vertProj x ∈ e '' unitSquare → u (vertProj x) ≠ 0) ∧
      ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b p 2 = h ∧
        vertProj (b p) ∈ e '' stripShape (fun q => γ q 0) ∧
        (|p.1| = 1 → 0 < p.1 * u (vertProj (b p))) := by
  obtain ⟨σ, hσ, O, hO⟩ := exists_opening hE
  have hch := saddleChart_symm e
  set c := saddleChart (pairConj e) with hc
  obtain ⟨ε, hε, hbot⟩ := E.bottom'
  have h0 : ∀ x, (x, 0) ∈ E.carrier ↔ x ∈ F.link.carrier := (hbot 0 hε).1
  -- the first link over the region
  have hlink : ∀ y : (ℝ × ℝ) × ℝ, |y.1.1| ≤ 1 → |y.1.2| ≤ 1 →
      (c.symm y ∈ F.link.carrier ↔ y.2 = h ∧ y.1.1 ^ 2 = γ y.1.2 0) := fun y h1 h2 => by
    obtain ⟨h3, h4, h5⟩ := hch y
    rw [← h0, hE.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ _ (h5.2 ⟨h1, h2⟩), h3]
    refine and_congr_right fun _ => ⟨?_, fun h6 => ⟨_, e.apply_symm_apply _, by rw [h4]; exact h6⟩⟩
    rintro ⟨z, hz, h6⟩
    rw [← hz, e.symm_apply_apply] at h4
    rw [h4] at h6
    exact h6
  have hsurf : ∀ y : (ℝ × ℝ) × ℝ, |y.1.1| ≤ 1 → |y.1.2| ≤ 1 →
      (c.symm y ∈ F.link.carrier ↔ (y, orient σ 0) ∈ O.surface h) := fun y h1 h2 => by
    rw [← hO (y, orient σ 0) ⟨h1, h2⟩, ← h0, orient_orient hσ]
  have hcar : c.symm.prodCongr (Homeomorph.refl ℝ) ''
      (c.prodCongr (Homeomorph.refl ℝ) '' E.carrier) = E.carrier :=
    Function.LeftInverse.image_image (fun w => Prod.ext (c.symm_apply_apply w.1) rfl) _
  have hcar' : c.symm '' (c '' F.link.carrier) = F.link.carrier :=
    Function.LeftInverse.image_image c.symm_apply_apply _
  have hmem : ∀ w : Opening.Place, w ∈ c.prodCongr (Homeomorph.refl ℝ) '' E.carrier ↔
      (c.symm w.1, w.2) ∈ E.carrier := fun w => by
    refine ⟨?_, fun h1 => ⟨_, h1, Prod.ext (c.apply_symm_apply _) rfl⟩⟩
    rintro ⟨v, hv, rfl⟩
    simpa using hv
  have hmem' : ∀ x, x ∈ c '' F.link.carrier ↔ c.symm x ∈ F.link.carrier := fun x => by
    refine ⟨?_, fun h1 => ⟨_, h1, c.apply_symm_apply _⟩⟩
    rintro ⟨v, hv, rfl⟩
    simpa using hv
  have hout : ∀ w, w ∉ Opening.inside → ∀ t, (c.symm w.1, t) ∈ E.carrier ↔
      c.symm w.1 ∈ F.link.carrier := fun w hw t =>
    mem_carrier_of_notMem hE (fun h1 => hw ((hch w.1).2.2.1 h1)) t
  have he : Continuous e.symm := e.symm.toContinuousAffineEquiv.continuous
  rcases hσ with rfl | rfl
  · -- the curve runs through at first
    have horient : ∀ t, orient 1 t = t := fun t => by unfold orient; ring
    simp only [horient, O.mem_surface_zero] at hO hsurf
    have hF := (O.isFlattening h (A := c '' F.link.carrier)
      (C := c.prodCongr (Homeomorph.refl ℝ) '' E.carrier)
      (fun w hw => by rw [hmem, hmem', hout w hw]) (fun w hw => by rw [hmem, hO w hw])
      (fun x => by rw [hmem, hmem', h0])).conj c.symm
    rw [hcar, hcar'] at hF
    have hγ : ∀ q, |q| ≤ 1 → γ q 0 = O.α q 0 ^ 2 := fun q hq => by
      have h1 : |O.α q 0| = O.α q 0 := abs_of_nonneg (O.α_nonneg q 0)
      have h2 : |O.α q 0| ≤ 1 := h1.trans_le ((O.α_le q 0).trans O.m_lt.le)
      exact ((hlink ((O.α q 0, q), h) h2 hq).1 ((hsurf ((O.α q 0, q), h) h2 hq).2 ⟨rfl, h1⟩)).2.symm
    refine ⟨_, _, _, _, fun z => e.symm z 0, hF, c.symm.continuous.comp (O.continuous_strip h),
      c.symm.injective.comp (O.strip_injective h), by fun_prop, fun x hx hxe => ?_, fun p hp => ?_⟩
    · obtain ⟨y, rfl⟩ := c.symm.surjective x
      obtain ⟨-, h1, h2⟩ := hch y
      obtain ⟨h3, h4⟩ := h2.1 hxe
      show e.symm (vertProj (c.symm y)) 0 ≠ 0
      rw [h1]
      exact abs_pos.1 (((hsurf y h3 h4).1 hx).2 ▸ O.α_zero_pos _)
    · obtain ⟨h1, h2, h3⟩ := hch (O.strip h p)
      obtain ⟨h4, h5⟩ := O.strip_mem_inside h (mem_image_of_mem _ hp) 0
      have h6 := O.α_zero_pos (O.strip h p).1.2
      refine ⟨h1, ⟨_, ?_, e.apply_symm_apply _⟩, fun h7 => ?_⟩
      · show e.symm (vertProj (c.symm (O.strip h p))) ∈ _
        rw [h2]
        refine ⟨⟨h4, h5⟩, .inl ⟨fun q hq => ?_, ?_⟩⟩
        · show 0 < γ q 0
          rw [hγ q (abs_le.2 hq)]
          exact pow_pos (O.α_zero_pos q) 2
        · show (O.strip h p).1.1 ^ 2 ≤ γ (O.strip h p).1.2 0
          rw [hγ _ h5, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((O.abs_strip h p).1.2 (abs_le.2 hp.1)) 2
      · show 0 < p.1 * e.symm (vertProj (c.symm (O.strip h p))) 0
        rw [h2]
        show 0 < p.1 * (p.1 * O.α (O.strip h p).1.2 0)
        rw [← mul_assoc, ← abs_mul_abs_self, h7, one_mul, one_mul]
        exact h6
  · -- the curve is cut at first
    have horient : ∀ t, orient (-1) t = 1 - t := fun t => by unfold orient; ring
    simp only [horient, sub_zero] at hO hsurf
    have hF := (O.isFlattening_reverse h (A := {x | (c.symm x, 1) ∈ E.carrier})
      (J := c '' F.link.carrier) (C := c.prodCongr (Homeomorph.refl ℝ) '' E.carrier)
      (fun w hw => by rw [hmem, mem_ofPred_eq, hout w hw, hout w hw])
      (fun w hw => by rw [hmem, hO w hw]) (fun x => by rw [hmem, mem_ofPred_eq])
      (fun x => by rw [hmem, hmem', h0])).conj c.symm
    rw [hcar, hcar'] at hF
    have h1 : O.clock 1 = O.t₁ := by
      rw [Opening.clock, min_eq_right O.t₁_lt.le, max_eq_right (O.τ_pos.trans O.τ_lt).le]
    have hgap := O.lt _ O.τ_lt
    have hγ : ∀ q, |q| ≤ 1 → 0 ≤ γ q 0 → Real.sqrt (γ q 0) = O.α q O.t₁ ∧
        ¬ (O.q₁ O.t₁ < q ∧ q < O.q₂ O.t₁) := fun q hq h2 => by
      have h3 : |Real.sqrt (γ q 0)| = Real.sqrt (γ q 0) := abs_of_nonneg (Real.sqrt_nonneg _)
      have h4 : |Real.sqrt (γ q 0)| ≤ 1 := h3.trans_le (Real.sqrt_le_one.2
        (hE.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ q (abs_le.1 hq)).le)
      obtain ⟨-, h5, h6⟩ := (hsurf ((Real.sqrt (γ q 0), q), h) h4 hq).1
        ((hlink ((Real.sqrt (γ q 0), q), h) h4 hq).2 ⟨rfl, Real.sq_sqrt h2⟩)
      change |Real.sqrt (γ q 0)| = O.α q (O.clock 1) at h5
      change ¬ (O.τ < O.clock 1 ∧ O.q₁ (O.clock 1) < q ∧ q < O.q₂ (O.clock 1)) at h6
      rw [h1] at h5 h6
      exact ⟨h3.symm.trans h5, fun h7 => h6 ⟨O.τ_lt, h7⟩⟩
    set m := (O.q₁ O.t₁ + O.q₂ O.t₁) / 2 with hm
    refine ⟨_, _, _, _, fun z => e.symm z 1 - m, hF,
      c.symm.continuous.comp ((O.top h).symm.continuous.comp ((O.continuous_strip h).comp
        (by fun_prop))), fun p p' hpp => ?_, by fun_prop, fun x hx hxe => ?_, fun p hp => ?_⟩
    · have h2 := O.strip_injective h ((O.top h).symm.injective (c.symm.injective hpp))
      exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
    · obtain ⟨y, rfl⟩ := c.symm.surjective x
      obtain ⟨-, h2, h3⟩ := hch y
      obtain ⟨h4, h5⟩ := h3.1 hxe
      obtain ⟨-, -, h6⟩ := (hsurf y h4 h5).1 hx
      change ¬ (O.τ < O.clock 1 ∧ O.q₁ (O.clock 1) < y.1.2 ∧ y.1.2 < O.q₂ (O.clock 1)) at h6
      rw [h1] at h6
      show e.symm (vertProj (c.symm y)) 1 - m ≠ 0
      rw [h2]
      intro h7
      have h8 : y.1.2 = m := sub_eq_zero.1 h7
      exact h6 ⟨O.τ_lt, by linarith, by linarith⟩
    · obtain ⟨P, Q, h2, h3, h4, h5, h6, h7⟩ := O.top_symm_strip h (w := (p.2, p.1)) ⟨hp.2, hp.1⟩
      have h8 : (c.symm ∘ fun p => (O.top h).symm (O.strip h (p.2, p.1))) p = c.symm ((P, Q), h) :=
        congrArg c.symm h2
      rw [h8]
      obtain ⟨h9, h10, h11⟩ := hch ((P, Q), h)
      refine ⟨h9, ⟨_, ?_, e.apply_symm_apply _⟩, fun h12 => ?_⟩
      · rw [h10]
        refine ⟨⟨h3, h4⟩, .inr ⟨⟨m, ?_, ?_⟩, ?_⟩⟩
        · exact ⟨by linarith [O.neg_one_lt O.t₁], by linarith [O.lt_one O.t₁]⟩
        · refine le_of_not_gt fun h12 => (hγ m (abs_le.2 ⟨by linarith [O.neg_one_lt O.t₁],
            by linarith [O.lt_one O.t₁]⟩) h12.le).2 ⟨by linarith, by linarith⟩
        · show γ Q 0 ≤ P ^ 2
          rcases le_total (γ Q 0) 0 with h12 | h12
          · exact h12.trans (sq_nonneg P)
          · rw [← Real.sq_sqrt h12, (hγ Q h4 h12).1, ← sq_abs P]
            exact pow_le_pow_left₀ (O.α_nonneg _ _) h5 2
      · show 0 < p.1 * (e.symm (vertProj (c.symm ((P, Q), h))) 1 - m)
        rw [h10]
        show 0 < p.1 * (Q - m)
        rcases (abs_eq zero_le_one).1 h12 with h13 | h13
        · rw [h13, one_mul]
          linarith [h6 h13]
        · rw [h13]
          linarith [h7 h13]

end FurtherProofs.HaydenSundberg

end
