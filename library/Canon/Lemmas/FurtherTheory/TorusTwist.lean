/-
An explicit twist coordinate on the once-punctured torus.
-/
import Canon.Lemmas.FurtherTheory.TorusTwist.Algebra
import Canon.Lemmas.FurtherTheory.TorusTwist.HalfSeams
import Canon.Lemmas.FurtherTheory.TorusTwist.Length
import Canon.Lemmas.FurtherTheory.TorusTwist.Pieces
import Canon.Lemmas.FurtherTheory.TorusTwist.Seams
import Canon.Lemmas.Surface.PuncturedTorusMeridian
import Canon.Lemmas.FurtherTheory.TwistFeet
import Canon.Lemmas.Teichmuller.Penner.WPFaceOrder

/-!
# The twist along the meridian of the once-punctured torus

With lambda lengths `a`, `b`, `c` of the three arcs of the triangulation, the meridian has
`cosh (ℓ / 2) = (a² + b² + c²) / (2 b c)`, and for two loops around the other copy of the
meridian the twist is given by `sinh (τ / 2) = (c² - a² - b²) / (2 a c)`.

## Main statements

* `FurtherTheory.exists_torusTwist`: the closed forms are the length and a twist coordinate.
-/

open UpperHalfPlane Topology Filter Set FareySet FareySet.IdealTriangulation Teichmuller
  Teichmuller.Penner FareySet.Developing
open scoped MatrixGroups

noncomputable section

open Surface.IdealTriangulation (puncturedTorus)

namespace FurtherTheory

open TorusTwist

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : Surface.puncturedTorus → Sbar}

/-- The perpendicular at the foot of `H` reaches the axis `M` of `H` on the side of the foot. -/
theorem exists_hit_of_isFootOf {H M : SL(2, ℝ)} {u ε : ℝ} (hu : u ≠ 0)
    (hH : ∀ z : ℍ, (H * M) • z = (M * dil u) • z) {R : {R : ℝ // 0 < R}} (hε : ε = 1 ∨ ε = -1)
    (hfoot : IsFootOf H ε R) :
    ∃ (s : ℝ) (r : {r : ℝ // 0 < r}), 0 < s ∧ radialPoint R (ε * s) = M • radialPoint r 0 := by
  obtain ⟨σ, hσ, e⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i j, H i j = σ * (M * dil u * M⁻¹) i j := by
    rcases eq_or_eq_neg_of_forall_smul (A := H) (B := M * dil u * M⁻¹) (fun z => by
      conv_lhs => rw [← smul_inv_smul M z, ← mul_smul, hH]
      rw [← mul_smul]) with e | e
    exacts [⟨1, Or.inl rfl, fun i j => by simp [e]⟩, ⟨-1, Or.inr rfl, fun i j => by simp [e]⟩]
  obtain ⟨k, hk⟩ : ∃ k, k = σ * ((dil u) 0 0 - (dil u) 1 1) := ⟨_, rfl⟩
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  have hdet : a * d - b * c = 1 := by
    have := M.2
    rw [Matrix.det_fin_two] at this
    exact this
  obtain ⟨h01, h10, hdiag⟩ : H 0 1 = -(k * (a * b)) ∧ H 1 0 = k * (c * d) ∧
      H 0 0 - H 1 1 = k * (a * d + b * c) := by
    simp only [e, hk, dil_apply]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, dil_apply, a, b, c, d] <;> ring
  have hk0 : k ≠ 0 := by
    rw [hk]
    refine mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (sub_ne_zero.2 fun h => hu ?_)
    simp [dil_apply] at h
    linarith
  obtain ⟨hR, hside⟩ := hfoot
  rw [h01, h10] at hR
  rw [h10, hdiag] at hside
  have hR' : c * d * (R : ℝ) ^ 2 = a * b := mul_left_cancel₀ hk0 (by linarith)
  have hpos : 0 < ε * (c * d * (a * d + b * c)) := by
    have : 0 < k ^ 2 := by positivity
    nlinarith
  have hq : a * d + b * c ≠ 0 := fun h => by simp [h] at hpos
  -- the point of the axis on the circle of radius `R`
  set v := 2 * (c * d) * (R : ℝ) / (a * d + b * c) with hv
  have hvpos : 0 < ε * v := by
    rw [show ε * v = 2 * (R : ℝ) * (ε * (c * d * (a * d + b * c))) / (a * d + b * c) ^ 2 by
      rw [hv]; field_simp]
    have := R.2
    positivity
  have hv1 : v ∈ Ioo (-1 : ℝ) 1 := by
    have h : v ^ 2 < 1 := by
      rw [hv, div_pow, div_lt_one (by positivity)]
      linarith [show (a * d + b * c) ^ 2 = (2 * (c * d) * (R : ℝ)) ^ 2 + 1 by
        linear_combination (a * d - b * c + 1) * hdet - 4 * (c * d) * hR']
    constructor <;> nlinarith
  refine ⟨ε * Real.artanh v, ⟨_, (M⁻¹ • radialPoint R (Real.artanh v)).im_pos⟩, ?_, ?_⟩
  · rcases hε with rfl | rfl
    · simpa using Real.artanh_pos ⟨by linarith, hv1.2⟩
    · have h := Real.artanh_neg (x := v) ⟨hv1.1, by linarith⟩
      linarith
  · have hεε : ε * (ε * Real.artanh v) = Real.artanh v := by
      rcases hε with rfl | rfl <;> ring
    rw [hεε]
    rw [← inv_smul_eq_iff]
    set w := radialPoint R (Real.artanh v)
    have hw : w.re = R * v ∧ w.re ^ 2 + w.im ^ 2 = (R : ℝ) ^ 2 := ⟨by
      rw [(radialPoint_coords R _).1, Real.tanh_artanh hv1], radialPoint_normSq R _⟩
    have hz : (M⁻¹ • w).re = 0 := by
      rw [re_smul_eq, div_eq_zero_iff]
      left
      have h : d * -c * (R : ℝ) ^ 2 + (d * a + -b * -c) * ((R : ℝ) * v) + -b * a = 0 := by
        rw [show (d * a + -b * -c) * ((R : ℝ) * v) = 2 * (c * d) * (R : ℝ) ^ 2 by
          rw [hv, show d * a + -b * -c = a * d + b * c by ring]; field_simp]
        linear_combination hR'
      rw [hw.2, hw.1]
      simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, a, b, c, d] using h
    refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
    · rw [coe_re, coe_re, hz]
      simp [radialPoint]
    · simp [radialPoint]

/-- **An explicit twist coordinate.**  Along the meridian of the once-punctured torus some loops
have as twist length the closed form in lambda lengths, and the length is the closed form.  Both
seams end at right angles on lifts of the meridian, so they need no puncture. -/
theorem exists_torusTwist {gg nn : ℕ} (hS : Surface.IsPuncturedSurface ι gg nn)
    (c : Unit → C(Circle, Surface.puncturedTorus))
    (hmer : ∀ z, (c () z : Circle × Circle) = (z, Circle.exp Real.pi)) :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus))
      (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ),
      IsOrientedTwistFunction ι puncturedTorus c () aR aL τ ∧ ∀ x : DecoratedSpace ι,
        FiniteAreaSpace.lengthFunction (c ()) x.forget = torusLength (fun e =>
          Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (puncturedTorus.edgeSet e)))) ∧
        twistLength (c ()) τ x.forget = torusTwist (fun e =>
          Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (puncturedTorus.edgeSet e)))) ∧
        ∃ p hp, FiniteAreaSpace.mk p hp = x.forget ∧ twistLength (c ()) τ x.forget ∈
          auxiliaryTwists (id : Surface.puncturedTorus → _) p c () aR aL := by
  have : T2Space Surface.puncturedTorus := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  have : ConnectedSpace Surface.puncturedTorus := hS.isOfType.connectedSpace
  have hm := Surface.meridian_cuts_pants (c ()) hmer
  have hc : IsPantsSystem c :=
    ⟨fun _ => hm.1, fun _ _ e => (e rfl).elim, hm.2.1, ⟨_, _, hm.2.2⟩, inferInstance⟩
  obtain ⟨G, C, E, _, _, _, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
      exists_marking_of_connected puncturedTorus
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  obtain ⟨B₀⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨Q, A, B, v, x, y, w, hQ, s1, s2, ⟨e0, e1, e2⟩, e3, e4⟩ := exists_isSquareLift hπ hL
  obtain ⟨Φ₁, x₁, -, -⟩ := exists_isVectorModel_pennerVec (j := ι) hS T hπ hL B₀
    (lam := fun _ => 1) fun _ => one_pos
  have : LocallyConnectedSpace E := Φ₁.isOpenEmbedding.locallyConnectedSpace
  obtain ⟨l, R, hl, hl0, hl1, hR, hAR, hKR, hstab, hlR, hBlR, hyR⟩ := exists_piece T hQ hmer
  obtain ⟨aR, mR, haR, hmR, hmR0, hmR1⟩ := exists_halfSeam T hQ hmer (Or.inr rfl)
  obtain ⟨aL, mL, haL, hmL, hmL0, hmL1⟩ := exists_halfSeam T hQ hmer (Or.inl rfl)
  rw [← hl0] at hmR0 hmR1 hmL0 hmL1
  rw [inv_inv] at hmR1
  -- the piece below
  set R' : Set E := (fun e => B⁻¹ • e) '' R
  have hR' : IsPiece p c R' := hR.smul hp B⁻¹
  have himage : ∀ a : G, (fun e => (B * a * B⁻¹) • e) '' R = R → (fun e => a • e) '' R' = R' := by
    intro a ha
    conv_rhs => rw [show R' = (fun e => B⁻¹ • e) '' R from rfl, ← ha]
    simp only [R', image_image, ← mul_smul]
    group
  have hAR' : (fun e => A • e) '' R' = R' := himage A (by
    conv_lhs => rw [← hKR]
    simp only [image_image, ← mul_smul, show B * A * B⁻¹ * (B * A⁻¹ * B⁻¹) = 1 by group,
      one_smul, image_id'])
  have hKR' : (fun e => (B⁻¹ * A⁻¹ * B⁻¹⁻¹) • e) '' R' = R' := himage _ (by
    conv_lhs => rw [← hAR]
    simp only [image_image, ← mul_smul,
      show B * (B⁻¹ * A⁻¹ * B⁻¹⁻¹) * B⁻¹ * A = 1 by group, one_smul, image_id'])
  have hstab' : ∀ a : G, ∀ e ∈ R', a • e ∈ R' →
      a ∈ Subgroup.closure {A, B⁻¹ * A⁻¹ * B⁻¹⁻¹} := by
    rintro a _ ⟨e, he, rfl⟩ ⟨e', he', hee⟩
    have h := hstab (B * a * B⁻¹) e he (by
      rw [mul_smul, mul_smul, ← hee, smul_inv_smul]
      exact he')
    have hle : Subgroup.closure {A, B * A⁻¹ * B⁻¹} ≤
        (Subgroup.closure {A, B⁻¹ * A⁻¹ * B⁻¹⁻¹}).comap (MulAut.conj B⁻¹).toMonoidHom := by
      rw [Subgroup.closure_le]
      refine insert_subset_iff.2 ⟨?_, singleton_subset_iff.2 ?_⟩ <;>
        simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
          MulAut.conj_apply]
      · rw [show B⁻¹ * A * B⁻¹⁻¹ = (B⁻¹ * A⁻¹ * B⁻¹⁻¹)⁻¹ by group]
        exact inv_mem (Subgroup.subset_closure (by simp))
      · rw [show B⁻¹ * (B * A⁻¹ * B⁻¹) * B⁻¹⁻¹ = A⁻¹ by group]
        exact inv_mem (Subgroup.subset_closure (by simp))
    have h' := hle h
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h'
    rwa [show B⁻¹ * (B * a * B⁻¹) * B⁻¹⁻¹ = a by group] at h'
  have hfr' : ∀ {X : Set E}, X ⊆ frontier R → (fun e => B⁻¹ • e) '' X ⊆ frontier R' := by
    intro X hX
    rw [show R' = Homeomorph.smul B⁻¹ '' R from rfl, ← Homeomorph.image_frontier]
    exact image_mono hX
  have hlR' : range l ⊆ frontier R' := fun e he =>
    hfr' hBlR ⟨B • e, mem_image_of_mem _ he, inv_smul_smul B e⟩
  have hxy : B⁻¹ • y = x := inv_smul_eq_iff.2 hQ.smul_bottom.2.symm
  have hxR' : R' ∈ cusp x := by
    rw [← hxy, ← T.map_smul_cusp]
    exact image_mem_map hyR
  have hdy : (A * (B * A⁻¹ * B⁻¹)) • y = y := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 hQ.smul_bottom.2.symm,
      inv_smul_eq_iff.2 hQ.smul_left.1.symm, hQ.smul_bottom.1, hQ.smul_left.2]
  have hdx : (A * (B⁻¹ * A⁻¹ * B⁻¹⁻¹)) • x = x := by
    rw [inv_inv, mul_smul, mul_smul, mul_smul, hQ.smul_bottom.2,
      inv_smul_eq_iff.2 hQ.smul_left.2.symm, inv_smul_eq_iff.2 hQ.smul_bottom.1.symm,
      hQ.smul_left.1]
  -- one point
  have hscale : ∀ (z : DecoratedSpace ι),
      (fun e => Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength z
          (puncturedTorus.edgeSet e)))) =
        Real.sqrt 2 •
            fun e => Real.exp (DecoratedSpace.signedLength z (puncturedTorus.edgeSet e) / 2) :=
    fun z => funext fun e => by
      rw [Real.sqrt_mul zero_le_two, ← Real.exp_half]
      rfl
  have hin : ∀ a b, T.IsEdge s(a, b) → ∃ d, sbtw a d b := fun a b h => by
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i a b hi
  have key : ∀ z : DecoratedSpace ι,
      FiniteAreaSpace.lengthFunction (c ()) z.forget = torusLength
          (fun e => Real.exp (DecoratedSpace.signedLength z (puncturedTorus.edgeSet e) / 2)) ∧
        ∃ p' hp', FiniteAreaSpace.mk p' hp' = z.forget ∧ PreservesFaceOrder puncturedTorus p' ∧
          torusTwist (fun e => Real.exp (DecoratedSpace.signedLength z
              (puncturedTorus.edgeSet e) / 2)) ∈
            auxiliaryTwists ι p' c () aR aL ∩
              auxiliaryTwists (id : Surface.puncturedTorus → _) p' c () aR aL := by
    intro z
    set lam : Fin 3 → ℝ :=
        fun e => Real.exp (DecoratedSpace.signedLength z (puncturedTorus.edgeSet e) / 2)
    have hlam : ∀ e, 0 < lam e := fun e => Real.exp_pos _
    obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength (j := ι) hS T hπ hL B₀
      (lam := fun e => ⟨lam e, hlam e⟩) (x := z) fun e => rfl
    change IsVectorModel T ι (pennerVec T lam B₀) Φ z at hx
    set u := pennerVec T lam B₀
    obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx.map_smul hx.exists_matrix
    have hu : ∀ a b d, sbtw a d b → 0 < vecDet3 (u a) (u d) (u b) := fun a b d h =>
      vecDet3_pos_of_sbtw (fun a b d he hd => vecDet3_pennerVec_pos T hlam B₀ he hd) h
    obtain ⟨NA, hNA⟩ := hx.exists_matrix A
    obtain ⟨NB, hNB⟩ := hx.exists_matrix B
    have habs : ∀ {a b : C} {i : Fin 3}, T.label s(a, b) = some i →
        |vecDet (u a) (u b)| = lam i := fun h => abs_vecDet_pennerVec T hlam B₀ hin h
    obtain ⟨MA, MB, hMA', hMB', hA, hB, hAB, hv, hw⟩ := exists_normal_matrices (hlam 0) (hlam 1)
      (hlam 2) (habs e0) (habs e1) (habs e2) (habs e3) (habs e4) (hu _ _ _ s1) (hu _ _ _ s2)
      (hQ.smul_left.1 ▸ hNA v) (hQ.smul_left.2 ▸ hNA w) (hQ.smul_bottom.1 ▸ hNB v)
      (hQ.smul_bottom.2 ▸ hNB x)
    have hMA : IsMatrixOf u A MA := by
      rcases hMA' with rfl | rfl
      exacts [hNA, IsMatrixOf.neg hNA]
    have hMB : IsMatrixOf u B MB := by
      rcases hMB' with rfl | rfl
      exacts [hNB, IsMatrixOf.neg hNB]
    have hact : ∀ {a : G} {M : SL(2, ℝ)}, IsMatrixOf u a M → ∀ e, Φ (a • e) = M • Φ e :=
      fun {a M} h => hx.map_smul a M h
    have hin' : ∀ {a : G} {M : SL(2, ℝ)}, IsMatrixOf u a M → M ∈ Δ := fun {a M} h =>
      (hmem M).2 ⟨a, h⟩
    refine ⟨lengthFunction_meridian hS hmer z, ?_⟩
    let m : C(ℝ, ℍ) := ⟨fun s => Φ (l s), Φ.continuous.comp l.continuous⟩
    have hmp : ∀ s, (p ∘ Φ.symm) (m s) = turns (c ()) s := fun s => by simp [m, turns, hl]
    obtain ⟨-, g, t, ht, hg, k, hk⟩ := exists_axis_coordinate hΔ hc (l := m) (i := ()) hmp
      (hin' hMA) fun n s => by
        show Φ (l (s + n)) = MA ^ n • Φ (l s)
        rw [lift_add_intCast T hl hl1, hMA.map_zpow hx]
    have hk' : ∀ s, |(g⁻¹ • Φ (l s)).re| ≤ k * (g⁻¹ • Φ (l s)).im := fun s => hk _ ⟨s, rfl⟩
    obtain ⟨hunL, hunR, hfL, hfR, htwist⟩ :=
      frame_values (hlam 0) (hlam 1) (hlam 2) ht hg hA hB hAB hv hw
    have hseamL := isSeamFoot_of_stabiliser hS hc hx hΔ hmem hMA hMB hl hl1 hR hAR hKR hstab
      hlR hBlR hdy hyR ht hg hk' (Or.inr rfl) hunL hfL
    have hseamR := isSeamFoot_of_stabiliser hS hc hx hΔ hmem hMA hMB.inv hl hl1 hR' hAR' hKR'
      hstab' hlR' (hfr' hlR) hdx hxR' ht hg hk' (Or.inl rfl)
      (by rw [inv_inv]; exact hunR) (by rw [inv_inv]; exact hfR)
    rw [inv_inv] at hseamR
    obtain ⟨Γ, hΓc, hΓ⟩ := hΔ.exists_geodesic_loop (l := m) hmp (hin' hMA)
      (show MA • Φ (l 0) = Φ (l 1) by rw [← hact hMA, hl1]) (L := 2 * t)
      fun z => by rw [hg, mul_div_cancel_left₀ _ two_ne_zero]
    have hrange : range Γ = range fun r => p (Φ.symm (g • radialPoint r 0)) :=
      range_geodesic_loop (q := p ∘ Φ.symm) (mul_pos two_pos ht).ne' hΓ
    have hunion : geodesicUnion (p ∘ Φ.symm) (fun _ : Unit => g) = ⋃ _ : Unit, range Γ := by
      simp only [geodesicUnion, hrange]
      rfl
    have hdeck : ∀ {a : G} {M : SL(2, ℝ)} {d : C(Circle, Surface.puncturedTorus)} {n : C(ℝ, E)},
        IsMatrixOf u a M → (∀ s : ℝ, p (n s) = d (Circle.exp (2 * Real.pi * s))) →
        n 0 = l 0 → n 1 = a • l 0 →
        IsDeckOfLoop (fun z => p (Φ.symm (g • z))) d (g⁻¹ • Φ (l 0)) (g⁻¹ * M * g) := by
      intro a M d n hM hn h0 h1
      refine ⟨fun z => ?_, ⟨fun s => g⁻¹ • Φ (n s),
        (continuous_const_smul _).comp (Φ.continuous.comp n.continuous)⟩,
        congrArg (g⁻¹ • Φ ·) h0, ?_, fun s => ?_⟩
      · show (p ∘ Φ.symm) (g • (g⁻¹ * M * g) • z) = _
        rw [mul_smul, mul_smul, smul_inv_smul, hΔ.apply_smul (hin' hM)]
        rfl
      · show g⁻¹ • Φ (n 1) = _
        rw [mul_smul, mul_smul, smul_inv_smul, h1, hact hM]
      · show p (Φ.symm (g • g⁻¹ • Φ (n s))) = _
        rw [smul_inv_smul, Φ.symm_apply_apply, hn]
    obtain ⟨hq, hforget⟩ := hx.forget_eq
    -- both seams end on a lift of the meridian
    have hfinite : ∀ {ε : ℝ} {R : {R : ℝ // 0 < R}} {a : G} {Mb H : SL(2, ℝ)},
        IsMatrixOf u a Mb → H = g⁻¹ * (Mb * MA⁻¹ * Mb⁻¹) * g → (ε = 1 ∨ ε = -1) →
        IsFootOf H ε R →
        IsSeamFoot ι (fun w => p (Φ.symm (g • w))) (geodesicUnion (p ∘ Φ.symm) fun _ : Unit => g)
          ε R →
        IsSeamFoot (id : Surface.puncturedTorus → _) (fun w => p (Φ.symm (g • w)))
          (⋃ _ : Unit, range Γ) ε R := by
      intro ε R a Mb H hb hH hε hfoot hseam
      rw [hunion] at hseam
      obtain ⟨s, r, hs, e⟩ := exists_hit_of_isFootOf (H := H) (M := g⁻¹ * Mb * g) (u := -t)
        (neg_ne_zero.2 ht.ne') (fun w => by
          have hA' : MA⁻¹ • g • w = g • dil (-t) • w := by
            rw [inv_smul_eq_iff, hg, ← mul_smul (dil t), ← dil_add, add_neg_cancel, dil_zero,
              one_smul]
          simp only [hH, mul_smul, smul_inv_smul, inv_smul_smul, hA']) hε hfoot
      rcases hseam with ⟨-, hfree, -⟩ | h
      · refine absurd ?_ (hfree s hs)
        simp only [e, mem_iUnion, hrange, mem_range, exists_const]
        refine ⟨r, ?_⟩
        rw [mul_smul, mul_smul, smul_inv_smul]
        exact (hΔ.apply_smul (hin' hb) (g • radialPoint r 0)).symm
      · exact Or.inr h
    have hseamR' := hfinite hMB.inv (by rw [inv_inv]) (Or.inl rfl) hfR hseamR
    have hseamL' := hfinite hMB rfl (Or.inr rfl) hfL hseamL
    have haxis : IsDeckOfLoop (fun w => p (Φ.symm (g • w))) (c ()) (g⁻¹ • Φ (l 0)) (dil t) := by
      refine ⟨fun z' => ?_, ⟨fun s => g⁻¹ • Φ (l s), (continuous_const_smul _).comp m.continuous⟩,
        rfl, ?_, fun s => ?_⟩
      · show (p ∘ Φ.symm) (g • dil t • z') = _
        rw [← hg, hΔ.apply_smul (hin' hMA)]
        rfl
      · show g⁻¹ • Φ (l 1) = dil t • g⁻¹ • Φ (l 0)
        rw [inv_smul_eq_iff, ← hg, smul_inv_smul, ← hact hMA, hl1]
      · show (p ∘ Φ.symm) (g • g⁻¹ • Φ (l s)) = _
        simp [hl]
    have hvalue : torusTwist lam =
        Real.log (footHeight (g⁻¹ * (MB * MA⁻¹ * MB⁻¹) * g)) -
          Real.log (footHeight (g⁻¹ * (MB⁻¹ * MA⁻¹ * MB) * g)) := by
      rw [htwist]
      congr 1
      funext e
      fin_cases e <;> rfl
    rw [hunion] at hseamR hseamL
    refine ⟨_, hq, hforget.symm, hx.preservesFaceOrder hu hπ hL id fun f z => rfl,
      ⟨fun _ => Γ, fun _ => ⟨hΓc, g, 2 * t, mul_pos two_pos ht, hΓ⟩, g, g⁻¹ • Φ (l 0),
        fun r => by rw [hrange]; exact ⟨r, rfl⟩,
        ⟨dil t, 2 * t, mul_pos two_pos ht, haxis, fun z' => dil_smul_coe t z'⟩, _, _, _, _,
        hdeck ((hMB.inv.mul hMA.inv).mul hMB) hmR hmR0 hmR1, hfR,
        hdeck ((hMB.mul hMA.inv).mul hMB.inv) hmL hmL0 hmL1, hfL, hseamR, hseamL, hvalue⟩,
      fun _ => Γ, fun _ => ⟨hΓc, g, 2 * t, mul_pos two_pos ht, hΓ⟩, g, g⁻¹ • Φ (l 0),
        fun r => by rw [hrange]; exact ⟨r, rfl⟩,
        ⟨dil t, 2 * t, mul_pos two_pos ht, haxis, fun z' => dil_smul_coe t z'⟩, _, _, _, _,
        hdeck ((hMB.inv.mul hMA.inv).mul hMB) hmR hmR0 hmR1, hfR,
        hdeck ((hMB.mul hMA.inv).mul hMB.inv) hmL hmL0 hmL1, hfL, hseamR', hseamL', hvalue⟩
  -- the coordinate
  let base : FiniteAreaSpace Surface.puncturedTorus → DecoratedSpace ι := fun x =>
    ⟨x, fun _ => ⟨1, one_pos⟩⟩
  have hd := fun x => (key (base x)).2
  obtain ⟨τ, hτ⟩ := Teichmuller.FurtherTheory.exists_twistLength_eq hS fun x =>
    let ⟨p', hp', he, _, hmem, _⟩ := hd x; ⟨p', hp', he, hmem⟩
  refine ⟨aR, aL, τ, Teichmuller.FurtherTheory.IsOrientedTwistFunction.of_mem hS hc
    (isSeamSystem_foldedSeams hmer) haR haL fun x => ?_, fun z => ?_⟩
  · obtain ⟨p', hp', he, ho, hmem, -⟩ := hd x
    exact ⟨p', hp', he, ho, hτ ▸ hmem⟩
  · have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [hscale, (torus_smul h2 _).1, (torus_smul h2 _).2, hτ]
    obtain ⟨hlen, p', hp', he, -, hmem, hclosed⟩ := key z
    obtain ⟨-, p'', hp'', he', -, hmem', -⟩ := key (base z.forget)
    have heq := Teichmuller.FurtherTheory.auxiliaryTwists_eq hS (he'.trans he.symm) hmem' hmem
    exact ⟨hlen, heq, p', hp', he, Eq.subst (motive := (· ∈ _)) heq.symm hclosed⟩

end FurtherTheory

end
