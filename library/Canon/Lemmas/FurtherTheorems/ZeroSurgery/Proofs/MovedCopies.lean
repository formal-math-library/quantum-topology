/-
Copies of the positive part moved to given places of the bands.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.BandCopies
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Copies of `R₊` moved along the bands

A sheet is turned near the edge when every stage of the turn is transversal there.  Over a straight
band this moves the copies of `R₊` of a sheet from one place of the bands to any other: the climb is
first made strictly rising and then given the wanted form.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isMovedSheet_turn`: a turn near the edge.
* `FurtherTheorems.ZeroSurgery.exists_movedCopies`: copies beside the sutures at given places.
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured unitInterval
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N}

/-- Values on the circle that move over a set turn by continuous angles, on a part by given ones. -/
theorem exists_angle_of_homotopy {X : Type*} [TopologicalSpace X] {S E : Set X} {Φ : ℝ → X → ℂ}
    (hΦ : Continuous fun p : ℝ × X => Φ p.1 p.2) (hn : ∀ u ∈ I, ∀ x ∈ S, ‖Φ u x‖ = 1) (hE : E ⊆ S)
    {D : ℝ × X → ℝ} (hD : Continuous D) (hD0 : ∀ x, D (0, x) = 0)
    (he : ∀ u, ∀ x ∈ E, Φ u x = Φ 0 x * (Circle.exp (D (u, x)) : ℂ)) :
    ∃ F : X → ℝ, ContinuousOn F S ∧
      (∀ x ∈ S, Φ 1 x = Φ 0 x * (Circle.exp (F x) : ℂ)) ∧ ∀ x ∈ E, F x = D (1, x) := by
  classical
  have h0 : ∀ x : S, ‖Φ 0 x‖ = 1 := fun x => hn 0 ⟨le_rfl, zero_le_one⟩ x x.2
  have hc : ∀ x : S, Φ 0 x * (starRingEnd ℂ) (Φ 0 x) = 1 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h0]
    simp
  let H : C(I × S, Circle) :=
    ⟨fun p => ⟨Φ p.1 p.2 * (starRingEnd ℂ) (Φ 0 p.2), mem_sphere_zero_iff_norm.2 <| by
      rw [norm_mul, RCLike.norm_conj, hn p.1 p.1.2 p.2 p.2.2, h0, one_mul]⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have hH0 : ∀ x : S, H (0, x) = Circle.exp ((ContinuousMap.const S (0 : ℝ)) x) :=
    fun x => Subtype.ext ((hc x).trans (by simp))
  set G := Circle.isCoveringMap_exp.liftHomotopy H (.const S 0) hH0
  have hG : ∀ p, Circle.exp (G p) = H p := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts ..)
  obtain ⟨F, hF⟩ : ∃ F : X → ℝ, ∀ x : S, F x = G (1, x) :=
    ⟨extend Subtype.val (fun x => G (1, x)) 0, Subtype.val_injective.extend_apply _ _⟩
  refine ⟨F, continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (show Continuous fun x => G (1, x) by fun_prop).congr fun x => (hF x).symm
  · rw [hF ⟨x, hx⟩, hG]
    change _ = Φ 0 x * (Φ 1 x * (starRingEnd ℂ) (Φ 0 x))
    rw [mul_left_comm, hc ⟨x, hx⟩, mul_one]
  · have hx' : x ∈ S := hE hx
    have h1 := (Circle.isCoveringMap_exp.eq_liftPath_iff (γ := H.comp
      ((ContinuousMap.id I).prodMk (.const I ⟨x, hx'⟩))) (e := 0) (hH0 _)
      (Γ := fun u => D (u, x))).2 ⟨by fun_prop, funext fun u => Subtype.ext ?_, hD0 x⟩
    · exact (hF ⟨x, hx'⟩).trans (congrFun h1 1).symm
    · change (Circle.exp (D (u, x)) : ℂ) = Φ u x * (starRingEnd ℂ) (Φ 0 x)
      rw [he u x hx, mul_right_comm, hc ⟨x, hx'⟩, one_mul]

/-- Along a path of sheets the values turn by continuous angles, on the edge by given ones. -/
theorem exists_angle_of_isSheetPath {Φ : ℝ → N → ℂ} (hΦ : P.IsSheetPath Φ) {D : ℝ × N → ℝ}
    (hD : Continuous D) (hD0 : ∀ x, D (0, x) = 0)
    (he : ∀ u, ∀ x ∈ P.edge, Φ u x = Φ 0 x * (Circle.exp (D (u, x)) : ℂ)) :
    ∃ F : N → ℝ, ContinuousOn F P.side ∧
      (∀ x ∈ P.side, Φ 1 x = Φ 0 x * (Circle.exp (F x) : ℂ)) ∧ ∀ x ∈ P.edge, F x = D (1, x) :=
  exists_angle_of_homotopy hΦ.contMDiff.continuous (fun u hu => (hΦ.isSheet u hu).norm_eq_one)
    (fun _ hx => hx.ge) hD hD0 he

variable {φ φ₀ : N → ℂ} {o : N → ℝ} {d δ : ℝ} {k : ℕ} {a b a' b' : ℝ → ℝ}

/-- **A turn near the edge.** If on the edge every stage of a turn of a sheet is transversal to edge
and sutures and off one at the filled sutures, then the sheet is moved to one that is turned there
by the last stage. -/
theorem exists_isMovedSheet_turn [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hφ : P.IsSheet φ) {D : ℝ × N → ℝ} (hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D)
    (hD0 : ∀ x, D (0, x) = 0)
    (hrim : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 →
      φ x * (Circle.exp (D (v, x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y * (Circle.exp (D (v, y)) : ℂ)).im)) x) ∧
      (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y * (Circle.exp (D (v, y)) : ℂ)).im)) x)))
    (hfilled : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.filled, φ x * (Circle.exp (D (v, x)) : ℂ) ≠ 1) :
    ∃ (φ' : N → ℂ) (F : N → ℝ), P.IsMovedSheet φ P φ' ∧ P.IsMovedSheet φ' P φ ∧
      ContinuousOn F P.side ∧ (∀ x ∈ P.side, φ' x = φ x * (Circle.exp (F x) : ℂ)) ∧
      ∀ x ∈ P.edge, F x = D (1, x) := by
  obtain ⟨Φ, hΦ, rfl, hΦe, -⟩ := hφ.exists_turned hD hD0 hrim hfilled isOpen_univ (subset_univ _)
  obtain ⟨F, hF, hΦF, hFe⟩ := exists_angle_of_isSheetPath hΦ hD.continuous hD0 hΦe
  refine ⟨Φ 1, F, .of_path (.refl P) hΦ hF fun x hx => ?_, ?_, hF, hΦF, hFe⟩
  · rw [hΦF x hx, Circle.coe_exp]
  · have h1 := Piece.IsMovedSheet.of_path (.refl P) hΦ.reverse hF.neg fun x hx => by
      simp [hΦF x hx, Circle.coe_exp, mul_assoc, ← Complex.exp_add]
    simpa using h1

/-- A smooth map turned by a smooth angle has a smooth imaginary part. -/
private theorem contMDiff_im_turn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {α : N → ℝ}
    (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ α) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y * (Circle.exp (α y) : ℂ)).im := by
  have hF : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1 * Complex.exp (p.2 * Complex.I)).im :=
    Complex.imCLM.contDiff.comp (contDiff_fst.mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
  exact (hF.contMDiff.comp (hφ.prodMk_space hα)).congr fun y => by simp [Circle.coe_exp]

/-- A sheet turned by a function of the suture function that is zero on the sutures stays
transversal to them. -/
private theorem surjective_sutures (hφ : P.IsSheet φ) {x : N} (hx : P.height x = 0)
    (hs : P.sign x = 0) (h1 : φ x = 1) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : w 0 = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y,
      (φ y * (Circle.exp (w (P.sign y)) : ℂ)).im)) x) := by
  set K : N → ℝ × ℝ × ℂ := fun y => (P.height y, P.sign y, φ y)
  have hK : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℂ) K x :=
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
      hφ.contMDiff)).mdifferentiableAt (by simp)
  have hKx : K x = (0, 0, 1) := by simp [K, hx, hs, h1]
  -- the last coordinate after the turn
  set Φ : ℝ × ℂ → ℝ := fun p => (p.2 * (Circle.exp (w p.1) : ℂ)).im
  have hΦ : HasFDerivAt Φ (Complex.imCLM.comp (.snd ℝ ℝ ℂ) + deriv w 0 • .fst ℝ ℝ ℂ) (0, 1) := by
    have hE : HasDerivAt (fun s => (Circle.exp (w s) : ℂ)) ((deriv w 0 : ℝ) * Complex.I) 0 := by
      have := (((hw.differentiable (by simp) 0).hasDerivAt.ofReal_comp).mul_const Complex.I).cexp
      simpa [Circle.coe_exp, hw0] using this
    have he := HasFDerivAt.comp ((0, 1) : ℝ × ℂ) (f := Prod.fst) hE.hasFDerivAt
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt)
    exact (Complex.imCLM.hasFDerivAt.comp ((0, 1) : ℝ × ℂ) (hasFDerivAt_snd.mul he)).congr_fderiv
      (ContinuousLinearMap.ext fun p => by simp [hw0, add_comm, mul_comm])
  have hΨ := hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).prodMk
    (hΦ.comp (f := Prod.snd) ((0, 0, 1) : ℝ × ℝ × ℂ) hasFDerivAt_snd))
  rw [← hKx] at hΨ
  set L : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ := .prodMap (.id ℝ ℝ) (.prodMap (.id ℝ ℝ) Complex.imCLM)
  have h := hφ.transverse_sutures x hx hs h1
  rw [show (fun y => (P.height y, P.sign y, (φ y).im)) = L ∘ K from rfl,
    (L.hasMFDerivAt.comp x hK.hasMFDerivAt).mfderiv] at h
  rintro ⟨a, b, c⟩
  obtain ⟨v, hv⟩ := h (a, b, c - deriv w 0 * b)
  refine ⟨v, (DFunLike.congr_fun (hΨ.hasMFDerivAt.comp x hK.hasMFDerivAt).mfderiv v).trans ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ × ℝ × ℂ, z = mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℂ) K x v := ⟨_, rfl⟩
  have h2 : (z.1, z.2.1, z.2.2.im) = (a, b, c - deriv w 0 * b) := hz ▸ hv
  have h3 : (z.1, z.2.1, z.2.2.im + deriv w 0 * z.2.1) = (a, b, c) := by
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, h2.2.1, by rw [h2.2.2, h2.2.1]; ring⟩
  subst hz
  exact h3

/-- For each side `c` of the sutures a function of the suture function that climbs from zero to `k`
in the band. -/
private structure IsClimb (d : ℝ) (k : ℕ) (q : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry q)
  eq_zero : ∀ c t, t ≤ -d → q c t = 0
  eq_natCast : ∀ c t, d ≤ t → q c t = k
  middle : ∀ c, q c 0 = c * k

/-- Two profiles make a climb. -/
private theorem isClimb (hd : 0 < d) (ha : IsProfile d k a) (hb : IsProfile d k b) :
    IsClimb d k fun c t => (1 - c) * a t + c * b (t + d) where
  contDiff := ((contDiff_const.sub contDiff_fst).mul (ha.contDiff.comp contDiff_snd)).add
    (contDiff_fst.mul (hb.contDiff.comp (contDiff_snd.add contDiff_const)))
  eq_zero c t ht := by rw [ha.eq_zero t (by linarith), hb.eq_zero _ (by linarith)]; ring
  eq_natCast c t ht := by rw [ha.eq_natCast t ht, hb.eq_natCast _ (by linarith)]; ring
  middle c := by rw [ha.eq_zero 0 le_rfl, hb.eq_natCast _ (zero_add d).ge]; ring

/-- Every mixture of the two functions, except for the first, has slope zero only at whole
numbers. -/
private def RisesTo (a a' : ℝ → ℝ) : Prop :=
  ∀ v ∈ Ioc (0 : ℝ) 1, ∀ t, deriv (fun s => (1 - v) * a s + v * a' s) t = 0 →
    ∃ m : ℤ, (1 - v) * a t + v * a' t = m

/-- Over a straight band the climb of a sheet is changed along a path of climbs that have slope
zero only at whole numbers. -/
private theorem exists_movedClimb [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (h₀ : P.IsSheet φ₀) (hs : P.IsStraight φ₀ δ) (ho : P.IsSideChoice δ o) (hd : d ∈ Ioo 0 δ)
    (ha : IsProfile d k a) (hb : IsProfile d k b) (ha' : IsProfile d k a')
    (hb' : IsProfile d k b') (haa : RisesTo a a') (hbb : RisesTo b b')
    (hφ : P.IsSheet φ) {u : N → ℝ} (hu : ContinuousOn u P.side)
    (hφu : ∀ x ∈ P.side, φ x = φ₀ x * (Circle.exp (2 * π * u x) : ℂ))
    (hue : ∀ x ∈ P.edge, u x = (1 - o x) * a (P.sign x) + o x * b (P.sign x + d)) :
    ∃ (φ' : N → ℂ) (u' : N → ℝ), P.IsMovedSheet φ P φ' ∧ P.IsMovedSheet φ' P φ ∧
      ContinuousOn u' P.side ∧ (∀ x ∈ P.side, φ' x = φ₀ x * (Circle.exp (2 * π * u' x) : ℂ)) ∧
      ∀ x ∈ P.edge, u' x = (1 - o x) * a' (P.sign x) + o x * b' (P.sign x + d) := by
  set q₀ : ℝ → ℝ → ℝ := fun c t => (1 - c) * a t + c * b (t + d)
  set q₁ : ℝ → ℝ → ℝ := fun c t => (1 - c) * a' t + c * b' (t + d)
  have hq₀ : IsClimb d k q₀ := isClimb hd.1 ha hb
  have hq₁ : IsClimb d k q₁ := isClimb hd.1 ha' hb'
  have hslope : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ c, c = 0 ∨ c = 1 → ∀ t,
      deriv (fun s => (1 - v) * q₀ c s + v * q₁ c s) t = 0 →
        ∃ m : ℤ, (1 - v) * q₀ c t + v * q₁ c t = m := by
    rintro v hv c (rfl | rfl) t h
    · simpa [q₀, q₁] using haa v hv t (by simpa [q₀, q₁] using h)
    · simpa [q₀, q₁] using hbb v hv (t + d) (by
        rw [← deriv_comp_add_const]
        simpa [q₀, q₁] using h)
  have hos : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (o y, P.sign y) :=
    ho.contMDiff.prodMk_space P.contMDiff_sign
  set W : N → ℝ := fun y => q₁ (o y) (P.sign y) - q₀ (o y) (P.sign y)
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W :=
    (hq₁.contDiff.contMDiff.comp hos).sub (hq₀.contDiff.contMDiff.comp hos)
  set D : ℝ × N → ℝ := fun p => 2 * π * (p.1 * W p.2)
  have hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D :=
    contMDiff_const.mul (contMDiff_fst.mul (hW.comp contMDiff_snd))
  have hD0 : ∀ x, D (0, x) = 0 := fun x => by simp [D]
  have hrim : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 →
      φ x * (Circle.exp (D (v, x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y * (Circle.exp (D (v, y)) : ℂ)).im)) x) ∧
      (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y * (Circle.exp (D (v, y)) : ℂ)).im)) x)) := by
    intro v hv x hx h1
    rcases lt_or_ge d |P.sign x| with hdx | hdx
    · -- off the band nothing changes
      have hev : ∀ᶠ y in 𝓝 x, D (v, y) = 0 := by
        filter_upwards [P.continuous_sign.abs.continuousAt.eventually (lt_mem_nhds hdx)] with y hy
        have h2 : q₁ (o y) (P.sign y) = q₀ (o y) (P.sign y) := by
          rcases lt_abs.1 hy with h | h
          · rw [hq₀.eq_natCast _ _ h.le, hq₁.eq_natCast _ _ h.le]
          · rw [hq₀.eq_zero _ _ (by linarith), hq₁.eq_zero _ _ (by linarith)]
        simp [D, W, h2]
      have hev' : (fun y => (φ y * (Circle.exp (D (v, y)) : ℂ)).im) =ᶠ[𝓝 x] fun y => (φ y).im := by
        filter_upwards [hev] with y hy
        simp [hy]
      rw [hev.self_of_nhds, Circle.exp_zero, Circle.coe_one, mul_one] at h1
      refine ⟨?_, fun h => ?_⟩
      · rw [(EventuallyEq.rfl.prodMk hev').mfderiv_eq]
        exact hφ.transverse x hx h1
      · exact absurd (h ▸ hdx) (by simp [hd.1.le])
    -- near the point the side does not change
    obtain ⟨c, hc, hoc⟩ : ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ᶠ y in 𝓝 x, o y = c :=
      (ho.eventually_eq x hx (hdx.trans hd.2.le)).elim (fun h => ⟨0, .inl rfl, h⟩)
        fun h => ⟨1, .inr rfl, h⟩
    have hocx := hoc.self_of_nhds
    refine ⟨?_, fun hsx => ?_⟩
    · rcases hv.1.eq_or_lt with rfl | hv0
      · rw [show (fun y => (P.height y, (φ y * (Circle.exp (D (0, y)) : ℂ)).im)) =
          fun y => (P.height y, (φ y).im) from funext fun y => by simp [hD0]]
        exact hφ.transverse x hx (by simpa [hD0] using h1)
      set Q : ℝ → ℝ := fun t => (1 - v) * q₀ c t + v * q₁ c t
      have hQ : ContDiff ℝ ∞ Q :=
        (contDiff_const.mul (hq₀.contDiff.comp (contDiff_const.prodMk contDiff_id))).add
          (contDiff_const.mul (hq₁.contDiff.comp (contDiff_const.prodMk contDiff_id)))
      have he : ∀ y ∈ P.edge, o y = c → φ y * (Circle.exp (D (v, y)) : ℂ) =
          φ₀ y * (Circle.exp (2 * π * Q (P.sign y)) : ℂ) := fun y hy hoy => by
        rw [hφu y hy.ge, show u y = q₀ (o y) (P.sign y) from hue y hy, mul_assoc,
          ← Circle.coe_mul, ← Circle.exp_add]
        simp only [D, W, Q, hoy]
        ring_nf
      refine (Piece.surjective_mfderiv_congr_edge hx ?_ ?_ ?_).2 (h₀.surjective_mfderiv_climb hs hx
        (hdx.trans_lt hd.2) hQ (fun h0 => ?_) ((he x hx hocx).symm.trans h1))
      · exact (contMDiff_im_turn hφ.contMDiff
          (hD.comp (contMDiff_const.prodMk contMDiff_id))).mdifferentiableAt (by simp)
      · exact (contMDiff_im_turn h₀.contMDiff (contMDiff_const.mul
          (hQ.contMDiff.comp P.contMDiff_sign))).mdifferentiableAt (by simp)
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hoc] with y hy hoy
        rw [he y hy hoy]
      · obtain ⟨m, hm⟩ := hslope v ⟨hv0, hv.2⟩ c hc _ h0
        rw [show Q (P.sign x) = m from hm, Circle.exp_two_pi_mul_int]
    · set w : ℝ → ℝ := fun t => 2 * π * (v * (q₁ c t - q₀ c t))
      have hw : ContDiff ℝ ∞ w := contDiff_const.mul (contDiff_const.mul
        ((hq₁.contDiff.comp (contDiff_const.prodMk contDiff_id)).sub
          (hq₀.contDiff.comp (contDiff_const.prodMk contDiff_id))))
      have hw0 : w 0 = 0 := by simp [w, hq₀.middle, hq₁.middle]
      have hev : (fun y => (P.height y, P.sign y, (φ y * (Circle.exp (D (v, y)) : ℂ)).im)) =ᶠ[𝓝 x]
          fun y => (P.height y, P.sign y, (φ y * (Circle.exp (w (P.sign y)) : ℂ)).im) := by
        filter_upwards [hoc] with y hy
        simp only [D, W, w, hy]
      rw [hev.mfderiv_eq]
      refine surjective_sutures hφ hx hsx ?_ hw hw0
      have h2 : D (v, x) = w (P.sign x) := by simp only [D, W, w, hocx]
      rwa [h2, hsx, hw0, Circle.exp_zero, Circle.coe_one, mul_one] at h1
  obtain ⟨φ', F, h1, h2, hF, hφF, hFe⟩ := exists_isMovedSheet_turn hφ hD hD0 hrim fun v _ x hx => by
    have h1 : P.sign x = 0 := (P.filled_subset hx).2
    simpa [D, W, h1, hq₀.middle, hq₁.middle] using hφ.ne_one_of_filled x hx
  refine ⟨φ', fun x => u x + F x / (2 * π), h1, h2, hu.add (hF.div_const _), fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [hφF x hx, hφu x hx, mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_add,
      Circle.coe_mul, mul_assoc]
  · change u x + F x / (2 * π) = q₁ (o x) (P.sign x)
    rw [show u x = q₀ (o x) (P.sign x) from hue x hx, hFe x hx]
    simp only [D, W]
    rw [one_mul, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    ring

/-- A full step of positive weight makes a profile strictly rising. -/
private theorem exists_int_of_deriv_eq_zero (hd : 0 < d) (ha : IsProfile d k a) {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hxy : x + y = 1)
    (h : deriv (fun s => x * a s + y * (k * Real.smoothTransition (s / d))) t = 0) :
    ∃ m : ℤ, x * a t + y * (k * Real.smoothTransition (t / d)) = m := by
  have hσ : IsProfile d k fun t => k * Real.smoothTransition (t / d) := by
    simpa using isProfile_step le_rfl hd (zero_add d).le k
  rcases le_or_gt t 0 with ht | ht
  · exact ⟨0, by rw [ha.eq_zero t ht, hσ.eq_zero t ht]; simp⟩
  rcases le_or_gt d t with ht' | ht'
  · exact ⟨k, by rw [ha.eq_natCast t ht', hσ.eq_natCast t ht', ← add_mul, hxy]; simp⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · exact ⟨0, by simpa using Or.inr (by simpa using ha.mem_Icc t)⟩
  have h1 : HasDerivAt (fun s => Real.smoothTransition (s / d))
      (deriv Real.smoothTransition (t / d) * (1 / d)) t :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const d)
  have h2 := ((ha.contDiff.differentiable (by simp) t).hasDerivAt.const_mul x).fun_add
    ((h1.const_mul (k : ℝ)).const_mul y)
  refine absurd h (ne_of_gt ?_)
  rw [h2.deriv]
  have h3 : 0 < deriv Real.smoothTransition (t / d) :=
    deriv_smoothTransition_pos (div_pos ht hd) ((div_lt_one hd).2 ht')
  have h4 : 0 ≤ deriv a t := ha.monotone.deriv_nonneg
  have h5 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  positivity

/-- **Copies of `R₊` at given places.** Over a straight band a sheet with copies of `R₊` on given
sides of the sutures is moved to one whose copies are beside the sutures. -/
theorem exists_movedCopies [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {δ' ρ : ℝ}
    (h₀ : P.IsSheet φ₀) (hs : P.IsStraight φ₀ δ) (ho : P.IsSideChoice δ o) (hφ : P.IsSheet φ)
    (hsh : P.IsShifted φ₀ δ' o k φ) (hδ' : δ' ∈ Ioo 0 δ) (hρ : 0 < ρ) (hρδ : ρ / 8 < δ) :
    ∃ (φ' : N → ℂ) (u : N → ℝ), P.IsMovedSheet φ P φ' ∧ P.IsMovedSheet φ' P φ ∧
      ContinuousOn u P.side ∧ (∀ x ∈ P.side, φ' x = φ₀ x * (Circle.exp (2 * π * u x) : ℂ)) ∧
      ∀ x ∈ P.edge, u x = k * bandClimb ρ (o x) (P.sign x) := by
  obtain ⟨a, b, u, ha, hb, hu, hφu, hue⟩ := hsh
  obtain ⟨d, hd, hdδ⟩ := exists_between (max_lt hδ'.2 hρδ)
  rw [max_lt_iff] at hd
  have hd0 : 0 < d := hδ'.1.trans hd.1
  -- the given climb, the full steps and the wanted climb
  have ha' : IsProfile d k a :=
    ⟨ha.contDiff, ha.monotone, ha.eq_zero, fun t ht => ha.eq_natCast t (hd.1.le.trans ht)⟩
  have hb' : IsProfile d k fun t => b (t - d + δ') :=
    ⟨hb.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const),
      hb.monotone.comp fun s t hst => by gcongr, fun t ht => hb.eq_zero _ (by linarith [hd.1]),
      fun t ht => hb.eq_natCast _ (by linarith)⟩
  have hσ : IsProfile d k fun t => k * Real.smoothTransition (t / d) := by
    simpa using isProfile_step le_rfl hd0 (zero_add d).le k
  obtain ⟨a₁, b₁, ha₁, hb₁, hab⟩ := exists_isProfile_bandClimb hρ hd.2.le k
  have hto : ∀ {a : ℝ → ℝ}, IsProfile d k a →
      RisesTo a fun t => k * Real.smoothTransition (t / d) := fun ha v hv t h =>
    exists_int_of_deriv_eq_zero hd0 ha (sub_nonneg.2 hv.2) hv.1 (by ring) h
  have hfrom : ∀ {a : ℝ → ℝ}, IsProfile d k a → (∀ t, deriv a t = 0 → ∃ m : ℤ, a t = m) →
      RisesTo (fun t => k * Real.smoothTransition (t / d)) a := fun ha h1 v hv t h => by
    rcases hv.2.eq_or_lt with rfl | hv1
    · simpa using h1 t (by simpa using h)
    · simp only [add_comm ((1 - v) * _)] at h ⊢
      exact exists_int_of_deriv_eq_zero hd0 ha hv.1.le (sub_pos.2 hv1) (by ring) h
  have hclimb : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ t, deriv (fun s => k * bandClimb ρ c s) t = 0 →
      ∃ m : ℤ, k * bandClimb ρ c t = m := fun c hc t h => by
    rw [deriv_const_mul_field, mul_eq_zero] at h
    rcases h with h | h
    · exact ⟨0, by simp [h]⟩
    · exact (bandClimb_of_deriv_eq_zero hρ hc h).elim (fun h => ⟨0, by simp [h]⟩)
        fun h => ⟨k, by simp [h]⟩
  have ha₁' : a₁ = fun s => k * bandClimb ρ 0 s := funext fun s => by simp [hab]
  have hb₁' : b₁ = fun s => k * bandClimb ρ 1 (s - d) := funext fun s => by simp [hab]
  have hslope : ∀ t, deriv b₁ t = 0 → ∃ m : ℤ, b₁ t = m := fun t h => by
    rw [hb₁'] at h ⊢
    exact hclimb 1 (.inr rfl) _
      ((deriv_comp_sub_const (fun s => k * bandClimb ρ 1 s) d t).symm.trans h)
  obtain ⟨φ₁, u₁, m₁, m₁', hu₁, hφ₁, hue₁⟩ := exists_movedClimb h₀ hs ho ⟨hd0, hdδ⟩ ha' hb' hσ hσ
    (hto ha') (hto hb') hφ hu hφu fun x hx => by rw [hue x hx, add_sub_cancel_right]
  obtain ⟨φ₂, u₂, m₂, m₂', hu₂, hφ₂, hue₂⟩ := exists_movedClimb h₀ hs ho ⟨hd0, hdδ⟩ hσ hσ ha₁ hb₁
    (hfrom ha₁ (ha₁' ▸ hclimb 0 (.inl rfl))) (hfrom hb₁ hslope) m₁.isSheet hu₁ hφ₁ hue₁
  exact ⟨φ₂, u₂, m₁.trans m₂, m₂'.trans m₁', hu₂, hφ₂, fun x hx => by rw [hue₂ x hx, hab]⟩

end FurtherTheorems.ZeroSurgery
