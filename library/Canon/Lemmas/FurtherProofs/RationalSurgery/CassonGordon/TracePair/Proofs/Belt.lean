/-
A zero surgery with its map to the circle and the belt about the new core.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.CassonGordon.TracePair.Radial
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.CircleMap
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.SurgeryCoordinates
import Canon.Lemmas.Torus.Automorphism

/-!
# Belts

A belt of a 3-manifold with a map to the circle is an embedded plane times circle on which the
map is the circle coordinate.  The zero surgery of a knot of the 3-sphere has one, and the
complement of the knot is the complement of the closed unit part of the belt, by a map which is
`ρ - ρ⁻¹ = m` between the radii near the knot.

## Main definitions and results

* `Knot.CassonGordon.Belt`, `Knot.CassonGordon.Belt.exterior`.
* `Knot.CassonGordon.exists_belt`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open _root_.Knot.CassonGordon
open FurtherProofs.RationalSurgery

/-- A map to the circle and an embedded plane times circle on which it is the circle
coordinate. -/
structure Belt (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] where
  /-- The map to the circle. -/
  angle : C(N, Circle)
  /-- The embedded plane times circle. -/
  map : ℂ × Circle → N
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding map
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ map
  /-- The map to the circle is its circle coordinate. -/
  angle_map : ∀ x, angle (map x) = x.2

namespace Belt

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (β : Belt N)

/-- The complement of the closed unit part of a belt. -/
def exterior : TopologicalSpace.Opens N :=
  ⟨(β.map '' (closedBall 0 1 ×ˢ univ))ᶜ,
    (((isCompact_closedBall 0 1).prod isCompact_univ).image
      β.isOpenEmbedding.continuous).isClosed.isOpen_compl⟩

/-- The points of the belt in the exterior. -/
theorem map_mem_exterior_iff (x : ℂ × Circle) : β.map x ∈ β.exterior ↔ 1 < ‖x.1‖ := by
  show β.map x ∉ β.map '' (closedBall 0 1 ×ˢ univ) ↔ _
  rw [β.isOpenEmbedding.injective.mem_set_image]
  simp

/-- A point outside the exterior is a point of the closed unit part. -/
theorem exists_eq_of_notMem {y : N} (hy : y ∉ β.exterior) :
    ∃ x : ℂ × Circle, ‖x.1‖ ≤ 1 ∧ β.map x = y := by
  obtain ⟨x, ⟨hx, -⟩, hxy⟩ : y ∈ β.map '' (closedBall 0 1 ×ˢ univ) := not_notMem.1 hy
  exact ⟨x, mem_closedBall_zero_iff.1 hx, hxy⟩

end Belt

/-- The change `(w, u) ↦ (w u ^ s, u⁻¹)` of the plane times the circle is a diffeomorphism. -/
def twistDiffeomorph (s : ℤ) :
    (ℂ × Circle) ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡 1), 𝓘(ℝ, ℂ).prod (𝓡 1)⟯ (ℂ × Circle) where
  toFun x := (x.1 * ((x.2 ^ s : Circle) : ℂ), x.2⁻¹)
  invFun x := (x.1 * ((x.2 ^ s : Circle) : ℂ), x.2⁻¹)
  left_inv x := Prod.ext (by
    show x.1 * ((x.2 ^ s : Circle) : ℂ) * ((x.2⁻¹ ^ s : Circle) : ℂ) = x.1
    rw [mul_assoc, ← Circle.coe_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Circle.coe_one,
      mul_one]) (inv_inv _)
  right_inv x := Prod.ext (by
    show x.1 * ((x.2 ^ s : Circle) : ℂ) * ((x.2⁻¹ ^ s : Circle) : ℂ) = x.1
    rw [mul_assoc, ← Circle.coe_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Circle.coe_one,
      mul_one]) (inv_inv _)
  contMDiff_toFun := by
    refine ContMDiff.prodMk ?_ contMDiff_snd.inv
    exact (ContDiff.contMDiff (f := fun x : ℂ × ℂ => x.1 * x.2)
      (contDiff_fst.mul contDiff_snd)).comp (contMDiff_fst.prodMk_space
        (Manifold.contMDiff_circle_coe.comp ((Torus.contMDiff_circle_zpow s).comp contMDiff_snd)))
  contMDiff_invFun := by
    refine ContMDiff.prodMk ?_ contMDiff_snd.inv
    exact (ContDiff.contMDiff (f := fun x : ℂ × ℂ => x.1 * x.2)
      (contDiff_fst.mul contDiff_snd)).comp (contMDiff_fst.prodMk_space
        (Manifold.contMDiff_circle_coe.comp ((Torus.contMDiff_circle_zpow s).comp contMDiff_snd)))

/-- The value of the change. -/
@[simp]
theorem twistDiffeomorph_apply (s : ℤ) (x : ℂ × Circle) :
    twistDiffeomorph s x = (x.1 * ((x.2 ^ s : Circle) : ℂ), x.2⁻¹) := rfl

/-- **The belt of the zero surgery.** -/
theorem exists_belt {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hz : T.IsZeroFramed) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (β : Belt N.carrier)
      (Ψ : ↥K.complement → N.carrier), IsOpenEmbedding Ψ ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ ∧ range Ψ = (β.exterior : Set N.carrier) ∧
      ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → ∀ a u : Circle,
        Ψ ⟨discTube T 0 ((m : ℂ) * (u : ℂ), a), discTube_mem_complement T 0
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Circle.coe_ne_zero _)) _⟩ =
          β.map ((hyperbolicRadius m : ℂ) * (a : ℂ), u) := by
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    ({ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
       orientation := Manifold.sphereOrientation 3 } : BordismB.ClosedOrientedManifold 3)
    T ho (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  obtain ⟨e, H, r, s, hdet, he, hed, -, hH, hHd, hcore, hcov, hglue⟩ :=
    exists_surgeryCoordinates hN
  have hr : r = -1 := by linarith
  subst hr
  -- the new solid torus, with the meridian angle as circle coordinate
  let T₀ : ℂ × Circle → N.carrier := H ∘ twistDiffeomorph s
  have hT₀ : IsOpenEmbedding T₀ :=
    hH.comp (twistDiffeomorph s).toHomeomorph.isOpenEmbedding
  have hT₀d : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ T₀ := fun x =>
    ((twistDiffeomorph s).isLocalDiffeomorph x).comp _ _ (hHd _)
  have hT₀e : ∀ (m : ℝ) (hm : 0 < m) (a u : Circle), e ⟨discTube T 0 ((m : ℂ) * (u : ℂ), a),
      discTube_mem_complement T 0 (mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne')
        (Circle.coe_ne_zero _)) _⟩ = T₀ ((m : ℂ) * (a : ℂ), u) := fun m hm a u => by
    have h := hglue m hm u⁻¹ (a * u ^ s)
    refine Eq.trans (congrArg e (Subtype.ext (congrArg (discTube T 0) ?_))) (h.trans ?_)
    · refine Prod.ext ?_ ?_
      · simp
      · simp [mul_comm a]
    · show _ = H (twistDiffeomorph s ((m : ℂ) * (a : ℂ), u))
      simp [mul_assoc]
  have hT₀0 : ∀ u, T₀ (0, u) ∉ range e := fun u => by
    show H (twistDiffeomorph s (0, u)) ∉ range e
    simpa using hcore u⁻¹
  have hcov₀ : ∀ y, y ∈ range e ∨ ∃ u, T₀ (0, u) = y := fun y => by
    rcases hcov.ge (mem_univ y) with h | ⟨u, hu⟩
    · exact Or.inl h
    · exact Or.inr ⟨u⁻¹, by rw [← hu]; simp [T₀]⟩
  -- the belt
  obtain ⟨h, hhd, hhp, hh2, hh5⟩ := exists_shrinkRadius
  have hhm : StrictMono h := strictMono_of_deriv_pos hhp
  have hhpos : ∀ r, 0 < r → 0 < h r := fun r hr => by
    have := hhm hr
    rwa [hh2 0 zero_le_two] at this
  have hid : ∀ w : ℂ, ‖w‖ ≤ 2 → scaleRadius h w = w := fun w hw => scaleRadius_of_eq (hh2 _ hw)
  have hshd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (scaleRadius h) := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph 0)
        (Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) two_pos) fun v hv =>
          (hid v (mem_ball_zero_iff.1 hv).le).symm)
    · exact isLocalDiffeomorphAt_scaleRadius isOpen_univ hhd.contDiffOn hw (mem_univ _)
        (hhpos _ (norm_pos_iff.2 hw)) (hhp _)
  have hshi : Injective (scaleRadius h) := fun a b hab => by
    by_cases ha : a = 0
    · subst ha
      by_contra hb
      have := congrArg norm hab
      rw [norm_scaleRadius (Ne.symm hb) (hhpos _ (norm_pos_iff.2 (Ne.symm hb))).le] at this
      simp [scaleRadius] at this
      linarith [hhpos _ (norm_pos_iff.2 (Ne.symm hb))]
    by_cases hb : b = 0
    · subst hb
      have := congrArg norm hab
      rw [norm_scaleRadius ha (hhpos _ (norm_pos_iff.2 ha)).le] at this
      simp [scaleRadius] at this
      linarith [hhpos _ (norm_pos_iff.2 ha)]
    have hn := congrArg norm hab
    rw [norm_scaleRadius ha (hhpos _ (norm_pos_iff.2 ha)).le,
      norm_scaleRadius hb (hhpos _ (norm_pos_iff.2 hb)).le] at hn
    have hab' := hhm.injective hn
    simp only [scaleRadius, hab'] at hab
    exact smul_right_injective ℂ (div_pos (hhpos _ (norm_pos_iff.2 hb))
      (norm_pos_iff.2 hb)).ne' hab
  let B : ℂ × Circle → N.carrier := fun x => T₀ (scaleRadius h x.1, x.2)
  have hBd : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ B := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) N.carrier (g := T₀)
      ((hshd.prodMap (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph) x) (hT₀d _)
  have hB : IsOpenEmbedding B := hBd.isLocalHomeomorph.isOpenEmbedding_of_injective
    fun x y hxy => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hT₀.injective hxy)
      exact Prod.ext (hshi h1) h2
  -- the map to the circle
  obtain ⟨φ, hφ⟩ := exists_meridianAngle T ho hz
  let f₀ : N.carrier → Circle := extend e φ fun y => (invFun T₀ y).2
  have hfB : ∀ x, f₀ (B x) = x.2 := fun ⟨w, u⟩ => by
    show f₀ (T₀ (scaleRadius h w, u)) = u
    rcases eq_or_ne w 0 with rfl | hw
    · rw [show scaleRadius h 0 = 0 by simp [scaleRadius],
        show f₀ (T₀ (0, u)) = _ from extend_apply' _ _ _ (hT₀0 u),
        leftInverse_invFun hT₀.injective]
    · obtain ⟨a, ha⟩ : ∃ a : Circle, w = (‖w‖ : ℂ) * (a : ℂ) :=
        ⟨⟨w / ‖w‖, mem_sphere_zero_iff_norm.2 (by simp [hw])⟩, by
          show w = (‖w‖ : ℂ) * (w / ‖w‖)
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]⟩
      have hw0 := norm_pos_iff.2 hw
      rw [ha, scaleRadius_mul_coe h hw0, ← hT₀e _ (hhpos _ hw0),
        show f₀ (e _) = _ from he.injective.extend_apply _ _ _]
      apply Circle.coe_injective
      have hn : ‖(h ‖w‖ : ℂ) * (u : ℂ)‖ = h ‖w‖ := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hhpos _ hw0).le]
      refine (hφ (Complex.arg (a : ℂ)) _ (mul_ne_zero
        (Complex.ofReal_ne_zero.2 (hhpos _ hw0).ne') (Circle.coe_ne_zero u))
          (by rw [hn]; linarith [hh5 ‖w‖])).trans ?_
      rw [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hhpos _ hw0).ne')]
  have hf₀ : Continuous f₀ := continuous_iff_continuousAt.2 fun y => by
    rcases hcov₀ y with ⟨x, rfl⟩ | ⟨u, rfl⟩
    · refine he.continuousAt_iff.1 ?_
      rw [show f₀ ∘ e = φ from funext fun z => by
        simp only [f₀, comp_apply]
        exact he.injective.extend_apply φ _ z]
      exact φ.continuous.continuousAt
    · rw [show T₀ (0, u) = B (0, u) by simp [B, scaleRadius]]
      refine hB.continuousAt_iff.1 ?_
      rw [show f₀ ∘ B = Prod.snd from funext hfB]
      exact continuousAt_snd
  let β : Belt N.carrier := ⟨⟨f₀, hf₀⟩, B, hB, hBd, hfB⟩
  -- the radial map of the complement
  obtain ⟨f, L, hL, hfd, hfp, hf1, hfL⟩ := exists_blendRadius
  have hfmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hfd.continuous.continuousOn fun r hr =>
      hfp r (interior_subset hr)
  have hf0 : ∀ r, 0 < r → 1 < f r := fun r hr => by
    have := hfmono self_mem_Ici hr.le hr
    rwa [hf1 0 zero_le_one, hyperbolicRadius_zero] at this
  let τ := discTube T 0
  have hτ := isOpenEmbedding_discTube T 0
  let R : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    extend τ (fun x => τ (scaleRadius f x.1, x.2)) id
  have hRτ : ∀ x, R (τ x) = τ (scaleRadius f x.1, x.2) := hτ.injective.extend_apply _ _
  have hRo : ∀ y, y ∉ range τ → R y = y := fun y hy => extend_apply' _ _ _ hy
  have hne : ∀ {v : ℂ} {a : Circle}, τ (v, a) ∈ K.complement → v ≠ 0 := by
    rintro v a hm rfl
    refine (K.mem_complement _).1 hm 0 (Complex.arg a) ?_
    show K 0 (Complex.arg a) = T 0 (Complex.arg a, 0)
    rw [T.core]
  have hRC : ∀ y : ↥K.complement, R y ∈ K.complement := fun y => by
    by_cases hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range τ
    · obtain ⟨⟨v, a⟩, hva⟩ := hy
      have hv : v ≠ 0 := hne (a := a) (by rw [hva]; exact y.2)
      rw [← hva, hRτ]
      refine discTube_mem_complement T 0 ?_ _
      exact norm_pos_iff.1 (by
        rw [norm_scaleRadius hv (zero_le_one.trans (hf0 _ (norm_pos_iff.2 hv)).le)]
        linarith [hf0 _ (norm_pos_iff.2 hv)])
    · rw [hRo _ hy]
      exact y.2
  have hRd : ∀ y : ↥K.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ R y := fun y => by
    by_cases hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range τ
    · obtain ⟨⟨v, a⟩, hva⟩ := hy
      have hv : v ≠ 0 := hne (a := a) (by rw [hva]; exact y.2)
      rw [← hva]
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := τ)
        (isLocalDiffeomorph_discTube T 0 (v, a)) ?_ (Eventually.of_forall hRτ)
      exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (g := τ)
        ((isLocalDiffeomorphAt_scaleRadius isOpen_univ hfd.contDiffOn hv (mem_univ _)
          (zero_lt_one.trans (hf0 _ (norm_pos_iff.2 hv))) (hfp _ (norm_nonneg _))).prodMap
            ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph a))
        (isLocalDiffeomorph_discTube T 0 _)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph (y : sphere (0 : EuclideanSpace ℝ
          (Fin 4)) 1)) ?_
      have hC : IsClosed (τ '' (closedBall 0 L ×ˢ univ)) :=
        (((isCompact_closedBall 0 L).prod isCompact_univ).image hτ.continuous).isClosed
      filter_upwards [hC.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
      by_cases hz' : z ∈ range τ
      · obtain ⟨⟨v, a⟩, rfl⟩ := hz'
        have hv : L < ‖v‖ := not_le.1 fun h =>
          hz ⟨(v, a), ⟨mem_closedBall_zero_iff.2 h, mem_univ _⟩, rfl⟩
        show τ (v, a) = R (τ (v, a))
        rw [hRτ, scaleRadius_of_eq (hfL _ hv.le)]
      · exact (hRo z hz').symm
  let Ψ : ↥K.complement → N.carrier := fun y => e ⟨R y, hRC y⟩
  have hΨd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ := fun y => by
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (fun z : ↥K.complement => (⟨R z, hRC z⟩ : ↥K.complement)) y :=
      Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
        (Manifold.isLocalDiffeomorph_subtype_val K.complement _)
        ((Manifold.isLocalDiffeomorph_subtype_val K.complement y).comp _ _ (hRd y))
        (continuous_iff_continuousAt.2 (fun z : ↥K.complement =>
          ((hRd z).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt))
            |>.subtype_mk _).continuousAt
    exact h1.comp _ _ (hed _)
  have hΨi : Injective Ψ := fun y z hyz => by
    have h1 : R y = R z := congrArg Subtype.val (he.injective hyz)
    have key : ∀ {y z : ↥K.complement}, R y = R z →
        (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range τ → (y : _) = z := by
      intro y z h1 ⟨⟨v, a⟩, hva⟩
      rw [← hva, hRτ] at h1
      by_cases hz : (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range τ
      · obtain ⟨⟨v', a'⟩, hva'⟩ := hz
        rw [← hva', hRτ] at h1
        obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 (hτ.injective h1)
        have hv : v ≠ 0 := hne (a := a) (by rw [hva]; exact y.2)
        have hv' : v' ≠ 0 := hne (a := a) (by rw [hva']; exact z.2)
        have hp := hf0 _ (norm_pos_iff.2 hv)
        have hp' := hf0 _ (norm_pos_iff.2 hv')
        have hn := congrArg norm h2
        rw [norm_scaleRadius hv (by linarith), norm_scaleRadius hv' (by linarith)] at hn
        have hn' := hfmono.injOn (norm_nonneg v) (norm_nonneg v') hn
        simp only [scaleRadius, hn'] at h2
        have hvv : v = v' :=
          smul_right_injective ℂ (div_pos (by linarith) (norm_pos_iff.2 hv')).ne' h2
        exact Subtype.ext (by rw [← hva, ← hva', hvv])
      · rw [hRo _ hz] at h1
        exact absurd ⟨_, h1⟩ hz
    by_cases hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range τ
    · exact key h1 hy
    by_cases hz : (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range τ
    · exact (key h1.symm hz).symm
    rw [hRo _ hy, hRo _ hz] at h1
    exact Subtype.ext h1
  refine ⟨N, β, Ψ, hΨd.isLocalHomeomorph.isOpenEmbedding_of_injective hΨi, hΨd, ?_,
    fun m hm hm1 a u => ?_⟩
  swap
  · have hf := hf1 m hm1
    have hψ2 : hyperbolicRadius m ≤ 2 := by
      have h1 := hyperbolicRadius_sub_inv m
      have h3 : (hyperbolicRadius m)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_lt_hyperbolicRadius hm).le
      linarith
    have hfm : 0 < f m := zero_lt_one.trans (hf0 m hm)
    have hR : ∀ h₁ h₂, (⟨R (τ ((m : ℂ) * (u : ℂ), a)), h₁⟩ : ↥K.complement) =
        ⟨τ ((f m : ℂ) * (u : ℂ), a), h₂⟩ := fun h₁ h₂ => Subtype.ext (by
      show R (τ _) = τ _
      rw [hRτ, scaleRadius_mul_coe f hm])
    refine Eq.trans (congrArg e (hR _ (discTube_mem_complement T 0
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hfm.ne') (Circle.coe_ne_zero _)) _))) ?_
    rw [hT₀e (f m) hfm a u, hf]
    show _ = T₀ (scaleRadius h _, u)
    rw [hid _ (by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hyperbolicRadius_pos m).le]; exact hψ2)]
  · -- the image
    ext y
    constructor
    · rintro ⟨x, rfl⟩ ⟨⟨w, u⟩, ⟨hw, -⟩, hwu⟩
      rw [mem_closedBall_zero_iff] at hw
      have hB' : T₀ (w, u) = e ⟨R x, hRC x⟩ := by
        rw [← hid w (by linarith)]
        exact hwu
      rcases eq_or_ne w 0 with rfl | hw0
      · exact hT₀0 u ⟨_, hB'.symm⟩
      obtain ⟨a, ha⟩ : ∃ a : Circle, w = (‖w‖ : ℂ) * (a : ℂ) :=
        ⟨⟨w / ‖w‖, mem_sphere_zero_iff_norm.2 (by simp [hw0])⟩, by
          show w = (‖w‖ : ℂ) * (w / ‖w‖)
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))]⟩
      have hwp := norm_pos_iff.2 hw0
      rw [ha, ← hT₀e _ hwp] at hB'
      have hR : τ ((‖w‖ : ℂ) * (u : ℂ), a) = R x := congrArg Subtype.val (he.injective hB')
      by_cases hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range τ
      · obtain ⟨⟨v, a'⟩, hva⟩ := hx
        have hv : v ≠ 0 := hne (a := a') (by rw [hva]; exact x.2)
        rw [← hva, hRτ] at hR
        have hn := congrArg (fun z => ‖z.1‖) (hτ.injective hR)
        have hp := hf0 _ (norm_pos_iff.2 hv)
        simp only [norm_scaleRadius hv (by linarith : (0 : ℝ) ≤ f ‖v‖), norm_mul,
          Circle.norm_coe, mul_one, Complex.norm_real, norm_norm] at hn
        linarith
      · rw [hRo _ hx] at hR
        exact hx ⟨_, hR⟩
    · intro hy
      have hy' : ∀ w u, ‖w‖ ≤ 1 → T₀ (w, u) ≠ y := fun w u hw e' => hy
        ⟨(w, u), ⟨mem_closedBall_zero_iff.2 hw, mem_univ _⟩, by
          show T₀ (scaleRadius h w, u) = y
          rw [hid w (by linarith), e']⟩
      obtain ⟨x, rfl⟩ : y ∈ range e := (hcov₀ y).resolve_right fun ⟨u, hu⟩ =>
        hy' 0 u (by simp) hu
      by_cases hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range τ
      swap
      · exact ⟨x, congrArg e (Subtype.ext (hRo _ hx))⟩
      obtain ⟨⟨v, a⟩, hva⟩ := hx
      have hv : v ≠ 0 := hne (a := a) (by rw [hva]; exact x.2)
      obtain ⟨u, hu⟩ : ∃ u : Circle, v = (‖v‖ : ℂ) * (u : ℂ) :=
        ⟨⟨v / ‖v‖, mem_sphere_zero_iff_norm.2 (by simp [hv])⟩, by
          show v = (‖v‖ : ℂ) * (v / ‖v‖)
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))]⟩
      have hvp := norm_pos_iff.2 hv
      have h1 : 1 < ‖v‖ := by
        by_contra hle
        refine hy' ((‖v‖ : ℂ) * (a : ℂ)) u ?_ ?_
        · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
          exact not_lt.1 hle
        · rw [← hT₀e _ hvp]
          exact congrArg e (Subtype.ext ((congrArg (fun z => τ (z, a)) hu.symm).trans hva))
      obtain ⟨m, ⟨hm, -⟩, hfm⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := max L ‖v‖)
        (zero_le_one.trans (hL.trans (le_max_left _ _))) hfd.continuous.continuousOn
        (show ‖v‖ ∈ Icc (f 0) (f (max L ‖v‖)) by
          rw [hf1 0 zero_le_one, hyperbolicRadius_zero, hfL _ (le_max_left _ _)]
          exact ⟨h1.le, le_max_right _ _⟩)
      have hm0 : 0 < m := hm.lt_of_ne fun h => by
        rw [← h, hf1 0 zero_le_one, hyperbolicRadius_zero] at hfm
        linarith
      refine ⟨⟨τ ((m : ℂ) * (u : ℂ), a), discTube_mem_complement T 0
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hm0.ne') (Circle.coe_ne_zero _)) a⟩,
        congrArg e (Subtype.ext ?_)⟩
      show R (τ _) = x
      rw [hRτ, scaleRadius_mul_coe f hm0, hfm, ← hu, hva]

end FurtherProofs.RationalSurgery.Knot.CassonGordon
