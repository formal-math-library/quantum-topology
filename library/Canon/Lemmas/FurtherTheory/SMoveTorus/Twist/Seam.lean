/-
The twist along the seam of a gluing of a standard sphere comes from a turn of the sphere.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Chart
import Canon.TensorCat.ExtendedModularFunctor
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Unique

/-!
# The twist along a seam

Two circles of a standard sphere are glued.  The collars outside the two discs make a band about
the seam, and the turn of the sphere at one of the circles becomes a turn carried by this band,
hence is isotopic to every twist along the seam.

## Main results

* `BordismPresentation.ModularFunctor.exists_turn_sphere`: the turn at a circle exists.
* `BordismPresentation.ModularFunctor.exists_turn_gluing`: the turn induced on the glued surface.
* `BordismPresentation.ModularFunctor.exists_turn_seam`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open BordismB BordismB.ParametrizedSurface Set Metric Function Filter

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {n : ℕ}

/-- The coordinates about the `k`-th circle of a standard sphere, with the circle of radius
one. -/
def collarPoint (P : StandardSphere S n) (k : Fin n) (z : ℂ) : S.surface.carrier :=
  P.model ((2 * (k : ℕ) + z / 2 : ℂ) : OnePoint ℂ)

variable (P : StandardSphere S n) {i j k : Fin n}

theorem collarPoint_eq_disc {z : ℂ} (hz : ‖z‖ ≤ 1) :
    collarPoint P k z = S.disc (P.order k) z :=
  (P.disc_eq k z (mem_closedBall_zero_iff.2 hz)).symm

theorem continuous_collarPoint : Continuous (collarPoint P k) :=
  P.model.continuous.comp (OnePoint.continuous_coe.comp (by fun_prop))

theorem injective_collarPoint : Injective (collarPoint P k) := fun a b h => by
  have h' := OnePoint.coe_injective (P.model.injective h)
  linear_combination 2 * h'

theorem preservesOrientationAt_collarPoint (z : ℂ) :
    Surface.PreservesOrientationAt S.surface.orientation (collarPoint P k) z :=
  (P.preserves _).comp_right (g := fun w : ℂ => (2 * (k : ℕ) + w / 2 : ℂ))
    (Complex.isOrientationPreservingAt_of_hasDerivAt
      (((hasDerivAt_id z).div_const 2).const_add _) (by norm_num)
      (Eventually.of_forall fun _ => by fun_prop))

theorem collarPoint_ne {l : Fin n} (hkl : k ≠ l) {z w : ℂ} (hz : ‖z‖ ≤ 6 / 5)
    (hw : ‖w‖ ≤ 6 / 5) : collarPoint P k z ≠ collarPoint P l w := fun h => by
  have h' := OnePoint.coe_injective (P.model.injective h)
  have hne : ((k : ℕ) : ℝ) - (l : ℕ) ≠ 0 := sub_ne_zero.2
    fun e => hkl (Fin.ext (Nat.cast_injective e))
  have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (l : ℕ)| := by
    have h2 : ((k : ℕ) : ℤ) - (l : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun e => hkl (Fin.ext (by exact_mod_cast e))
    exact_mod_cast Int.one_le_abs h2
  have h3 : (2 : ℂ) * ((((k : ℕ) : ℝ) - (l : ℕ) : ℝ) : ℂ) = w / 2 - z / 2 := by
    push_cast
    linear_combination h'
  have h4 := congrArg norm h3
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs] at h4
  have h5 := norm_sub_le (w / 2) (z / 2)
  rw [norm_div, norm_div, Complex.norm_ofNat] at h5
  linarith

theorem notMem_disc_collarPoint {z : ℂ} (h1 : 1 < ‖z‖) (h2 : ‖z‖ ≤ 6 / 5) (c : S.index) :
    collarPoint P k z ∉ S.disc c '' closedBall 0 1 := by
  rintro ⟨w, hw, e⟩
  obtain ⟨l, rfl⟩ := P.order.surjective c
  rw [mem_closedBall_zero_iff] at hw
  rw [← collarPoint_eq_disc P hw] at e
  by_cases h : l = k
  · subst h
    rw [injective_collarPoint P e] at hw
    linarith
  · exact collarPoint_ne P h (by linarith) h2 e

theorem collarPoint_mem_body {z : ℂ} (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 6 / 5) :
    collarPoint P k z ∈ S.body := fun hmem => by
  obtain ⟨c, w, hw, e⟩ := mem_iUnion.1 hmem
  obtain ⟨l, rfl⟩ := P.order.surjective c
  rw [mem_ball_zero_iff] at hw
  rw [← collarPoint_eq_disc P hw.le] at e
  by_cases h : l = k
  · subst h
    rw [injective_collarPoint P e] at hw
    linarith
  · exact collarPoint_ne P h (by linarith) h2 e

/-- The angle of the turn in the coordinates about a circle. -/
def collarAngle (r : ℝ) : ℝ :=
  2 * Real.pi * Surface.Planar.profile 1 (6 / 5) r

theorem isTwistProfile_collarAngle : IsTwistProfile collarAngle 1 (6 / 5) :=
  isTwistProfile_profile (by norm_num)

theorem turn_eq_collar (w : ℂ) :
    Surface.Planar.turn (2 * (k : ℕ)) (2 * Real.pi) (1 / 2) (3 / 5) (2 * (k : ℕ) + w / 2) =
      2 * (k : ℕ) + turnBy collarAngle w / 2 := by
  have hp : Surface.Planar.profile (1 / 2) (3 / 5) (‖w‖ / 2) =
      Surface.Planar.profile 1 (6 / 5) ‖w‖ := by
    simp only [Surface.Planar.profile]
    congr 2
    field_simp
    ring
  rw [Surface.Planar.turn, add_sub_cancel_left, norm_div, Complex.norm_ofNat, hp, turnBy,
    collarAngle, Circle.coe_exp]
  ring

/-- **The turn of a standard sphere at a circle.** -/
theorem exists_turn_sphere (k : Fin n) :
    ∃ h : S.surface.carrier ≃ₜ S.surface.carrier, P.IsTurnAt k h ∧
      IsDiscHomeo (_root_.Equiv.refl S.index) h ∧
      (∀ z, h (collarPoint P k z) = collarPoint P k (turnBy collarAngle z)) ∧
      ∀ x, (∀ z ∈ openRing 1 (6 / 5), x ≠ collarPoint P k z) → h x = x := by
  have hp : IsTwistProfile collarAngle (1 / 2) 2 :=
    isTwistProfile_collarAngle.mono (by norm_num) (by norm_num)
  obtain ⟨H, hH, hH'⟩ := exists_extension (P := Unit) (g := fun _ => turnBy collarAngle)
    isCompact_closedRing (openRing_subset_closedRing (a := 1 / 2) (b := 2))
    (continuous_collarPoint P (k := k)).continuousOn (injective_collarPoint P).injOn
    (Markings.isOpen_image_planeMap (𝓡 2) finrank_euclideanSpace_fin isOpen_openRing
      (continuous_collarPoint P).continuousOn (injective_collarPoint P).injOn)
    ((continuous_turnBy (P := Unit) (F := fun _ => collarAngle)
      (isTwistProfile_collarAngle.1.comp continuous_snd)).continuousOn)
    (fun _ => (bijOn_turnBy _ _ _).mapsTo) fun _ z hz => hp.turnBy_eq hz.2
  have hb : Bijective fun x => H ((), x) :=
    bijective_extension (g := fun _ : Unit => turnBy collarAngle) (p := ()) (H := H)
      (injective_collarPoint P).injOn openRing_subset_closedRing (bijOn_turnBy _ _ _) (hH ())
      (hH' ())
  let h : S.surface.carrier ≃ₜ S.surface.carrier := Continuous.homeoOfEquivCompactToT2
    (f := _root_.Equiv.ofBijective _ hb) (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hall : ∀ z, h (collarPoint P k z) = collarPoint P k (turnBy collarAngle z) := fun z => by
    by_cases hz : z ∈ openRing (1 / 2) 2
    · exact hH () z (openRing_subset_closedRing hz)
    · rw [hp.turnBy_eq hz]
      exact hH' () _ fun ⟨w, hw, e⟩ => hz (injective_collarPoint P e ▸ hw)
  have hfix : ∀ x, (∀ z ∈ openRing 1 (6 / 5), x ≠ collarPoint P k z) → h x = x := fun x hx => by
    by_cases hx' : x ∈ collarPoint P k '' openRing (1 / 2) 2
    · obtain ⟨z, hz, rfl⟩ := hx'
      rw [hall, isTwistProfile_collarAngle.turnBy_eq fun h => hx z h rfl]
    · exact hH' () x hx'
  refine ⟨h, fun z => ?_, ⟨homeomorphPreserves_of_forall_chart fun x => ?_, fun c z hz => ?_⟩,
    hall, hfix⟩
  · have e : collarPoint P k (2 * (z - 2 * (k : ℕ))) = P.model (z : OnePoint ℂ) := by
      simp only [collarPoint]
      congr 2
      ring
    rw [← e, hall, collarPoint, ← turn_eq_collar]
    congr 3
    ring
  · by_cases hx : x ∈ range (collarPoint P k)
    · obtain ⟨z, rfl⟩ := hx
      exact ⟨collarPoint P k, univ, z, isOpen_univ, mem_univ z,
        (continuous_collarPoint P).continuousOn, (injective_collarPoint P).injOn, rfl,
        preservesOrientationAt_collarPoint P z,
        ((preservesOrientationAt_collarPoint P _).comp_right
          (isOrientationPreservingAt_turnBy isTwistProfile_collarAngle.1 z)).congr
          (Eventually.of_forall fun w => (hall w).symm)⟩
    · obtain ⟨ψ, U, z, hU, hz, hc, hi, rfl, hψ⟩ :=
        exists_preservesOrientationAt S.surface.orientation x
      refine ⟨ψ, U, z, hU, hz, hc, hi, rfl, hψ, hψ.congr ?_⟩
      have hK : IsClosed (collarPoint P k '' closedRing 1 (6 / 5)) :=
        (isCompact_closedRing.image (continuous_collarPoint P)).isClosed
      filter_upwards [(hc.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h))] with w hw
      exact (hfix _ fun v hv e => hw ⟨v, openRing_subset_closedRing hv, e.symm⟩).symm
  · refine hfix _ fun w hw e => ?_
    exact notMem_disc_collarPoint P (mem_openRing.1 hw).1 (mem_openRing.1 hw).2.le c ⟨z, hz, e⟩

/-- The radii of the band about a seam. -/
def seamRadius (r : ℝ) : ℝ :=
  4 / 5 + r / 5

theorem isRadialChange_seamRadius : IsRadialChange seamRadius :=
  ⟨continuous_const.add (continuous_id.div_const 5),
    fun a _ b _ hab => by simp only [seamRadius]; linarith,
    fun _ hr => by simp only [seamRadius]; linarith⟩

variable (G : Gluing S (P.order i) (P.order j) T)

/-- The band about the seam made of the two collars. -/
def seamBand (z : ℂ) : T.surface.carrier :=
  if 1 ≤ ‖z‖ then G.toFun (collarPoint P i (radialMap seamRadius z))
  else G.toFun (collarPoint P j (-radialMap seamRadius z⁻¹))

theorem radialMap_seamRadius_of_norm {z : ℂ} (hz : ‖z‖ = 1) : radialMap seamRadius z = z := by
  have h0 : z ≠ 0 := fun e => by simp [e] at hz
  conv_rhs => rw [← Jordan.norm_mul_dir h0, hz]
  norm_num [radialMap, seamRadius, hz]

theorem seamBand_of_le {z : ℂ} (h : 1 ≤ ‖z‖) :
    seamBand P G z = G.toFun (collarPoint P i (radialMap seamRadius z)) :=
  if_pos h

theorem seamBand_of_ge {z : ℂ} (h : ‖z‖ ≤ 1) :
    seamBand P G z = G.toFun (collarPoint P j (-radialMap seamRadius z⁻¹)) := by
  rcases h.lt_or_eq with h' | h'
  · exact if_neg (not_le.2 h')
  · have hinv : ‖z⁻¹‖ = 1 := by rw [norm_inv, h', inv_one]
    rw [seamBand_of_le P G h'.ge, radialMap_seamRadius_of_norm h',
      radialMap_seamRadius_of_norm hinv]
    refine (G.toFun_eq_iff _ (collarPoint_mem_body P h'.ge (by linarith)) _
      (collarPoint_mem_body P (by rw [norm_neg, hinv]) (by rw [norm_neg, hinv]; norm_num))).2
      (.inr (.inl ⟨z, mem_sphere_zero_iff_norm.2 h', collarPoint_eq_disc P h'.le, ?_⟩))
    rw [Complex.inv_eq_conj h', collarPoint_eq_disc P (by rw [norm_neg, Complex.norm_conj, h'])]

/-- The outer half of the band lies in the collar of the first circle. -/
private theorem outer_facts {z : ℂ} (hz : z ∈ closedRing (1 / 2) 2) (h : 1 ≤ ‖z‖) :
    1 ≤ ‖radialMap seamRadius z‖ ∧ ‖radialMap seamRadius z‖ ≤ 6 / 5 ∧
      (‖radialMap seamRadius z‖ = 1 ↔ ‖z‖ = 1) := by
  have h2 := (mem_closedRing.1 hz).2
  rw [isRadialChange_seamRadius.norm_map, seamRadius]
  exact ⟨by linarith, by linarith, ⟨fun e => by linarith, fun e => by linarith⟩⟩

/-- The inner half of the band lies in the collar of the second circle. -/
private theorem inner_facts {z : ℂ} (hz : z ∈ closedRing (1 / 2) 2) (h : ‖z‖ ≤ 1) :
    1 ≤ ‖-radialMap seamRadius z⁻¹‖ ∧ ‖-radialMap seamRadius z⁻¹‖ ≤ 6 / 5 ∧
      (‖-radialMap seamRadius z⁻¹‖ = 1 ↔ ‖z‖ = 1) := by
  have h2 := (mem_closedRing.1 hz).1
  have h0 : 0 < ‖z‖ := by linarith
  have h3 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ h0).2 h
  have h4 : ‖z‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 two_pos]; linarith
  rw [norm_neg, isRadialChange_seamRadius.norm_map, seamRadius, norm_inv]
  exact ⟨by linarith, by linarith, ⟨fun e => inv_eq_one.1 (by linarith),
    fun e => by rw [e, inv_one]; norm_num⟩⟩

/-- A point outside the discs is glued only to itself. -/
private theorem eq_of_toFun_eq {x y : S.surface.carrier} (hx : x ∈ S.body) (hy : y ∈ S.body)
    (hxd : ∀ c, x ∉ S.disc c '' closedBall 0 1) (h : G.toFun x = G.toFun y) : x = y := by
  rcases (G.toFun_eq_iff x hx y hy).1 h with h | ⟨w, hw, e, -⟩ | ⟨w, hw, -, e⟩
  · exact h
  · exact absurd ⟨w, sphere_subset_closedBall hw, e.symm⟩ (hxd _)
  · exact absurd ⟨_, mem_closedBall_zero_iff.2 (by
      rw [norm_neg, Complex.norm_conj, mem_sphere_zero_iff_norm.1 hw]), e.symm⟩ (hxd _)

/-- A point of the sphere off the circles that stay goes to the interior. -/
private theorem toFun_mem_openBody {x : S.surface.carrier} (hx : x ∈ S.body)
    (hk : ∀ c, c ≠ P.order i → c ≠ P.order j → x ∉ S.disc c '' closedBall 0 1) :
    G.toFun x ∈ T.openBody := fun hmem => by
  obtain ⟨l, w, hw, e⟩ := mem_iUnion.1 hmem
  rw [mem_closedBall_zero_iff] at hw
  rcases hw.lt_or_eq with hlt | heq
  · exact (G.image_body ▸ mem_image_of_mem G.toFun hx : G.toFun x ∈ T.body)
      (mem_iUnion.2 ⟨l, w, mem_ball_zero_iff.2 hlt, e⟩)
  · have hkeep : G.keep l ∈ ({P.order i, P.order j}ᶜ : Set S.index) :=
      G.range_keep ▸ mem_range_self l
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hkeep
    rw [← G.toFun_disc l w (mem_sphere_zero_iff_norm.2 heq)] at e
    have hb : S.disc (G.keep l) w ∈ S.body := fun hm => by
      obtain ⟨c, v, hv, ev⟩ := mem_iUnion.1 hm
      have hv' := mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hv).le
      by_cases hc : c = G.keep l
      · subst hc
        rw [S.injOn_disc _ hv' (mem_closedBall_zero_iff.2 heq.le) ev, mem_ball_zero_iff] at hv
        linarith
      · exact disjoint_left.1 (S.disjoint_disc hc) (mem_image_of_mem _ hv')
          ⟨w, mem_closedBall_zero_iff.2 heq.le, ev.symm⟩
    have hdis : ∀ c, c ≠ G.keep l → S.disc (G.keep l) w ∉ S.disc c '' closedBall 0 1 :=
      fun c hc ⟨v, hv, ev⟩ => disjoint_left.1 (S.disjoint_disc hc) (mem_image_of_mem _ hv)
        ⟨w, mem_closedBall_zero_iff.2 heq.le, ev.symm⟩
    rcases (G.toFun_eq_iff _ hb x hx).1 e with h | ⟨v, hv, h, -⟩ | ⟨v, hv, -, h⟩
    · exact hk _ hkeep.1 hkeep.2 (h ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 heq.le))
    · exact hdis _ (Ne.symm hkeep.1) ⟨v, sphere_subset_closedBall hv, h.symm⟩
    · exact hdis _ (Ne.symm hkeep.2) ⟨_, mem_closedBall_zero_iff.2 (by
        rw [norm_neg, Complex.norm_conj, mem_sphere_zero_iff_norm.1 hv]), h.symm⟩

/-- The collars lie off the circles that stay. -/
private theorem collar_off {l : Fin n} (hl : l = i ∨ l = j) {z : ℂ} (h1 : 1 ≤ ‖z‖)
    (h2 : ‖z‖ ≤ 6 / 5) : G.toFun (collarPoint P l z) ∈ T.openBody := by
  refine toFun_mem_openBody P G (collarPoint_mem_body P h1 h2) fun c hci hcj ⟨w, hw, e⟩ => ?_
  obtain ⟨m, rfl⟩ := P.order.surjective c
  rw [mem_closedBall_zero_iff] at hw
  rw [← collarPoint_eq_disc P hw] at e
  refine collarPoint_ne P (fun h => ?_) (by linarith) h2 e
  rcases hl with rfl | rfl
  · exact hci (congrArg P.order h)
  · exact hcj (congrArg P.order h)

/-- **The band about the seam.** -/
theorem isTwistBand_seamBand : IsTwistBand T
    (G.toFun '' (S.disc (P.order i) '' sphere 0 1)) (seamBand P G) := by
  have h0 : ∀ z ∈ closedRing (1 / 2) 2, z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (mem_closedRing.1 hz).1)
  have hij : i ≠ j := fun h => G.ne (congrArg P.order h)
  have hcont : ContinuousOn (seamBand P G) (closedRing (1 / 2) 2) := by
    have e : closedRing (1 / 2) 2 = closedRing (1 / 2) 2 ∩ {z | 1 ≤ ‖z‖} ∪
        closedRing (1 / 2) 2 ∩ {z | ‖z‖ ≤ 1} := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun z _ => le_total 1 ‖z‖).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed
      (ContinuousOn.congr ?_ fun z hz => seamBand_of_le P G hz.2)
      (ContinuousOn.congr ?_ fun z hz => seamBand_of_ge P G hz.2)
      (isCompact_closedRing.isClosed.inter (isClosed_le continuous_const continuous_norm))
      (isCompact_closedRing.isClosed.inter (isClosed_le continuous_norm continuous_const))
    · exact G.continuousOn_toFun.comp ((continuous_collarPoint P).comp_continuousOn
        (isRadialChange_seamRadius.continuousOn.mono fun z hz => h0 z hz.1)) fun z hz =>
          collarPoint_mem_body P (outer_facts hz.1 hz.2).1 (outer_facts hz.1 hz.2).2.1
    · exact G.continuousOn_toFun.comp ((continuous_collarPoint P).comp_continuousOn
        (isRadialChange_seamRadius.continuousOn.comp (continuousOn_inv₀.mono fun z hz => h0 z hz.1)
          fun z hz => inv_ne_zero (h0 z hz.1)).neg) fun z hz =>
          collarPoint_mem_body P (inner_facts hz.1 hz.2).1 (inner_facts hz.1 hz.2).2.1
  have hinj : InjOn (seamBand P G) (closedRing (1 / 2) 2) := fun a ha b hb hab => by
    have key1 : ∀ a ∈ closedRing (1 / 2) 2, 1 ≤ ‖a‖ → ∀ b ∈ closedRing (1 / 2) 2, 1 ≤ ‖b‖ →
        seamBand P G a = seamBand P G b → a = b := fun a ha a1 b hb b1 hab => by
      obtain ⟨a2, a3, a4⟩ := outer_facts ha a1
      obtain ⟨b2, b3, b4⟩ := outer_facts hb b1
      rw [seamBand_of_le P G a1, seamBand_of_le P G b1] at hab
      refine isRadialChange_seamRadius.injOn (h0 a ha) (h0 b hb)
        (injective_collarPoint P (k := i) ?_)
      rcases (G.toFun_eq_iff _ (collarPoint_mem_body P a2 a3) _
        (collarPoint_mem_body P b2 b3)).1 hab with h | ⟨w, hw, -, h⟩ | ⟨w, hw, h, h'⟩
      · exact h
      · rw [← collarPoint_eq_disc P (by rw [norm_neg, Complex.norm_conj,
          mem_sphere_zero_iff_norm.1 hw])] at h
        exact absurd h (collarPoint_ne P hij b3 (by
          rw [norm_neg, Complex.norm_conj, mem_sphere_zero_iff_norm.1 hw]; norm_num))
      · rw [← collarPoint_eq_disc P (by rw [norm_neg, Complex.norm_conj,
          mem_sphere_zero_iff_norm.1 hw])] at h'
        exact absurd h' (collarPoint_ne P hij a3 (by
          rw [norm_neg, Complex.norm_conj, mem_sphere_zero_iff_norm.1 hw]; norm_num))
    have key2 : ∀ a ∈ closedRing (1 / 2) 2, 1 ≤ ‖a‖ → ∀ b ∈ closedRing (1 / 2) 2, ‖b‖ < 1 →
        seamBand P G a ≠ seamBand P G b := fun a ha a1 b hb b1 hab => by
      obtain ⟨a2, a3, -⟩ := outer_facts ha a1
      obtain ⟨b2, b3, b4⟩ := inner_facts hb b1.le
      rw [seamBand_of_le P G a1, seamBand_of_ge P G b1.le] at hab
      exact collarPoint_ne P hij.symm b3 a3 (eq_of_toFun_eq P G (collarPoint_mem_body P b2 b3)
        (collarPoint_mem_body P a2 a3)
        (notMem_disc_collarPoint P (lt_of_le_of_ne b2 fun e => b1.ne (b4.1 e.symm)) b3) hab.symm)
    rcases le_or_gt 1 ‖a‖ with a1 | a1 <;> rcases le_or_gt 1 ‖b‖ with b1 | b1
    · exact key1 a ha a1 b hb b1 hab
    · exact absurd hab (key2 a ha a1 b hb b1)
    · exact absurd hab.symm (key2 b hb b1 a ha a1)
    · obtain ⟨a2, a3, a4⟩ := inner_facts ha a1.le
      obtain ⟨b2, b3, -⟩ := inner_facts hb b1.le
      rw [seamBand_of_ge P G a1.le, seamBand_of_ge P G b1.le] at hab
      have h := eq_of_toFun_eq P G (collarPoint_mem_body P a2 a3) (collarPoint_mem_body P b2 b3)
        (notMem_disc_collarPoint P (lt_of_le_of_ne a2 fun e => a1.ne (a4.1 e.symm)) a3) hab
      exact inv_injective (isRadialChange_seamRadius.injOn (inv_ne_zero (h0 a ha))
        (inv_ne_zero (h0 b hb)) (neg_injective (injective_collarPoint P h)))
  refine ⟨hcont, hinj, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rcases le_total 1 ‖z‖ with h | h
    · rw [seamBand_of_le P G h]
      exact collar_off P G (.inl rfl) (outer_facts hz h).1 (outer_facts hz h).2.1
    · rw [seamBand_of_ge P G h]
      exact collar_off P G (.inr rfl) (inner_facts hz h).1 (inner_facts hz h).2.1
  · -- orientation at one point of the outer half
    set p : ℂ := ((3 / 2 : ℝ) : ℂ)
    have hpn : ‖p‖ = 3 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hp : p ∈ openRing (1 / 2) 2 := by rw [mem_openRing, hpn]; norm_num
    refine preservesOrientationAt_of_isPreconnected finrank_euclideanSpace_fin isOpen_openRing
      (hcont.mono openRing_subset_closedRing) (hinj.mono openRing_subset_closedRing)
      (isPreconnected_openRing (by norm_num)) Subset.rfl hp ?_ hz
    obtain ⟨h1, h2, -⟩ := outer_facts (openRing_subset_closedRing hp) (by rw [hpn]; norm_num)
    have hopen : collarPoint P i (radialMap seamRadius p) ∈ S.openBody := fun hm => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact notMem_disc_collarPoint P
        (by rw [isRadialChange_seamRadius.norm_map, seamRadius, hpn]; norm_num) h2 c hc
    have hG := G.preserves (collarPoint P i) (radialMap seamRadius p) hopen
      (continuous_collarPoint P).continuousAt (preservesOrientationAt_collarPoint P _)
    refine (hG.comp_right (g := radialMap seamRadius)
      (isRadialChange_seamRadius.isOrientationPreservingAt
        (norm_pos_iff.1 (by rw [hpn]; norm_num)))).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show 1 < ‖p‖ by rw [hpn]; norm_num)] with w hw
    exact (seamBand_of_le P G (le_of_lt hw)).symm
  · ext x
    simp only [mem_image, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, by
        rw [seamBand_of_le P G hz.ge, radialMap_seamRadius_of_norm hz, collarPoint_eq_disc P hz.le]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by
        rw [seamBand_of_le P G hz.ge, radialMap_seamRadius_of_norm hz, collarPoint_eq_disc P hz.le]⟩

/-- **The turn induced on the glued surface.** -/
theorem exists_turn_gluing {hf : S.surface.carrier ≃ₜ S.surface.carrier}
    (hcollar : ∀ z, hf (collarPoint P i z) = collarPoint P i (turnBy collarAngle z))
    (hfix : ∀ x, (∀ z ∈ openRing 1 (6 / 5), x ≠ collarPoint P i z) → hf x = x) :
    ∃ (f : ℝ → ℝ) (hg : T.surface.carrier ≃ₜ T.surface.carrier),
      IsTwistProfile f (1 / 2) 2 ∧ IsTurnOn (seamBand P G) f hg ∧
        ∀ x ∈ S.body, hg (G.toFun x) = G.toFun (hf x) := by
  have hband := isTwistBand_seamBand P G
  set f : ℝ → ℝ := fun r => collarAngle (seamRadius r) with hfdef
  have hf' : IsTwistProfile f (1 / 2) 2 :=
    ⟨isTwistProfile_collarAngle.1.comp isRadialChange_seamRadius.1,
      fun r hr => isTwistProfile_collarAngle.2.1 _ (by simp only [seamRadius]; linarith),
      fun r hr => isTwistProfile_collarAngle.2.2 _ (by simp only [seamRadius]; linarith)⟩
  obtain ⟨hg, hgt⟩ := exists_turn_on hband hf'
  refine ⟨f, hg, hf', hgt, fun x hx => ?_⟩
  by_cases hxc : ∃ z ∈ openRing 1 (6 / 5), x = collarPoint P i z
  · obtain ⟨v, hv, rfl⟩ := hxc
    obtain ⟨h1, h2⟩ := mem_openRing.1 hv
    set z : ℂ := ((5 * ‖v‖ - 4 : ℝ) : ℂ) * Jordan.dir v with hzdef
    have hn : ‖z‖ = 5 * ‖v‖ - 4 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hz : z ∈ closedRing (1 / 2) 2 := by rw [mem_closedRing, hn]; constructor <;> linarith
    have hv0 : v ≠ 0 := norm_pos_iff.1 (by linarith)
    have hrad : radialMap seamRadius z = v := by
      rw [radialMap, hn, Jordan.dir_ofReal_mul (by linarith),
        show seamRadius (5 * ‖v‖ - 4) = ‖v‖ by simp only [seamRadius]; ring]
      exact Jordan.norm_mul_dir hv0
    have hχ : seamBand P G z = G.toFun (collarPoint P i v) := by
      rw [seamBand_of_le P G (by rw [hn]; linarith), hrad]
    rw [hcollar, ← hχ, hgt.1 z hz, seamBand_of_le P G (by rw [norm_turnBy, hn]; linarith)]
    congr 2
    have hd : Jordan.dir (turnBy f z) = Jordan.dir v * Circle.exp (f ‖z‖) := by
      rw [turnBy, hzdef, mul_assoc, ← Circle.coe_mul, ← hzdef]
      exact Jordan.dir_ofReal_mul (by linarith) _
    rw [radialMap, norm_turnBy, hd, hn,
      show seamRadius (5 * ‖v‖ - 4) = ‖v‖ by simp only [seamRadius]; ring, Circle.coe_mul,
      ← mul_assoc, Jordan.norm_mul_dir hv0, turnBy, hfdef]
    simp only
    rw [show seamRadius (5 * ‖v‖ - 4) = ‖v‖ by simp only [seamRadius]; ring]
  · simp only [not_exists, not_and] at hxc
    rw [hfix x hxc]
    by_cases hm : G.toFun x ∈ seamBand P G '' openRing (1 / 2) 2
    · obtain ⟨z, hz, e⟩ := hm
      rw [← e, hgt.1 z (openRing_subset_closedRing hz)]
      rcases le_or_gt ‖z‖ 1 with hz1 | hz1
      · rw [turnBy_of_eq_two_pi (f := f) (isTwistProfile_collarAngle.2.1 _
          (by simp only [seamRadius]; linarith))]
      · exfalso
        obtain ⟨b2, b3, b4⟩ := outer_facts (openRing_subset_closedRing hz) hz1.le
        rw [seamBand_of_le P G hz1.le] at e
        have h1 : 1 < ‖radialMap seamRadius z‖ := lt_of_le_of_ne b2 fun h => hz1.ne' (b4.1 h.symm)
        refine hxc _ (mem_openRing.2 ⟨h1, ?_⟩) (eq_of_toFun_eq P G (collarPoint_mem_body P b2 b3) hx
          (notMem_disc_collarPoint P h1 b3) e).symm
        rw [isRadialChange_seamRadius.norm_map, seamRadius]
        linarith [(mem_openRing.1 hz).2]
    · exact hgt.2 _ hm

/-- **The twist along the seam comes from a turn of the sphere.** -/
theorem exists_turn_seam (P : StandardSphere S 3) (G : Gluing S (P.order 1) (P.order 2) T)
    {ta : T.surface.carrier ≃ₜ T.surface.carrier} (hta : T.IsTwistAlong (seamCurve P G) ta) :
    ∃ (f : Morphism S S) (g : Morphism T T) (hf : S.surface.carrier ≃ₜ S.surface.carrier)
      (hg : T.surface.carrier ≃ₜ T.surface.carrier), f.IsRepresentedBy hf ∧
      g.IsRepresentedBy hg ∧ P.IsTurnAt 1 hf ∧ f.weight = 0 ∧ g.weight = 0 ∧
      f.perm = _root_.Equiv.refl _ ∧ g.perm = _root_.Equiv.refl _ ∧
      (∀ x ∈ S.body, hg (G.toFun x) = G.toFun (hf x)) ∧ g.IsRepresentedBy ta := by
  obtain ⟨hf, hturn, hfd, hcollar, hfix⟩ := exists_turn_sphere P (1 : Fin 3)
  obtain ⟨p, hg, hp, hgt, hcomm⟩ := exists_turn_gluing P G hcollar hfix
  obtain ⟨φ, q, hφ, hq, hat⟩ := exists_band_of_isTwistAlong hta
  have hband := isTwistBand_seamBand P G
  have hgd := isDiscHomeo_of_isTurnOn hband hp hgt
  refine ⟨⟨_root_.Equiv.refl _, Quot.mk _ ⟨hf, hfd⟩, 0⟩,
    ⟨_root_.Equiv.refl _, Quot.mk _ ⟨hg, hgd⟩, 0⟩, hf, hg, ⟨hfd, rfl⟩,
      ⟨hgd, rfl⟩, by simpa using hturn,
    rfl, rfl, rfl, rfl, hcomm, isDiscHomeo_of_isTwistAlong hta,
    Quot.sound (isotopic_of_bands hφ hband hq hp hat hgt)⟩

end BordismPresentation.ModularFunctor

end
