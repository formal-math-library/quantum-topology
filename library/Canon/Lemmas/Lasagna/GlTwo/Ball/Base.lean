/-
The product of a link and a link in a round ball outside it.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.BallMap

/-!
# Products for balls

The product along a ball map is the product of a link and a link in that ball.  It commutes with
families of diffeomorphisms that move the ball, and it is the product of separated links when the
link outside is on the negative side of a plane and the ball on the positive one.

## Main definitions and results

* `SphereTheory.ballProd`;
* `SphereTheory.act_ballProd_of_family`: covariance;
* `SphereTheory.ballProd_eq_mul`: the comparison with the product of separated links.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {L K L' K' : SpaceLink}

/-- Images of split links make an image of the insertion. -/
theorem RoundLink.IsImage.insertion {g : S3 → S3} {o o' : R3} {ρ ρ' : ℝ} (h : IsBallSplit L K o ρ)
    (h' : IsBallSplit L' K' o' ρ') (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) :
    RoundLink.IsImage g (L.insert K h).round (L'.insert K' h').round :=
  hL.union h.disjoint h'.disjoint hK

theorem preserves_refl :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) S3 ∞) :=
  fun _ => Manifold.Orientation.preservesAt_id _ _

/-- Turns of the pencil are smooth along smooth parameters. -/
theorem contMDiff_pencilTurn_family {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ∀ t, 0 < a t ^ 2 + b t ^ 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => pencilTurn (a q.1) (b q.1) q.2 := by
  unfold pencilTurn
  exact contMDiff_turn_family (p := fun t => pencilPoint (a t) (b t))
    (contMDiff_pencilPoint ha hb h)

/-- The open ball and the outside of the ball `(s, √(s² + 1))` are two sides of the pencil. -/
theorem ballMap_axis_sign {s r : ℝ} (hr : 0 < r) (hrs : r ^ 2 = s ^ 2 + 1) (z : S3) :
    (0 < (ballMap (EuclideanSpace.single 0 s) r hr z : EuclideanSpace ℝ (Fin 4)) 0 ↔
      0 < s * (z : EuclideanSpace ℝ (Fin 4)) 0 - (z : EuclideanSpace ℝ (Fin 4)) 3) ∧
    ((ballMap (EuclideanSpace.single 0 s) r hr z : EuclideanSpace ℝ (Fin 4)) 0 < 0 ↔
      s * (z : EuclideanSpace ℝ (Fin 4)) 0 - (z : EuclideanSpace ℝ (Fin 4)) 3 < 0) := by
  by_cases hz : z = Knot.spherePole
  · rw [hz, spherePole_eq_pole, ballMap_pole_zero]
    simp [Pole.pole]
  rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hz]
  set u := Knot.stereoProj (z : EuclideanSpace ℝ (Fin 4))
  have hD : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have e : ‖u - EuclideanSpace.single 0 s‖ ^ 2 = ‖u‖ ^ 2 - 2 * s * u 0 + s ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    ring
  have ez : s * (Knot.stereoInv u : EuclideanSpace ℝ (Fin 4)) 0 -
      (Knot.stereoInv u : EuclideanSpace ℝ (Fin 4)) 3 =
        (r ^ 2 - ‖u - EuclideanSpace.single 0 s‖ ^ 2) / (‖u‖ ^ 2 + 1) := by
    rw [stereoInv_zero_eq, stereoInv_three_eq, e, hrs]
    field_simp
    ring
  rw [ez, ballMap_stereoInv_zero]
  constructor
  · rw [div_pos_iff_of_pos_right (by positivity), div_pos_iff_of_pos_right hD]
  · rw [div_lt_iff₀ (by positivity), zero_mul, div_lt_iff₀ hD, zero_mul]

namespace SphereTheory

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)

theorem act_refl (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) S3 ∞))
    (hL : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) L.round L.round) (n : ℤ)
    (x : A.space L n) : B.act _ hg L L hL n x = x := by
  simp [act, B.transport_refl']

/-- The product of a link and a link in a ball outside it. -/
def ballProd {o : R3} {ρ : ℝ} (h : IsBallSplit L K o ρ) {a b c : ℤ} (hc : a + b = c) :
    A.space L a →ₗ[k] A.space K b →ₗ[k] A.space (L.insert K h) c :=
  B.prodAlong P (ballMap o ρ h.pos) (preserves_ballMap o h.pos) h.disjoint h.straightens hc

/-- **A family that moves the ball commutes with the product.** -/
theorem act_ballProd_of_family {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hor : ∀ u ∈ Icc (0 : ℝ) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G u))
    {o : ℝ → R3} {ρ : ℝ → ℝ} (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, Straightens ((G u).trans (ballMap (o u) (ρ u) (hpos u))) L K)
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg1 : G 1 = g)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {o₀ o₁ : R3} {ρ₀ ρ₁ : ℝ} (h : IsBallSplit L K o₀ ρ₀) (h' : IsBallSplit L' K' o₁ ρ₁)
    (e₀ : o 0 = o₀ ∧ ρ 0 = ρ₀) (e₁ : o 1 = o₁ ∧ ρ 1 = ρ₁)
    (hL : RoundLink.IsImage g L.round L'.round) (hK : RoundLink.IsImage g K.round K'.round)
    {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b) :
    B.act g hg (L.insert K h) (L'.insert K' h') (hL.insertion h h' hK) c (B.ballProd P h hc x y) =
      B.ballProd P h' hc (B.act g hg L L' hL a x) (B.act g hg K K' hK b y) := by
  obtain ⟨rfl, rfl⟩ := e₀
  obtain ⟨rfl, rfl⟩ := e₁
  subst hg1
  set φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t => ballMap (o t) (ρ t) (hpos t)
  have hφ : ∀ t, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (φ t) :=
    fun t => preserves_ballMap _ _
  set F : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t => (φ 0).symm.trans ((G t).trans (φ t))
  have hFapp : ∀ t z, F t (φ 0 z) = φ t (G t z) := fun t z => by simp [F]
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => F q.1 q.2 :=
    ((contMDiff_ballMap_family ho hρ hpos).comp
      (f := fun q : ℝ × S3 => (q.1, G q.1 ((φ 0).symm q.2))) (contMDiff_fst.prodMk
      (hG.comp (f := fun q : ℝ × S3 => (q.1, (φ 0).symm q.2))
        (contMDiff_fst.prodMk ((φ 0).symm.contMDiff.comp contMDiff_snd)))) :)
  have hF0 : ∀ z, F 0 z = z := fun z => by simp [F, h0]
  have hcomp : ∀ u ∈ Icc (0 : ℝ) 1, Straightens ((φ 0).trans (F u)) L K := fun u hu =>
    ⟨fun y hy => by simpa [φ, hFapp] using (hfam u hu).left y hy,
      fun y hy => by simpa [φ, hFapp] using (hfam u hu).right y hy⟩
  have e : (φ 0).trans (F 1) = (G 1).trans (φ 1) := Diffeomorph.ext fun z => hFapp 1 z
  have hgφ := hg.diffeomorph_trans (hφ 1)
  have hs' := hfam 1 ⟨zero_le_one, le_rfl⟩
  have key := B.prodAlong_eq_of_family P (φ := φ 0) (hφ 0) (hd := h.disjoint) hF hF0
    (fun u hu => (hφ 0).diffeomorph_symm.diffeomorph_trans ((hor u hu).diffeomorph_trans (hφ u)))
    hcomp e hgφ h.straightens hs' hc x y
  exact (congrArg (B.act (G 1) hg _ _ (hL.insertion h h' hK) c) key.symm).trans
    (B.act_prodAlong_trans P hg (hφ 1) hgφ hs' h'.straightens hL hK hc x y)

/-- Balls joined by an interpolation give one product. -/
theorem ballProd_eq_of_interpolate {o o' : R3} {ρ ρ' : ℝ} (h : IsBallSplit L K o ρ)
    (h' : IsBallSplit L K o' ρ')
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, IsBallSplit L K ((1 - t) • o + t • o') ((1 - t) * ρ + t * ρ'))
    {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b) :
    B.ballProd P h hc x y = B.ballProd P h' hc x y := by
  have hI : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have key := B.act_ballProd_of_family P (L := L) (K := K) (G := fun _ => Diffeomorph.refl (𝓡 3) S3 ∞)
    contMDiff_snd (fun _ => rfl) (fun _ _ => preserves_refl)
    (o := fun t => (1 - Real.smoothTransition t) • o + Real.smoothTransition t • o')
    (ρ := fun t => (1 - Real.smoothTransition t) * ρ + Real.smoothTransition t * ρ')
    (((contDiff_const.sub hst).smul contDiff_const).add (hst.smul contDiff_const))
    (((contDiff_const.sub hst).mul contDiff_const).add (hst.mul contDiff_const))
    (fun t => (ht _ (hI t)).pos)
    (fun u _ => ⟨(ht _ (hI u)).straightens.left, (ht _ (hI u)).straightens.right⟩)
    rfl preserves_refl h h' ⟨by simp, by simp⟩ ⟨by simp, by simp⟩
    (RoundLink.isImage_id _) (RoundLink.isImage_id _) hc x y
  exact (B.act_refl preserves_refl _ c _).symm.trans (key.trans
    (congrArg₂ (fun x y => B.ballProd P h' hc x y) (B.act_refl preserves_refl _ a x)
      (B.act_refl preserves_refl _ b y)))

/-- The product along the identity is the product of separated links. -/
theorem prodAlong_refl (h : IsSeparated L K)
    (hs : Straightens (Diffeomorph.refl (𝓡 3) S3 ∞) L K) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.prodAlong P _ preserves_refl h.disjoint hs hc x y = P.mul h hc x y := by
  have key := B.act_prodAlong P preserves_refl (hd := h.disjoint) hs (RoundLink.isImage_id L.round)
    (RoundLink.isImage_id K.round) hc x y
  exact (B.act_refl preserves_refl _ c _).symm.trans (key.trans
    (congrArg₂ (fun x y => P.mul h hc x y) (B.act_refl preserves_refl _ a x)
      (B.act_refl preserves_refl _ b y)))

/-- A ball in `x₀ ≥ 0` grows to a ball about a far point of the axis that contains a circle of
the plane `x₀ = 0` as an equator, and stays split. -/
theorem exists_axis_ball {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ)
    (hneg : ∀ y ∈ L.2.carrier, y 0 < 0) (hK0 : ∀ y ∈ K.2.carrier, 0 < y 0) (ho : ρ ≤ o 0) :
    ∃ S > 0, ∀ t ∈ Icc (0 : ℝ) 1, IsBallSplit L K
      ((1 - t) • o + t • EuclideanSpace.single 0 S) ((1 - t) * ρ + t * Real.sqrt (S ^ 2 + 1)) := by
  have hcoord : Continuous fun y : R3 => y 0 := by fun_prop
  obtain ⟨δ, hδ, hLδ⟩ := L.2.isCompact_carrier.exists_forall_le' (a := (0 : ℝ))
    hcoord.neg.continuousOn fun y hy => neg_pos.2 (hneg y hy)
  obtain ⟨η, hη, hKη⟩ := K.2.isCompact_carrier.exists_forall_le' (a := (0 : ℝ))
    hcoord.continuousOn hK0
  obtain ⟨R, hR, hKR⟩ := K.2.exists_forall_norm_le
  set S := δ⁻¹ + R ^ 2 / η + 1
  have hS : 0 < S := by positivity
  have hSδ : 1 < S * δ := by
    have h2 : 0 ≤ R ^ 2 / η * δ := by positivity
    simp only [S, add_mul, inv_mul_cancel₀ hδ.ne', one_mul]
    linarith
  have hSη : R ^ 2 < S * η := by
    have h1 : 0 < δ⁻¹ * η := mul_pos (inv_pos.2 hδ) hη
    simp only [S, add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    linarith
  set e : R3 := EuclideanSpace.single 0 S
  set r := Real.sqrt (S ^ 2 + 1)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = S ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hrS : r < S + δ := by nlinarith
  have hKe : ∀ y ∈ K.2.carrier, ‖y - e‖ < r := fun y hy => by
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, hr2]
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    have h1 : ‖K.2 i t - e‖ ^ 2 = ‖K.2 i t‖ ^ 2 - 2 * S * K.2 i t 0 + S ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, e]
      ring
    have h2 := mul_le_mul_of_nonneg_left (hKη _ hy) hS.le
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hKR i t) 2
    nlinarith
  refine ⟨S, hS, fun t ht => ?_⟩
  show IsBallSplit L K ((1 - t) • o + t • e) ((1 - t) * ρ + t * r)
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hpos : 0 < (1 - t) * ρ + t * r := by
    rcases ht.1.eq_or_lt with rfl | h'
    · simpa using hs.pos
    · nlinarith [mul_nonneg ht' hs.pos.le, mul_pos h' hr]
  refine ⟨fun y hy => ?_, disjoint_left.2 fun y hy hy' => ?_, hpos⟩
  · have h1 := hs.1 hy
    rw [Metric.mem_ball, dist_eq_norm] at h1 ⊢
    have e1 : y - ((1 - t) • o + t • e) = (1 - t) • (y - o) + t • (y - e) := by module
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht', Real.norm_of_nonneg ht.1]
    rcases ht.1.eq_or_lt with rfl | h'
    · simpa using h1
    · nlinarith [mul_lt_mul_of_pos_left (hKe y hy) h', mul_le_mul_of_nonneg_left h1.le ht']
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy'
    have h2 := PiLp.norm_apply_le (((1 - t) • o + t • e) - y) 0
    rw [Real.norm_eq_abs] at h2
    have h3 := (le_abs_self _).trans (h2.trans hy')
    have e0 : e 0 = S := by simp [e]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0] at h3
    have h4 := hLδ y hy
    simp only [Pi.neg_apply] at h4
    rcases ht.1.eq_or_lt with rfl | h'
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left ho ht', mul_lt_mul_of_pos_left hrS h',
        mul_le_mul_of_nonneg_right ht.2 hδ.le]

/-- The ball map of an axis ball and the turn of the pencil give one product. -/
theorem prodAlong_axis_eq {S : ℝ} {hd : ∀ i j s t, L.2 i s ≠ K.2 j t}
    (he : IsBallSplit L K (EuclideanSpace.single 0 S) (Real.sqrt (S ^ 2 + 1))) :
    ∃ hsQ : Straightens (pencilTurn 1 S) L K, ∀ {a b c : ℤ} (hc : a + b = c) (x : A.space L a)
      (y : A.space K b), B.prodAlong P (pencilTurn 1 S) (preserves_pencilTurn 1 S) hd hsQ hc x y =
        B.prodAlong P (ballMap (EuclideanSpace.single 0 S) (Real.sqrt (S ^ 2 + 1)) he.pos) (preserves_ballMap _ he.pos) hd he.straightens hc x y := by
  have hsq : ∀ t, 0 < Real.sqrt ((t * S) ^ 2 + 1) := fun t => Real.sqrt_pos.2 (by positivity)
  have hab : ∀ t : ℝ, 0 < (1 : ℝ) ^ 2 + (t * S) ^ 2 := fun t => by positivity
  set φ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t =>
    ballMap (EuclideanSpace.single 0 (t * S)) (Real.sqrt ((t * S) ^ 2 + 1)) (hsq t)
  set F : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t => (φ t).symm.trans (pencilTurn 1 (t * S))
  have hsgn : ∀ t z,
      (0 < (φ t z : EuclideanSpace ℝ (Fin 4)) 0 →
        0 < (pencilTurn 1 (t * S) z : EuclideanSpace ℝ (Fin 4)) 0) ∧
      ((φ t z : EuclideanSpace ℝ (Fin 4)) 0 < 0 →
        (pencilTurn 1 (t * S) z : EuclideanSpace ℝ (Fin 4)) 0 < 0) := fun t z => by
    obtain ⟨h1, h2⟩ := ballMap_axis_sign (hsq t) (Real.sq_sqrt (by positivity)) z
    rw [pencilTurn_apply_zero (hab t), one_mul]
    exact ⟨fun hz => mul_pos (by positivity) (h1.1 hz),
      fun hz => mul_neg_of_pos_of_neg (by positivity) (h2.1 hz)⟩
  have ht : ContDiff ℝ ∞ fun t : ℝ => t * S := contDiff_id.mul contDiff_const
  have ho : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 3) (t * S) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have hr : ContDiff ℝ ∞ fun t : ℝ => Real.sqrt ((t * S) ^ 2 + 1) :=
    ((ht.pow 2).add contDiff_const).sqrt fun t => (by positivity : 0 < (t * S) ^ 2 + 1).ne'
  have hsymm := contMDiff_ballMap_family_symm ho hr hsq
  have hturn := contMDiff_pencilTurn_family (a := fun _ => 1) (b := fun t => t * S)
    contDiff_const ht hab
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => F q.1 q.2 :=
    (hturn.comp (f := fun q : ℝ × S3 => (q.1, (φ q.1).symm q.2)) (contMDiff_fst.prodMk hsymm) :)
  have hφ0 : ∀ z, φ 0 z = pencilTurn 1 0 z := fun z => by
    by_cases hz : z = Knot.spherePole
    · simp [φ, ballMap, hz, spherePole_eq_pole]
    · rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hz]
      simp [φ, ballMap, show EuclideanSpace.single (0 : Fin 3) (0 : ℝ) = 0 by ext i; simp]
  have hF0 : ∀ z, F 0 z = z := fun z => by
    show pencilTurn 1 (0 * S) ((φ 0).symm z) = _
    rw [zero_mul, ← hφ0, Diffeomorph.apply_symm_apply]
  have hφ1 : φ 1 = ballMap (EuclideanSpace.single 0 S) (Real.sqrt (S ^ 2 + 1)) he.pos := Diffeomorph.ext fun z => by simp [φ]
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, Straightens ((ballMap (EuclideanSpace.single 0 S) (Real.sqrt (S ^ 2 + 1)) he.pos).trans (F u)) L K := by
    refine fun u _ => ⟨fun w hw => exists_side_neg ?_, fun w hw => exists_side_pos ?_⟩
    · have h := disjoint_left.1 he.2.1 hw
      rw [Metric.mem_closedBall, not_le, dist_eq_norm] at h
      have h0 := (ballMap_neg_iff _ he.pos w).2 h
      refine (hsgn u _).2 ?_
      simpa [F] using h0
    · have h := he.1 hw
      rw [Metric.mem_ball, dist_eq_norm] at h
      have h0 := (ballMap_pos_iff _ he.pos w).2 h
      refine (hsgn u _).1 ?_
      simpa [F] using h0
  have eQ : (ballMap (EuclideanSpace.single 0 S) (Real.sqrt (S ^ 2 + 1)) he.pos).trans (F 1) = pencilTurn 1 S := by
    rw [← hφ1]
    exact Diffeomorph.ext fun z => by simp [F]
  refine ⟨eQ ▸ hfam 1 ⟨zero_le_one, le_rfl⟩, fun hc x y => ?_⟩
  exact B.prodAlong_eq_of_family P (preserves_ballMap _ he.pos) (hd := hd) hF hF0
    (fun u _ => (preserves_ballMap _ _).diffeomorph_symm.diffeomorph_trans
      (preserves_pencilTurn _ _)) hfam eQ _ he.straightens _ hc x y

/-- The turn of the pencil gives the product of separated links. -/
theorem prodAlong_pencil_eq {S : ℝ} (hS : 0 < S) (h : IsSeparated L K)
    (hneg : ∀ y ∈ L.2.carrier, y 0 < 0) (hK0 : ∀ y ∈ K.2.carrier, 0 < y 0)
    (hsQ : Straightens (pencilTurn 1 S) L K) {a b c : ℤ} (hc : a + b = c) (x : A.space L a)
    (y : A.space K b) :
    B.prodAlong P (pencilTurn 1 S) (preserves_pencilTurn 1 S) h.disjoint hsQ hc x y =
      P.mul h hc x y := by
  set E : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
    fun t => (pencilTurn 1 S).symm.trans (pencilTurn (1 - t) S)
  have hab' : ∀ t : ℝ, 0 < (1 - t) ^ 2 + S ^ 2 := fun t => by positivity
  have hturn := contMDiff_pencilTurn_family (a := fun t => 1 - t) (b := fun _ => S)
    (contDiff_const.sub contDiff_id) contDiff_const hab'
  have hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => E q.1 q.2 :=
    (hturn.comp (f := fun q : ℝ × S3 => (q.1, (pencilTurn 1 S).symm q.2))
      (contMDiff_fst.prodMk ((pencilTurn 1 S).symm.contMDiff.comp contMDiff_snd)) :)
  have eid : (pencilTurn 1 S).trans (E 1) = Diffeomorph.refl (𝓡 3) S3 ∞ :=
    Diffeomorph.ext fun z => by simp [E, pencilTurn_eq_refl hS]
  have hpl : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ z : S3,
      (0 < S * (z : EuclideanSpace ℝ (Fin 4)) 0 - (z : EuclideanSpace ℝ (Fin 4)) 3 →
        0 < (z : EuclideanSpace ℝ (Fin 4)) 0 →
        0 < (pencilTurn (1 - t) S z : EuclideanSpace ℝ (Fin 4)) 0) ∧
      (S * (z : EuclideanSpace ℝ (Fin 4)) 0 - (z : EuclideanSpace ℝ (Fin 4)) 3 < 0 →
        (z : EuclideanSpace ℝ (Fin 4)) 0 < 0 →
        (pencilTurn (1 - t) S z : EuclideanSpace ℝ (Fin 4)) 0 < 0) := fun {t} ht z => by
    rw [pencilTurn_apply_zero (hab' t)]
    refine ⟨fun h1 h2 => mul_pos (by positivity) ?_,
      fun h1 h2 => mul_neg_of_pos_of_neg (by positivity) ?_⟩
    · rcases ht.1.eq_or_lt with rfl | h'
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) h1.le, mul_pos (mul_pos h' hS) h2]
    · rcases ht.1.eq_or_lt with rfl | h'
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (neg_pos.2 h1).le,
          mul_pos (mul_pos h' hS) (neg_pos.2 h2)]
  have hfam' : ∀ u ∈ Icc (0 : ℝ) 1, Straightens ((pencilTurn 1 S).trans (E u)) L K := by
    refine fun u hu => ⟨fun w hw => exists_side_neg ?_, fun w hw => exists_side_pos ?_⟩
    · obtain ⟨x', hx', hlt⟩ := hsQ.left w hw
      have h1 : (pencilTurn 1 S (Knot.stereoInv w) : EuclideanSpace ℝ (Fin 4)) 0 < 0 := by
        rw [← hx', stereoInv_zero_eq]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      rw [pencilTurn_apply_zero (by positivity), mul_neg_iff] at h1
      rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
      · have h2 : (Knot.stereoInv w : EuclideanSpace ℝ (Fin 4)) 0 < 0 := by
          rw [stereoInv_zero_eq]
          exact div_neg_of_neg_of_pos (by linarith [hneg w hw]) (by positivity)
        simpa [E] using (hpl hu _).2 (by simpa using h1) h2
      · exact absurd h1 (not_lt.2 (by positivity))
    · obtain ⟨x', hx', hgt⟩ := hsQ.right w hw
      have h1 : 0 < (pencilTurn 1 S (Knot.stereoInv w) : EuclideanSpace ℝ (Fin 4)) 0 := by
        rw [← hx', stereoInv_zero_eq]
        positivity
      rw [pencilTurn_apply_zero (by positivity), mul_pos_iff_of_pos_left (by positivity)] at h1
      have h2 : 0 < (Knot.stereoInv w : EuclideanSpace ℝ (Fin 4)) 0 := by
        rw [stereoInv_zero_eq]
        have := hK0 w hw
        positivity
      simpa [E] using (hpl hu _).1 (by simpa using h1) h2
  have hsI : Straightens (Diffeomorph.refl (𝓡 3) S3 ∞) L K :=
    eid ▸ hfam' 1 ⟨zero_le_one, le_rfl⟩
  rw [← B.prodAlong_eq_of_family P (preserves_pencilTurn 1 S) (hd := h.disjoint) hE
    (fun z => by simp [E]) (fun u _ =>
      (preserves_pencilTurn _ _).diffeomorph_symm.diffeomorph_trans (preserves_pencilTurn _ _))
    hfam' eid preserves_refl hsQ hsI hc x y]
  exact B.prodAlong_refl P h hsI hc x y

/-- **With the link on the negative and the ball on the positive side of `x₀ = 0` the product is
that of separated links.** -/
theorem ballProd_eq_mul {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) (h : IsSeparated L K)
    (hneg : ∀ y ∈ L.2.carrier, y 0 < 0) (ho : ρ ≤ o 0) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) : B.ballProd P hs hc x y = P.mul h hc x y := by
  have hK0 : ∀ y ∈ K.2.carrier, 0 < y 0 := fun y hy => by
    have h1 := hs.1 hy
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at h1
    have h2 := PiLp.norm_apply_le (o - y) 0
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
    linarith [le_abs_self (o 0 - y 0)]
  obtain ⟨S, hS, hsplit⟩ := exists_axis_ball hs hneg hK0 ho
  have he : IsBallSplit L K (EuclideanSpace.single 0 S) (Real.sqrt (S ^ 2 + 1)) := by
    simpa using hsplit 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨hsQ, hQ⟩ := B.prodAlong_axis_eq P (hd := h.disjoint) he
  rw [B.ballProd_eq_of_interpolate P hs he hsplit hc x y]
  exact (hQ hc x y).symm.trans (B.prodAlong_pencil_eq P hS h hneg hK0 hsQ hc x y)

end SphereTheory

end Lasagna.GlTwo

end
