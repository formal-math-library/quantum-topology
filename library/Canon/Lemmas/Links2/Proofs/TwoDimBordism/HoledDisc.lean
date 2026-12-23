/-
The discs with round holes as bordisms: the normal forms of genus zero.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.PlanarHoles
import Canon.Lemmas.Links2.Proofs.TwoDimBordism.Models
import Canon.Other.Proofs.Lemmas.TQFT.Surface.HoledDiscBordism
import Canon.Published2.TwoDimBordism.NormalForm

/-!
# Discs with round holes as bordisms

The proofs read a disc with round holes as a bordism from `p` circles to `q` circles, for any way of
dividing and numbering its boundary circles.  It is connected of genus zero, so its class is the
official normal form of genus zero with `p` incoming and `q` outgoing circles.

## Main results

* `Published2.Links.TwoDimBordism.hasEulerChar_holedDisc`,
  `Published2.Links.TwoDimBordism.isConnected_holedDisc`: the topology of a disc with round holes.
* `Published2.Links.TwoDimBordism.map_homMk_bordism`: the bordism is the normal form.
-/

open BordismB CategoryTheory MonoidalCategory Set Metric
open BordismB.ClosedOrientedManifold (ofOther)
open Published2.Links.Bordism (official toOfficial circlePowerIso)

noncomputable section

namespace Published2.Links.TwoDimBordism

/-! ### The topology of a disc with round holes -/

variable {n : ℕ} (D : Canon.Manifold.HoledDisc n)

/-- A radial map of the plane that keeps the unit disc and moves the disc of radius `2` into the one
of radius `3 / 2`. -/
def squeeze (v : ℂ) : ℂ :=
  (3 / (2 + ‖v‖) : ℝ) * v

theorem norm_squeeze (v : ℂ) : ‖squeeze v‖ = 3 * ‖v‖ / (2 + ‖v‖) := by
  have h : 0 < 2 + ‖v‖ := by positivity
  rw [squeeze, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

theorem continuous_squeeze : Continuous squeeze := by
  have h : ∀ v : ℂ, 2 + ‖v‖ ≠ 0 := fun v => by positivity
  unfold squeeze
  fun_prop (disch := exact h _)

theorem injective_squeeze : Function.Injective squeeze := fun v w h => by
  have hv : 0 < 2 + ‖v‖ := by positivity
  have hw : 0 < 2 + ‖w‖ := by positivity
  have hn : ‖v‖ = ‖w‖ := by
    have h' := congrArg norm h
    rw [norm_squeeze, norm_squeeze, div_eq_div_iff hv.ne' hw.ne'] at h'
    linarith
  rw [squeeze, squeeze, hn] at h
  exact mul_left_cancel₀ (by exact_mod_cast (by positivity : (3 / (2 + ‖w‖) : ℝ) ≠ 0)) h

theorem image_squeeze_ball : squeeze '' ball 0 1 = ball 0 1 := by
  ext u
  rw [mem_ball_zero_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    rw [norm_squeeze, div_lt_one (by positivity)]
    linarith
  · intro hu
    have h3 : 0 < 3 - ‖u‖ := by linarith
    have hn : ‖(2 / (3 - ‖u‖) : ℝ) * u‖ = 2 * ‖u‖ / (3 - ‖u‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    refine ⟨(2 / (3 - ‖u‖) : ℝ) * u, ?_, ?_⟩
    · rw [mem_ball_zero_iff, hn, div_lt_one h3]
      linarith
    · rw [squeeze, hn, ← mul_assoc, ← Complex.ofReal_mul]
      have : 3 / (2 + 2 * ‖u‖ / (3 - ‖u‖)) * (2 / (3 - ‖u‖)) = 1 := by
        field_simp
        ring
      rw [this, Complex.ofReal_one, one_mul]

/-- The discs about the centres of the holes. -/
def hole (i : Fin n) (v : ℂ) : ℂ :=
  D.centre i + D.radius * squeeze v

theorem isHoleFamily : FloerLinks.GrigsbyNi.IsHoleFamily D.outer (hole D) := by
  have hr : (D.radius : ℂ) ≠ 0 := by exact_mod_cast D.radius_pos.ne'
  have hn : ∀ v ∈ closedBall (0 : ℂ) 2, ‖(D.radius : ℂ) * squeeze v‖ < 2 * D.radius := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg D.radius_pos.le, norm_squeeze, mul_comm 2]
    refine mul_lt_mul_of_pos_left ?_ D.radius_pos
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨fun i => ?_, fun i j v hv w hw h => ?_, fun i v hv => ?_⟩
  · exact (continuous_const.add (continuous_const.mul continuous_squeeze)).continuousOn
  · by_cases hij : i = j
    · subst hij
      exact ⟨rfl, injective_squeeze (mul_left_cancel₀ hr (add_left_cancel h))⟩
    · have h1 : D.centre i - D.centre j = D.radius * squeeze w - D.radius * squeeze v := by
        have h' : D.centre i + D.radius * squeeze v = D.centre j + D.radius * squeeze w := h
        linear_combination h'
      have h2 := norm_sub_le (D.radius * squeeze w) (D.radius * squeeze v)
      rw [← h1] at h2
      linarith [D.separated i j hij, hn v hv, hn w hw]
  · have h2 := norm_add_le (D.centre i) (D.radius * squeeze v)
    change ‖D.centre i + D.radius * squeeze v‖ < _
    linarith [D.inside i, hn v hv, D.radius_pos, norm_nonneg (D.centre i)]

theorem image_hole (i : Fin n) : hole D i '' ball 0 1 = ball (D.centre i) D.radius := by
  have h : hole D i = (fun u : ℂ => D.centre i + D.radius * u) ∘ squeeze := rfl
  rw [h, image_comp, image_squeeze_ball]
  have hr := D.radius_pos
  have hr' : (D.radius : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext z
  rw [mem_ball_iff_norm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_ball_zero_iff] at hu
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hu
  · intro hz
    refine ⟨(z - D.centre i) / D.radius, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
      exact hz
    · change D.centre i + D.radius * ((z - D.centre i) / D.radius) = z
      rw [mul_div_cancel₀ _ hr', add_sub_cancel]

theorem holedDisc_eq : FloerLinks.GrigsbyNi.holedDisc D.outer (hole D) = D.carrier := by
  ext z
  simp only [FloerLinks.GrigsbyNi.holedDisc, image_hole, mem_sdiff, mem_closedBall_zero_iff,
    mem_iUnion, mem_ball_iff_norm, not_exists, not_lt, Canon.Manifold.HoledDisc.carrier,
    mem_ofPred_eq]
  exact and_comm

/-- A disc with `n` round holes has the Euler characteristic `1 - n`. -/
theorem hasEulerChar_holedDisc : Canon.HasEulerChar D.carrier (1 - n) := by
  rw [← holedDisc_eq]
  exact (isHoleFamily D).hasEulerChar_holedDisc D.outer_pos.le

/-- A disc with round holes is connected. -/
theorem isConnected_holedDisc : IsConnected D.carrier := by
  refine ⟨⟨D.outer, fun i => ?_, ?_⟩, holedDisc_eq D ▸ (isHoleFamily D).isPreconnected_holedDisc⟩
  · have h1 := norm_sub_norm_le (D.outer : ℂ) (D.centre i)
    rw [Complex.norm_real, Real.norm_of_nonneg D.outer_pos.le] at h1
    linarith [D.inside i, D.radius_pos, norm_nonneg (D.centre i)]
  · rw [Complex.norm_real, Real.norm_of_nonneg D.outer_pos.le]

/-! ### The normal form -/

/-- The in-part of the normal form is connected of genus zero. -/
theorem counts_inPart (m : ℕ) : Hom.compCount (Published2.TwoDimBordism.inPart m) = 1 ∧
    Hom.genusSum (Published2.TwoDimBordism.inPart m) = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨compCount_mk_disc, genusSum_mk_disc⟩
  | one => exact ⟨(isGeometric_rightUnitor circle).compCount_hom.trans
      (card_circles_tensorPow_circle 1), (isGeometric_rightUnitor circle).genusSum_hom⟩
  | more m _ ih =>
    have h := Published2.TwoDimBordism.counts_whiskerLeft_comp_pants ih.1
    exact ⟨h.1, h.2.trans ih.2⟩

/-- The out-part of the normal form is connected of genus zero. -/
theorem counts_outPart (m : ℕ) : Hom.IsInSurjective (Published2.TwoDimBordism.outPart m) ∧
    Hom.compCount (Published2.TwoDimBordism.outPart m) = 1 ∧
      Hom.genusSum (Published2.TwoDimBordism.outPart m) = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨isInSurjective_mk_cap, compCount_mk_cap, genusSum_mk_cap⟩
  | one =>
    have h := (isGeometric_rightUnitor circle).symm
    exact ⟨h.isInSurjective_hom, h.compCount_hom.trans card_circles_circle, h.genusSum_hom⟩
  | more m _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := Published2.TwoDimBordism.counts_copants_comp_whiskerLeft ih.1 ih.2.1
    exact ⟨h₁, h₂, h₃.trans ih.2.2⟩

/-- The normal form of genus `g` is connected of genus `g`. -/
theorem counts_normalForm (p g q : ℕ) :
    Hom.compCount (Published2.TwoDimBordism.normalForm p g q) = 1 ∧
      Hom.genusSum (Published2.TwoDimBordism.normalForm p g q) = g := by
  obtain ⟨h₁, h₂⟩ := counts_inPart p
  obtain ⟨h₃, h₄, h₅⟩ := counts_outPart q
  have hm := Hom.compCount_comp_eq_one (compCount_handlePow g) h₃
  have hc := Hom.compCount_comp_eq_one h₁ ((isInSurjective_handlePow g).comp h₃)
  refine ⟨hc, ?_⟩
  have e₁ := Hom.genusSum_comp (handlePow g) (Published2.TwoDimBordism.outPart q)
  have e₂ := Hom.genusSum_comp (Published2.TwoDimBordism.inPart p)
    (handlePow g ≫ Published2.TwoDimBordism.outPart q)
  rw [hm, compCount_handlePow, h₄, genusSum_handlePow, h₅, card_circles_circle] at e₁
  rw [hc, hm, h₁, h₂, card_circles_circle] at e₂
  rw [Published2.TwoDimBordism.normalForm]
  omega

/-- An equality of closed manifolds comes from a diffeomorphism. -/
theorem isGeometric_eqToIso {M N : ClosedOrientedManifold 1} (h : M = N) :
    IsGeometric (eqToIso h) := by
  subst h
  exact isGeometric_refl M

/-- The isomorphism between `m` circles of the proofs and `m` official circles comes from a
diffeomorphism. -/
theorem isGeometric_circlePowerIso (m : ℕ) : IsGeometric (circlePowerIso m) := by
  have hshift : ∀ m, IsGeometric (FrobeniusSchur.tensorPowShift circle m) := by
    intro m
    induction m with
    | zero => exact (isGeometric_leftUnitor circle).trans (isGeometric_rightUnitor circle).symm
    | succ m ih => exact (isGeometric_associator _ _ _).trans (ih.whiskerLeft circle)
  induction m with
  | zero => exact isGeometric_refl _
  | succ m ih =>
    have h : IsGeometric (Functor.Monoidal.μIso (toOfficial 1) (Canon.TQFT.circlePower m)
        Canon.Bord.circle) := isGeometric_isoOfDiffeo _ (Bordism.preserves_sumRefl _ _)
    exact h.symm.trans ((ih.tensor (isGeometric_eqToIso _)).trans (hshift m))

/-- There are `m` circles. -/
theorem card_circlePower (m : ℕ) : Fintype.card
    (ConnectedComponents ((toOfficial 1).obj (Canon.TQFT.circlePower m)).carrier) = m :=
  (isGeometric_circlePowerIso m).card_circles_eq.trans (card_circles_tensorPow_circle m)

/-- **Discs with round holes.**  A disc with round holes as a bordism from `p` to `q` circles, with
its boundary circles divided and numbered in any way, is officially the normal form of genus zero
with `p` incoming and `q` outgoing circles. -/
theorem map_homMk_bordism {p q : ℕ} (c : Fin p → Option (Fin n)) (d : Fin q → Option (Fin n))
    (h : Function.Bijective (Sum.elim c d)) :
    (toOfficial 1).map (Canon.Bord.homMk (X := Canon.TQFT.circlePower p)
        (Y := Canon.TQFT.circlePower q) (D.bordism c d h)) ≫ (circlePowerIso q).hom =
      (circlePowerIso p).hom ≫ Published2.TwoDimBordism.normalForm p 0 q := by
  rw [← Iso.eq_comp_inv, Category.assoc]
  obtain ⟨h₁, h₂⟩ := counts_normalForm p 0 q
  have hp := isGeometric_circlePowerIso p
  have hq := (isGeometric_circlePowerIso q).symm
  have hc : ConnectedSpace (official (D.bordism c d h)).carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_holedDisc D)
  refine (Published2.TwoDimBordism.mk_eq_iff_of_counts (g := 0) ?_ ?_ _).2 ⟨hc, fun x => ?_⟩
  · exact (hp.compCount_hom_comp _).trans ((hq.compCount_comp_hom _).trans h₁)
  · exact (hp.genusSum_hom_comp _).trans ((hq.genusSum_comp_hom _).trans h₂)
  · have hn : p + q = n + 1 := by
      simpa using Fintype.card_of_bijective h
    have hg : ∀ g : ℕ, 2 - 2 * (g : ℤ) - (p + q : ℕ) = 1 - n → g = 0 := by omega
    have hχ := (isOfType_carrier_of_connectedSpace (M := (toOfficial 1).obj _)
      (N := (toOfficial 1).obj _) (official (D.bordism c d h)) x).hasEulerChar
    rw [card_circlePower, card_circlePower] at hχ
    exact hg _ (hχ.unique (hasEulerChar_holedDisc D))

end Published2.Links.TwoDimBordism
