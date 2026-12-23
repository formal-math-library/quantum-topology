import Canon.Lemmas.FurtherTheory.StolzTeichner.HarmonicSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.OpenUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.Torus
import Mathlib.Analysis.Complex.Liouville

/-!
# Harmonic spinors on super Euclidean tori

The harmonic spinors on the torus with periodic spin structure are the constant ones.  For the other
three spin structures there are none except zero.

## Main results

* `FurtherTheory.SuperTorus.exists_span_eq`: the periodic spin structure.
* `FurtherTheory.SuperTorus.harmonicSpinors_eq_bot`: the other ones.
-/

open TopologicalSpace Set
open scoped ComplexConjugate ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

theorem CSManifold.Covering.isometricAt_toQuotient {P S : CSManifold.{u}} {G : Type u} [Group G]
    {X : Type u} [TopologicalSpace X] [T2Space X] (c : Covering P G X) (p : Hom P S)
    {C : PlaneChart P} (hC : c.IsSmall C.domain) {x : P.space} (hx : x ∈ C.domain) :
    PlaneChart.IsometricAt p C ((c.planeChart C hC).pullback c.toQuotient) x := by
  have hV : C.domain ≤ Opens.comap p.toContinuousMap ⊤ := fun _ _ => trivial
  refine ⟨⊤, 1, C.domain, le_rfl, c.le_over_image, hV, hx, PlaneIsometry.sends_iff.2 ?_⟩
  rw [PlaneIsometry.along_one, PlaneIsometry.one_act]
  have e := fun a : P.functions C.domain =>
    ((c.fromSmall_eq_iff hC (a := a)).1 rfl).symm.trans (P.restrict_refl _ a).symm
  exact PlanePoint.ext (e _) (e _) (e _)

namespace SuperTorus

/-- An entire function whose modulus is invariant under a lattice is constant. -/
theorem eq_of_norm_invariant {F : ℂ → ℂ} (hF : Differentiable ℂ F) {τ : ℂ} (hτ : 0 < τ.im)
    (h : ∀ (k : ℤ × ℤ) w, ‖F (k.1 + k.2 * τ + w)‖ = ‖F w‖) (w w' : ℂ) : F w = F w' := by
  refine hF.apply_eq_apply_of_bounded ?_ w w'
  let c : ℝ × ℝ → ℂ := fun x => x.1 + x.2 * τ
  have hc : Continuous c := by fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)).image
    (hF.continuous.comp hc)).isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨⟨a, b⟩, hx⟩ : ∃ x, realCoords τ w = x := ⟨_, rfl⟩
  have hw := realCoords_spec τ w hτ.ne'
  rw [hx] at hw
  refine (h (-⌊a⌋, -⌊b⌋) w).ge.trans (hC _ ⟨(Int.fract a, Int.fract b),
    ⟨⟨Int.fract_nonneg a, Int.fract_nonneg b⟩, (Int.fract_lt_one a).le, (Int.fract_lt_one b).le⟩,
    congrArg F ?_⟩)
  simp only [c, Int.fract, ← hw]
  push_cast
  ring

section Points

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- The point of the plane over the parameter `v` with the coordinate `w`. -/
def pairPoint (v : V) (w : ℂ) : joinOpens (wholeOpens V) :=
  ⟨(splitPlane p).symm (v.1, w), symm_mem_joinOpens v.2⟩

theorem exists_pairPoint (x : joinOpens (wholeOpens V)) : ∃ v w, pairPoint v w = x :=
  ⟨⟨(splitPlane p x.1).1, x.2⟩, (splitPlane p x.1).2,
    Subtype.ext ((splitPlane p).symm_apply_apply x.1)⟩

theorem act_pairPoint {τ : EuclideanSpace ℝ (Fin p) → ℂ} (hτ : ContDiffOn ℝ ∞ τ V) {s : ℤˣ × ℤˣ} (k : ℤ × ℤ) (v : V) (w : ℂ) :
    act (q := q) hτ s k (pairPoint v w) = pairPoint v (k.1 + k.2 * τ v + w) := by
  have h := splitPlane_act (q := q) hτ s k (pairPoint v w)
  have h' : splitPlane p (pairPoint v w).1 = (v.1, w) := (splitPlane p).apply_symm_apply _
  rw [h'] at h
  exact Subtype.ext ((splitPlane p).eq_symm_apply.2 h)

/-- The value in the exterior algebra of a function on the plane. -/
def valueAt (b : (wholePlane q V).functions ⊤) (v : V) (w : ℂ) :
    ExteriorAlgebra ℂ (Fin (q + 1) → ℂ) :=
  b.1 ⟨(pairPoint v w).1, pairPoint v w, trivial, rfl⟩

end Points

variable {τ : EuclideanSpace ℝ (Fin 0) → ℂ} 
  {hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))}
  {h0 : ∀ s : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ s).im} {s : ℤˣ × ℤˣ}

theorem onGlobal_act_θ (k : ℤ × ℤ) : (act (q := 0) hτ s k).onGlobal (oddCoord 0) =
    (sign s k : ℤ) • oddCoord 0 := by
  have h := congrArg PlanePoint.θ
    (standardPoint_comp_planeMap (.id _) (latticePoint (q := 0) hτ k) (sign s k))
  exact h.trans ((congrArg (· + _) (map_zero (wholeProj 0 _).onGlobal.toAlgHom)).trans (zero_add _))

/-- The coefficient of a spinor on the plane. -/
def planeCoeff (b : pointPlane.functions ⊤) (w : ℂ) : ℂ :=
  lineCoeff (valueAt (q := 0) b ⟨0, trivial⟩ w)

theorem planeCoeff_act {b : pointPlane.functions ⊤} (hb : (pointPlane.functions ⊤).parity b = -b)
    (k : ℤ × ℤ) (w : ℂ) : planeCoeff ((act (q := 0) hτ s k).onGlobal b) w =
      (sign s k : ℤ) * planeCoeff b (k.1 + k.2 * τ 0 + w) := by
  let f : pointPlane.functions ⊤ := ofSmooth 1 (applyForm lineCoeff b)
  have hf : ∀ w, pointPlane.HasValue f (pairPoint ⟨0, trivial⟩ w) (planeCoeff b w) := fun w =>
    hasValue_ofSmooth (U := ⊤) _ _ trivial
  have e : b = f * oddCoord 0 := Subtype.ext (funext fun x =>
    (eq_smul_of_involute (congrFun (congrArg Subtype.val hb) x)).trans (Algebra.smul_def _ _))
  have e' : (act (q := 0) hτ s k).onGlobal b =
      ((sign s k : ℤ) • (act hτ s k).onGlobal f) * oddCoord 0 := by
    conv_lhs => rw [e, map_mul, onGlobal_act_θ, mul_smul_comm]
    rw [smul_mul_assoc]
  have hv : pointPlane.HasValue ((act (q := 0) hτ s k).onGlobal f) (pairPoint ⟨0, trivial⟩ w)
      (planeCoeff b (k.1 + k.2 * τ 0 + w)) :=
    (hasValue_onGlobal_iff _).2 ((act_pairPoint (q := 0) hτ (s := s) k ⟨0, trivial⟩ w).symm ▸ hf _)
  rw [← Int.cast_smul_eq_zsmul ℂ] at e'
  exact lineCoeff_of_restrict_eq (p := 0 + 2) (W₀ := joinOpens (wholeOpens ⊤)) (U := ⊤) (W := ⊤)
    (h := le_rfl) e' trivial (hv.smul (U := ⊤) trivial _)

variable {a : (family (q := 0) hτ h0 s).total.functions ⊤}

theorem onGlobal_act_toQuotient (k : ℤ × ℤ) : (act (q := 0) hτ s k).onGlobal
    ((covering hτ h0 s).toQuotient.onGlobal a) = (covering hτ h0 s).toQuotient.onGlobal a :=
  (Hom.onGlobal_comp (covering hτ h0 s).toQuotient (act hτ s k) a).symm.trans
    (congrArg (fun g : Hom pointPlane _ => g.onGlobal a)
      ((covering hτ h0 s).toQuotient_comp_act (.ofAdd k)))

/-- Harmonic spinors on a torus are harmonic spinors on the plane. -/
theorem toQuotient_mem_harmonicSpinors (ha : a ∈ harmonicSpinors (family (q := 0) hτ h0 s) ⊤) :
    (covering hτ h0 s).toQuotient.onGlobal a ∈ harmonicSpinors (planes hτ h0 s) ⊤ := by
  refine ⟨?_, ?_⟩
  · exact ((covering hτ h0 s).toQuotient.onGlobal.map_parity a).symm.trans
      ((congrArg (covering hτ h0 s).toQuotient.onGlobal ha.1).trans (map_neg _ _))
  · intro C hC x hx _
    refine (PlaneChart.isHarmonicAt_restrict_iff (U := ⊤)
      (map_top (Opens.comap (covering hτ h0 s).toQuotient.toContinuousMap)).ge trivial).2
        (PlaneChart.IsHarmonicAt.pullback rfl rfl ((covering hτ h0 s).isometricAt_toQuotient
          (wholeProj 0 ⊤) ((isIsometric hτ h0 s).isSmall C hC) hx)
            (ha.2 _ ⟨C, hC, rfl⟩ _ ⟨x, hx, rfl⟩ trivial))

/-- A harmonic spinor on a torus has a constant coefficient on the plane. -/
theorem planeCoeff_eq (ha : a ∈ harmonicSpinors (family (q := 0) hτ h0 s) ⊤) (w w' : ℂ) :
    planeCoeff ((covering hτ h0 s).toQuotient.onGlobal a) w =
      planeCoeff ((covering hτ h0 s).toQuotient.onGlobal a) w' := by
  have hb := toQuotient_mem_harmonicSpinors ha
  have hk : ∀ k, _ := fun k => onGlobal_act_toQuotient (hτ := hτ) (h0 := h0) (s := s) (a := a) k
  set b := (covering hτ h0 s).toQuotient.onGlobal a
  have hb' : pointPlane.restrict (le_top : planeOpens ⊤ ≤ ⊤) b ∈
      harmonicSpinors (planes hτ h0 s) (planeOpens ⊤) :=
    restrict_mem_harmonicSpinors _ hb
  obtain ⟨F, hF, e⟩ := exists_eq_planeSpinor hb'.1
  have hd := (planeSpinor_mem_harmonicSpinors_iff hF).1 (e ▸ hb')
  have hbF : ∀ w, planeCoeff b w = F w := fun w => by
    have h := congrFun (congrArg Subtype.val e) ⟨_, pairPoint ⟨0, trivial⟩ w, trivial, rfl⟩
    refine (congrArg lineCoeff (h.trans (planeSpinor_apply hF _))).trans
      ((lineCoeff_smul _).trans ?_)
    exact congrArg (fun y : EuclideanSpace ℝ (Fin 0) × ℂ => F y.2)
      ((splitPlane 0).apply_symm_apply (0, w))
  rw [hbF, hbF]
  refine (starRingEnd ℂ).injective (eq_of_norm_invariant (F := fun w => conj (F w)) (τ := τ 0)
    (fun w => hd.differentiableAt Filter.univ_mem) (h0 ⟨0, trivial⟩) (fun k w => ?_) w w')
  have h := planeCoeff_act (hτ := hτ) (s := s) hb.1 k w
  rw [hk, hbF, hbF] at h
  rcases Int.units_eq_one_or (sign s k) with e | e <;> simp [e, h]

theorem onGlobal_toQuotient_eq (ha : a ∈ harmonicSpinors (family (q := 0) hτ h0 s) ⊤) :
    (covering hτ h0 s).toQuotient.onGlobal a =
      planeCoeff ((covering hτ h0 s).toQuotient.onGlobal a) 0 •
        (oddCoord 0 : pointPlane.functions ⊤) := by
  refine Subtype.ext (funext ?_)
  rintro ⟨_, x, -, rfl⟩
  obtain ⟨v, w, rfl⟩ := exists_pairPoint x
  obtain rfl : v = ⟨0, trivial⟩ := Subsingleton.elim _ _
  refine (eq_smul_of_involute (congrFun (congrArg Subtype.val
    (toQuotient_mem_harmonicSpinors ha).1) _)).trans ?_
  exact congrArg (· • ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 1 → ℂ)) (planeCoeff_eq ha w 0)

theorem exists_sign_eq (hs : s ≠ 1) : ∃ k, sign s k = -1 := by
  by_cases h : s.1 = 1
  · exact ⟨(0, 1), by
      simpa [sign] using (Int.units_eq_one_or s.2).resolve_left fun h' => hs (Prod.ext h h')⟩
  · exact ⟨(1, 0), by simpa [sign] using (Int.units_eq_one_or s.1).resolve_left h⟩

/-- The tori with a spin structure that is not periodic have no harmonic spinors except zero. -/
theorem harmonicSpinors_eq_bot (hs : s ≠ 1) : harmonicSpinors (family (q := 0) hτ h0 s) ⊤ = ⊥ := by
  obtain ⟨k, hk⟩ := exists_sign_eq hs
  refine (Submodule.eq_bot_iff _).2 fun a ha => (covering hτ h0 s).injective_onGlobal ?_
  have h₁ := planeCoeff_act (hτ := hτ) (s := s) (toQuotient_mem_harmonicSpinors ha).1 k 0
  have h₂ := planeCoeff_eq ha (k.1 + k.2 * τ 0 + 0) 0
  have h₃ := onGlobal_toQuotient_eq ha
  rw [onGlobal_act_toQuotient, hk] at h₁
  generalize (covering hτ h0 s).toQuotient.onGlobal a = b at h₁ h₂ h₃ ⊢
  have h₄ : planeCoeff b 0 = 0 := by
    rw [h₂, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h₁
    exact self_eq_neg.1 h₁
  rw [h₄, zero_smul] at h₃
  exact h₃.trans (map_zero _).symm

/-- On the tori with the periodic spin structure the harmonic spinors are the constant ones. -/
theorem exists_span_eq : ∃ e : (family (q := 0) hτ h0 1).total.functions ⊤,
    (covering hτ h0 1).toQuotient.onGlobal e = (oddCoord 0 : pointPlane.functions ⊤) ∧
      harmonicSpinors (family (q := 0) hτ h0 1) ⊤ = Submodule.span ℂ {e} := by
  let c := covering (q := 0) hτ h0 1
  have hi : ∀ k, (c.act k).onGlobal (oddCoord 0 : pointPlane.functions ⊤) = oddCoord 0 :=
      fun k => by
    refine (onGlobal_act_θ k.toAdd).trans ?_
    rw [show sign 1 k.toAdd = 1 by simp [sign], Units.val_one, one_smul]
  have he := c.onGlobal_descFunction _ hi
  let e : (family (q := 0) hτ h0 1).total.functions ⊤ := c.descFunction _ hi
  refine ⟨e, he, le_antisymm (fun a ha => Submodule.mem_span_singleton.2
    ⟨planeCoeff (c.toQuotient.onGlobal a) 0, c.injective_onGlobal ?_⟩) ?_⟩
  · refine (map_smul c.toQuotient.onGlobal.toAlgHom _ _).trans ?_
    rw [he]
    exact (onGlobal_toQuotient_eq ha).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨c.injective_onGlobal ?_, ?_⟩
    · refine (c.toQuotient.onGlobal.map_parity e).trans ?_
      refine Eq.trans ?_ (map_neg c.toQuotient.onGlobal.toAlgHom e).symm
      rw [he]
      exact parity_oddCoord 0
    · rintro D ⟨C, ⟨U, hU, rfl⟩, rfl⟩ y hy -
      refine ⟨fun _ => 1, ?_⟩
      filter_upwards [(c.image U).2.mem_nhds hy] with y hy
      obtain ⟨w, hw, -⟩ := (c.planeChart (smallChart U) hU).coords.conj y hy
      refine ⟨w, 0, hw, ⟨c.image U, le_top, le_rfl, 1, hy, ?_, ?_⟩, hasFDerivAt_const 1 w,
        dirac_eq_zero_iff_apply.2 (by simp)⟩
      · have h := c.quotient.hasValue_algebraMap hy 1
        rwa [map_one] at h
      · refine (c.fromSmall_onGlobal hU e).symm.trans ((congrArg (fun b => c.fromSmall hU
          (pointPlane.restrict le_top b)) he).trans ?_)
        exact ((one_mul _).trans (c.quotient.restrict_refl _ _)).symm

end SuperTorus

end FurtherTheory

end
