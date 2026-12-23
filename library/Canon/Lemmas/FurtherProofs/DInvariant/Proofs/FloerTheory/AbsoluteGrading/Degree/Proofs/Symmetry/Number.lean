import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Pushforward
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Existence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Turns

/-!
# The numbers of the symmetries

The number of a symmetry is the mean over the orientations of that of its change of tether, less a
quarter of its turns.  The numbers compose with the form of the classes and the crossed
homomorphism of the windings.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.orientNumber`: the
  number for orientations.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.symmetryNumber`: the
  number.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.pairing_orientTether`:
  two changes of tether.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.symmetryNumber_mul`:
  **the law**. -/

open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.Increment FloerAnalysis.TransverseField
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

namespace Symmetry

variable {n : ℕ} {M : GradingModel n}

/-- The class of a difference of vectors. -/
theorem _root_.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.classMap_sub (M : GradingModel n)
    (v w : Vec n) : M.classMap ℚ (v - w) = M.classMap ℚ v - M.classMap ℚ w := by
  rw [sub_eq_add_neg, sub_eq_add_neg, M.classMap_add, M.classMap_neg]

/-- The standard tether for orientations is that of the identity. -/
theorem orientTether_one (ε : Fin n → Bool) : orientTether ε (1 : Symmetry M) = M.tether ε := by
  have e := tether_one (M := M)
  simp only [orientTether, e, show (1 : Symmetry M).base = M.baseAngle from rfl]
  rfl

/-- The cycle of a change does not depend on the orientations. -/
theorem tetherCycle_orientTether (ε : Fin n → Bool) (a b : Symmetry M) :
    tetherCycle (orient ε M.circle) (orientTether ε a) (orientTether ε b) =
      tetherCycle M.circle a.tether b.tether := by
  simp only [tetherCycle, orientTether, arcs_orient]
  rfl

/-- The class of a change. -/
theorem chainClass_between (a b : Symmetry M) :
    FloerTheory.AbsoluteGrading.chainClass (tetherCycle M.circle a.tether b.tether) =
      M.classMap ℚ b.tetherVector - M.classMap ℚ a.tetherVector := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨u, rfl⟩ := cls_surjective c
  rw [LinearMap.sub_apply, classMap_tetherVector, classMap_tetherVector]
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Rat.cast_sub, sub_mul, chainClass_mul_increment (isCycle_between a b),
    chainClass_mul_increment (isCycle_cycle a), chainClass_mul_increment (isCycle_cycle b)]
  have hf : Continuous fun p => (u p : ℂ) := continuous_subtype_val.comp u.continuous
  have hc : ∀ k, Continuous (M.circle k) := fun k => (M.circle_attaching.1 k).contMDiff.continuous
  simp only [cycle, tetherCycle, map_add, map_sub,
    chainIncrement_arcs hf (coe_circle_ne_zero u) hc]
  simp only [tether, GradingModel.tether, signAngle_true]
  have split : ∀ k,
      increment (fun x => (u (M.circle k (Circle.exp x)) : ℂ)) (b.base k) (a.base k) +
      increment (fun x => (u (M.circle k (Circle.exp x)) : ℂ)) (a.base k) (M.baseAngle k) =
      increment (fun x => (u (M.circle k (Circle.exp x)) : ℂ)) (b.base k) (M.baseAngle k) :=
    fun k => increment_add (p := -(|b.base k| + |a.base k| + |M.baseAngle k|))
      (q := |b.base k| + |a.base k| + |M.baseAngle k|)
      (hf.comp ((hc k).comp Circle.exp.continuous)).continuousOn
      (fun x _ => coe_circle_ne_zero u _)
      (abs_le.1 (by linarith [abs_nonneg (a.base k), abs_nonneg (M.baseAngle k)]))
      (abs_le.1 (by linarith [abs_nonneg (b.base k), abs_nonneg (M.baseAngle k)]))
      (abs_le.1 (by linarith [abs_nonneg (b.base k), abs_nonneg (a.base k)]))
  rw [← Finset.sum_congr rfl fun k _ => split k, Finset.sum_add_distrib]
  ring

/-- The number of the change of tether for orientations. -/
def orientNumber (ε : Fin n → Bool) (s : Symmetry M) : ℚ :=
  changePair (exists_isChangeData ε (toFinite ({1, s} : Set (Symmetry M)))).choose ε 1 s

/-- It is read in any data. -/
theorem orientNumber_eq {ε : Fin n → Bool} {Y : Set (Symmetry M)} {I : IndexData M.Surface}
    (h : IsChangeData ε Y I) {s : Symmetry M} (h1 : 1 ∈ Y) (hs : s ∈ Y) :
    orientNumber ε s = changePair I ε 1 s :=
  changePair_congr (exists_isChangeData ε (toFinite ({1, s} : Set (Symmetry M)))).choose_spec h
    (Or.inl rfl) (Or.inr rfl) h1 hs

/-- The pairing of two changes. -/
theorem pairing_orientTether {ε : Fin n → Bool} {Y : Set (Symmetry M)} {I : IndexData M.Surface}
    (h : IsChangeData ε Y I) {a b c d : Symmetry M} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y)
    (hd : d ∈ Y) :
    FloerTheory.AbsoluteGrading.pairing I.push I.time (tetherCycle (orient ε M.circle)
        (orientTether ε a) (orientTether ε b))
        (tetherCycle (orient ε M.circle) (orientTether ε c) (orientTether ε d)) =
      (omega (d.tetherVector - c.tetherVector) (b.tetherVector - a.tetherVector) : ℤ) := by
  obtain ⟨-, -, -, -, hfin, hdim⟩ := exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching
  rw [pairing_eq_neg_form M.isDualPair M.circle_attaching M.dual_attaching hdim M.form_spec.1
      h.index.push h.index.ne_zero
      (isPushable_tetherCycle h.system (h.tether a ha) (h.tether b hb))
      (isPushable_tetherCycle h.system (h.tether c hc) (h.tether d hd))
      (chainBoundary_tetherCycle (h.tether a ha) (h.tether b hb))
      (chainBoundary_tetherCycle (h.tether c hc) (h.tether d hd)),
    tetherCycle_orientTether, tetherCycle_orientTether, chainClass_between, chainClass_between]
  rw [M.form_spec.2.1.neg_eq, ← M.form_classMap]
  simp only [M.classMap_sub]

/-- **The number of a product** for orientations. -/
theorem orientNumber_mul (ε : Fin n → Bool) (s t : Symmetry M) :
    orientNumber ε (s * t) = orientNumber ε s + orientNumber (s.pullOrient ε) t +
      ((M.tetherTurns (s * t).map : ℚ) - M.tetherTurns t.map - M.tetherTurns s.map) / 4 +
      (omega (classMatrix (M.reading s.map : Aut n) *ᵥ t.tetherVector) s.tetherVector : ℤ) -
      (omega (windingCrossed (M.reading s.map))
        (classMatrix (M.reading s.map : Aut n) *ᵥ t.tetherVector) : ℤ) := by
  set ε' := s.pullOrient ε
  obtain ⟨J₀, hJ₀⟩ := exists_isChangeData ε' (toFinite ({1, t} : Set (Symmetry M)))
  obtain ⟨J, I, hJ, hI, hg', hT, htime, hpush⟩ := s.exists_carriedData hJ₀
  obtain ⟨K, hK⟩ := exists_isChangeData ε (toFinite ({1, s, s * t} : Set (Symmetry M)))
  have hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.map p : ℂ →L[ℝ] ℂ).det :=
    fun p => s.mem.1 p (mem_univ p)
  have hs' : s ∈ (s * ·) '' ({1, t} : Set (Symmetry M)) := ⟨1, Or.inl rfl, mul_one s⟩
  have hst : s * t ∈ (s * ·) '' ({1, t} : Set (Symmetry M)) := ⟨t, Or.inr rfl, rfl⟩
  -- the second change in the carried data
  have τeq : ∀ a : Symmetry M, (⟨reparamAngles s.perm (s.orientLift ε)
      (Tether.map s.map (orientTether ε' a)).base, (Tether.map s.map (orientTether ε' a)).chain⟩ :
        Tether M.Surface n) = orientTether ε (s * a) := fun a => by
    rw [show (Tether.map s.map (orientTether ε' a)).base = (orientTether ε' a).base from rfl,
      s.reparamAngles_orient ε a, s.map_orientTether_chain ε ε' a]
  have e₁ : changeNumber I (fun k => s.map ∘ orient ε' M.circle k)
      (Tether.map s.map (orientTether ε' 1)) (Tether.map s.map (orientTether ε' t)) =
      changePair K ε s (s * t) := by
    rw [(s.isReparametrised_orient ε).changeNumber_eq hI.index hI.system hg' (hT 1 (Or.inl rfl))
        (hT t (Or.inr rfl)), τeq, τeq, mul_one,
      changePair_congr hK hI (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hs' hst, changePair]
  have e₂ := changeNumber_carry hdet hJ.index hI.index (hI.sect_eq.trans hJ.sect_eq.symm)
    (hJ.sect_eq ▸ M.isFixedNearZeros s.mem) hJ.system hg'
    (contMDiff_orient (fun k => (M.circle_attaching.1 k).contMDiff) ε') (hJ.tether 1 (Or.inl rfl))
    (hJ.tether t (Or.inr rfl)) htime hpush
  rw [e₁, hJ.sect_eq, shiftedTurns_orientTether s.mem, shiftedTurns_orientTether s.mem,
    tetherCycle_orientTether,
    tether_one, show tetherCycle M.circle (M.tether fun _ => true) t.tether = t.cycle from rfl,
    chainIncrement_shift s.mem (chainClass_moved (s := s.map) (isCycle_cycle t)).1,
    (chainClass_moved (s := s.map) (isCycle_cycle t)).2, ← classMap_tetherVector,
    pushClass_classMap s.mem, M.form_classMap, show changeNumber J (orient ε' M.circle) (orientTether ε' 1)
      (orientTether ε' t) = orientNumber ε' t from
      (orientNumber_eq hJ (Or.inl rfl) (Or.inr rfl)).symm] at e₂
  have h1 : M.tetherTurns (1 : Symmetry M).map = 0 := by
    refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    have e := shiftedTurns_orientTether (1 : Symmetry M).mem (fun _ => true) (1 : Symmetry M)
    rw [orientTether_one, ← mul_map, mul_one, sub_self, zero_mul] at e
    rw [tetherTurns_mul_two_pi (1 : Symmetry M).mem, Int.cast_zero, zero_mul]
    exact Eq.trans (by congr 1) e
  rw [show (1 : Symmetry M).map.trans s.map = (s * 1).map from rfl, mul_one] at e₂
  have e₃ : changePair K ε s (s * t) = orientNumber ε' t +
      ((M.tetherTurns (s * t).map : ℚ) - M.tetherTurns t.map - M.tetherTurns s.map) / 4 -
      (omega (windingCrossed (M.reading s.map))
        (classMatrix (M.reading s.map : Aut n) *ᵥ t.tetherVector) : ℤ) := by
    refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [h1] at e₂
    push_cast at e₂ ⊢
    linear_combination e₂
  rw [orientNumber_eq hK (Or.inl rfl) (Or.inr (Or.inr rfl)),
    orientNumber_eq hK (Or.inl rfl) (Or.inr (Or.inl rfl)), changePair,
    changeNumber_trans hK.index hK.system (hK.tether 1 (Or.inl rfl))
      (hK.tether s (Or.inr (Or.inl rfl))) (hK.tether _ (Or.inr (Or.inr rfl))),
    pairing_orientTether hK (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl)), ← changePair, ← changePair, e₃, tetherVector_mul, add_sub_cancel_left,
    tetherVector_one, sub_zero]
  ring

/-- **The number of a symmetry.** -/
def symmetryNumber (s : Symmetry M) : ℚ :=
  (∑ ε, orientNumber ε s) / (Fintype.card (Fin n → Bool) : ℚ) - (M.tetherTurns s.map : ℚ) / 4

/-- **The law.** -/
theorem symmetryNumber_mul (s t : Symmetry M) :
    symmetryNumber (s * t) = symmetryNumber s + symmetryNumber t +
      (omega (classMatrix (M.reading s.map : Aut n) *ᵥ t.tetherVector) s.tetherVector : ℤ) -
      (omega (windingCrossed (M.reading s.map))
        (classMatrix (M.reading s.map : Aut n) *ᵥ t.tetherVector) : ℤ) := by
  have h : (Fintype.card (Fin n → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [symmetryNumber, orientNumber_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    s.pullOrient_bijective.sum_comp fun ε => orientNumber ε t]
  field_simp
  ring

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
