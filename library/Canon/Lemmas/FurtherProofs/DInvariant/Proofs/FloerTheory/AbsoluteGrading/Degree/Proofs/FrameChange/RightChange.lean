import Canon.Lemmas.FloerTheory.AbsoluteGrading.Algebra.TetherChange
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ReparametrisedValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Dual.Value
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameChange.Data
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Action

/-!
# The moved system parametrised by a symmetry

For `s` and `s` after a symmetry `k`, both in general position, the moved systems have the same
circles.  The class of a generator changes by the moved class of the change of tether, its number by
the number of the symmetry less the forms of the class with the crossed vector and with the class
of the generator, and the frame by the reading.  So where the classes reach the centre the value is
the same.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.positionClass_trans_symmetry`:
  the class.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.meanNumber_trans_symmetry`: the
  number.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasValue.trans_symmetry`: **the
  value.** -/

open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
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

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {k : Symmetry M} {x : SymmetricProductSpace M.Surface n} {θ φ : Fin n → ℝ}
  {ε ε' : Fin n → Bool} {I : IndexData M.Surface}

/-- The crossed vector of the moved change. -/
theorem classMap_moved_tetherVector (hs : s ∈ M.fixedGroup) :
    M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector) =
      M.pushClass s (FloerTheory.AbsoluteGrading.chainClass (tetherCycle M.circle (M.tether fun _ =>
          true) k.tether)) := by
  rw [← pushClass_classMap hs, Symmetry.classMap_tetherVector]
  rfl

/-- The moved circles have the same span. -/
theorem movedSpan_trans_symmetry :
    M.movedSpan (k.map.trans s) ℚ = M.movedSpan s ℚ := by
  rw [← map_movedSpan, ← map_standardSpan (s := s)]
  congr 1
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    show circleClass ℚ _ ∈ M.standardSpan ℚ
    rw [Symmetry.circleClass_moved k i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := k.perm.surjective j
    show circleClass ℚ _ ∈ M.movedSpan k.map ℚ
    have e := congrArg (fun c => (k.turnSign i : ℚ) • c) (Symmetry.circleClass_moved k i)
    simp only [smul_smul] at e
    rw [show (k.turnSign i : ℚ) * k.turnSign i = 1 by exact_mod_cast k.turnSign_mul_self i,
      one_smul] at e
    rw [← e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The change of the winding vector lies in the moved span up to twice the class. -/
theorem windingChange_mem (hs : s ∈ M.fixedGroup) :
    M.classMap ℚ (frameWinding (M.reading (k.map.trans s))) -
        M.classMap ℚ (frameWinding (M.reading s)) -
      (2 : ℚ) • M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector) ∈
        M.movedSpan s ℚ := by
  rw [← M.classMap_sub, M.reading_trans s hs k.map k.mem, frameWinding_mul_sub,
    ← pushClass_classMap hs, ← pushClass_classMap hs, ← map_smul, ← map_sub,
    show (2 : ℚ) • M.classMap ℚ k.tetherVector = M.classMap ℚ ((2 : ℤ) • k.tetherVector) by
      rw [two_smul, two_zsmul, M.classMap_add],
    ← M.classMap_sub, ← map_standardSpan (s := s)]
  refine Submodule.mem_map_of_mem (Submodule.sum_mem _ ?_)
  rintro (i | i) -
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [k.winding_mem i, Int.cast_zero, zero_smul]
    exact zero_mem _

/-- The corresponding angles give the same point. -/
theorem mk_moved_reparam
    (hφ : SymmetricProductSpace.mk (fun j => M.movedCircle (k.map.trans s) j (Circle.exp (φ j))) =
      x) :
    SymmetricProductSpace.mk (fun j => M.movedCircle s j
      (Circle.exp (reparamAngles k.perm k.lift φ j))) = x := by
  rw [← hφ]
  exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨k.perm, funext fun l => congrArg s (k.isReparametrised.apply_angles φ l).symm⟩

/-- **The class** in the second pair. -/
theorem positionClass_trans_symmetry (hs : s ∈ M.fixedGroup)
    (hI : M.IsPairData s x (fun _ => true) ε' I) {J : IndexData M.Surface} {δ : Fin n → Bool}
    (hJ : M.IsPairData (k.map.trans s) x (fun _ => true) δ J)
    (hθ : SymmetricProductSpace.mk (fun j => M.circle j (Circle.exp (θ j))) = x)
    (hφ : SymmetricProductSpace.mk (fun j => M.movedCircle (k.map.trans s) j (Circle.exp (φ j))) =
      x) :
    M.positionClass (k.map.trans s) θ φ =
      M.positionClass s θ (reparamAngles k.perm k.lift φ) -
        M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector) := by
  obtain rfl : SymmetricProductSpace.mk (fun j => M.circle j (Circle.exp (θ j))) = x := hθ
  have hx' := mk_moved_reparam (s := s) (k := k) hφ
  have hc₁ := IsPairData.isCycle hJ rfl hφ
  have hc₀ := IsPairData.isCycle hI rfl hx'
  have hb := Symmetry.isCycle_between 1 k
  rw [Symmetry.tether_one] at hb
  obtain ⟨hc₂, e₂⟩ := chainClass_moved (s := s) hb
  rw [classMap_moved_tetherVector hs, ← e₂]
  refine LinearMap.ext fun c => ?_
  obtain ⟨u, rfl⟩ := cls_surjective c
  rw [LinearMap.sub_apply, positionClass, positionClass]
  refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [Rat.cast_sub, sub_mul, chainClass_mul_increment hc₁, chainClass_mul_increment hc₀,
    chainClass_mul_increment hc₂]
  set f : M.Surface → ℂ := fun p => (u p : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp u.continuous
  have hgc : ∀ j, Continuous (M.movedCircle s j) :=
    (M.isCurveFamily_movedCircle s).continuous
  set G : Fin n → ℝ → ℂ := fun j t => f (M.movedCircle s j (Circle.exp t))
  have hG : ∀ j, Continuous (G j) := fun j => hf.comp ((hgc j).comp Circle.exp.continuous)
  have e₁ : chainIncrement f (arcs (M.movedCircle (k.map.trans s)) M.baseAngle φ) =
      ∑ j, increment (G j) (k.base j) (reparamAngles k.perm k.lift φ j) := by
    rw [chainIncrement_arcs hf (coe_circle_ne_zero u)
      (M.isCurveFamily_movedCircle (k.map.trans s)).continuous]
    conv_rhs => rw [← Equiv.sum_comp k.perm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hH := (k.isReparametrised.contDiff j).continuous
    simp only [Symmetry.base, reparamAngles, Equiv.symm_apply_apply]
    obtain ⟨p, q, hpq⟩ := bddBelow_bddAbove_iff_subset_Icc.1
      ⟨(isCompact_uIcc (a := M.baseAngle j) (b := φ j)).bddBelow_image hH.continuousOn,
        (isCompact_uIcc (a := M.baseAngle j) (b := φ j)).bddAbove_image hH.continuousOn⟩
    rw [show (fun t => f (M.movedCircle (k.map.trans s) j (Circle.exp t))) =
      fun t => G (k.perm j) (k.lift j t) from
        funext fun t => congrArg (fun p => f (s p)) (k.isReparametrised.curve j t)]
    exact increment_comp hH.continuousOn (fun v hv => hpq (mem_image_of_mem _ hv))
      (hG _).continuousOn fun v _ => coe_circle_ne_zero u _
  have e₃ : Finsupp.mapDomain (s ∘ ·) (arcs M.circle k.base M.baseAngle) =
      arcs (M.movedCircle s) k.base M.baseAngle := mapDomain_arcs _ _ _ _
  simp only [tetherCycle, position, GradingModel.tether, movedTether, Symmetry.tether,
    signAngle_true, Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, e₃, map_add, map_sub, e₁, chainIncrement_arcs hf
      (coe_circle_ne_zero u) hgc]
  have split : ∀ j, increment (G j) (k.base j) (M.baseAngle j) +
      increment (G j) (M.baseAngle j) (reparamAngles k.perm k.lift φ j) =
      increment (G j) (k.base j) (reparamAngles k.perm k.lift φ j) := fun j => by
    have h₁ := abs_nonneg (k.base j)
    have h₂ := abs_nonneg (M.baseAngle j)
    have h₃ := abs_nonneg (reparamAngles k.perm k.lift φ j)
    exact increment_add
      (p := -(|k.base j| + |M.baseAngle j| + |reparamAngles k.perm k.lift φ j|))
      (q := |k.base j| + |M.baseAngle j| + |reparamAngles k.perm k.lift φ j|)
      (hG j).continuousOn (fun v _ => coe_circle_ne_zero u _) (abs_le.1 (by linarith))
      (abs_le.1 (by linarith)) (abs_le.1 (by linarith))
  rw [← Finset.sum_congr rfl fun j _ => split j, Finset.sum_add_distrib]
  simp only [G]
  rw [show (fun j => Finsupp.single (⇑(k.map.trans s) ∘ M.stem j) (1 : ℚ)) =
    fun j => Finsupp.single (⇑s ∘ ⇑k.map ∘ M.stem j) 1 from rfl]
  ring

/-- The signed angles of the second pair. -/
theorem reparamAngles_signAngle_pullOrient (ε' : Fin n → Bool) (φ : Fin n → ℝ) :
    reparamAngles k.perm (k.orientLift ε') (signAngle (k.pullOrient ε') φ) =
      signAngle ε' (reparamAngles k.perm k.lift φ) := by
  funext j
  obtain ⟨l, rfl⟩ := k.perm.surjective j
  simp only [reparamAngles, Equiv.symm_apply_apply, Symmetry.orientLift, signAngle_eq_mul,
    ← mul_assoc, signOf_mul_self_real, one_mul]

/-- The turns along the moved tether of a symmetry. -/
theorem shiftedTurns_orientTether_moved (hs : s ∈ M.fixedGroup) (ε : Fin n → Bool) :
    shiftedTurns s M.sect (orient ε M.circle) (Symmetry.orientTether ε k) =
      ((M.tetherTurns (k.map.trans s) : ℂ) - M.tetherTurns k.map) * (2 * π * Complex.I) := by
  have hg := M.circle_attaching.isCurveFamily
  have hsm := fun j => (M.circle_attaching.1 j).contMDiff
  have hne := M.sect_circle_ne_zero
  have e₁ : shiftedTurns s M.sect (orient ε M.circle) (Symmetry.orientTether ε k) =
      shiftedTurns s M.sect M.circle k.tether :=
    (shiftedTurns_orient hs hg hsm hne ε k.base _).trans rfl
  have e₂ : shiftedTurns s M.sect (M.movedCircle k.map) (M.movedTether k.map fun _ => true) =
      shiftedTurns s M.sect M.circle k.tether := by
    rw [shiftedTurns, shiftedTurns, show baseShift s M.sect (M.movedCircle k.map)
        (M.movedTether k.map fun _ => true).base = _ from k.isReparametrised.baseShift_eq s M.sect
          hg (M.isCurveFamily_movedCircle k.map) (M.isCurveFamily_movedCircle s)
          (isCurveFamily_comp s (M.isCurveFamily_movedCircle k.map) fun j =>
            k.map.contMDiff.comp (hsm j)) hne
          (fun j t => (M.isFixedNearZeros hs).apply_ne_zero (hne j t)) _]
    simp [Tether.map, movedTether, Symmetry.tether, Symmetry.base, signAngle_true]
  have h := shiftedTurns_standard_trans (s := s) (u := k.map) hs k.mem
  rw [e₂, ← e₁, ← tetherTurns_mul_two_pi (trans_mem_fixedGroup hs k.mem),
    ← tetherTurns_mul_two_pi k.mem] at h
  linear_combination -h

/-- **A crossing value** of the second pair. -/
theorem crossingValue_trans_symmetry (hs : M.IsGeneral s) (hk : M.IsGeneral (k.map.trans s))
    (h : M.IsMovedData s k x ε ε' I)
    (hθ : SymmetricProductSpace.mk (fun j => M.circle j (Circle.exp (θ j))) = x)
    (hφ : SymmetricProductSpace.mk (fun j => M.movedCircle (k.map.trans s) j (Circle.exp (φ j))) =
      x) :
    crossingValue I (M.tether ε) (M.movedTether (k.map.trans s) (k.pullOrient ε'))
        (orient ε M.circle) (orient (k.pullOrient ε') (M.movedCircle (k.map.trans s)))
        (signAngle ε θ) (signAngle (k.pullOrient ε') φ) =
      crossingValue I (M.tether ε) (M.movedTether s ε') (orient ε M.circle)
          (orient ε' (M.movedCircle s)) (signAngle ε θ)
          (signAngle ε' (reparamAngles k.perm k.lift φ)) -
        Symmetry.orientNumber ε' k -
        ((M.tetherTurns (k.map.trans s) : ℚ) - M.tetherTurns k.map - M.tetherTurns s) / 4 +
        M.form (M.classMap ℚ (windingCrossed (M.reading s)))
          (M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector)) +
        M.form (M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector))
          (M.positionClass s θ (reparamAngles k.perm k.lift φ)) := by
  classical
  set θ' := reparamAngles k.perm k.lift φ
  set g' := orient ε' (M.movedCircle s)
  set Z := M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector) with hZ
  obtain rfl : SymmetricProductSpace.mk (fun j => M.circle j (Circle.exp (θ j))) = x := hθ
  have hx' := mk_moved_reparam (s := s) (k := k) hφ
  have hP₀ := h.isPairData_left hs.mem
  have hP := h.isPairData (k := k) hk.mem
  have hW₀ : ∀ j, orient ε M.circle j (Circle.exp (signAngle ε θ j)) ∈
      M.movedCorners s k (SymmetricProductSpace.mk fun j => M.circle j (Circle.exp (θ j))) :=
    fun j => Or.inl (orient_mem_cornerSet rfl ε j)
  have hW' : ∀ j, g' j (Circle.exp (signAngle ε' θ' j)) ∈
      M.movedCorners s k (SymmetricProductSpace.mk fun j => M.circle j (Circle.exp (θ j))) :=
    fun j => Or.inl (orient_mem_cornerSet hx' ε' j)
  have hm := mk_orient (s := s) (ε := ε) (ε' := ε') rfl hx'
  -- the parameters
  have e₀ := (isReparametrised_moved (s := s) (k := k) ε').crossingValue_right
    (k.deriv_orientLift_pos ε') hP.index hP.standard
    (IsSystemData.restrict (g := g') h.moved
      (show M.cornerSet (k.map.trans s) _ ⊆ M.movedCorners s k _ by
        rintro p (rfl | (⟨a, rfl⟩ | ⟨a, rfl⟩) | hp)
        exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr (Or.inl (Or.inl ⟨a, rfl⟩))), Or.inr ⟨a, rfl⟩,
          Or.inl (Or.inr (Or.inr hp))]) le_rfl)
    hP.moved hP.tether hP.moved_tether (orient_mem_cornerSet rfl ε)
    (orient_mem_cornerSet hφ (k.pullOrient ε')) (mk_orient rfl hφ)
  rw [reparamAngles_movedTether, reparamAngles_signAngle_pullOrient,
    show (M.movedTether (k.map.trans s) (k.pullOrient ε')).chain =
      ((Symmetry.orientTether ε' k).map s).chain from (map_orientTether_moved ε').symm] at e₀
  -- the change of tether
  have hτ₀ : (Symmetry.orientTether ε' (1 : Symmetry M)).map s = M.movedTether s ε' := by
    rw [Symmetry.orientTether_one]
    simp only [Tether.map, GradingModel.tether, movedTether, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single]
  have e₁ := crossingValue_change_right h.index h.standard h.moved
    (crosses_orient M.circle_attaching.isCurveFamily (M.isCurveFamily_movedCircle s)
      (SmallTranslate.crosses_of_isTransversePair hs.transverse) ε ε') h.tether h.moved_tether
    h.changed_tether hW₀ hW' hm
  have hcycle : tetherCycle g' (M.movedTether s ε') ((Symmetry.orientTether ε' k).map s) =
      Finsupp.mapDomain (s ∘ ·) (tetherCycle M.circle (M.tether fun _ => true) k.tether) := by
    rw [← hτ₀, ← Symmetry.tether_one, ← Symmetry.tetherCycle_orientTether ε' 1 k,
      ← tetherCycle_map]
    rfl
  have hb := Symmetry.isCycle_between 1 k
  rw [Symmetry.tether_one] at hb
  obtain ⟨hc, hcl⟩ := chainClass_moved (s := s) hb
  rw [← classMap_moved_tetherVector hs.mem] at hcl
  obtain ⟨-, -, -, -, hfin, hdim⟩ := exists_intersectionForm ℚ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching
  have epair := pairing_eq_neg_form M.isDualPair M.circle_attaching M.dual_attaching hdim
    M.form_spec.1 h.index.push h.index.ne_zero
    ((h.tether.isPushable_position h.standard.family.continuous h.standard.points hW₀).sub
      (h.moved_tether.isPushable_position h.moved.family.continuous h.moved.points hW'))
    (isPushable_tetherCycle h.moved h.moved_tether h.changed_tether)
    (fun f => by
      rw [map_sub, h.tether.chainBoundary_position, h.moved_tether.chainBoundary_position]
      linarith [sum_eq_of_mk_eq f hm])
    (chainBoundary_tetherCycle h.moved_tether h.changed_tether)
  rw [hcycle, hcl, show FloerTheory.AbsoluteGrading.chainClass _ = M.positionClass s θ θ' from
    congrArg FloerTheory.AbsoluteGrading.chainClass (position_sub_orient ε ε')] at epair
  -- the number of the change
  have hK := h.isChangeData hs.mem
  have ht := symm_mem_fixedGroup hs.mem
  have hIK := h.index.conjugate s.symm
  have hgK := h.moved.conjugate s.symm (fun q => ht.1 q (mem_univ q))
    ((symm_comp_orient_movedCircle (s := s) ε').symm ▸
      isCurveFamily_orient M.circle_attaching.isCurveFamily ε')
    fun j t => h.sect_eq ▸
      (M.isFixedNearZeros ht).apply_ne_zero (h.sect_eq ▸ h.moved.sect_ne_zero j t)
  have hτK := h.moved_tether.conjugate s.symm
  have hkK := h.changed_tether.conjugate s.symm
  rw [symm_comp_orient_movedCircle] at hgK hτK hkK
  rw [map_symm_movedTether, ← Symmetry.orientTether_one] at hτK
  have hmap : ((Symmetry.orientTether ε' k).map s).map s.symm = Symmetry.orientTether ε' k := by
    simp only [Tether.map, Symmetry.orientTether, ← Finsupp.mapDomain_comp]
    congr 1
    exact (Finsupp.mapDomain_congr fun γ _ => funext fun t => s.symm_apply_apply _).trans
      Finsupp.mapDomain_id
  rw [hmap] at hkK
  have ecarry := changeNumber_carry (φ := s) (fun q => hs.mem.1 q (mem_univ q)) hIK h.index
    (I' := I) rfl (h.sect_eq ▸ M.isFixedNearZeros hs.mem) hgK h.moved
    (contMDiff_orient (fun j => (M.circle_attaching.1 j).contMDiff) ε') hτK hkK rfl
    (fun v _ q => by
      show I.push v (s q) = s (s.symm (I.push v (s.symm.symm q)))
      rw [s.apply_symm_apply]
      rfl)
  rw [hτ₀, show (I.conjugate s.symm).sect = M.sect from h.sect_eq,
    shiftedTurns_orientTether_moved hs.mem,
    Symmetry.orientTether_one, shiftedTurns_standard hs.mem,
    ← Symmetry.orientTether_one, Symmetry.tetherCycle_orientTether, Symmetry.tether_one,
    chainIncrement_shift hs.mem hc, hcl,
    show changeNumber (I.conjugate s.symm) (orient ε' M.circle) (Symmetry.orientTether ε' 1)
      (Symmetry.orientTether ε' k) = Symmetry.orientNumber ε' k from
        (Symmetry.orientNumber_eq hK (Or.inl rfl) (Or.inr rfl)).symm] at ecarry
  have enum : changeNumber I g' (M.movedTether s ε') ((Symmetry.orientTether ε' k).map s) =
      Symmetry.orientNumber ε' k +
        ((M.tetherTurns (k.map.trans s) : ℚ) - M.tetherTurns k.map - M.tetherTurns s) / 4 -
          M.form (M.classMap ℚ (windingCrossed (M.reading s))) Z := by
    refine Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [show (fun j => ⇑s ∘ orient ε' M.circle j) = g' from rfl] at ecarry
    push_cast at ecarry ⊢
    linear_combination ecarry
  rw [e₀, e₁, hcycle, epair, enum]
  linear_combination M.form_spec.2.1.neg_eq (M.positionClass s θ θ') Z

/-- **The number** in the second pair. -/
theorem meanNumber_trans_symmetry (hs : M.IsGeneral s) (hk : M.IsGeneral (k.map.trans s))
    {J : (Fin n → Bool) → (Fin n → Bool) → IndexData M.Surface}
    (hJ : ∀ ε δ, M.IsPairData (k.map.trans s) x ε δ (J ε δ))
    {I : (Fin n → Bool) → (Fin n → Bool) → IndexData M.Surface}
    (hI : ∀ ε ε', M.IsMovedData s k x ε ε' (I ε ε'))
    (hθ : SymmetricProductSpace.mk (fun j => M.circle j (Circle.exp (θ j))) = x)
    (hφ : SymmetricProductSpace.mk (fun j => M.movedCircle (k.map.trans s) j (Circle.exp (φ j))) =
      x) :
    M.meanNumber (k.map.trans s) J θ φ =
      M.meanNumber s I θ (reparamAngles k.perm k.lift φ) - k.symmetryNumber +
        M.form (M.classMap ℚ (windingCrossed (M.reading s)))
          (M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector)) +
        M.form (M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector))
          (M.positionClass s θ (reparamAngles k.perm k.lift φ)) := by
  simp only [meanNumber, Symmetry.symmetryNumber]
  rw [Finset.sum_congr rfl fun ε _ => (k.pullOrient_bijective.sum_comp fun δ =>
    crossingValue (J ε δ) (M.tether ε) (M.movedTether (k.map.trans s) δ) (orient ε M.circle)
      (orient δ (M.movedCircle (k.map.trans s))) (signAngle ε θ) (signAngle δ φ)).symm]
  rw [Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ε' _ => by
    rw [crossingValue_pair_congr hk hθ hφ ((hI ε ε').isPairData hk.mem) (hJ _ _),
      crossingValue_trans_symmetry hs hk (hI ε ε') hθ hφ]]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hN : (Fintype.card (Fin n → Bool) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp
  ring

/-- The value of two frames from the standard one changes by the terms. -/
theorem framePair_one_sub (d : wordStabilizer n → ℚ) (φ ψ : wordStabilizer n) :
    framePair d 1 ψ - framePair d 1 φ = frameTerm d ψ - frameTerm d φ := by
  rw [framePair_trans 1 φ ψ, framePair, show framePair d φ ψ =
    -3 / 4 * (frameMaslov 1 φ ψ : ℤ) + frameTerm d ψ - frameTerm d φ from rfl]
  ring

/-- The classes reach the centre in the second pair. -/
theorem IsCentredAt.trans_symmetry (hs : M.IsGeneral s) (hk : M.IsGeneral (k.map.trans s))
    (hc : M.IsCentredAt s x) : M.IsCentredAt (k.map.trans s) x := by
  intro θ φ hθ hφ
  obtain ⟨I, hI⟩ := exists_isMovedData hs hk hθ (mk_moved_reparam hφ) (fun _ => true)
    fun _ => true
  obtain ⟨A, hA, B, hB, e⟩ := hc θ _ hθ (mk_moved_reparam hφ)
  rw [positionClass_trans_symmetry hs.mem (hI.isPairData_left hs.mem) (hI.isPairData hk.mem) hθ hφ,
    movedSpan_trans_symmetry]
  refine ⟨A, hA, _, Submodule.add_mem _ hB
    (Submodule.smul_mem _ (2 : ℚ)⁻¹ (windingChange_mem (k := k) hs.mem)), ?_⟩
  rw [centre] at e ⊢
  linear_combination (norm := module) e

/-- **The value is the same** for the system parametrised by a symmetry. -/
theorem HasValue.trans_symmetry
    (hA : IsTetherAction (Symmetry.readingHom M) Symmetry.tetherVector Symmetry.symmetryNumber)
    (hs : M.IsGeneral s) (hk : M.IsGeneral (k.map.trans s)) {q : ℚ} (h : M.HasValue s x q)
    (hc : M.IsCentredAt s x) : M.HasValue (k.map.trans s) x q := by
  obtain ⟨θ, θ₀, I₀, hθ, hθ₀, hI₀, hq⟩ := id h
  -- angles of the point on the second moved system
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → ℝ, SymmetricProductSpace.mk
      (fun j => M.movedCircle (k.map.trans s) j (Circle.exp (φ j))) = x := by
    have hsurj : ∀ j, ∃ v, M.movedCircle (k.map.trans s) j (Circle.exp v) =
        M.movedCircle s (k.perm j) (Circle.exp (θ₀ (k.perm j))) := fun j => by
      obtain ⟨p, ⟨t, rfl⟩, hp⟩ : M.circle (k.perm j) (Circle.exp (θ₀ (k.perm j))) ∈
          k.map '' range (M.circle j) := by
        rw [Symmetry.image_range_circle]
        exact mem_range_self _
      obtain ⟨v, rfl⟩ := Circle.exp_surjective t
      exact ⟨v, congrArg s hp⟩
    choose φ hφ using hsurj
    refine ⟨φ, hθ₀ ▸ (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨k.perm.symm, funext fun j => by
      obtain ⟨l, rfl⟩ := k.perm.surjective j
      simpa using (hφ l).symm⟩⟩
  choose J hJ using fun ε δ => exists_isPairData hk hθ hφ ε δ
  choose I hI using fun ε ε' => exists_isMovedData hs hk hθ (mk_moved_reparam hφ) ε ε'
  refine ⟨θ, φ, J, hθ, hφ, hJ, ?_⟩
  set θ' := reparamAngles k.perm k.lift φ
  obtain rfl : q = M.degreeOf s (M.positionClass s θ θ') (M.meanNumber s I θ θ') :=
    HasValue.unique hs ⟨θ, θ', I, hθ, mk_moved_reparam hφ,
      fun ε ε' => (hI ε ε').isPairData_left hs.mem, rfl⟩ h
  set z := classMatrix (M.reading s : Aut n) *ᵥ k.tetherVector with hz
  set Z := M.classMap ℚ z with hZ
  set δ := frameWinding (M.reading (k.map.trans s)) - frameWinding (M.reading s) with hδ
  have hterm := hA.tetherTerm_eq (isCoreFun_coreFun n) (exists_isCoreFun_blockTwist n).choose_spec.2
    (M.reading s) k
  rw [Symmetry.readingHom_apply, ← M.reading_trans s hs.mem k.map k.mem,
    ← framePair_one_sub, ← hδ, ← hz, tetherTerm] at hterm
  have hpv := pairValue_tether_right (δ := M.classMap ℚ δ) (z := Z) M.form_spec.2.1
    M.standardSpan_isotropic (M.movedSpan_isotropic hs.mem) (hc θ θ' hθ (mk_moved_reparam hφ))
    (by rw [hδ, M.classMap_sub]; exact windingChange_mem hs.mem)
    (M.meanNumber s I θ θ')
    (k.symmetryNumber - M.form (M.classMap ℚ (windingCrossed (M.reading s))) Z)
  rw [hδ, M.classMap_sub, add_sub_cancel, ← M.classMap_sub, ← hδ,
    ← positionClass_trans_symmetry hs.mem ((hI _ fun _ => true).isPairData_left hs.mem)
      (hJ _ fun _ => true) hθ hφ] at hpv
  rw [degreeOf, degreeOf, meanNumber_trans_symmetry hs hk hJ hI hθ hφ, movedSpan_trans_symmetry]
  simp only [← hz, ← hZ] at hpv ⊢
  rw [show M.meanNumber s I θ θ' - k.symmetryNumber +
      M.form (M.classMap ℚ (windingCrossed (M.reading s))) Z + M.form Z (M.positionClass s θ θ') =
    M.meanNumber s I θ θ' -
      (k.symmetryNumber - M.form (M.classMap ℚ (windingCrossed (M.reading s))) Z) +
      M.form Z (M.positionClass s θ θ') by ring, hpv]
  simp only [hZ, M.form_classMap] at hterm ⊢
  linear_combination hterm

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
