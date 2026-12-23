/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CrossingTwist
import Canon.Lemmas.OblomkovRozansky.CharacterTwist
import Canon.Lemmas.StatementNotions.OblomkovRozansky.LineBundleCohomology
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.PositiveGenerator

/-!
# Closures of braid words on few strands

The closure of a braid word, for any factorizations of words that multiply the crossings of their
letters, depends only on the braid.  On one strand it has a class in degree zero, its homology is
even and of degree zero in `t`, and the dual of the tautological bundle is trivial.  On two strands
the homology of a crossing vanishes in some degrees that depend on its sign, and the two crossings
differ by the determinant of the dual of the tautological bundle.

## Main results

* `FurtherTheory.FewStrands.nonempty_closure_word`: two words of one braid.
* `FurtherTheory.FewStrands.subsingleton_one_strand`, `nontrivial_one_strand`,
  `nonempty_one_strand_bundle`: one strand.
* `FurtherTheory.FewStrands.subsingleton_negative`, `subsingleton_positive`,
  `subsingleton_positive_two`: the crossings of two strands.
* `FurtherTheory.FewStrands.nonempty_full_twist`: the determinant between them.
-/

noncomputable section

open CategoryTheory MatrixFactorization Braid OblomkovRozansky
open OblomkovRozansky.FreeTriple
open FurtherTheory.CrossingTwist
open scoped TensorProduct

namespace FurtherTheory.FewStrands

variable {n : ℕ}

section Words

variable {W : List (Fin (n - 1) × Bool) →
    MixedFactorization (configurationSpace n 2) (potential n)}
  {L : Fin (n - 1) × Bool → MixedFactorization (configurationSpace n 2) (potential n)}

/-- Words that multiply the crossings of their letters have the classes of the braid words. -/
theorem nonempty_word_iso (h₀ : W [] = unitMatrixFactorization n) (h₁ : ∀ a, W [a] = L a)
    (h₂ : ∀ a b w, W (a :: b :: w) = convolutionObj (L a) (W (b :: w)))
    (hL : ∀ a, L a = if a.2 then positiveCrossingFactorization a.1
      else negativeCrossingFactorization a.1) :
    ∀ w, Nonempty ((homotopyClass n).obj (W w) ≅ (homotopyClass n).obj
      (braidFactorization (unitMatrixFactorization n) positiveCrossingFactorization
        negativeCrossingFactorization w))
  | [] => ⟨eqToIso (by rw [h₀]; rfl)⟩
  | [a] => by
    obtain ⟨r⟩ := (isUnitFactorization_unitMatrixFactorization n).nonempty_rightUnitor
    rw [h₁, hL]
    exact ⟨(r.app _).symm⟩
  | a :: b :: w => by
    obtain ⟨e⟩ := nonempty_word_iso h₀ h₁ h₂ hL (b :: w)
    rw [h₂, hL]
    exact ⟨(convolution n).mapIso ((Iso.refl ((homotopyClass n).obj (if a.2 then
      positiveCrossingFactorization a.1 else negativeCrossingFactorization a.1))).prod e)⟩

/-- The class of a word depends only on its braid. -/
theorem nonempty_class_word (h₀ : W [] = unitMatrixFactorization n) (h₁ : ∀ a, W [a] = L a)
    (h₂ : ∀ a b w, W (a :: b :: w) = convolutionObj (L a) (W (b :: w)))
    (hL : ∀ a, L a = if a.2 then positiveCrossingFactorization a.1
      else negativeCrossingFactorization a.1) {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    Nonempty ((homotopyClass n).obj (W w) ≅ (homotopyClass n).obj (W w')) := by
  obtain ⟨-, -, -, -, -, hwd⟩ := braidFactorization_relations
    (isUnitFactorization_unitMatrixFactorization n)
    isPositiveCrossing_positiveCrossingFactorization
    isNegativeCrossing_negativeCrossingFactorization
  obtain ⟨a⟩ := nonempty_word_iso h₀ h₁ h₂ hL w
  obtain ⟨b⟩ := (hwd w w' h).1
  obtain ⟨c⟩ := nonempty_word_iso h₀ h₁ h₂ hL w'
  exact ⟨a ≪≫ b ≪≫ c.symm⟩

/-- A complex that represents the closure of a word is that of any other word of its braid. -/
theorem nonempty_closure_word (h₀ : W [] = unitMatrixFactorization n) (h₁ : ∀ a, W [a] = L a)
    (h₂ : ∀ a b w, W (a :: b :: w) = convolutionObj (L a) (W (b :: w)))
    (hL : ∀ a, L a = if a.2 then positiveCrossingFactorization a.1
      else negativeCrossingFactorization a.1) {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    Nonempty ((stableQuasiIsos n).Q.obj ((Localization.Construction.objEquiv
        (stableQuasiIsos n)).symm ((closureFunctor n).obj ((homotopyClass n).obj (W w)))) ≅
      (stableQuasiIsos n).Q.obj (closureComplex (W w'))) :=
  (nonempty_class_word h₀ h₁ h₂ hL h).elim fun e =>
    (closureFunctor_obj _).map ((closureFunctor n).mapIso e ≪≫ ·)

end Words

/-- The product with the zeroth exterior power changes nothing. -/
theorem nonempty_zeroth_power (P : PeriodicComplex n) : Nonempty
    ((stableQuasiIsos n).Q.obj (P.tensorExteriorDual 0) ≅ (stableQuasiIsos n).Q.obj P) := by
  let t : ⋀[ℂ]^0 (Module.Dual ℂ (Fin n → ℂ)) ≃ₗ[ℂ] ℂ := exteriorPower.zeroEquiv ℂ _
  have hρ : ∀ h, exteriorDualRep n 0 h = LinearMap.id := fun h =>
    exteriorPower.linearMap_ext (AlternatingMap.ext fun v =>
      (exteriorPower.map_apply_ιMulti _ v).trans
        (congrArg (exteriorPower.ιMulti ℂ 0) (Subsingleton.elim _ _)))
  exact nonempty_line_iso (P := P) (Q := P) (exteriorDualRep n 0) (isRationalRep_exteriorDualRep 0)
    t.toLinearMap (u₀ := t.symm 1) (t.apply_symm_apply 1)
    (fun u => t.injective (by simp)) LinearMap.id (fun _ => 1) (fun h u => by rw [hρ]; simp)
    (fun h m => (one_smul ℂ _).symm) (fun _ => rfl) (fun _ => rfl) (c := 1) (fun p _ => by simp)
    LinearMap.id (fun _ => rfl) (fun m => (one_smul _ m).symm) fun m => (one_smul _ m).symm

/-! ### One strand -/

theorem isEmpty_root (ℓ : ℕ) : IsEmpty (Root 1 ℓ) :=
  ⟨fun a => absurd a.row_lt_col (by rw [Subsingleton.elim a.row a.col]; exact lt_irrefl _)⟩

/-- The second factor of the scalings. -/
def secondScaling (u : ℂˣ) : StrongGroup Unit 1 1 := ((), 1, 1, u)

theorem strongIncl_secondScaling (u : ℂˣ) :
    strongIncl Unit 1 1 (secondScaling u) = ((), 1, 1, u) :=
  Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)

/-- On one strand it fixes every triple. -/
theorem secondScaling_smul (u : ℂˣ) (p : FreeTriple 1) :
    strongIncl Unit 1 1 (secondScaling u) • p = p := by
  rw [strongIncl_secondScaling]
  refine FreeTriple.ext ?_ ?_ ?_
  · refine (congrFun (pair_smul (((), 1, 1, u) : EquivGroup Unit 1 1) p) 0).trans ?_
    simp [pairFactor, conj, pair, matrixPart]
  · ext i j
    exact ((_ • p).strictlyUpper (Subsingleton.elim j i).le).trans
      (p.strictlyUpper (Subsingleton.elim j i).le).symm
  · rw [v_smul]
    simp [matrixPart]

/-- On one strand, if the second scalings and the parity act trivially, the cochains are in even
parity and in `t`-degree zero. -/
theorem eq_zero_of_trivial {P : PeriodicComplex 1} (hs : ∀ m, P.sign m = m)
    (hr : ∀ u m, P.rep (strongIncl Unit 1 1 (secondScaling u)) m = m) {q t : ℤ} {ε : ZMod 2}
    (h : t ≠ 0 ∨ ε = 1) {x : P.Cochain} (hx : x ∈ P.gradedCochains q t ε) : x = 0 := by
  have hW : Subsingleton (ChartIndex 1) := ⟨fun w w' => Subtype.ext (ofLex.injective
    ((show ofLex w.1 = fun _ => [] from w.2).trans (show ofLex w'.1 = fun _ => [] from w'.2).symm))⟩
  have := isEmpty_root 1
  funext J T
  obtain rfl : T = ∅ := Subsingleton.elim _ _
  obtain ⟨h₀, h₁, h₂⟩ := hx J ∅
  by_cases hJ : J = ∅
  · exact h₀ hJ
  have hc : J.card = 1 := le_antisymm (Finset.card_le_one.2 fun a _ b _ => Subsingleton.elim a b)
    (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJ))
  show x J ∅ = 0
  rcases eq_or_ne ε 1 with rfl | hε
  · have hid : P.localMap J P.sign (x J ∅) = x J ∅ := by
      induction x J ∅ using LocalizedModule.induction_on with
      | h m s => exact (LocalizedModule.map_mk _ _ m s).trans (by rw [hs])
    rw [hid, hc, Finset.card_empty, show ((1 : ZMod 2).val + 1 + 1 + 0) = 3 from rfl] at h₁
    have h2 : (2 : ℂ) • x J ∅ = 0 := by
      rw [two_smul]; nth_rw 1 [h₁]; norm_num
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · have e := h₂ (secondScaling (Units.mk0 2 two_ne_zero))
    have hid : P.localRep J (strongIncl Unit 1 1 (secondScaling (Units.mk0 2 two_ne_zero)))
        (x J ∅) = x J ∅ := by
      induction x J ∅ using LocalizedModule.induction_on with
      | h m s =>
        refine P.smul_translate_cancel J _ s ((P.smul_localAct_mk J _ m s).trans ?_)
        rw [hr, show functionRep 1 _ (s : functions 1) = s from Subtype.ext (funext fun p =>
          congrArg (fun r => evalAt r (s : functions 1))
            (inv_smul_eq_iff.2 (secondScaling_smul _ p).symm))]
        exact (LocalizedModule.mk_cancel s m).symm.trans
          (LocalizedModule.smul'_mk (s : functions 1) m s).symm
    rw [hid, monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul, hc,
      show ((1 : ℕ) : ℤ) - 1 - t = -t by simp] at e
    by_contra hx
    have e' : (1 : ℂ) = (2 : ℂ) ^ (-t) := by
      simpa [secondScaling] using smul_left_injective ℂ hx ((one_smul ℂ _).trans e)
    have e'' : ((2 : ℝ) : ℂ) ^ (-t) = ((1 : ℝ) : ℂ) := by simpa using e'.symm
    rw [← Complex.ofReal_zpow, Complex.ofReal_inj, zpow_eq_one_iff_right₀ zero_le_two
      (by norm_num)] at e''
    exact h.resolve_right hε (neg_eq_zero.1 e'')

variable {U : MixedFactorization (configurationSpace 1 2) (potential 1)}

/-- On one strand the torus acts trivially on the fibre of the closure of the unit. -/
theorem closureRep_strongIncl (hU : IsUnitFactorization U) (s : StrongGroup Unit 1 1)
    (w : U.carrier) : closureRep U (strongIncl Unit 1 1 s) w = w := by
  obtain ⟨e, he, -⟩ := hU
  have := isEmpty_root 1
  have := isEmpty_root 2
  have hb : ∀ s : StrongGroup (GL (Fin 1) ℂ) 1 2, unitBottom s = 1 := fun s => by
    simp [unitBottom, lowerCount]
  rw [closureRep_apply, closureCharacter_strongIncl, closureHom_strongIncl, hb, Units.val_one,
    one_smul]
  exact LinearMap.congr_fun (f := U.rep _) (g := LinearMap.id) (e.ext fun A => by
    rw [he, hb, Subsingleton.elim A ∅]; simp) w

/-- On one strand the second scalings act trivially on the closure of the unit. -/
theorem rep_secondScaling (hU : IsUnitFactorization U) (u : ℂˣ) (m : (closureComplex U).carrier) :
    (closureComplex U).rep (strongIncl Unit 1 1 (secondScaling u)) m = m := by
  have := isEmpty_root 1
  refine Subtype.ext (funext fun T => funext fun (z : (closureSpace 1).Point) => ?_)
  obtain rfl : T = ∅ := Subsingleton.elim _ _
  have hz : strongIncl Unit 1 1 (secondScaling u) • z = z := by
    refine ClosurePoint.ext ?_ (RestrictedPoint.ext (secondScaling_smul u z.point.triple) ?_)
    · rw [smul_b, strongIncl_secondScaling]
      exact (congrArg _ inv_one).trans (mul_one _)
    · ext i j
      rw [(_ • z).point.Y'_strict i j (Subsingleton.elim j i).le,
        z.point.Y'_strict i j (Subsingleton.elim j i).le]
  have hc : OblomkovRozansky.leftTranslate
      ((strongIncl Unit 1 1 (secondScaling u)).2.1 0)⁻¹ z = z := by
    rw [strongIncl_secondScaling]
    exact ClosurePoint.ext ((congrArg (· * z.b) inv_one).trans (one_mul _)) rfl
  show (monomialWeight Unit ∅ (secondScaling u) : ℂ) • closureRep U
    (strongIncl Unit 1 1 (secondScaling u)) (m.1 ∅ (OblomkovRozansky.leftTranslate
      ((strongIncl Unit 1 1 (secondScaling u)).2.1 0)⁻¹
        ((strongIncl Unit 1 1 (secondScaling u))⁻¹ • z))) = _
  rw [inv_smul_eq_iff.2 hz.symm, hc]
  refine (congrArg ((monomialWeight Unit ∅ (secondScaling u) : ℂ) • ·)
    (closureRep_strongIncl hU _ _)).trans ?_
  rw [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one]
  exact one_smul ℂ _

/-- On one strand the closure of the unit is even. -/
theorem sign_closureComplex (hU : IsUnitFactorization U) (m : (closureComplex U).carrier) :
    (closureComplex U).sign m = m := by
  obtain ⟨e, -, he, -⟩ := hU
  have := isEmpty_root 1
  have := isEmpty_root 2
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  obtain rfl : T = ∅ := Subsingleton.elim _ _
  have hs : ∀ w, closureSign U w = w := LinearMap.congr_fun (g := LinearMap.id) (e.ext fun A => by
    rw [Subsingleton.elim A ∅]
    simp [closureSign, he, lowerCount])
  show (-1 : ℂ) ^ (∅ : Finset (Root 1 1)).card • closureSign U (m.1 ∅ z) = m.1 ∅ z
  rw [Finset.card_empty, pow_zero]
  exact (one_smul ℂ _).trans (hs _)

/-- On one strand the homology of the unit is in even parity and in `t`-degree zero. -/
theorem subsingleton_one_strand (hU : IsUnitFactorization U) (k : ℕ) (q : ℤ) {t : ℤ} {ε : ZMod 2}
    (h : t ≠ 0 ∨ ε = 1) :
    Subsingleton (((closureComplex U).tensorExteriorDual k).Hypercohomology q t ε) := by
  have hs : ∀ m, ((closureComplex U).tensorExteriorDual k).sign m = m := LinearMap.congr_fun
    (f := TensorProduct.AlgebraTensorModule.map (closureComplex U).sign LinearMap.id)
    (g := LinearMap.id) (TensorProduct.AlgebraTensorModule.ext fun m v => by
      simp [sign_closureComplex hU])
  have ht : ∀ u, (tautologicalRep 1).dual (strongIncl Unit 1 1 (secondScaling u)) =
      LinearMap.id := fun u => by
    rw [strongIncl_secondScaling]
    refine LinearMap.ext fun f => LinearMap.ext fun v => congrArg f ?_
    simp [tautologicalRep, matrixPart]
  have hr : ∀ u m, ((closureComplex U).tensorExteriorDual k).rep
      (strongIncl Unit 1 1 (secondScaling u)) m = m := fun u => LinearMap.congr_fun
    (f := TensorProduct.map ((closureComplex U).rep _) (exteriorDualRep 1 k _))
    (g := LinearMap.id) (TensorProduct.ext' fun m v => by
      rw [TensorProduct.map_tmul, rep_secondScaling hU]
      show m ⊗ₜ[ℂ] exteriorPower.map k ((tautologicalRep 1).dual _) v = m ⊗ₜ[ℂ] v
      rw [ht, exteriorPower.map_id, LinearMap.id_apply])
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨⟨x, hx, hx'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain rfl := eq_zero_of_trivial hs hr h hx
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)

/-- On one strand the unit has a class in degree zero. -/
theorem nontrivial_one_strand (hU : IsUnitFactorization U) :
    Nontrivial ((closureComplex U).Hypercohomology 0 0 0) := by
  have := isEmpty_root 1
  obtain ⟨e, -⟩ := id hU
  have hfix : ∀ s : StrongGroup Unit 1 1, (closureSpace 1).formRep
      (elementPullback (restrictToClosureObj U)).rep s (fun _ _ => e ∅) = fun _ _ => e ∅ :=
    fun s => funext fun T => funext fun z => by
      obtain rfl : T = ∅ := Subsingleton.elim _ _
      show (monomialWeight Unit ∅ s : ℂ) • closureRep U (strongIncl Unit 1 1 s) (e ∅) = e ∅
      rw [closureRep_strongIncl hU, monomialWeight, Finset.prod_empty, MonoidHom.one_apply,
        Units.val_one, one_smul]
  let m : (closureComplex U).carrier :=
    ⟨fun _ _ => e ∅, fun T => const_mem_regularMaps _, fun t => hfix _⟩
  have hs := sign_closureComplex hU
  have hd : (closureComplex U).differential m = 0 := by
    have h := (closureComplex U).sign_differential m
    rw [hs, hs] at h
    have h2 : (2 : ℂ) • (closureComplex U).differential m = 0 := by
      rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hr : ∀ s : StrongGroup Unit 1 1, (closureComplex U).rep (strongIncl Unit 1 1 s) m = m :=
    fun s => Subtype.ext (hfix _)
  obtain ⟨c, hc⟩ := StatementNotions.FreeHilbertTwo.exists_section_class (closureComplex U) (m := m)
    (q := 0) (t := 0) (ε := 0) (fun a => isEmptyElim a) (fun s => by simp [hr]) (by simp [hs]) hd
  refine ⟨⟨Submodule.Quotient.mk c, 0, fun h => ?_⟩⟩
  obtain ⟨y, hy, hyc⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  obtain rfl := eq_zero_of_trivial hs (rep_secondScaling hU) (Or.inr rfl) hy
  let p : FreeTriple 1 := ⟨0, 0, fun _ => 1, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hp : p ∈ stableLocus 1 := (mem_stableLocus_iff_adjoin p).2 fun u =>
    ⟨u 0 • 1, Subalgebra.smul_mem _ (one_mem _) _, by
      funext i
      rw [Subsingleton.elim i 0]
      simp [p, Matrix.smul_mulVec]⟩
  obtain ⟨w, hw⟩ := (mem_stableLocus_iff_exists_chart p).1 hp
  have h0 : (closureComplex U).toLocal {w} m = 0 := by
    rw [← hc w, ← show (_ : (closureComplex U).Cochain) = c from hyc]
    simp
  obtain ⟨f, hf⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (coverFunction {w}))
    ((closureComplex U).toLocal {w})).1 h0
  obtain ⟨k, hk⟩ := f.2
  let z : ClosurePoint 1 := (1, (p, ⟨0, fun _ _ _ => rfl⟩))
  have hz : ((f : functions 1) : FreeTriple 1 → ℂ) (moved z) • e ∅ = 0 :=
    congrFun (congrFun (congrArg Subtype.val hf) ∅) z
  have hm : moved z = p := one_smul (EquivGroup Unit 1 1) p
  rw [hm, ← hk] at hz
  refine (smul_eq_zero.1 hz).elim (fun h => ?_) (e.ne_zero ∅)
  have h' : evalAt p (coverFunction {w} ^ k) = 0 := h
  rw [map_pow, coverFunction, Finset.prod_singleton] at h'
  exact pow_ne_zero k hw h'

/-- On one strand the vector trivialises the dual of the tautological bundle. -/
theorem nonempty_one_strand_bundle (P : PeriodicComplex 1) : Nonempty
    ((stableQuasiIsos 1).Q.obj (P.tensorExteriorDual 1) ≅ (stableQuasiIsos 1).Q.obj P) := by
  have hv : ∀ p ∈ stableLocus 1, evalAt p (vecEntry 0) ≠ 0 := fun p hp h0 => by
    obtain ⟨M, -, hM⟩ := (mem_stableLocus_iff_adjoin p).1 hp fun _ => 1
    have h1 : p.v = 0 := funext fun j => by rw [Subsingleton.elim j 0]; exact h0
    simpa [h1] using congrFun hM 0
  refine nonempty_line_iso (P := P) (Q := P) (exteriorDualRep 1 1) (isRationalRep_exteriorDualRep 1)
    (topValue 1) topValue_volumeForm topValue_smul_volumeForm
    ((vecEntry 0 : functions 1) • LinearMap.id) _ topValue_exteriorDualRep (fun h m => ?_)
    (fun m => ?_) (fun m => ?_) (c := vecEntry 0) hv LinearMap.id (fun m => rfl) (fun m => rfl)
    fun m => rfl
  · have hf : functionRep 1 h (vecEntry 0) =
        ((h.2.2.1 : ℂ) ^ 1 * (matrixPart h).val.det)⁻¹ • (vecEntry 0 : functions 1) := by
      refine Subtype.ext (funext fun p => ?_)
      have e : ∀ q : FreeTriple 1, (h • q).v 0 =
          (h.2.2.1 : ℂ) ^ 1 * (matrixPart h).val.det * q.v 0 := fun q => by
        simp [FreeTriple.v_smul, Matrix.mulVec, dotProduct, mul_assoc]
      have hd : (h.2.2.1 : ℂ) ^ 1 * (matrixPart h).val.det ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ h.2.2.1.ne_zero)
          ((Matrix.isUnit_iff_isUnit_det _).1 (matrixPart h).isUnit).ne_zero
      exact (eq_inv_mul_iff_mul_eq₀ hd).2 ((e (h⁻¹ • p)).symm.trans (by rw [smul_inv_smul]; rfl))
    refine (P.rep_smul h _ m).trans ?_
    rw [hf, smul_assoc]
    rfl
  · exact (map_smul P.sign _ _).symm
  · exact (map_smul P.differential _ _).symm

/-! ### Two strands -/

/-- The homology of a complex that is the closure of a crossing is that of its braid word. -/
theorem nonempty_letter_homology (s : Bool) {P : PeriodicComplex 2}
    (e : (stableQuasiIsos 2).Q.obj P ≅ (stableQuasiIsos 2).Q.obj (closureComplex (if s then
      positiveCrossingFactorization (0 : Fin (2 - 1)) else negativeCrossingFactorization 0)))
    (k : ℕ) (q t : ℤ) (ε : ZMod 2) : Nonempty ((P.tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
      BraidHomology (unitMatrixFactorization 2) positiveCrossingFactorization
        negativeCrossingFactorization [((0 : Fin (2 - 1)), s)] k q t ε) := by
  obtain ⟨r⟩ := (isUnitFactorization_unitMatrixFactorization 2).nonempty_rightUnitor
  obtain ⟨i⟩ := nonempty_closureComplex_iso (r.app ((CategoryTheory.Quotient.functor _).obj (if s
    then positiveCrossingFactorization (0 : Fin (2 - 1)) else negativeCrossingFactorization 0)))
  exact nonempty_hypercohomology_of_iso (Q := closureComplex _) (e ≪≫ i.symm) k q t ε

/-- The negative crossing has no homology in exterior degree zero. -/
theorem subsingleton_negative {P : PeriodicComplex 2} (e : (stableQuasiIsos 2).Q.obj P ≅
      (stableQuasiIsos 2).Q.obj (closureComplex (negativeCrossingFactorization (0 : Fin (2 - 1)))))
    (q t : ℤ) (ε : ZMod 2) : Subsingleton ((P.tensorExteriorDual 0).Hypercohomology q t ε) := by
  obtain ⟨a⟩ := nonempty_letter_homology false e 0 q t ε
  have h : Subsingleton (BraidHomology (n := 2) (unitMatrixFactorization 2)
      positiveCrossingFactorization negativeCrossingFactorization [((0 : Fin (2 - 1)), false)]
        0 q t ε) :=
    (Markov.homology_negativeKink (m := 0) (isUnitFactorization_unitMatrixFactorization 1)
      isPositiveCrossing_positiveCrossingFactorization
      isNegativeCrossing_negativeCrossingFactorization
      (isUnitFactorization_unitMatrixFactorization 2)
      isPositiveCrossing_positiveCrossingFactorization
      isNegativeCrossing_negativeCrossingFactorization []).2 0 zero_lt_one q t ε
  exact a.toEquiv.subsingleton

/-- The positive crossing has homology in degree one of `t` only. -/
theorem subsingleton_positive {P : PeriodicComplex 2} (e : (stableQuasiIsos 2).Q.obj P ≅
      (stableQuasiIsos 2).Q.obj (closureComplex (positiveCrossingFactorization (0 : Fin (2 - 1)))))
    (k : ℕ) (q : ℤ) {t : ℤ} (ht : t ≠ 1) (ε : ZMod 2) :
    Subsingleton ((P.tensorExteriorDual k).Hypercohomology q t ε) := by
  obtain ⟨a⟩ := nonempty_letter_homology true e k q t ε
  obtain ⟨b⟩ := Markov.homology_positiveKink (m := 0)
    (isUnitFactorization_unitMatrixFactorization 1)
    (isPositiveCrossing_positiveCrossingFactorization (n := 1))
    (isNegativeCrossing_negativeCrossingFactorization (n := 1))
    (isUnitFactorization_unitMatrixFactorization 2)
    isPositiveCrossing_positiveCrossingFactorization
    isNegativeCrossing_negativeCrossingFactorization [] k (q - 3) (t - 1) ε
  rw [show q - 3 + (2 * ((0 : ℕ) : ℤ) + 3) = q by simp, sub_add_cancel, add_zero] at b
  have h₁ : Subsingleton (BraidHomology (n := 1) (unitMatrixFactorization 1)
      positiveCrossingFactorization negativeCrossingFactorization [] k (q - 3) (t - 1) ε) :=
    subsingleton_one_strand (isUnitFactorization_unitMatrixFactorization 1) k (q - 3)
      (Or.inl (sub_ne_zero.2 ht))
  have h₂ := b.toEquiv.subsingleton
  simp only [List.map_nil, List.nil_append, add_zero] at h₂
  have h : Subsingleton (BraidHomology (n := 2) (unitMatrixFactorization 2)
      positiveCrossingFactorization negativeCrossingFactorization [((0 : Fin (2 - 1)), true)]
        k q t ε) := h₂
  exact a.toEquiv.subsingleton

/-- The positive crossing has no homology in exterior degree two. -/
theorem subsingleton_positive_two {P : PeriodicComplex 2} (e : (stableQuasiIsos 2).Q.obj P ≅
      (stableQuasiIsos 2).Q.obj (closureComplex (positiveCrossingFactorization (0 : Fin (2 - 1)))))
    (q t : ℤ) (ε : ZMod 2) : Subsingleton ((P.tensorExteriorDual 2).Hypercohomology q t ε) := by
  obtain ⟨a⟩ := nonempty_letter_homology true e 2 q t ε
  have := Markov.subsingleton_homology_positiveGenerator
    (isUnitFactorization_unitMatrixFactorization 2) isPositiveCrossing_positiveCrossingFactorization
    isNegativeCrossing_negativeCrossingFactorization (w := [((0 : Fin (2 - 1)), true)]) rfl q t ε
  exact a.toEquiv.subsingleton

/-- The positive crossing of two strands is the twist of the negative one. -/
theorem nonempty_twist_iso : Nonempty
    ((stableQuasiIsos 2).Q.obj (closureComplex ((negativeCrossingFactorization
      (0 : Fin (2 - 1))).twist (positiveCharacter (n := 2) 0))) ≅
      (stableQuasiIsos 2).Q.obj (closureComplex (positiveCrossingFactorization 0))) := by
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_crossingRow (n := 2) (i := (0 : Fin (2 - 1)))
  obtain ⟨i⟩ := IsKoszulStabilisation.nonempty_iso
    (row := fun a => ⟨crossingRow 0 a, crossingRow_mem 0 a⟩)
    (isNegativeCrossing_negativeCrossingFactorization (n := 2) 0).twist_positiveCharacter
    (isPositiveCrossing_positiveCrossingFactorization (n := 2) 0)
    (crossingRowWeight_scalingElement 0)
    (fun g => by simp [positiveBottom, crossingBottom, unitBottom])
    (fun a g => by simp [crossingRowWeight, unitRowWeight]) hl (potential_mem_leftInvariants 2)
  exact nonempty_closureComplex_iso i

/-- A full twist: the positive crossing times the determinant of the dual of the tautological bundle
is the negative one. -/
theorem nonempty_full_twist {P : PeriodicComplex 2} (e : (stableQuasiIsos 2).Q.obj P ≅
      (stableQuasiIsos 2).Q.obj (closureComplex (positiveCrossingFactorization
        (0 : Fin (2 - 1))))) :
    Nonempty ((stableQuasiIsos 2).Q.obj (P.tensorExteriorDual 2) ≅
      (stableQuasiIsos 2).Q.obj (closureComplex (negativeCrossingFactorization
        (0 : Fin (2 - 1))))) := by
  obtain ⟨i⟩ := nonempty_twist_iso
  obtain ⟨d⟩ := nonempty_tensorRep_of_iso (exteriorDualRep 2 2) (isRationalRep_exteriorDualRep 2)
    (e ≪≫ i.symm)
  obtain ⟨t⟩ := nonempty_closureComplex_twist (negativeCrossingFactorization (n := 2) (0 : Fin 1))
  exact ⟨d ≪≫ t⟩

end FurtherTheory.FewStrands
