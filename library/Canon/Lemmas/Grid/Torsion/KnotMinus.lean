/-
The collapsed complex with one marked column is minus grid homology over `F₂[v]`.
-/
import Canon.Lemmas.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.MinusQuasiIso
import Canon.Lemmas.Grid.Torsion.Collapse
import Canon.Lemmas.Grid.Torsion.Module
import Canon.Lemmas.KnotFloer.TorsionPower
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# One marked column

With one marked column nothing is identified, so the homology of the collapsed complex is minus
grid homology, and the common variable is the variable of `F₂[v]`.  A pair of maps between two
such homologies that commute with the variable and are inverse up to what `v ^ b` kills bounds
the distance of the two modules.

## Main results

* `Grid.Diagram.exists_collapsedHomology_addEquiv`: the identification.
* `Grid.Diagram.powRangeDistance_markedMinusHomology_le`,
  `Grid.Diagram.powTorsionOrder_markedMinusHomology_le`: the transfer of the two bounds.
* `Grid.Diagram.exists_collapsedVar_pow_eq_zero`: a class killed by a nonzero polynomial in the
  variable is killed by a power of it.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' : ℕ}

/-- With one marked column no relation is imposed. -/
theorem collapseRel_one_eq_bot (m : Fin 1 → Fin n) : collapseRel m = ⊥ := by
  refine eq_bot_iff.2 (iSup_le fun t => ?_)
  rw [Fin.fin_one_eq_zero t]
  rintro _ ⟨z, rfl⟩
  refine (Submodule.mem_bot _).2 (Finsupp.ext fun g => ?_)
  simp [CharTwo.add_self_eq_zero]

/-- The collapsed homology of one marked column is the homology of the minus differential. -/
private theorem exists_endHomology_addEquiv (G : Diagram n) (m : Fin 1 → Fin n) :
    ∃ Φ : endHomology (G.minusDifferential (ZMod 2) (fun _ => 1)) ≃+ G.collapsedHomology m,
      ∀ ξ, Φ ((MvPolynomial.X (m 0) : MvPolynomial (Fin n) (ZMod 2)) • ξ) =
        G.collapsedVar m (Φ ξ) := by
  have hbot := collapseRel_one_eq_bot m
  have hdiff : ∀ v : Gens n, monomialEquiv n (ZMod 2) (G.countOp (ZMod 2) ∅ 0 v) =
      G.minusDifferential (ZMod 2) (fun _ => 1) (monomialEquiv n (ZMod 2) v) := fun v => by
    rw [G.minusDifferential_eq (ZMod 2) _ (isSignFunction_of_two_eq_zero (by decide) _),
      ← monomialEquiv_blockedBoundary, blockedBoundary_one_eq_countOp]
  let f : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+ (Gens n ⧸ collapseRel m) :=
    (collapseRel m).mkQ.toAddMonoidHom.comp (monomialEquiv n (ZMod 2)).symm.toAddMonoidHom
  have hf : ∀ v, f (monomialEquiv n (ZMod 2) v) = Submodule.Quotient.mk v := fun v =>
    congrArg (Submodule.Quotient.mk (p := collapseRel m)) (LinearEquiv.symm_apply_apply _ v)
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun w hw => ?_
    obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective w
    rw [hf, Submodule.Quotient.mk_eq_zero, hbot, Submodule.mem_bot] at hw
    rw [hw, map_zero]
  have hsurj : Function.Surjective f := fun q => by
    induction q using Submodule.Quotient.induction_on with
    | _ v => exact ⟨_, hf v⟩
  have hcomm : ∀ w, f (G.minusDifferential (ZMod 2) (fun _ => 1) w) =
      G.collapsedBoundary m (f w) := fun w => by
    obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective w
    rw [← hdiff, hf, hf]
    rfl
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_endHomology (G.minusDifferential (ZMod 2) (fun _ => 1))
    (G.collapsedBoundary m) f (fun w hw => by rw [← hcomm, hw, map_zero])
    (fun w => ⟨f w, (hcomm w).symm⟩)
    (fun w _ ⟨q, hq⟩ => by
      obtain ⟨u, rfl⟩ := hsurj q
      exact ⟨u, hinj ((hcomm u).trans hq)⟩)
    (fun q hq => by
      obtain ⟨w, rfl⟩ := hsurj q
      exact ⟨w, hinj (by rw [hcomm, hq, map_zero]), 0, by rw [map_zero, sub_self]⟩)
  refine ⟨Φ, fun x => ?_⟩
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective w
  have hz : G.collapsedBoundary m (Submodule.Quotient.mk v) = 0 := by
    rw [← hf, ← hcomm, LinearMap.mem_ker.1 hw, map_zero]
  have hz' : f (monomialEquiv n (ZMod 2) v) ∈ LinearMap.ker (G.collapsedBoundary m) := by
    rw [hf]
    exact hz
  obtain ⟨hv, hvar⟩ := (G.existsUnique_isInduced m G m
    (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0)) (collapseRel_le_comap _ fun t => by
      ext g : 2
      simp [mulVar, Finsupp.lmapDomain_apply, add_right_comm])
    fun z => by
      have h := LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅ 0 (m 0)) z
      simp only [LinearMap.comp_apply] at h
      rw [h, sub_self]
      exact zero_mem _).exists.choose_spec v hz
  have hX : (MvPolynomial.X (m 0) : MvPolynomial (Fin n) (ZMod 2)) •
      monomialEquiv n (ZMod 2) v = monomialEquiv n (ZMod 2)
        (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0) v) := by
    rw [monomialEquiv_mulVar]
  have h1 : Φ (Submodule.Quotient.mk ⟨monomialEquiv n (ZMod 2) v, hw⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk v, hz⟩ := by
    rw [hΦ ⟨monomialEquiv n (ZMod 2) v, hw⟩ hz']
    have hs : (⟨f (monomialEquiv n (ZMod 2) v), hz'⟩ : LinearMap.ker (G.collapsedBoundary m)) =
        ⟨Submodule.Quotient.mk v, hz⟩ := Subtype.ext (hf v)
    rw [hs]
  have hw' : monomialEquiv n (ZMod 2) (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0) v) ∈
      LinearMap.ker (G.minusDifferential (ZMod 2) (fun _ => 1)) := by
    rw [← hX]
    exact Submodule.smul_mem _ _ hw
  have h2 : Φ (Submodule.Quotient.mk ⟨_, hw'⟩) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk _, hv⟩ :=
    (hΦ _ (by rw [hf]; exact hv)).trans (congrArg Submodule.Quotient.mk (Subtype.ext (hf _)))
  have h3 : (MvPolynomial.X (m 0) : MvPolynomial (Fin n) (ZMod 2)) •
      (Submodule.Quotient.mk ⟨monomialEquiv n (ZMod 2) v, hw⟩ :
        endHomology (G.minusDifferential (ZMod 2) (fun _ => 1))) =
      Submodule.Quotient.mk ⟨monomialEquiv n (ZMod 2)
        (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0) v), hw'⟩ := by
    rw [← Submodule.Quotient.mk_smul]
    have hs : (MvPolynomial.X (m 0) : MvPolynomial (Fin n) (ZMod 2)) •
        (⟨monomialEquiv n (ZMod 2) v, hw⟩ :
          LinearMap.ker (G.minusDifferential (ZMod 2) (fun _ => 1))) =
        ⟨_, hw'⟩ := Subtype.ext hX
    rw [hs]
  rw [h3, h2, h1]
  exact hvar.symm

/-- **With one marked column the collapsed homology is minus grid homology over `F₂[v]`**: an
additive isomorphism carries the variable to the common variable. -/
theorem exists_collapsedHomology_addEquiv (G : Diagram n) (m : Fin 1 → Fin n) :
    ∃ e : G.markedMinusHomology (ZMod 2) (fun _ => 1) m ≃+ G.collapsedHomology m,
      ∀ x, e ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
        G.collapsedVar m (e x) := by
  obtain ⟨Φ, hΦ⟩ := G.exists_endHomology_addEquiv m
  refine ⟨Φ, fun x => (congrArg Φ ?_).trans (hΦ x)⟩
  exact (markedMinusHomology_X_smul G (fun _ => 1) m 0 x)

/-- The powers of the variable under such an isomorphism. -/
private theorem addEquiv_pow_smul {G : Diagram n} {m : Fin 1 → Fin n}
    {e : G.markedMinusHomology (ZMod 2) (fun _ => 1) m ≃+ G.collapsedHomology m}
    (he : ∀ x, e ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
      G.collapsedVar m (e x)) (j : ℕ) (x : G.markedMinusHomology (ZMod 2) (fun _ => 1) m) :
    e ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ j • x) =
      (G.collapsedVar m ^ j) (e x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, he, ih, pow_succ', Module.End.mul_apply]

/-- The polynomials in the variable under such an isomorphism. -/
private theorem addEquiv_aeval_smul {G : Diagram n} {m : Fin 1 → Fin n}
    {e : G.markedMinusHomology (ZMod 2) (fun _ => 1) m ≃+ G.collapsedHomology m}
    (he : ∀ x, e ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
      G.collapsedVar m (e x)) (q : Polynomial (ZMod 2))
    (y : G.markedMinusHomology (ZMod 2) (fun _ => 1) m) :
    e (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) q • y) =
      Polynomial.aeval (G.collapsedVar m) q (e y) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, map_add, add_smul, map_add, hq, hr, LinearMap.add_apply]
  | monomial j a =>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    · simp
    · simp only [Polynomial.aeval_monomial, map_one, one_mul, addEquiv_pow_smul he]

/-- A map of collapsed homologies that commutes with the variables is one of modules over
`F₂[v]`. -/
private theorem exists_linearMap_lift {G : Diagram n} {m : Fin 1 → Fin n} {G' : Diagram n'}
    {m' : Fin 1 → Fin n'}
    {e : G.markedMinusHomology (ZMod 2) (fun _ => 1) m ≃+ G.collapsedHomology m}
    (he : ∀ x, e ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
      G.collapsedVar m (e x))
    {e' : G'.markedMinusHomology (ZMod 2) (fun _ => 1) m' ≃+ G'.collapsedHomology m'}
    (he' : ∀ x, e' ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • x) =
      G'.collapsedVar m' (e' x))
    (f : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m')
    (hf : ∀ x, f (G.collapsedVar m x) = G'.collapsedVar m' (f x)) :
    ∃ F : G.markedMinusHomology (ZMod 2) (fun _ => 1) m →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        G'.markedMinusHomology (ZMod 2) (fun _ => 1) m', ∀ x, e' (F x) = f (e x) := by
  refine ⟨{ (e'.symm.toAddMonoidHom.comp f.toAddMonoidHom).comp e.toAddMonoidHom with
    map_smul' := fun p x => ?_ }, fun x => e'.apply_symm_apply _⟩
  change e'.symm (f (e (p • x))) = p • e'.symm (f (e x))
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp
  | add p q hp hq => rw [add_smul, add_smul, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [Subsingleton.elim i 0, mul_smul, mul_smul, hp]
    congr 1
    refine e'.injective ?_
    rw [he', e'.apply_symm_apply, e'.apply_symm_apply, he, hf]

/-- **Inverse maps up to what `v ^ b` kills bound the distance of minus grid homologies.** -/
theorem powRangeDistance_markedMinusHomology_le (G : Diagram n) (m : Fin 1 → Fin n)
    (G' : Diagram n') (m' : Fin 1 → Fin n') (b : ℕ)
    (Φ : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m')
    (E : G'.collapsedHomology m' →ₗ[ZMod 2] G.collapsedHomology m)
    (hΦ : ∀ x, Φ (G.collapsedVar m x) = G'.collapsedVar m' (Φ x))
    (hE : ∀ y, E (G'.collapsedVar m' y) = G.collapsedVar m (E y))
    (hEΦ : ∀ x, (G.collapsedVar m ^ b) (E (Φ x)) = (G.collapsedVar m ^ b) x)
    (hΦE : ∀ y, (G'.collapsedVar m' ^ b) (Φ (E y)) = (G'.collapsedVar m' ^ b) y) :
    Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
      (G.markedMinusHomology (ZMod 2) (fun _ => 1) m)
      (G'.markedMinusHomology (ZMod 2) (fun _ => 1) m') ≤ b := by
  obtain ⟨e, he⟩ := G.exists_collapsedHomology_addEquiv m
  obtain ⟨e', he'⟩ := G'.exists_collapsedHomology_addEquiv m'
  obtain ⟨F', hF'⟩ := exists_linearMap_lift he he' Φ hΦ
  obtain ⟨E', hE'⟩ := exists_linearMap_lift he' he E hE
  refine Module.powRangeDistance_le_of_maps F' E' (fun x => e.injective ?_)
    fun y => e'.injective ?_
  · rw [addEquiv_pow_smul he, map_zero, map_sub, map_sub, sub_eq_zero, hE', hF']
    exact hEΦ (e x)
  · rw [addEquiv_pow_smul he', map_zero, map_sub, map_sub, sub_eq_zero, hF', hE']
    exact hΦE (e' y)

/-- **A class killed by a nonzero polynomial in the variable is killed by a power of it.** -/
theorem exists_collapsedVar_pow_eq_zero (G : Diagram n) (m : Fin 1 → Fin n)
    {p : Polynomial (ZMod 2)} (hp : p ≠ 0) {x : G.collapsedHomology m}
    (h : Polynomial.aeval (G.collapsedVar m) p x = 0) :
    ∃ T : ℕ, (G.collapsedVar m ^ T) x = 0 := by
  obtain ⟨e, he⟩ := G.exists_collapsedHomology_addEquiv m
  have hne : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) p ≠ 0 := by
    intro h0
    apply hp
    have h1 := congrArg (MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial (ZMod 2)))
      h0
    rwa [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_X_left_apply,
      map_zero] at h1
  obtain ⟨T, hT⟩ := G.exists_pow_smul_eq_zero_of_torsion_marked (F := ZMod 2) (fun _ => 1) m
  refine ⟨T, ?_⟩
  generalize hq : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) p = q at hne
  have h0 : q • e.symm x = 0 := by
    refine e.injective ?_
    subst hq
    refine (addEquiv_aeval_smul he p (e.symm x)).trans ?_
    refine ((congrArg (fun y => Polynomial.aeval (G.collapsedVar m) p y)
      (e.apply_symm_apply x)).trans h).trans ?_
    exact (map_zero e).symm
  have hy : e.symm x ∈ Submodule.torsion (MvPolynomial (Fin 1) (ZMod 2))
      (G.markedMinusHomology (ZMod 2) (fun _ => 1) m) :=
    (Submodule.mem_torsion_iff _).2 ⟨⟨q, mem_nonZeroDivisors_of_ne_zero hne⟩, h0⟩
  rw [← e.apply_symm_apply x, ← addEquiv_pow_smul he, hT _ hy, map_zero]

/-- **A bound on the powers that kill torsion bounds the torsion order of minus grid
homology.** -/
theorem powTorsionOrder_markedMinusHomology_le (G : Diagram n) (m : Fin 1 → Fin n)
    (G' : Diagram n') (m' : Fin 1 → Fin n') {a b : ℕ}
    (h : ∀ N : ℕ, (∀ y, (∃ T, (G'.collapsedVar m' ^ T) y = 0) →
        (G'.collapsedVar m' ^ N) y = 0) →
      ∀ x, (∃ T, (G.collapsedVar m ^ T) x = 0) → (G.collapsedVar m ^ (max N a + b)) x = 0) :
    Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G.markedMinusHomology (ZMod 2) (fun _ => 1) m) ≤
      max (a : ℕ∞) (Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G'.markedMinusHomology (ZMod 2) (fun _ => 1) m')) + b := by
  generalize hN : Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
    (G'.markedMinusHomology (ZMod 2) (fun _ => 1) m') = N'
  induction N' using ENat.recTopCoe with
  | top => simp
  | coe N =>
    obtain ⟨e, he⟩ := G.exists_collapsedHomology_addEquiv m
    obtain ⟨e', he'⟩ := G'.exists_collapsedHomology_addEquiv m'
    have hN' := (Module.powTorsionOrder_le_natCast_iff N).1 hN.le
    obtain ⟨T, hT⟩ := G.exists_pow_smul_eq_zero_of_torsion_marked (F := ZMod 2) (fun _ => 1) m
    refine le_of_le_of_eq ((Module.powTorsionOrder_le_natCast_iff (max N a + b)).2
      fun x hx => e.injective ?_) (by rcases le_total N a with hNa | hNa <;> simp [hNa])
    rw [addEquiv_pow_smul he, map_zero]
    refine h N (fun y ⟨T', hT'⟩ => ?_) (e x) ⟨T, by rw [← addEquiv_pow_smul he, hT x hx, map_zero]⟩
    have hy : e'.symm y ∈ Submodule.torsion (MvPolynomial (Fin 1) (ZMod 2))
        (G'.markedMinusHomology (ZMod 2) (fun _ => 1) m') := by
      refine (Submodule.mem_torsion_iff _).2 ⟨⟨_, mem_nonZeroDivisors_of_ne_zero
        (pow_ne_zero T' (MvPolynomial.X_ne_zero 0))⟩, e'.injective ?_⟩
      rw [Submonoid.smul_def, addEquiv_pow_smul he', e'.apply_symm_apply, hT', map_zero]
    rw [← e'.apply_symm_apply y, ← addEquiv_pow_smul he', hN' _ hy, map_zero]

end Diagram

end Grid
