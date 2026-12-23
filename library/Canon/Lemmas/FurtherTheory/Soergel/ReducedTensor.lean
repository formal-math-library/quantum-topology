/-
The unreduced triply graded homology of a braid word is free over the reduced one.
-/
import Mathlib.Algebra.DualNumber
import Canon.Lemmas.FurtherTheory.Soergel.PolynomialSplitting
import Canon.Lemmas.FurtherTheory.Soergel.TranslationPowers
import Canon.Lemmas.Soergel.Yified.BasepointSplit
import Canon.Lemmas.Soergel.Yified.Lefschetz.Defs
import Canon.Lemmas.Soergel.Yified.TautologicalQuotient

/-!
# Unreduced homology from reduced homology

For every braid word and every strand `r` the triply graded homology, over any commutative ring
`k`, is the tensor product of the reduced homology at `r` with `k[x, θ]`, where `x` is a polynomial
and `θ` an exterior variable; `x` acts as the variable of `r` and `θ` as its exterior generator.

## Main results

* `FurtherTheory.exists_tensorReducedEquiv`.
-/

noncomputable section

namespace FurtherTheory

open Soergel BimoduleComplex TwistedAction

section Homology

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {a : Module.End R V}
  {Δ : ℕ → Module.End R V}

theorem IsTranslation.injective (h : IsTranslation a Δ) : Function.Injective a := by
  refine (injective_iff_map_eq_zero a).2 fun v hv => h.injective_expansion ?_
  refine Finsupp.mapDomain_injective Nat.succ_injective ?_
  rw [← h.expansion_mul, hv, map_zero, Finsupp.mapDomain_zero]

/-- A translation that commutes with an operator passes to its homology. -/
theorem IsTranslation.act (h : IsTranslation a Δ) {D : Module.End R V} (ha : Commute D a)
    (hΔ : ∀ m, Commute D (Δ m)) : IsTranslation (OperatorHomology.act a ha)
      fun m => OperatorHomology.act (Δ m) (hΔ m) where
  zero := Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (LinearMap.congr_fun h.zero v.1)))
  succ_mul m := Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (LinearMap.congr_fun (h.succ_mul m) v.1)))
  finite z := by
    induction z using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨N, hN⟩ := h.finite v.1
      have key : ∀ l : List ℕ, ∃ hv, (l.map fun m => OperatorHomology.act (Δ m) (hΔ m)).prod
          (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨(l.map Δ).prod v.1, hv⟩ := by
        intro l
        induction l with
        | nil => exact ⟨v.2, rfl⟩
        | cons m l ih =>
          obtain ⟨hv, hl⟩ := ih
          refine ⟨?_, ?_⟩
          · rw [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.mem_ker,
              ← Module.End.mul_apply, (hΔ m).eq, Module.End.mul_apply, LinearMap.mem_ker.1 hv,
              map_zero]
          · rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hl]
            rfl
      refine ⟨N, fun l hl => ?_⟩
      obtain ⟨hv, h1⟩ := key l
      rw [h1]
      exact (Submodule.Quotient.mk_eq_zero _).2 (show (l.map Δ).prod v.1 ∈ LinearMap.range D from
        hN l hl ▸ zero_mem _)

end Homology

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n}

namespace TranslationPowers

variable (t : TranslationPowers M)

theorem commute_theta (m : ℕ) (i : Fin n) : Commute (M.theta i) (t.Δ m) := by
  refine LinearMap.ext fun v => ?_
  cases m with
  | zero => rw [t.zero]; rfl
  | succ m =>
    simp only [Module.End.mul_apply, theta_apply, map_sub, t.succ_xl, t.succ_xr]
    abel

/-- On a complex bounded below in internal degree long products of the operators vanish. -/
theorem isTranslation_xl {c : ℤ} (hc : ∀ a b, a < c → M.piece a b = ⊥) (r : Fin n) :
    IsTranslation (M.xl r) t.Δ where
  zero := t.zero
  succ_mul m := LinearMap.ext fun v => t.succ_xl m r v
  finite v := by
    have hl : ∀ (l : List ℕ) (a b : ℤ) (v : M.carrier), v ∈ M.piece a b →
        (l.map t.Δ).prod v ∈ M.piece (a - 2 * l.sum) b := by
      intro l
      induction l with
      | nil => exact fun a b v hv => by simpa using hv
      | cons m l ih =>
        intro a b v hv
        have h := t.hasBidegree m _ _ _ (ih a b v hv)
        rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.sum_cons]
        rwa [show a - 2 * (l.sum : ℤ) + -(2 * m) = a - 2 * ((m + l.sum : ℕ) : ℤ) by push_cast; ring,
          add_zero] at h
    refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
      (motive := fun v => ∃ N : ℕ, ∀ l : List ℕ, N ≤ l.sum → (l.map t.Δ).prod v = 0) ?_ ?_ ?_ v
    · exact ⟨0, fun _ _ => map_zero _⟩
    · rintro ⟨a, b⟩ v hv
      refine ⟨(a - c).toNat + 1, fun l h => ?_⟩
      have := hl l a b v hv
      rwa [hc _ _ (by omega), Submodule.mem_bot] at this
    · rintro v w ⟨N, hN⟩ ⟨N', hN'⟩
      exact ⟨N + N', fun l h => by rw [map_add, hN l (by omega), hN' l (by omega), add_zero]⟩

theorem isTranslation_componentwise {c : ℤ} (hc : ∀ a b, a < c → M.piece a b = ⊥)
    (S : Finset (Fin n)) (r : Fin n) :
    IsTranslation (M.componentwise S (M.xl r)) fun m => M.componentwise S (t.Δ m) where
  zero := by rw [t.zero, map_one]
  succ_mul m := by
    rw [← map_mul, (t.isTranslation_xl hc r).succ_mul, map_add, map_mul]
  finite φ := by
    choose N hN using fun I => (t.isTranslation_xl hc r).finite (φ I)
    refine ⟨Finset.univ.sup N, fun l hl => funext fun I => ?_⟩
    rw [← Function.comp_def (M.componentwise S) t.Δ, ← List.map_map, ← map_list_prod,
      componentwise_apply]
    exact hN I l ((Finset.le_sup (Finset.mem_univ I)).trans hl)

theorem commute_koszulOn (S : Finset (Fin n)) (m : ℕ) :
    Commute (M.koszulOn S) (M.componentwise S (t.Δ m)) :=
  (Commute.sum_right _ _ _ fun i _ =>
    ((t.commute_theta m i).symm.map _).mul_right (M.commute_componentwise_wedge S _ i)).symm

/-- The operators on Hochschild cohomology. -/
def hochschild (S : Finset (Fin n)) (m : ℕ) : Module.End k (M.HochschildTotal S) :=
  OperatorHomology.act (M.componentwise S (t.Δ m)) (t.commute_koszulOn S m)

theorem isTranslation_hochschild {c : ℤ} (hc : ∀ a b, a < c → M.piece a b = ⊥)
    (S : Finset (Fin n)) (r : Fin n) : IsTranslation (hochschildX M S r) (t.hochschild S) := by
  have h := (t.isTranslation_componentwise hc S r).act
    (M.commute_componentwise_koszulOn S (xl_mem_biCentralizer M r)).symm (t.commute_koszulOn S)
  exact h

theorem hochschild_mem_hochschildPiece (S : Finset (Fin n)) (m : ℕ) {a j b : ℤ}
    {z : M.HochschildTotal S} (hz : z ∈ M.hochschildPiece S a j b) :
    t.hochschild S m z ∈ M.hochschildPiece S (a - 2 * m) j b := by
  obtain ⟨φ, hφ, rfl⟩ := hz
  refine ⟨⟨M.componentwise S (t.Δ m) φ.1, ?_⟩, ?_, rfl⟩
  · rw [LinearMap.mem_ker, ← Module.End.mul_apply, (t.commute_koszulOn S m).eq,
      Module.End.mul_apply, LinearMap.mem_ker.1 φ.2, map_zero]
  · have h := M.componentwise_mem_koszulPiece S (t.hasBidegree m) hφ
    rwa [add_zero, ← sub_eq_add_neg] at h

theorem commute_hochschildDifferential (S : Finset (Fin n)) (m : ℕ) :
    Commute (M.hochschildDifferential S) (t.hochschild S m) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
    (Subtype.ext (funext fun I => (t.map_d m (v.1 I)).symm)))

end TranslationPowers

section Grading

variable {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] {κ : Type*}
  [DecidableEq κ]

/-- A map between graded modules that respects the degrees commutes with the projections. -/
theorem proj_map_apply {P : κ → Submodule k U} (hP : DirectSum.IsInternal P)
    {Q : κ → Submodule k V} (hQ : DirectSum.IsInternal Q) {f : U →ₗ[k] V} (e : κ ≃ κ)
    (hf : ∀ i, ∀ v ∈ P i, f v ∈ Q (e i)) (i : κ) (v : U) :
    Internal.proj Q hQ (e i) (f v) = f (Internal.proj P hP i v) := by
  refine LinearMap.congr_fun (f := Internal.proj Q hQ (e i) ∘ₗ f) (g := f ∘ₗ Internal.proj P hP i)
    (Internal.ext_of_isInternal P hP fun j u hu => ?_) v
  simp only [LinearMap.comp_apply]
  by_cases hij : i = j
  · subst hij
    rw [Internal.proj_of_mem P hP hu, Internal.proj_of_mem Q hQ (hf i u hu)]
  · rw [Internal.proj_of_mem_ne P hP hij hu, map_zero,
      Internal.proj_of_mem_ne Q hQ (e.injective.ne hij) (hf j u hu)]

end Grading

open OperatorHomology

/-- The homology of Hochschild cohomology in one tridegree. -/
abbrev homologyPiece (M : BimoduleComplex k n) (S : Finset (Fin n)) (a j b : ℤ) :
    Submodule k (OperatorHomology (M.hochschildDifferential S)) :=
  OperatorHomology.piece (M.hochschildDifferential S) (M.hochschildPiece S) a j b

/-- The variable of `r` on the homology of Hochschild cohomology. -/
abbrev homologyX (M : BimoduleComplex k n) (S : Finset (Fin n)) (r : Fin n) :
    Module.End k (OperatorHomology (M.hochschildDifferential S)) :=
  act (hochschildX M S r) (commute_X_hochschildD M S r).symm

theorem commute_hochschildDifferential_wedge (M : BimoduleComplex k n) (S : Finset (Fin n))
    (r : Fin n) : Commute (M.hochschildDifferential S) (M.hochschildWedge S r) :=
  M.commute_hochschildEnd_hochschildWedge S ⟨M.d, d_mem_biCentralizer M⟩ r

/-- The exterior generator of `r` on the homology of Hochschild cohomology. -/
abbrev homologyTheta (M : BimoduleComplex k n) (S : Finset (Fin n)) (r : Fin n) :
    Module.End k (OperatorHomology (M.hochschildDifferential S)) :=
  act (M.hochschildWedge S r) (commute_hochschildDifferential_wedge M S r)

/-- The homology of Hochschild cohomology is the polynomials in the variable of the base point with
coefficients in the homology at the base point. -/
theorem exists_equiv_finsupp (t : TranslationPowers M) {c : ℤ}
    (hc : ∀ a b, a < c → M.piece a b = ⊥) (S : Finset (Fin n)) (r : Fin n) :
    ∃ e : OperatorHomology (M.hochschildDifferential S) ≃ₗ[k] (ℕ →₀ M.BasepointHomology S r),
      (∀ z, e (homologyX M S r z) = (e z).mapDomain Nat.succ) ∧
      ∀ (a j b : ℤ) (m : ℕ), ∀ w ∈ M.basepointPiece S r a j b,
        e.symm (Finsupp.single m w) ∈ homologyPiece M S (a + 2 * m) j b := by
  have hX := (commute_X_hochschildD M S r).symm
  have hT := t.isTranslation_hochschild hc S r
  have hT' := hT.act hX (t.commute_hochschildDifferential S)
  have hdd : M.hochschildDifferential S * M.hochschildDifferential S = 0 :=
    (M.HochschildTotal S).d_mul_d
  let χ : OperatorHomology (M.hochschildDifferential S) →ₗ[k] M.BasepointHomology S r :=
    OperatorHomology.map (E := basepointD M S r) (LinearMap.range (hochschildX M S r)).mkQ rfl
  have hχs : Function.Surjective χ := map_surjective_of_exact (Submodule.mkQ_surjective _)
    (Submodule.ker_mkQ _) hdd rfl hX hT.injective hT'.injective
  have hχk : LinearMap.ker χ = LinearMap.range (act (hochschildX M S r) hX) :=
    ker_map_of_exact (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _) hdd rfl hX hT.injective
  let q : (_ ⧸ LinearMap.range (act (hochschildX M S r) hX)) ≃ₗ[k] M.BasepointHomology S r :=
    (Submodule.quotEquivOfEq _ _ hχk.symm).trans (χ.quotKerEquivOfSurjective hχs)
  let e := (LinearEquiv.ofBijective _ hT'.bijective_expansion).trans
    (Finsupp.mapRange.linearEquiv q)
  have he : ∀ z m, e z m = χ (act (t.hochschild S m) (t.commute_hochschildDifferential S m) z) :=
    fun _ _ => rfl
  refine ⟨e, fun z => ?_, fun a j b m w hw => ?_⟩
  · have hχX : ∀ u, χ (act (hochschildX M S r) hX u) = 0 := fun u =>
      LinearMap.mem_ker.1 (hχk ▸ LinearMap.mem_range_self _ u)
    ext m
    rw [he]
    cases m with
    | zero =>
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), ← hχX z]
      exact congrArg χ (LinearMap.congr_fun hT'.zero _)
    | succ m =>
      rw [Finsupp.mapDomain_apply Nat.succ_injective, he]
      refine (congrArg χ (hT'.succ_apply m z)).trans ?_
      rw [map_add, hχX, zero_add]
  · have hint : DirectSum.IsInternal fun p : ℤ × ℤ × ℤ => homologyPiece M S p.1 p.2.1 p.2.2 :=
      Internal.isInternal_operatorHomology _ (M.isInternal_hochschildPiece S) _
        (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
        fun _ _ hv => M.hochschildDifferential_mem_hochschildPiece S hv
    have hdeg : ∀ (l : ℕ) (p : ℤ × ℤ × ℤ), ∀ z ∈ homologyPiece M S p.1 p.2.1 p.2.2,
        e z l ∈ M.basepointPiece S r (p.1 - 2 * l) p.2.1 p.2.2 := by
      rintro l p _ ⟨v, hv, rfl⟩
      exact ⟨⟨(LinearMap.range (hochschildX M S r)).mkQ (t.hochschild S l v.1), _⟩,
        ⟨_, t.hochschild_mem_hochschildPiece S l hv, rfl⟩, rfl⟩
    have hproj := fun (l : ℕ) => proj_map_apply hint (M.isInternal_basepointPiece S r)
      (f := Finsupp.lapply l ∘ₗ e.toLinearMap)
      (Equiv.prodCongr (Equiv.subRight (2 * (l : ℤ))) (Equiv.refl _)) (hdeg l)
      (a + 2 * m, j, b) (e.symm (Finsupp.single m w))
    have h1 : Internal.proj _ hint (a + 2 * m, j, b) (e.symm (Finsupp.single m w)) =
        e.symm (Finsupp.single m w) := by
      refine e.injective (Finsupp.ext fun l => ?_)
      refine (hproj l).symm.trans ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply, Finsupp.lapply_apply]
      rcases eq_or_ne m l with rfl | hml
      · rw [Finsupp.single_eq_same]
        exact Internal.proj_of_mem _ _ (by simpa using hw)
      · rw [Finsupp.single_eq_of_ne hml.symm, map_zero]
    rw [← h1]
    exact Internal.proj_mem _ hint (a + 2 * m, j, b) _

/-- The homology of Hochschild cohomology of all the variables is two copies of that of the others,
exchanged by the exterior generator of the base point. -/
theorem exists_equiv_prod (hθ : ∑ i, M.theta i = 0) (r : Fin n) :
    ∃ h : OperatorHomology (M.hochschildDifferential Finset.univ) ≃ₗ[k]
        OperatorHomology (M.hochschildDifferential (Finset.univ.erase r)) ×
          OperatorHomology (M.hochschildDifferential (Finset.univ.erase r)),
      (∀ z, h (homologyX M Finset.univ r z) = (homologyX M (Finset.univ.erase r) r (h z).1,
        homologyX M (Finset.univ.erase r) r (h z).2)) ∧
      (∀ z, h (homologyTheta M Finset.univ r z) = (0, (h z).1)) ∧
      ∀ a j b : ℤ, (homologyPiece M Finset.univ a j b).map h.toLinearMap =
        (homologyPiece M (Finset.univ.erase r) a j b).prod
          (homologyPiece M (Finset.univ.erase r) (a + 2) (j - 1) b) := by
  let g := hochschildSplit r hθ
  have hD : ∀ v, g (M.hochschildDifferential Finset.univ v) =
      (M.hochschildDifferential (Finset.univ.erase r) (g v).1,
        M.hochschildDifferential (Finset.univ.erase r) (g v).2) :=
    hochschildSplit_hochschildEnd r hθ _
  refine ⟨quotientProdEquiv (restrictProdEquiv g (map_ker_eq_prod g hD))
    (map_restrictProdEquiv_submoduleOf g (map_ker_eq_prod g hD) (map_range_eq_prod g hD)),
    fun z => ?_, fun z => ?_, fun a j b => ?_⟩
  · induction z using Submodule.Quotient.induction_on with
    | H v =>
      have hc := hochschildSplit_hochschildEnd r hθ ⟨M.xl r, xl_mem_biCentralizer M r⟩ v.1
      exact Prod.ext (congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Prod.fst hc)))
        (congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Prod.snd hc)))
  · induction z using Submodule.Quotient.induction_on with
    | H v =>
      have hc := hochschildSplit_hochschildWedge r hθ v.1
      exact Prod.ext ((congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Prod.fst hc))).trans
          (Submodule.Quotient.mk_zero _))
        (congrArg Submodule.Quotient.mk (Subtype.ext (congrArg Prod.snd hc)))
  · exact map_quotientProdEquiv_map_mkQ _ _ (map_restrictProdEquiv_submoduleOf g
      (map_ker_eq_prod g hD) (map_hochschildSplit_hochschildPiece r hθ a j b))

open Polynomial DualNumber TensorProduct in
/-- **Unreduced homology is reduced homology tensor `k[x, θ]`.**  For every braid word `w` and every
strand `r`, over every commutative ring: the variable of `r` acts as `x`, its exterior generator as
`θ`, and `x` has tridegree `(2, 0, 0)`, `θ` has `(-2, 1, 0)`. -/
theorem exists_tensorReducedEquiv (k : Type) [CommRing k] (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (r : Fin n) :
    ∃ E : k[ε][X] ⊗[k] ReducedHomology k n w r ≃ₗ[k]
        OperatorHomology ((rouquierEH k n w).hochschildDifferential Finset.univ),
      (∀ p z, E ((X * p) ⊗ₜ z) = homologyX (rouquierEH k n w) Finset.univ r (E (p ⊗ₜ z))) ∧
      (∀ p z, E ((C ε * p) ⊗ₜ z) =
        homologyTheta (rouquierEH k n w) Finset.univ r (E (p ⊗ₜ z))) ∧
      ∀ (a j b : ℤ) (m : ℕ),
        ∀ z ∈ (rouquierEH k n w).basepointPiece (Finset.univ.erase r) r a j b,
          E ((X ^ m : k[ε][X]) ⊗ₜ z) ∈
            homologyPiece (rouquierEH k n w) Finset.univ (a + 2 * m) j b ∧
          E ((C ε * X ^ m : k[ε][X]) ⊗ₜ z) ∈
            homologyPiece (rouquierEH k n w) Finset.univ (a + 2 * m - 2) (j + 1) b := by
  obtain ⟨t⟩ := nonempty_translationPowers_rouquierEH k n w
  obtain ⟨c, hc⟩ := exists_rouquierEH_piece_eq_bot (k := k) w
  have hθ := (rouquierEH k n w).sum_theta_eq_zero (rouquierAction k n w).lact_eq_ract
  obtain ⟨h, hx, hw, hp⟩ := exists_equiv_prod hθ r
  obtain ⟨e, hex, hep⟩ := exists_equiv_finsupp t hc (Finset.univ.erase r) r
  obtain ⟨E, h1, h2, h3⟩ := exists_tensorEquiv (h.trans (e.prodCongr e))
    (fun z => (congrArg (e.prodCongr e) (hx z)).trans (Prod.ext (hex _) (hex _)))
    fun z => (congrArg (e.prodCongr e) (hw z)).trans (Prod.ext (map_zero e) rfl)
  refine ⟨E, h1, h2, fun a j b m z hz => ?_⟩
  have hz' := hep a j b m z hz
  have hE : h (E ((X ^ m : k[ε][X]) ⊗ₜ z)) = (e.symm (Finsupp.single m z), 0) := by
    rw [h3]
    exact (h.apply_symm_apply _).trans (Prod.ext rfl (map_zero e.symm))
  refine ⟨(map_linearEquiv_prod_mk_mem h (hp _ _ _) _).2 ?_,
    (map_linearEquiv_prod_mk_mem h (hp _ _ _) _).2 ?_⟩
  · rw [hE]
    exact ⟨hz', zero_mem _⟩
  · rw [h2, hw, hE, sub_add_cancel, add_sub_cancel_right]
    exact ⟨zero_mem _, hz'⟩

end FurtherTheory
