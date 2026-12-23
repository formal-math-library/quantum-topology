/-
Changing the signs of the variables of a twisted complex.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Laurent
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedMatrix
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.ClassShift

/-!
# Changing the signs of the variables

A complex over the Laurent polynomials with one line keeps it when the variables are multiplied by
signs, and the character of the line changes by these signs.  For the signed twisted differential
this is the change of the system of orientations by signs at pairs of points.

## Main definitions and results

* `FloerTheory.TwistedInfinity.signChange ε`: the ring automorphism.
* `FloerTheory.TwistedInfinity.HasOneLine.map`: one line along an isomorphism of rings.
* `FloerTheory.TwistedInfinity.signedTwistedMatrix_eq_map_signChange`: the twisted differential.
-/

open Set Function Matrix HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open scoped Manifold ContDiff
open FloerAnalysis.Weighted (weight)

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- One line is carried along by isomorphisms of rings. -/
theorem HasOneLine.map {A B : Type*} [CommRing A] [CommRing B] {χ : A →+* ℤ} {G : Type*} [Fintype G]
    {D : Matrix G G A} (h : HasOneLine χ D) (φ : A ≃+* B) :
    HasOneLine (χ.comp φ.symm) (D.map φ) := by
  obtain ⟨e, he, he0⟩ := h
  have hmul (E : Matrix G G A) (v : G → A) : E.map φ *ᵥ (φ ∘ v) = φ ∘ (E *ᵥ v) :=
    funext fun i => ((φ : A →+* B).map_mulVec E v i).symm
  have hinv (v : G → B) : φ ∘ φ.symm ∘ v = v := funext fun i => φ.apply_symm_apply _
  have hinj : Injective fun v : G → A => φ ∘ v := φ.injective.comp_left
  have hmem (v : LinearMap.ker (D.map φ).mulVecLin) :
      φ.symm ∘ (v : G → B) ∈ LinearMap.ker D.mulVecLin := by
    have := v.2
    rw [LinearMap.mem_ker, mulVecLin_apply] at this ⊢
    refine hinj ?_
    change φ ∘ _ = φ ∘ _
    rw [← hmul, hinv, this]
    exact funext fun i => (map_zero φ).symm
  refine ⟨{ toFun := fun v => e ⟨φ.symm ∘ v, hmem v⟩
            map_add' := fun v w => ?_
            map_smul' := fun a v => ?_ }, fun n => ?_, fun v => ?_⟩
  · rw [← map_add]
    exact congrArg e (Subtype.ext (funext fun i => map_add φ.symm _ _))
  · refine (congrArg e (Subtype.ext (funext fun i => map_mul φ.symm a _))).trans
      (e.map_smulₛₗ (φ.symm a) ⟨φ.symm ∘ v, hmem v⟩)
  · obtain ⟨v, rfl⟩ := he n
    refine ⟨⟨φ ∘ v, ?_⟩, congrArg e (Subtype.ext (funext fun i => φ.symm_apply_apply _))⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, hmul, show D *ᵥ v = 0 from v.2]
    exact funext fun i => map_zero φ
  · refine (he0 _).trans ⟨fun ⟨w, hw⟩ => ⟨φ ∘ w, ?_⟩, fun ⟨w, hw⟩ => ⟨φ.symm ∘ w, hinj ?_⟩⟩
    · rw [hmul, hw, hinv]
    · change φ ∘ _ = φ ∘ _
      rw [← hmul, hinv, hw, hinv]

variable {s : ℕ} (ε : Fin s → ℤˣ)

/-- The sign of an exponent when the variables are signs. -/
def exponentSign : Multiplicative (Fin s → ℤ) →* ℤˣ where
  toFun g := ∏ i, ε i ^ g.toAdd i
  map_one' := by simp
  map_mul' g g' := by simp [_root_.zpow_add, Finset.prod_mul_distrib]

/-- The variables of the Laurent polynomials multiplied by signs. -/
def signChange : Laurent s ≃+* Laurent s :=
  let f : Laurent s →ₐ[ℤ] Laurent s := AddMonoidAlgebra.lift ℤ (Laurent s) (Fin s → ℤ)
    { toFun := fun g => AddMonoidAlgebra.single g.toAdd (exponentSign ε g : ℤ)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun g g' => by simp [AddMonoidAlgebra.single_mul_single] }
  have hf : f.comp f = .id ℤ _ := AddMonoidAlgebra.algHom_ext (fun g => by
    simp [f, AddMonoidAlgebra.smul_single]) (Subsingleton.elim _ _)
  (AlgEquiv.ofAlgHom f f hf hf).toRingEquiv

theorem signChange_single (g : Fin s → ℤ) (a : ℤ) :
    signChange ε (AddMonoidAlgebra.single g a) =
      AddMonoidAlgebra.single g (a * exponentSign ε (.ofAdd g)) :=
  (AddMonoidAlgebra.lift_single _ g a).trans (AddMonoidAlgebra.smul_single ..)

variable {ε} in
/-- Changing the variables by their signs under a character makes it trivial on them. -/
theorem comp_signChange_symm_laurentUnit {χ : Laurent s →+* ℤ}
    (h : ∀ i, χ (laurentUnit i : (Laurent s)ˣ) = ε i) (i : Fin s) :
    χ.comp ((signChange ε).symm : Laurent s →+* Laurent s) (laurentUnit i : (Laurent s)ˣ) = 1 := by
  have h1 : exponentSign ε (.ofAdd (Pi.single i 1)) = ε i := by
    change ∏ j, ε j ^ (Pi.single i 1 : Fin s → ℤ) j = ε i
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
      Pi.single_eq_same, zpow_one]
  have h2 : (signChange ε).symm (laurentUnit i : (Laurent s)ˣ) =
      (ε i : ℤ) • ((laurentUnit i : (Laurent s)ˣ) : Laurent s) := by
    refine (signChange_single ε (Pi.single i 1) 1).trans (Eq.trans ?_
      (AddMonoidAlgebra.smul_single ..).symm)
    rw [h1, one_mul, smul_eq_mul, mul_one]
  refine (congrArg χ h2).trans ?_
  rw [map_zsmul, h, smul_eq_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {p q : Fin s → S}
  (hp : ∀ i, p i ∈ offCurves (range ∘ α) (range ∘ β))
  (hq : ∀ i, q i ∈ offCurves (range ∘ α) (range ∘ β))

include hp hq in
/-- The weight of a class of discs without negative multiplicities in the Laurent polynomials. -/
theorem weight_laurentTurns {x y : Gen α β} {φ : Cls α β x y}
    (hφ : ∀ r ∈ offCurves (range ∘ α) (range ∘ β), 0 ≤ classMultiplicity φ r) :
    weight (laurentTurns s) (exponent α β (Fin.append p q) φ) =
      AddMonoidAlgebra.single
        (fun i => classMultiplicity φ (q i) - classMultiplicity φ (p i)) 1 := by
  have hpq : ∀ i, Fin.append p q i ∈ offCurves (range ∘ α) (range ∘ β) :=
    Fin.addCases (fun i => (Fin.append_left p q i).symm ▸ hp i)
      fun i => (Fin.append_right p q i).symm ▸ hq i
  have he (i : Fin (s + s)) : exponent α β (Fin.append p q) φ i =
      (classMultiplicity φ (Fin.append p q i)).toNat :=
    exponent_apply hpq ((isDomain_classMultiplicity φ _ (hpq i) _).2 rfl)
  have hu (i : Fin s) : laurentTurns s (Fin.castAdd s i) =
      AddMonoidAlgebra.of ℤ (Fin s → ℤ) (.ofAdd (Pi.single i (-1))) :=
    Fin.append_left _ _ i
  have hu' (i : Fin s) : laurentTurns s (Fin.natAdd s i) =
      AddMonoidAlgebra.of ℤ (Fin s → ℤ) (.ofAdd (Pi.single i 1)) :=
    Fin.append_right _ _ i
  simp only [weight, Fin.prod_univ_add, he, Fin.append_left, Fin.append_right, hu, hu', ← map_pow,
    ← map_prod, ← map_mul]
  refine congrArg (fun g => AddMonoidAlgebra.single g (1 : ℤ)) (funext fun i => ?_)
  simp [Finset.sum_apply, Pi.single_apply, hφ _ (hp i), hφ _ (hq i), neg_add_eq_sub]

include hp hq in
/-- Changing a system of orientations by signs at pairs of points multiplies the variables of the
signed twisted differential by these signs. -/
theorem signedTwistedMatrix_eq_map_signChange
    {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {os : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β))}
    {os' : CoherentOrientation 𝒥' (torus (range ∘ α)) (torus (range ∘ β))}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ (x y : Gen α β) (t : Disc α β J x y), ∀ r ∈ offCurves (range ∘ α) (range ∘ β),
      0 ≤ classMultiplicity t.1.1 r)
    (h : ∀ (x y : Gen α β) (t : Disc α β J x y), os'.diskSign (x := x) (y := y) J t.1.1 t.2.1 =
      ((∏ i, ε i ^ (classMultiplicity t.1.1 (q i) - classMultiplicity t.1.1 (p i)) : ℤˣ) : ℤ) *
        os.diskSign (x := x) (y := y) J t.1.1 t.2.1) (G : Set (Gen α β)) :
    signedTwistedMatrix os' J (Fin.append p q) (laurentTurns s) G =
      (signedTwistedMatrix os J (Fin.append p q) (laurentTurns s) G).map (signChange ε) := by
  refine Matrix.ext fun y x => ?_
  refine Eq.trans (finsum_congr fun t => ?_)
    ((signChange ε).toAddEquiv.toAddMonoidHom.map_finsum_of_injective
      (signChange ε).injective _).symm
  refine Eq.trans ?_ (map_mul (signChange ε) _ _).symm
  rw [weight_laurentTurns hp hq (hJ _ _ t), h, signChange_single, map_intCast, one_mul,
    Int.cast_mul, mul_right_comm, mul_comm]
  refine congrArg (_ * ·) ?_
  rw [← zsmul_eq_mul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rfl

end FloerTheory.TwistedInfinity

end
