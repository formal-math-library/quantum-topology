/-
The isomorphism of a diagonal exchange for the tori of two lattices of exponents.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlipDegree

/-!
# The isomorphism of a diagonal exchange

Two lattices of exponents of the faces correspond if membership only depends on the exponents on the
boundary of the square and on the other faces, and is the same after a quarter turn.  Then the
automorphism of a diagonal exchange restricts to an isomorphism of their skew fields of fractions.

## Main results

* `FurtherTheorems.SLnNaturality.exists_eq_of_mem_adjoin`: the pairs of values are related by the
  automorphism.
* `FurtherTheorems.SLnNaturality.exists_algEquiv_of_mem_iff`: the isomorphism.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnSkein Matrix QuantumGroup

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Fintype F] (w : Rˣ) {f₁ f₂ : F}
  (k₁ k₂ : Fin 3)

/-- An automorphism of a diagonal exchange fixes the monomials of the other faces. -/
theorem map_e_other {ρ : QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂) →ₐ[R]
      QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂)}
    (hρ : ∀ a, ρ (QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 0 a)) =
        QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 1 a)) {f : F} (h₁ : f ≠ f₁)
    (h₂ : f ≠ f₂) (x : SmallVertex n → ℤ) :
    ρ (QuantumTorus.toFractionField w _ (QuantumTorus.e w _
        ⟨singleFace f x, singleFace_mem_squareLattice h₁ h₂ k₁ k₂ x⟩)) =
      QuantumTorus.toFractionField w _ (QuantumTorus.e w _
        ⟨singleFace f x, singleFace_mem_squareLattice h₁ h₂ k₁ k₂ x⟩) := by
  let ε : squareLattice n f₁ f₂ k₁ k₂ → QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂) :=
    fun y => QuantumTorus.toFractionField w _ (QuantumTorus.e w _ y)
  let G : AddSubgroup (squareLattice n f₁ f₂ k₁ k₂) :=
    { carrier := {y | ρ (ε y) = ε y}
      zero_mem' := by
        show ρ (ε 0) = ε 0
        simp only [ε, QuantumTorus.e_zero, map_one]
      add_mem' := by
        intro a b ha hb
        show ρ (ε (a + b)) = ε (a + b)
        simp only [ε, QuantumTorus.e_add, map_smul, map_mul]
        exact congrArg _ (congrArg₂ _ ha hb)
      neg_mem' := by
        intro a ha
        have h1 : ε (-a) = (((w ^ squareForm n f₁ f₂ k₁ k₂ a a)⁻¹ : Rˣ) : R) • (ε a)⁻¹ := by
          simp only [ε]
          rw [QuantumTorus.FractionField.inv_toFractionField_e, smul_smul, Units.inv_mul, one_smul]
        show ρ (ε (-a)) = ε (-a)
        rw [h1, map_smul, map_inv₀]
        exact congrArg _ (congrArg _ ha) }
  have hx : (⟨singleFace f x, singleFace_mem_squareLattice h₁ h₂ k₁ k₂ x⟩ :
      squareLattice n f₁ f₂ k₁ k₂) = ∑ b, x b • ⟨singleFace f (Pi.single b 1),
        singleFace_mem_squareLattice h₁ h₂ k₁ k₂ _⟩ := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    simp only [AddSubgroup.coe_zsmul, ← map_zsmul, ← map_sum]
    refine congrArg (singleFace f) (funext fun b => ?_)
    rw [Finset.sum_apply, Finset.sum_eq_single b (fun c _ hc => by
      rw [Pi.smul_apply, Pi.single_eq_of_ne hc.symm, smul_zero]) (by simp), Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
  have key : (⟨singleFace f x, singleFace_mem_squareLattice h₁ h₂ k₁ k₂ x⟩ :
      squareLattice n f₁ f₂ k₁ k₂) ∈ G := by
    rw [hx]
    exact sum_mem fun b _ => zsmul_mem (show _ ∈ G from hρ (.other f b h₁ h₂)) _
  exact key

/-- **The pairs of values are related by the automorphism** of a diagonal exchange. -/
theorem exists_eq_of_mem_adjoin (hf : f₁ ≠ f₂)
    {ρ : QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂) →ₐ[R]
      QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂)}
    (hρ : ∀ a, ρ (QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 0 a)) =
        QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 1 a))
    (harc : ∀ {i j : Fin 4}, i ≠ j → ∀ s t, ρ (QuantumTorus.toFractionField w _
          (squareArc n R w f₁ f₂ k₁ k₂ i j s t)) =
        QuantumTorus.toFractionField w _ (squareArc n R w f₁ f₂ k₁ k₂ (i + 1) (j + 1) s t))
    {z : QuantumTorus R w (faceForm n F) × QuantumTorus R w (faceForm n F)}
    (hz : z ∈ Algebra.adjoin R (flipPairs n w f₁ f₂ k₁ k₂)) :
    ∃ x y, (squareToFace n w f₁ f₂ k₁ k₂ x, squareToFace n w f₁ f₂ k₁ k₂ y) = z ∧
      ρ (QuantumTorus.toFractionField w _ x) = QuantumTorus.toFractionField w _ y := by
  let ι := QuantumTorus.toFractionField (R := R) w (squareForm n f₁ f₂ k₁ k₂)
  let S := (AlgHom.equalizer ((ρ.comp ι).comp (AlgHom.fst R _ _)) (ι.comp (AlgHom.snd R _ _))).map
    (AlgHom.prodMap (squareToFace n w f₁ f₂ k₁ k₂) (squareToFace n w f₁ f₂ k₁ k₂))
  have hS : Algebra.adjoin R (flipPairs n w f₁ f₂ k₁ k₂) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, k, h₁, h₂, rfl⟩ | ⟨i, j, s, t, hij, rfl⟩)
    · exact ⟨(_, _), map_e_other w k₁ k₂ hρ h₁ h₂ k, Prod.ext (squareToFace_e _ _ _ _ _ _)
        (squareToFace_e _ _ _ _ _ _)⟩
    · exact ⟨(_, _), harc hij s t, Prod.ext (squareToFace_squareArc w k₁ k₂ hf hij s t)
        (squareToFace_squareArc w k₁ k₂ hf (by simpa using hij) s t)⟩
  obtain ⟨⟨x, y⟩, hxy, h⟩ := hS hz
  exact ⟨x, y, h, hxy⟩

variable {Λ Λ' : Type*} [AddCommGroup Λ] [UniqueSums Λ] [AddCommGroup Λ'] [UniqueSums Λ']
  {ω : Λ →+ Λ →+ ℤ} {ω' : Λ' →+ Λ' →+ ℤ}

omit [IsDomain R] [UniqueSums Λ] in
/-- The torus of a lattice of exponents of a square in the torus of the faces. -/
theorem squareToFace_map (i : Λ →+ squareLattice n f₁ f₂ k₁ k₂)
    (hω : ∀ a b, squareForm n f₁ f₂ k₁ k₂ (i a) (i b) = ω a b) (x : QuantumTorus R w ω) :
    squareToFace n w f₁ f₂ k₁ k₂ (QuantumTorus.map i hω x) =
      QuantumTorus.map ((squareLattice n f₁ f₂ k₁ k₂).subtype.comp i) hω x := by
  have h : (squareToFace n w f₁ f₂ k₁ k₂).comp (QuantumTorus.map (R := R) i hω) =
      QuantumTorus.map ((squareLattice n f₁ f₂ k₁ k₂).subtype.comp i) hω :=
    QuantumTorus.algHom_ext fun a => by
      rw [AlgHom.comp_apply, QuantumTorus.map_e i hω, squareToFace_e]
      exact (QuantumTorus.map_e (ω' := faceForm n F)
        ((squareLattice n f₁ f₂ k₁ k₂).subtype.comp i) hω a).symm
  exact DFunLike.congr_fun h x

/-- Fractions of a lattice that contains all exponents that vanish on the boundary. -/
theorem innerFraction_mul_mem {i : Λ →+ squareLattice n f₁ f₂ k₁ k₂} (hi : Function.Injective i)
    (hω : ∀ a b, squareForm n f₁ f₂ k₁ k₂ (i a) (i b) = ω a b)
    (h : ∀ x : squareLattice n f₁ f₂ k₁ k₂, boundaryValue f₁ f₂ k₁ k₂ x.1 = 0 → x ∈ i.range)
    {x : squareLattice n f₁ f₂ k₁ k₂} (hx : x ∈ i.range)
    (c : QuantumTorus.FractionField R w _) :
    innerFraction n R w f₁ f₂ k₁ k₂ c * QuantumTorus.toFractionField w _ (QuantumTorus.e w _ x) ∈
      (QuantumTorus.FractionField.mapLattice (R := R) (q := w) i hω hi).range := by
  have he : ∀ y ∈ i.range, QuantumTorus.toFractionField w _ (QuantumTorus.e w _ y) ∈
      (QuantumTorus.FractionField.mapLattice (R := R) (q := w) i hω hi).range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, QuantumTorus.FractionField.mapLattice_toFractionField_e _ _ _ a⟩
  refine mul_mem (QuantumTorus.FractionField.map_mem_range_of_closure _
    (innerFraction n R w f₁ f₂ k₁ k₂) Set.univ AddSubgroup.closure_univ (fun y _ => ?_) c) (he x hx)
  rw [innerFraction, QuantumTorus.FractionField.mapLattice_toFractionField_e]
  exact he _ (h _ y.2)

/-- **The isomorphism of a diagonal exchange** for two lattices of exponents that correspond under
a quarter turn. -/
theorem exists_algEquiv_of_mem_iff (hn : 2 ≤ n) (hf : f₁ ≠ f₂)
    {j' : Λ' →+ F × SmallVertex n → ℤ} (hj' : Function.Injective j')
    (hω' : ∀ a b, faceForm n F (j' a) (j' b) = ω' a b)
    (hL' : ∀ a, j' a ∈ squareLattice n f₁ f₂ k₁ k₂)
    {j : Λ →+ F × SmallVertex n → ℤ} (hj : Function.Injective j)
    (hω : ∀ a b, faceForm n F (j a) (j b) = ω a b) (hL : ∀ a, j a ∈ squareLattice n f₁ f₂ k₁ k₂)
    (h : ∀ x ∈ squareLattice n f₁ f₂ k₁ k₂, ∀ y ∈ squareLattice n f₁ f₂ k₁ k₂,
      boundaryValue f₁ f₂ k₁ k₂ x = rotateValue (boundaryValue f₁ f₂ k₁ k₂ y) →
        (x ∈ j'.range ↔ y ∈ j.range)) :
    ∃ Ψ : QuantumTorus.FractionField R w ω' ≃ₐ[R] QuantumTorus.FractionField R w ω,
      ∀ x y, (QuantumTorus.map j' hω' x, QuantumTorus.map j hω y) ∈
          Algebra.adjoin R (flipPairs n w f₁ f₂ k₁ k₂) →
        Ψ (QuantumTorus.toFractionField w ω' x) = QuantumTorus.toFractionField w ω y := by
  obtain ⟨ρ, hρ, harc, h4⟩ := exists_flipEquiv (R := R) w k₁ k₂ hn hf
  let i' : Λ' →+ squareLattice n f₁ f₂ k₁ k₂ := j'.codRestrict _ hL'
  let i : Λ →+ squareLattice n f₁ f₂ k₁ k₂ := j.codRestrict _ hL
  have hi' : Function.Injective i' := fun a b hab => hj' (congrArg Subtype.val hab)
  have hi : Function.Injective i := fun a b hab => hj (congrArg Subtype.val hab)
  have hr' : ∀ x : squareLattice n f₁ f₂ k₁ k₂, x.1 ∈ j'.range → x ∈ i'.range :=
    fun x ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩
  have hr : ∀ x : squareLattice n f₁ f₂ k₁ k₂, x.1 ∈ j.range → x ∈ i.range :=
    fun x ⟨a, ha⟩ => ⟨a, Subtype.ext ha⟩
  let J' := QuantumTorus.FractionField.mapLattice (R := R) (q := w)
    (ω' := squareForm n f₁ f₂ k₁ k₂) i' hω' hi'
  let J := QuantumTorus.FractionField.mapLattice (R := R) (q := w)
    (ω' := squareForm n f₁ f₂ k₁ k₂) i hω hi
  have he' : ∀ a, J' (QuantumTorus.toFractionField w _ (QuantumTorus.e w _ a)) =
      QuantumTorus.toFractionField w _ (QuantumTorus.e w _ (i' a)) :=
    QuantumTorus.FractionField.mapLattice_toFractionField_e _ _ _
  have he : ∀ a, J (QuantumTorus.toFractionField w _ (QuantumTorus.e w _ a)) =
      QuantumTorus.toFractionField w _ (QuantumTorus.e w _ (i a)) :=
    QuantumTorus.FractionField.mapLattice_toFractionField_e _ _ _
  have h1 : ∀ x, ρ (J' x) ∈ J.range := QuantumTorus.FractionField.map_mem_range_of_closure J
    (ρ.toAlgHom.comp J') Set.univ AddSubgroup.closure_univ fun a _ => by
      obtain ⟨x, hx, c, hc⟩ := exists_innerFraction_mul w k₁ k₂ hn hf (ρ := ρ.toAlgHom) hρ (i' a)
      rw [AlgHom.comp_apply, he', hc]
      refine innerFraction_mul_mem w k₁ k₂ hi hω (fun y hy => hr y ?_) (hr x ?_) c
      · exact (h 0 (zero_mem _) y y.2 (by rw [hy, map_zero, map_zero])).1 (zero_mem _)
      · exact (h _ (hL' a) x x.2 hx).1 ⟨a, rfl⟩
  have h2 : ∀ x, ρ.symm (J x) ∈ J'.range := QuantumTorus.FractionField.map_mem_range_of_closure J'
    (ρ.symm.toAlgHom.comp J) Set.univ AddSubgroup.closure_univ fun a _ => by
      obtain ⟨x, hx, c, hc⟩ := exists_innerFraction_mul_symm w k₁ k₂ hn hf hρ h4 (i a)
      rw [AlgHom.comp_apply, he]
      refine hc ▸ innerFraction_mul_mem w k₁ k₂ hi' hω' (fun y hy => hr' y ?_) (hr' x ?_) c
      · exact (h y y.2 0 (zero_mem _) (by rw [hy, map_zero, map_zero])).2 (zero_mem _)
      · exact (h x x.2 _ (hL a) hx).2 ⟨a, rfl⟩
  have hJ' : Function.Injective J' := QuantumTorus.FractionField.mapLattice_injective _ _ _
  have hJ : Function.Injective J := QuantumTorus.FractionField.mapLattice_injective _ _ _
  refine ⟨.restrictAlong J' hJ' J hJ ρ h1 h2, fun x y hxy => hJ ?_⟩
  refine (AlgEquiv.restrictAlong_spec _ _ _ _ _ _ _ _).trans ?_
  obtain ⟨x₀, y₀, hxy₀, h0⟩ := exists_eq_of_mem_adjoin w k₁ k₂ hf (ρ := ρ.toAlgHom) hρ harc hxy
  have hx : QuantumTorus.map (q := w) (ω' := squareForm n f₁ f₂ k₁ k₂) i' hω' x = x₀ :=
    squareToFace_injective w f₁ f₂ k₁ k₂
      ((squareToFace_map w k₁ k₂ i' hω' x).trans (congrArg Prod.fst hxy₀).symm)
  have hy : QuantumTorus.map (q := w) (ω' := squareForm n f₁ f₂ k₁ k₂) i hω y = y₀ :=
    squareToFace_injective w f₁ f₂ k₁ k₂
      ((squareToFace_map w k₁ k₂ i hω y).trans (congrArg Prod.snd hxy₀).symm)
  rw [← hx, ← hy] at h0
  refine Eq.trans (congrArg ρ (QuantumTorus.FractionField.map_toFractionField _ _ x)) (h0.trans ?_)
  exact (QuantumTorus.FractionField.map_toFractionField _ _ y).symm

end FurtherTheorems.SLnNaturality
