import Canon.Lemmas.GeometricCanonicalBasis.PolynomialAction

/-!
# Actions of the algebra of a quiver on shifted objects

Let polynomials give morphisms from `E` to objects `L i`, and let the dots and crossings of the
algebra of a quiver act on them by morphisms between the `L i` whose degrees are not those of the
grading of the algebra. If shifts of the objects `L i` correct the degrees, the algebra acts on the
shifted objects.

## Main results

* `exists_isQuiverAction_shift`: the action.
-/

universe u v w

open CategoryTheory KLRAlgebra MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- An object is a retract of a shift of itself, by morphisms of opposite degrees. -/
theorem exists_comp_eq_id {𝒟 : Type*} [Category* 𝒟] [HasShift 𝒟 ℤ] {X Y : 𝒟} {p : ℤ}
    (e : X⟦p⟧ ≅ Y) : ∃ (ι : ShiftedHom X Y (-p)) (κ : ShiftedHom Y X p),
      ι.comp κ (add_neg_cancel p) = ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X) := by
  refine ⟨((shiftFunctorZero' 𝒟 (0 : ℤ) rfl).inv.app X ≫
    (shiftFunctorAdd' 𝒟 p (-p) 0 (add_neg_cancel p)).hom.app X) ≫ e.hom⟦-p⟧' , e.inv, ?_⟩
  simp [ShiftedHom.comp, ShiftedHom.mk₀, ← Functor.map_comp_assoc]

variable {I : Type u} {K : Type v} [Field K] {ν : Multiset I} {𝒟 : Type*} [Category* 𝒟]
  [Preadditive 𝒟] [Linear K 𝒟] [HasShift 𝒟 ℤ] {E : 𝒟} {L L' : Seq ν → 𝒟} {p : Seq ν → ℤ}
  {φ : ∀ i, MvPolynomial (Fin (Multiset.card ν)) K →ₗ[K] ∀ n : ℤ, ShiftedHom E (L i) n}
  {Γ : Quiver.{w} I} {c : I → I → ℤ}

/-- Let the dots and crossings of the algebra of a quiver act by morphisms between the objects
`L i`, the dots by morphisms of degree two and the crossings by morphisms whose degrees become those
of the algebra if each `L i` is shifted by `p i`. Then the algebra acts on the shifted objects. -/
theorem exists_isQuiverAction_shift (e : ∀ i, (L i)⟦p i⟧ ≅ L' i)
    (hdot : ∀ a i, ∃ x : ShiftedHom (L i) (L i) (2 : ℤ), ∀ (f) (n n' : ℤ) (e : 2 + n = n'),
      (φ i f n).comp x e = φ i (X a * f) n')
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν), ∃ (m : ℤ)
      (t : ShiftedHom (L i) (L (i.swap a)) m), p i + m = p (i.swap a) - c (i (lo a)) (i (hi a)) ∧
        ∀ (f) (n n' : ℤ) (e : m + n = n'),
          (φ i f n).comp t e = φ (i.swap a) (factorCrossOp (arrowFactor Γ) a i f) n') :
    ∃ φ' : ∀ i, MvPolynomial (Fin (Multiset.card ν)) K →ₗ[K] ∀ n : ℤ, ShiftedHom E (L' i) n,
      IsQuiverAction φ' Γ c ∧ ∀ i f, φ' i f = 0 → φ i f = 0 := by
  choose ι κ h using fun i => exists_comp_eq_id (e i)
  let φ' (i : Seq ν) : MvPolynomial (Fin (Multiset.card ν)) K →ₗ[K]
      ∀ n : ℤ, ShiftedHom E (L' i) n :=
    { toFun f n := (φ i f (n + p i)).comp (ι i) (by omega)
      map_add' f g := funext fun n => by
        rw [map_add, Pi.add_apply, ShiftedHom.add_comp]
        rfl
      map_smul' r f := funext fun n => by
        rw [map_smul, Pi.smul_apply, ShiftedHom.smul_comp]
        rfl }
  have hκ (i : Seq ν) (f) (n : ℤ) : (φ' i f n).comp (κ i) (add_comm _ _) = φ i f (n + p i) := by
    refine (ShiftedHom.comp_assoc _ (ι i) (κ i) _ (add_neg_cancel (p i)) (by omega)).trans ?_
    rw [h, ShiftedHom.comp_mk₀_id]
  have key {i j : Seq ν} {m m' : ℤ} (g : ShiftedHom (L i) (L j) m) (hm : p i + m = p j + m')
      {T : MvPolynomial (Fin (Multiset.card ν)) K → MvPolynomial (Fin (Multiset.card ν)) K}
      (hg : ∀ (f) (n n' : ℤ) (e : m + n = n'), (φ i f n).comp g e = φ j (T f) n') :
      ∃ g' : ShiftedHom (L' i) (L' j) m', ∀ (f) (n n' : ℤ) (e : m' + n = n'),
        (φ' i f n).comp g' e = φ' j (T f) n' := by
    refine ⟨((κ i).comp g rfl).comp (ι j) (by omega), fun f n n' e => ?_⟩
    rw [← ShiftedHom.comp_assoc (φ' i f n) ((κ i).comp g rfl) (ι j) (a₁₂ := n' + p j) (a₂₃ := m')
      (by omega) (by omega) (by omega), ← ShiftedHom.comp_assoc (φ' i f n) (κ i) g (add_comm _ _)
      rfl (by omega), hκ, hg]
    rfl
  refine ⟨φ', ⟨fun a i => ?_, fun a i => ?_⟩, fun i f hf => funext fun n => ?_⟩
  · obtain ⟨x, hx⟩ := hdot a i
    exact key x rfl hx
  · obtain ⟨m, t, hm, ht⟩ := hcross a i
    exact key t (by omega) ht
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + p i := ⟨n - p i, by omega⟩
    rw [← hκ, hf, Pi.zero_apply, ShiftedHom.zero_comp]
    rfl

end ComparisonTheorems.GeometricCanonicalBasis
