import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms
import Canon.Lemmas.GeometricCanonicalBasis.ClosedCondition

/-!
# Representations with a decomposition into lines

Let `w` be a sequence of vertices of an oriented graph. We consider representations `x` of the graph
on the trivial bundle of rank `N` at every vertex together with lines `f r` in the bundle at `w r`,
given by idempotent matrices of rank one, such that the lines at one vertex are orthogonal. The
arrow `h` takes the line `f r` to the sum of the lines `f s` with `ρ h r s`.

## Main definitions

* `IsLineSplitting`: the conditions on `x` and `f`.
* `splitScheme`: the scheme of these data.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Splitting

variable {I Ω : Type u} {out inn : Ω → I} {n N : ℕ} {R S : Type*} [CommRing R] [CommRing S]

open Classical in
variable (out inn) in
/-- The lines `f r` at the vertices `w r` are orthogonal at each vertex, and the matrix `x h` takes
`f r` to the sum of the lines `f s` with `ρ h r s`. -/
structure IsLineSplitting (w : Fin n → I) (ρ : Ω → Fin n → Fin n → Prop)
    (x : Ω → Matrix (Fin N) (Fin N) R) (f : Fin n → Matrix (Fin N) (Fin N) R) : Prop where
  isLine (r : Fin n) : IsLine (f r)
  mul_eq_zero (r s : Fin n) : r ≠ s → w r = w s → f r * f s = 0
  stable (h : Ω) (r : Fin n) : w r = out h →
    (∑ s with w s = inn h ∧ ρ h r s, f s) * x h * f r = x h * f r

variable {w : Fin n → I} {ρ : Ω → Fin n → Fin n → Prop}

/-- Ring homomorphisms respect decompositions of representations into lines. -/
theorem IsLineSplitting.map {x : Ω → Matrix (Fin N) (Fin N) R}
    {f : Fin n → Matrix (Fin N) (Fin N) R}
    (h : IsLineSplitting out inn w ρ x f) (φ : R →+* S) :
    IsLineSplitting out inn w ρ (fun h => (x h).map φ) fun r => (f r).map φ where
  isLine r := (h.isLine r).map φ
  mul_eq_zero r s hrs hw := by
    rw [← Matrix.map_mul, h.mul_eq_zero r s hrs hw, Matrix.map_zero _ (map_zero φ)]
  stable a r ha := by
    have := congrArg φ.mapMatrix (h.stable a r ha)
    simp only [map_mul, map_sum] at this
    exact this

/-- That given matrices decompose a representation into lines is a closed condition. -/
theorem isClosedCondition_isSplitting {R : Type u} [CommRing R] (x : Ω → Matrix (Fin N) (Fin N) R)
    (f : Fin n → Matrix (Fin N) (Fin N) R) : IsClosedCondition fun _ _ φ =>
      IsLineSplitting out inn w ρ (fun h => (x h).map φ) fun r => (f r).map φ := by
  classical
  have (S : Type u) [CommRing S] (φ : R →+* S) :
      IsLineSplitting out inn w ρ (fun h => (x h).map φ) (fun r => (f r).map φ) ↔
        (∀ r, IsLine ((f r).map φ)) ∧ (∀ r s, r ≠ s → w r = w s →
          (f r * f s).map φ = (0 : Matrix (Fin N) (Fin N) R).map φ) ∧
          ∀ h r, w r = out h → ((∑ s with w s = inn h ∧ ρ h r s, f s) * x h * f r).map φ =
            (x h * f r).map φ := by
    have h₁ (h r) : ((∑ s with w s = inn h ∧ ρ h r s, f s) * x h * f r).map φ =
        (∑ s with w s = inn h ∧ ρ h r s, (f s).map φ) * (x h).map φ * (f r).map φ := by
      rw [Matrix.map_mul, Matrix.map_mul]
      congr 2
      exact map_sum φ.mapMatrix _ _
    simp only [h₁, Matrix.map_mul, Matrix.map_zero _ (map_zero φ)]
    exact ⟨fun h => ⟨h.isLine, h.mul_eq_zero, h.stable⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  simp only [this]
  exact isClosedCondition_and (isClosedCondition_forall fun r => isClosedCondition_isLine _)
    (isClosedCondition_and (isClosedCondition_forall fun r => isClosedCondition_forall fun s =>
      isClosedCondition_forall fun _ => isClosedCondition_forall fun _ =>
        isClosedCondition_matrix _ _) (isClosedCondition_forall fun h =>
      isClosedCondition_forall fun r => isClosedCondition_forall fun _ =>
        isClosedCondition_matrix _ _))

end Splitting

variable {I Ω : Type u} (out inn : Ω → I) (k : Type u) [Field k] (N : ℕ) {n : ℕ} (w : Fin n → I)
  (ρ : Ω → Fin n → Fin n → Prop)

/-- There is a universal representation with a decomposition into lines. -/
theorem exists_splitScheme : ∃ (Z : Scheme.{u}) (z : Z ⟶ repSpace out inn k fun _ => N)
    (f : Fin n → Matrix (Fin N) (Fin N) Γ(Z, ⊤)), (IsAffine Z ∧ LocallyOfFiniteType z) ∧
      IsLineSplitting (N := N) out inn w ρ (pointMatrix z) f ∧ ∀ ⦃T : Scheme.{u}⦄
        (x : T ⟶ repSpace out inn k fun _ => N) (g : Fin n → Matrix (Fin N) (Fin N) Γ(T, ⊤)),
        IsLineSplitting (N := N) out inn w ρ (pointMatrix x) g →
          ∃! y : T ⟶ Z, y ≫ z = x ∧ ∀ r, (f r).map y.appTop = g r := by
  let X := repSpace out inn k fun _ => N
  let A := 𝔸(ULift.{u} (Fin n × Fin N × Fin N); X)
  let M (h : Ω) : Matrix (Fin N) (Fin N) Γ(X, ⊤) := pointMatrix (𝟙 X) h
  obtain ⟨Z, i, v, hi, hv, hZ⟩ := exists_universal_solution (X := X) (σ := Fin n × Fin N × Fin N)
    (P := fun S _ φ v => IsLineSplitting out inn w ρ (fun h => (M h).map φ) fun r =>
      .of fun a b => v (r, a, b)) (isClosedCondition_isSplitting (R := Γ(A, ⊤))
        (fun h => (M h).map (A ↘ X).appTop.hom) fun r =>
          .of fun a b => AffineSpace.coord X ⟨r, a, b⟩)
  have hM {T : Scheme.{u}} (x : T ⟶ X) : (fun h => (M h).map x.appTop.hom) = pointMatrix x :=
    funext fun h => by
      rw [← Category.comp_id x, pointMatrix_comp]
      rfl
  refine ⟨Z, i ≫ A ↘ X, fun r => .of fun a b => v (r, a, b), ?_, hM (i ≫ A ↘ X) ▸ hv,
    fun T x g hg => ?_⟩
  · have : IsAffine A := inferInstance
    exact ⟨isAffine_of_isAffineHom i, inferInstance⟩
  · obtain ⟨y, hy, hy'⟩ := hZ x (fun p => g p.1 p.2.1 p.2.2) (hM x ▸ hg)
    exact ⟨y, ⟨hy.1, fun r => Matrix.ext fun a b => hy.2 (r, a, b)⟩,
      fun y' h => hy' y' ⟨h.1, fun p => congrFun (congrFun (h.2 p.1) p.2.1) p.2.2⟩⟩

/-- The scheme of the representations with a decomposition into lines. -/
noncomputable def splitScheme : Scheme.{u} :=
  (exists_splitScheme out inn k N w ρ).choose

/-- The representation that belongs to a representation with a decomposition into lines. -/
noncomputable def splitMap : splitScheme out inn k N w ρ ⟶ repSpace out inn k fun _ => N :=
  (exists_splitScheme out inn k N w ρ).choose_spec.choose

/-- The line with number `r`. -/
noncomputable def splitLine (r : Fin n) :
    Matrix (Fin N) (Fin N) Γ(splitScheme out inn k N w ρ, ⊤) :=
  (exists_splitScheme out inn k N w ρ).choose_spec.choose_spec.choose r

instance : IsAffine (splitScheme out inn k N w ρ) :=
  (exists_splitScheme out inn k N w ρ).choose_spec.choose_spec.choose_spec.1.1

instance : LocallyOfFiniteType (splitMap out inn k N w ρ) :=
  (exists_splitScheme out inn k N w ρ).choose_spec.choose_spec.choose_spec.1.2

/-- The universal lines decompose the universal representation. -/
theorem isSplitting_splitLine : IsLineSplitting (N := N) out inn w ρ
    (pointMatrix (splitMap out inn k N w ρ)) (splitLine out inn k N w ρ) :=
  (exists_splitScheme out inn k N w ρ).choose_spec.choose_spec.choose_spec.2.1

variable {out inn k N w ρ}

/-- A representation with a decomposition into lines over `T` is the same as a morphism from `T` to
the scheme of all of them. -/
theorem existsUnique_hom_splitScheme {T : Scheme.{u}} {x : T ⟶ repSpace out inn k fun _ => N}
    {g : Fin n → Matrix (Fin N) (Fin N) Γ(T, ⊤)}
    (h : IsLineSplitting (N := N) out inn w ρ (pointMatrix x) g) :
    ∃! y : T ⟶ splitScheme out inn k N w ρ, y ≫ splitMap out inn k N w ρ = x ∧
      ∀ r, (splitLine out inn k N w ρ r).map y.appTop = g r :=
  (exists_splitScheme out inn k N w ρ).choose_spec.choose_spec.choose_spec.2.2 x g h

end ComparisonTheorems.GeometricCanonicalBasis
