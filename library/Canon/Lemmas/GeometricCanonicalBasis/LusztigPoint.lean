import Canon.Lemmas.GeometricCanonicalBasis.FlagComplex
import Canon.Lemmas.GeometricCanonicalBasis.FlagSchemeBasic
import Canon.Lemmas.GeometricCanonicalBasis.PerversePoint

/-!
# Lusztig's sheaves for the multiples of one vertex

In a graph without loops the representations of dimension vector `n i`, for a vertex `i`, are zero.
So their space is a point, and the constant sheaf is the only one of Lusztig's sheaves on it.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} (k : Type u) [Field k]

open Classical in
omit [Finite I] in
/-- In a graph without loops the space of representations of dimension vector `n i` is a point. -/
theorem isIso_repSpace_single (hloop : ∀ h, out h ≠ inn h) (i : I) (n : ℕ) :
    IsIso (repSpace out inn k (Pi.single i n) ↘ Spec (.of k)) := by
  have : IsEmpty (Σ h : Ω, Fin ((Pi.single i n : I → ℕ) (inn h)) ×
      Fin ((Pi.single i n : I → ℕ) (out h))) := ⟨fun ⟨h, a, b⟩ ↦ by
    have ha : inn h = i := by
      by_contra hi
      rw [Pi.single_eq_of_ne hi] at a
      exact a.elim0
    have hb : out h = i := by
      by_contra hi
      rw [Pi.single_eq_of_ne hi] at b
      exact b.elim0
    exact hloop h (hb.trans ha.symm)⟩
  infer_instance

variable {k} {ℓ : ℕ} [Fact ℓ.Prime]

open Classical in
/-- The complex `L_ν` for the type `ν = ((i, n))` with one member is the constant sheaf. -/
theorem nonempty_flagComplex_single_iso (hloop : ∀ h, out h ≠ inn h) (i : I) (n : ℕ) :
    Nonempty (flagComplex out inn k ℓ (Pi.single i n) ![(i, n)] ≅ AdicComplex.constant ℓ _) := by
  have h₁ := isIso_repSpace_single k hloop i n
  have h₂ := isIso_flagMap out inn k (Pi.single i n) (flagType ![(i, n)]) (by simp [flagType])
  have h₃ : topologicalKrullDim
      (flagScheme out inn k (Pi.single i n) (flagType ![(i, n)])) = 0 := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ (flagMap out inn k (Pi.single i n)
      (flagType ![(i, n)]) ≫ repSpace out inn k (Pi.single i n) ↘
        Spec (.of k)).homeomorph.isHomeomorph]
    exact (topologicalKrullDim_zero_of_discreteTopology (Spec (.of k))).antisymm
      topologicalKrullDim_nonneg
  unfold flagComplex
  rw [h₃]
  exact ⟨(shiftFunctorZero _ ℤ).app _ ≪≫ AdicComplex.pushforwardConstantIso _⟩

variable [IsAlgClosed k]

omit [Finite I] in
open Classical in
/-- For the multiples of one vertex the constant sheaf is the only simple perverse sheaf. -/
theorem isSimplePerverse_single_iff (hloop : ∀ h, out h ≠ inn h) {i : I} {n : ℕ}
    {P : AdicComplex ℓ (repSpace out inn k (Pi.single i n))} :
    P.IsSimplePerverse ↔ Nonempty (P ≅ AdicComplex.constant ℓ _) := by
  have := isIso_repSpace_single k hloop i n
  let f := repSpace out inn k (Pi.single i n) ↘ Spec (.of k)
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ isSimplePerverse_of_iso
    ((AdicComplex.pushforwardConstantIso (inv f)) ≪≫ e.symm)
    (isSimplePerverse_pushforward (inv f) (isSimplePerverse_point_iff.2 ⟨.refl _⟩))⟩
  obtain ⟨e⟩ := isSimplePerverse_point_iff.1 (isSimplePerverse_pushforward f h)
  exact ⟨(AdicComplex.pushforwardHomInvIso f).symm.app P ≪≫
    (AdicComplex.pushforward ℓ (inv f)).mapIso e ≪≫ AdicComplex.pushforwardConstantIso (inv f)⟩

open Classical ZeroObject in
/-- The constant sheaf is the only member of `P_V` for the multiples of one vertex. -/
theorem lusztigSheaves_single_iff (hloop : ∀ h, out h ≠ inn h) {i : I} {n : ℕ}
    {P : AdicComplex ℓ (repSpace out inn k (Pi.single i n))} :
    lusztigSheaves out inn k ℓ (Pi.single i n) P ↔ Nonempty (P ≅ AdicComplex.constant ℓ _) := by
  refine ⟨fun h ↦ (isSimplePerverse_single_iff hloop).1 h.1, fun ⟨e⟩ ↦ lusztigSheaves_iff.2
    ⟨(isSimplePerverse_single_iff hloop).2 ⟨e⟩, 1, ![(i, n)], by simp [flagType], 0, 0, ?_⟩⟩
  obtain ⟨e'⟩ := nonempty_flagComplex_single_iso (k := k) (ℓ := ℓ) hloop i n
  exact ⟨e' ≪≫ e.symm ≪≫ ((shiftFunctorZero _ ℤ).app P).symm ≪≫ isoBiprodZero (isZero_zero _)⟩

/-- For the graph with one vertex and no arrows the constant sheaf is the only member of `P_V`. -/
theorem lusztigSheaves_iff_of_unique [Unique I] [IsEmpty Ω] {d : I → ℕ}
    {P : AdicComplex ℓ (repSpace out inn k d)} :
    lusztigSheaves out inn k ℓ d P ↔ Nonempty (P ≅ AdicComplex.constant ℓ _) := by
  have hd : d = @Pi.single I (fun _ ↦ ℕ) _ (fun a b ↦ Classical.propDecidable (a = b)) default
      (d default) := by
    ext i
    obtain rfl := Unique.eq_default i
    simp
  generalize d default = n at hd
  subst hd
  exact lusztigSheaves_single_iff isEmptyElim

end ComparisonTheorems.GeometricCanonicalBasis
