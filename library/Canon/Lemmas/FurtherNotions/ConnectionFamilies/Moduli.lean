import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionModuliExists
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.PoincareBundle
import Canon.Lemmas.FurtherNotions.DualAbelianVariety

/-!
# Line bundles with connection on an abelian variety

Over an algebraically closed field of characteristic zero every abelian variety has a universal
family of line bundles with connection, over a group whose law is the tensor product; in positive
dimension this group is not of exponent two, as it contains the one-forms. A line bundle has a
connection exactly when it lies in `Pic⁰`.

## Main results

* `FurtherNotions.ConnectionFamily.exists_isUniversal`: the universal family.
* `FurtherNotions.ConnectionFamily.exists_obj_iso_iff`: the line bundles with a connection.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry TensorProduct ClassicalLanglands

open AlgebraicGeometry.Scheme.LineClass (along along_along along_mul mk_eq_mk_iff)

namespace FurtherNotions.ConnectionFamily

attribute [local instance] sectionsAlgebra

/-- A group containing a non-trivial vector space over a field of characteristic zero is not of
exponent two. -/
theorem exists_mul_self_ne_one_of_injective {k M N G : Type*} [Field k] [CharZero k]
    [AddCommMonoid M] [AddCommMonoid N] [Module k M] [Module k N] (_ : Nontrivial (M ⊗[k] N))
    [Monoid G] {κ : Multiplicative (M ⊗[k] N) →* G} (hκ : Function.Injective κ) :
    ∃ a : G, a * a ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : M ⊗[k] N)
  refine ⟨κ (.ofAdd v), fun h => hv ?_⟩
  have h2 : v + v = 0 := Multiplicative.ofAdd.injective
    (hκ ((map_mul κ _ _).trans (h.trans (map_one κ).symm)))
  rw [← two_smul k v] at h2
  rw [← one_smul k v, ← inv_mul_cancel₀ (two_ne_zero (α := k)), mul_smul, h2, smul_zero]

variable {k : Type u} [Field k] {A T T' : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The condition of `Pic⁰` over a base is stable under change of the base. -/
theorem isPicZero_pullback {N : (A ⊗ T).left.Modules} (h : IsPicZero A N) (s : T' ⟶ T) :
    IsPicZero A ((Scheme.Modules.pullback (A ◁ s).left).obj N) := by
  have h' : along (μ[A] ▷ T) (Scheme.LineClass.mk N h.1) =
      along (fst A A ▷ T) (Scheme.LineClass.mk N h.1) *
        along (snd A A ▷ T) (Scheme.LineClass.mk N h.1) :=
    mk_eq_mk_iff.2 h.2
  have hc : ∀ f : A ⊗ A ⟶ A, ((A ⊗ A) ◁ s) ≫ f ▷ T = f ▷ T' ≫ A ◁ s := fun f =>
    whisker_exchange f s
  have e := congrArg (along ((A ⊗ A) ◁ s)) h'
  simp only [along_mul, along_along, hc] at e
  simp only [← along_along] at e
  exact ⟨h.1.pullback _, mk_eq_mk_iff.1 e⟩

/-- The kernel of the one-forms lies in the group. -/
theorem exists_injective_oneForms {S B : Over (Spec (CommRingCat.of k))} [GrpObj S] [GrpObj B]
    {P : ConnectionLineBundle A S} {π : S ⟶ B} (h : P.HasOneFormKernel π) :
    ∃ κ : Multiplicative (Γ(T.left, ⊤) ⊗[k] globalOneForms A) →* (T ⟶ S), Function.Injective κ :=
  h.2.2.2.elim fun κ h => ⟨κ T, (h.2 T).1⟩

variable [IsAlgClosed k] [IsAbelianVariety A]

/-- There is a one-form on an abelian variety of positive dimension. -/
theorem nontrivial_oneForms (F : InvariantFrame A) (hF : 0 < F.rank)
    (T : Over (Spec (CommRingCat.of k))) [Nontrivial Γ(T.left, ⊤)] :
    Nontrivial (Γ(T.left, ⊤) ⊗[k] globalOneForms A) :=
  have : Nonempty (Fin F.rank) := ⟨⟨0, hF⟩⟩
  (F.oneFormsTensorEquiv T).toEquiv.nontrivial

variable [CharZero k]

/-- On an abelian variety of positive dimension a group for which the one-forms are a kernel is not
of exponent two. -/
theorem exists_mul_self_ne_one {S B : Over (Spec (CommRingCat.of k))} [GrpObj S] [GrpObj B]
    {P : ConnectionLineBundle A S} {π : S ⟶ B} (h : P.HasOneFormKernel π)
    (F : InvariantFrame A) (hF : 0 < F.rank)
    (T : Over (Spec (CommRingCat.of k))) [Nontrivial Γ(T.left, ⊤)] : ∃ a : T ⟶ S, a * a ≠ 1 :=
  (exists_injective_oneForms h).elim fun _ =>
    exists_mul_self_ne_one_of_injective (nontrivial_oneForms F hF T)

/-- An abelian variety of dimension `g` has a universal family of line bundles with connection, over
a smooth connected group scheme of dimension `2 * g` whose law is the tensor product. -/
theorem exists_isUniversal {g : ℕ} (hg : topologicalKrullDim A.left = g) :
    ∃ (S : Over (Spec (CommRingCat.of k))) (_ : GrpObj S) (P : ConnectionLineBundle A S),
      P.IsUniversal ∧ P.IsTensorLaw ∧ ConnectedSpace S.left ∧
        SmoothOfRelativeDimension (2 * g) S.hom ∧
        (0 < g → ∃ a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ S, a * a ≠ 1) := by
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain ⟨B, _, Q, hQ, hT, hB, -⟩ := exists_isDualAbelianVariety hg
  obtain ⟨S, i, P, π, hP, hP', -, hS, hS', -, -, -, -, -, -, hker⟩ :=
    exists_connectionModuli hg hQ hT
  have : Nontrivial Γ((𝟙_ (Over (Spec (CommRingCat.of k)))).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact ⟨S, i, P, hP, hP', hS', hS, fun h => exists_mul_self_ne_one hker F (F.rank_eq hg ▸ h) _⟩

/-- A line bundle over a rational point of a dual abelian variety carries a connection. -/
theorem exists_obj_iso_of_point {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
    [IsAbelianVariety B] {Q : RigidifiedLineBundle η[A] B} (hQ : IsDualAbelianVariety A B Q)
    (hT : Q.IsTensorLaw) (b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ B) :
    ∃ L : ConnectionLineBundle A (𝟙_ _), Nonempty (L.obj ≅ (Q.pullback b).bundle.1) := by
  have := IsAbelianVariety.isIntegral A
  obtain ⟨g, hg⟩ := DualAbelianVariety.exists_topologicalKrullDim_eq A.hom
  have := IsAbelianVariety.isCommMonObj A
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain ⟨S, _, P, π, -, -, -, hS, -, -, -, hπ, -, -, hf, -⟩ := exists_connectionModuli hg hQ hT
  have : LocallyOfFiniteType S.hom :=
    have := SmoothOfRelativeDimension.smooth (2 * g) S.hom
    inferInstance
  obtain ⟨s, rfl⟩ := exists_point_comp_eq (q := π) hπ.surj b
  obtain ⟨L, hL⟩ := ConnectionLineBundle.exists_hom F s P
  exact ⟨L, hf _ s L hL⟩

/-- A line bundle on an abelian variety carries an integrable connection exactly when it lies in
`Pic⁰`. -/
theorem exists_obj_iso_iff (N : (A ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.Modules) :
    (∃ L : ConnectionLineBundle A (𝟙_ _), Nonempty (L.obj ≅ N)) ↔ IsPicZero A N := by
  let O := 𝟙_ (Over (Spec (CommRingCat.of k)))
  refine ⟨fun ⟨L, ⟨e⟩⟩ => ?_, fun h => ?_⟩
  · exact (L.hasPicZeroFibres k (𝟙 _) (𝟙 O)).of_iso ((Scheme.Modules.pullbackCongr
      (congrArg CommaMorphism.left (MonoidalCategory.whiskerLeft_id A O))).app L.obj ≪≫
        (Scheme.Modules.pullbackId _).app L.obj ≪≫ e)
  · have : Subsingleton O.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    obtain ⟨z⟩ := (h.1.pullback (sectionAlong η[A] O).left).nonempty_iso_unit_of_subsingleton
    have := IsAbelianVariety.isIntegral A
    obtain ⟨g, hg⟩ := DualAbelianVariety.exists_topologicalKrullDim_eq A.hom
    obtain ⟨B, _, Q, hQ, hT, _, -⟩ := exists_isDualAbelianVariety hg
    obtain ⟨b, ⟨e, -⟩, -⟩ := hQ.universal _ ⟨⟨N, h.1⟩, z⟩ fun _ _ _ s => isPicZero_pullback h s
    obtain ⟨L, ⟨i⟩⟩ := exists_obj_iso_of_point hQ hT b
    exact ⟨L, ⟨i ≪≫ e⟩⟩

end FurtherNotions.ConnectionFamily

end
