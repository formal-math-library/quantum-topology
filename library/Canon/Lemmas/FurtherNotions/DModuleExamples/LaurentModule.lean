import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.PushforwardStructure
import Canon.Lemmas.ClassicalLanglands.DeRhamCohomology.Line
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleOpenImmersion
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpacePoints

/-!
# The pushforward of the functions on the punctured line

Along an open immersion `j` the sections of the pushforward over `W` are those over `j⁻¹ W`, on
which operators act through their restrictions. So the functions on the punctured line give the
Laurent polynomials, with multiplication by polynomials and the derivative.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry Polynomial
  LaurentPolynomial
open DifferentialOperatorSheafTests (specOver derivationOperator derivationOperator_apply)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Open

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- The restriction of a vector field along an open immersion is a vector field. -/
theorem isVectorField_pullOperators {V₀ : V.left.Opens} {U : Y.left.Opens}
    (h : j.left ''ᵁ V₀ ≤ U) {θ : differentialOperatorsOn Y U} (hθ : IsVectorField θ) :
    IsVectorField (pullOperators j h θ) := fun T a b => by
  have hW : j.left ''ᵁ T.1 ≤ U := (j.left.image_mono T.2).trans h
  let e := sectionsAlgEquiv j (j.left.image_le_opensRange T.1) (eq_preimage_image j T.1)
  have he : ∀ t, (pullOperators j h θ).1 T (e t) = e (θ.1 ⟨_, hW⟩ t) :=
    pullOperators_apply j h θ hW (j.left.image_le_opensRange T.1) T (eq_preimage_image j T.1)
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [← map_mul, he, he, he, hθ, map_add, map_mul, map_mul]

/-- The restriction of an operator along an open immersion acts on the functions pulled back as the
operator does. -/
theorem pullOperators_pullbackSections {U : Y.left.Opens} (P : differentialOperatorsOn Y U)
    (a : Γ(Y.left, U)) :
    (pullOperators j (j.left.image_preimage_le U) P).1 ⟨j.left ⁻¹ᵁ U, le_rfl⟩
        (pullbackSections j le_rfl a) =
      pullbackSections j le_rfl (P.1 ⟨U, le_rfl⟩ a) := by
  have hW := j.left.image_preimage_le U
  have hR := j.left.image_le_opensRange (j.left ⁻¹ᵁ U)
  have hT := eq_preimage_image j (j.left ⁻¹ᵁ U)
  have e : ∀ b : Γ(Y.left, U), sectionsAlgEquiv j hR hT (restrictSections Y hW b) =
      pullbackSections j le_rfl b := fun b => (pullbackSections_restrict j hT.le hW b).symm
  rw [← e a, ← e, P.2.1 ⟨U, le_rfl⟩ ⟨_, hW⟩ hW a]
  exact pullOperators_apply j hW P hW hR ⟨j.left ⁻¹ᵁ U, le_rfl⟩ hT _

end Open

section Line

variable (k : Type u) [Field k]

/-- The inclusion of the punctured line into the line. -/
def puncturedLineInclusion : specOver k k[T;T⁻¹] ⟶ specOver k k[X] :=
  specMapOver toLaurentAlg

instance : IsOpenImmersion (puncturedLineInclusion k).left :=
  IsOpenImmersion.of_isLocalization (R := k[X]) (S := k[T;T⁻¹]) X

/-- The Laurent polynomials as functions on the preimage of the line. -/
def laurentSections :
    k[T;T⁻¹] ≃ₐ[k] Γ((specOver k k[T;T⁻¹]).left, (puncturedLineInclusion k).left ⁻¹ᵁ ⊤) :=
  functionsOnSpec k k[T;T⁻¹]

theorem pullbackSections_functionsOnSpec (p : k[X]) :
    pullbackSections (puncturedLineInclusion k) (U := (puncturedLineInclusion k).left ⁻¹ᵁ ⊤) le_rfl
      (functionsOnSpec k k[X] p) = laurentSections k (toLaurent p) :=
  pullbackSections_specMapOver toLaurentAlg p

/-- A polynomial acts on Laurent polynomials by multiplication. -/
theorem pullOperators_polynomial (p : k[X]) (f : k[T;T⁻¹]) :
    (pullOperators (puncturedLineInclusion k) ((puncturedLineInclusion k).left.image_preimage_le ⊤)
      (mulOn _ ⊤ (functionsOnSpec k k[X] p))).1 ⟨(puncturedLineInclusion k).left ⁻¹ᵁ ⊤, le_rfl⟩
        (laurentSections k f) = laurentSections k (toLaurent p * f) := by
  rw [pullOperators_mulOn _ _ le_rfl, pullbackSections_functionsOnSpec, map_mul]
  exact congrArg (· * laurentSections k f) (restrictSections_self _ _ _)

/-- The derivative of polynomials acts on Laurent polynomials as the derivative. -/
theorem pullOperators_derivative (f : k[T;T⁻¹]) :
    (pullOperators (puncturedLineInclusion k) ((puncturedLineInclusion k).left.image_preimage_le ⊤)
      (derivationOperator derivative')).1 ⟨(puncturedLineInclusion k).left ⁻¹ᵁ ⊤, le_rfl⟩
        (laurentSections k f) = laurentSections k (LaurentPolynomial.derivative f) := by
  let j := puncturedLineInclusion k
  let σ := laurentSections k
  let θ : differentialOperatorsOn (specOver k k[X]) ⊤ := derivationOperator derivative'
  have hθ : IsVectorField θ := fun V a b =>
    DifferentialOperatorSheafTests.germ_injective fun x =>
      DifferentialOperatorSheafTests.localDerivation_mul _ (DifferentialOperatorSheafTests.germ a x)
        (DifferentialOperatorSheafTests.germ b x)
  let θ' := pullOperators j (j.left.image_preimage_le ⊤) θ
  have hθ' : IsVectorField θ' := isVectorField_pullOperators j _ hθ
  let D : Derivation k k[T;T⁻¹] k[T;T⁻¹] := .mk' (σ.symm.toLinearMap ∘ₗ
      θ'.1 ⟨j.left ⁻¹ᵁ ⊤, le_rfl⟩ ∘ₗ σ.toLinearMap) fun a b => by
    refine (congrArg σ.symm ((congrArg (θ'.1 ⟨j.left ⁻¹ᵁ ⊤, le_rfl⟩) (map_mul σ a b)).trans
      (hθ' _ _ _))).trans ?_
    rw [map_add, map_mul, map_mul, σ.symm_apply_apply, σ.symm_apply_apply]
    rfl
  have hD : D = (CoordinateSystem.laurent k).deriv 0 :=
    (CoordinateSystem.laurent k).derivation_ext fun i => by
      rw [CoordinateSystem.deriv_coord, if_pos (Subsingleton.elim 0 i),
        CoordinateSystem.laurent_coord, ← toLaurent_X]
      refine (congrArg (fun a => σ.symm (θ'.1 ⟨j.left ⁻¹ᵁ ⊤, le_rfl⟩ a))
        (pullbackSections_functionsOnSpec k X).symm).trans ?_
      refine (congrArg σ.symm (pullOperators_pullbackSections j θ _)).trans ?_
      refine (congrArg (fun a => σ.symm (pullbackSections j le_rfl a))
        (derivationOperator_apply derivative' X)).trans ?_
      refine (congrArg σ.symm (pullbackSections_functionsOnSpec k _)).trans
        ((σ.symm_apply_apply _).trans ?_)
      simp
  have h : σ (D f) = θ'.1 ⟨j.left ⁻¹ᵁ ⊤, le_rfl⟩ (σ f) := σ.apply_symm_apply _
  exact h.symm.trans (congrArg σ ((Derivation.congr_fun hD f).trans
    (CoordinateSystem.laurent_deriv k 0 f)))

end Line

variable {k : Type u} [Field k] [CharZero k]

/-- **Along an open immersion the pushforward is the direct image**: its sections over `W` are those
over `j⁻¹ W`, on which an operator on `W` acts through its restriction. -/
theorem exists_pushforwardDModule_equiv {V Y : Over (Spec (CommRingCat.of k))} [Smooth V.hom]
    [Smooth Y.hom] (j : V ⟶ Y) [IsOpenImmersion j.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf V)) (W : Y.left.Opens) :
    ∃ e : ((pushforwardDModule j).obj M).val.obj (op W) ≃+ M.val.obj (op (j.left ⁻¹ᵁ W)),
      ∀ (P : differentialOperatorsOn Y W) (s : ((pushforwardDModule j).obj M).val.obj (op W)),
        e ((show (differentialOperatorSheaf Y).obj.obj (op W) from P) • s) =
          (show (differentialOperatorSheaf V).obj.obj (op (j.left ⁻¹ᵁ W)) from
            pullOperators j (j.left.image_preimage_le W) P) • e s := by
  let i := (pushforwardDModuleOpenIso j).app M
  have : IsIso (i.hom.val.app (op W)) :=
    inferInstanceAs (IsIso ((SheafOfModules.evaluation _ (op W)).map i.hom))
  refine ⟨AddEquiv.ofBijective (i.hom.val.app (op W)).hom.toAddMonoidHom
    (ConcreteCategory.bijective_of_isIso (i.hom.val.app (op W))), fun P s => ?_⟩
  exact (i.hom.val.app (op W)).hom.map_smul _ s

variable (k)

/-- **The functions on the punctured line are pushed forward to the Laurent polynomials**, on which
polynomials act by multiplication and the derivation of the line by the derivative. -/
theorem exists_pushforwardDModule_equiv_laurent :
    ∃ e : ((pushforwardDModule (puncturedLineInclusion k)).obj
        (structureModule (specOver k k[T;T⁻¹]))).val.obj (op ⊤) ≃+ k[T;T⁻¹],
      (∀ (p : k[X]) s, e ((show (differentialOperatorSheaf (specOver k k[X])).obj.obj (op ⊤) from
        mulOn (specOver k k[X]) ⊤ (functionsOnSpec k k[X] p)) • s) = toLaurent p * e s) ∧
      ∀ s, e ((show (differentialOperatorSheaf (specOver k k[X])).obj.obj (op ⊤) from
        derivationOperator derivative') • s) = LaurentPolynomial.derivative (e s) := by
  obtain ⟨e, he⟩ := exists_pushforwardDModule_equiv (puncturedLineInclusion k)
    (structureModule (specOver k k[T;T⁻¹])) ⊤
  have hs (P : differentialOperatorsOn (specOver k k[X]) ⊤)
      (s : ((pushforwardDModule (puncturedLineInclusion k)).obj
        (structureModule (specOver k k[T;T⁻¹]))).val.obj (op ⊤)) :
      e ((show (differentialOperatorSheaf (specOver k k[X])).obj.obj (op ⊤) from P) • s) =
        (pullOperators (puncturedLineInclusion k)
          ((puncturedLineInclusion k).left.image_preimage_le ⊤) P).1
            ⟨(puncturedLineInclusion k).left ⁻¹ᵁ ⊤, le_rfl⟩
              (laurentSections k ((laurentSections k).symm (e s))) := by
    exact (he P s).trans (congrArg
      ((pullOperators (puncturedLineInclusion k)
        ((puncturedLineInclusion k).left.image_preimage_le ⊤) P).1
          ⟨(puncturedLineInclusion k).left ⁻¹ᵁ ⊤, le_rfl⟩)
      ((laurentSections k).apply_symm_apply (e s)).symm)
  refine ⟨e.trans (laurentSections k).symm.toRingEquiv.toAddEquiv, fun p s => ?_, fun s => ?_⟩
  · refine (congrArg (laurentSections k).symm ((hs _ s).trans
      (pullOperators_polynomial k p _))).trans ?_
    exact (laurentSections k).symm_apply_apply _
  · refine (congrArg (laurentSections k).symm ((hs _ s).trans
      (pullOperators_derivative k _))).trans ?_
    exact (laurentSections k).symm_apply_apply _

end ClassicalLanglands

end
