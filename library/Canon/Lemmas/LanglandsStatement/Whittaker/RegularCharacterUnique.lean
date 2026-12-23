import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.LeastDegree
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterCharts

/-!
# The character of maps `f_α` is unique

The functions on the unipotent radical of the weight of a simple root are the multiples of one. So
a simple root has one character and one coordinate on the Borel subgroup. On charts with sections of
`F` a functional has one value at a point, and values can be moved there. So characters of the same
maps `L_α → ω`, read on two charts with the same trace, have the same values.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.unique`: the coordinate of a simple root.
* `LanglandsStatement.IsCharacterOn.lineValue_eq`: the character.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra PositiveGradedBialgebra
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}

include hG in
/-- **A simple root has one character and one coordinate.** -/
theorem IsSimpleRootCoordinate.unique {α : X} (hα : α ∈ P.simpleRoots) {ξ ξ' a a' : H ⧸ P.borel}
    (h : IsSimpleRootCoordinate P α ξ a) (h' : IsSimpleRootCoordinate P α ξ' a') :
    ξ = ξ' ∧ a = a' := by
  classical
  obtain ⟨deg, hA, hdeg, hsimple⟩ := P.toBorelTorus.exists_isPositiveGrading_height hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  have hξ {ξ a} (h : IsSimpleRootCoordinate P α ξ a) :
      P.productHom ξ = AddMonoidAlgebra.single α 1 ⊗ₜ 1 :=
    (congrArg (Algebra.TensorProduct.map _ _) h.comul_character).trans
      (congrArg₂ (· ⊗ₜ ·) h.torusRestriction_character (h.radicalRestriction_character hA))
  obtain rfl : ξ = ξ' := hinj ((hξ h).trans (hξ h').symm)
  have ha {a} (h : IsSimpleRootCoordinate P α ξ a) :
      P.productHom a = AddMonoidAlgebra.single α 1 ⊗ₜ P.toBorelTorus.radicalRestriction a := by
    refine (congrArg (Algebra.TensorProduct.map _ _) h.comul_coordinate).trans
      ((map_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (congrArg (· ⊗ₜ _) h.torusRestriction_character)
      (congrArg (· ⊗ₜ _) h.torusRestriction_coordinate)).trans ?_
    rw [TensorProduct.zero_tmul, add_zero]
    rfl
  obtain ⟨I, ⟨G⟩⟩ :=
    exists_generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading
  have := G.finite hA
  have hbij := P.toBorelTorus.bijOn_degree hG hA G
  obtain ⟨i, -, rfl⟩ := hbij.surjOn (P.simpleRoots_subset hα)
  have hi : deg (G.degree i) = 2 := (hsimple _ (P.simpleRoots_subset hα)).2 hα
  have key {a} (h : IsSimpleRootCoordinate P (G.degree i) ξ a) :=
    G.exists_smul_elem_eq hA (fun _ _ ↦ hbij.injOn trivial trivial) (by omega)
      (fun j ↦ by have := hdeg _ (hbij.mapsTo (Set.mem_univ j)); omega)
      h.radicalRestriction_mem_grading
  obtain ⟨t, ht⟩ := key h
  obtain ⟨t', ht'⟩ := key h'
  obtain ⟨v, hv⟩ := h.exists_toForm_eq_one hG hα
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [← ht, zero_smul, map_zero] at hv
    exact zero_ne_one hv
  have hc : (t' * t⁻¹) • a = a' := hinj <| by
    rw [map_smul, ha h, ha h', ← TensorProduct.tmul_smul, ← ht, ← ht', smul_smul,
      inv_mul_cancel_right₀ ht0]
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 := h'.coordinate_rootVector ((t' * t⁻¹) • b) hc
  rw [map_smul, h.coordinate_rootVector b rfl, smul_eq_mul, mul_one] at h1
  exact ⟨rfl, by rw [← hc, h1, one_smul]⟩

variable {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup C}
  {f : ∀ α : P.simpleRoots,
    F.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle C.hom}
  {χ χ' : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory} {U₀ U₁ : C.left.Opens}
  {t : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁) → k}

include hG in
/-- **Characters of the same maps are equal**, if they are read on two charts with the same
trace. -/
theorem IsCharacterOn.lineValue_eq (ht : IsCechTrace U₀ U₁ t) (h : IsCharacterOn P f χ U₀ U₁ t)
    (h' : IsCharacterOn P f χ' U₀ U₁ t) (A : BunUnipotentPoint P.toBorelTorus C F) :
    lineValue χ A = lineValue χ' A := by
  classical
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  let _ : RightActObj (SplitTorus.scheme k X) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨V₀, V₁, h₀, h₁, σ₀, σ₁, hσ₀, hσ₁, hcov, h₀₁, -⟩ :=
    SplitTorus.exists_twoCharts (C := C) (M := X) (π := F.proj) F.isPullback
  obtain ⟨t', ht', hl⟩ := ht.exists_forall_eq h₀ h₁ hcov
  obtain ⟨s, hs, hsum⟩ := h
  obtain ⟨s', hs', hsum'⟩ := h'
  refine (hsum A).trans ((finsum_congr fun α ↦ ?_).trans (hsum' A).symm)
  obtain ⟨ξ, a, ha, r, hr, rfl⟩ := exists_isSimpleRootCoordinate P hG α.2
  have hval {s : ∀ A : BunUnipotentPoint P.toBorelTorus C F, A.borel.algebra}
      (hs : ∃ ξ a : H ⧸ P.borel, IsSimpleRootCoordinate P α.1 ξ a ∧
        ∀ A, HasClassValue ξ a U₀ U₁ (fun c ↦ t ((f α).app (U₀ ⊓ U₁) c)) A (s A)) :
      HasClassValue (r (AddMonoidAlgebra.single α.1 1)) a V₀ V₁
        (fun c ↦ t' ((f α).app (V₀ ⊓ V₁) c)) A (s A) := by
    obtain ⟨ξ, b, hb, hs⟩ := hs
    obtain ⟨rfl, rfl⟩ := hb.unique hG α.2 ha
    exact (hs A).of_haveSameClass hinj hr ht.sup_eq_top h₀ h₁ hcov
      fun c c' hc ↦ hl _ _ (hc.map (f α))
  exact (existsUnique_hasClassValue hA hinj hr ha.comul_coordinate h₀ h₁ h₀₁
    (σ₀ := SplitTorus.openToChart h₀ ≫ σ₀)
    (by rw [Category.assoc, hσ₀, SplitTorus.openToChart_chartι])
    (σ₁ := SplitTorus.openToChart h₁ ≫ σ₁)
    (by rw [Category.assoc, hσ₁, SplitTorus.openToChart_chartι])
    (fun x y ↦ by rw [map_add, ht'.map_add])
    (fun b x ↦ by rw [Scheme.Modules.Hom.app_smul, ht'.map_smul])
    (fun p q ↦ (ht'.eq_zero_iff _).2 ⟨(f α).app V₀ p, (f α).app V₁ q, by
      rw [map_sub, Scheme.Modules.app_sectionRes, Scheme.Modules.app_sectionRes]⟩) A).unique
    (hval (hs α)) (hval (hs' α))

end LanglandsStatement

end
