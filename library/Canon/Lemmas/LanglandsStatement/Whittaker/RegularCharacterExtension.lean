import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.LanglandsStatement.Whittaker.RootFunctional

/-!
# The root character in terms of multiples of an extension

Let `W` be a non-split extension of `O` by `L_α`. On two affine charts the lifts of `1` to `W`
differ by a section `q` of `L_α` that is no Čech difference, and the crossed functions of a point by
a multiple of `q`. If `L_α` is isomorphic to `ω`, a multiple of the isomorphism sends `q` to a
differential with trace `1`, and its value at the point is the multiple of `W`. So the extension
character can be given by the multiples of non-split extensions in place of classes.

## Main results

* `LanglandsStatement.IsRootCharacter.exists_isExtensionMultiple`: the extensions.
* `LanglandsStatement.isRootCharacter_of_isExtensionMultiple`: the converse.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra PositiveGradedBialgebra
open AlgebraicGeometry.Scheme.Modules (sectionRes scaleIso structureModule)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C}
  {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

include hG in
/-- **The root character is a sum of multiples of non-split extensions.** -/
theorem IsRootCharacter.exists_isExtensionMultiple (hχ : IsRootCharacter P F χ) :
    ∃ s : P.simpleRoots → ∀ A : BunUnipotentPoint P.toBorelTorus C F, A.borel.algebra,
      (∀ α, HasExtensionMultiples P F α.1 (s α)) ∧ ∀ A, lineValue χ A = ∑ᶠ α, s α A := by
  obtain ⟨κ, hκ⟩ := hχ
  choose s hs hsum using hκ
  obtain ⟨x, U, V, c, hV, h⟩ := exists_isLogDifferential_isAffineOpen C
  obtain ⟨t, ht, hc⟩ := h.exists_isCechTrace hV
  refine ⟨fun α A ↦ s A α, fun α ↦ ?_, hsum⟩
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨ξ, a, ha, r, hr, rfl⟩ := exists_isSimpleRootCoordinate P hG α.2
  have hq : (F.associatedBundle (FDComod.character k α.1)).IsQuasicoherent :=
    SchemeTorsor.isQuasicoherent_associatedBundle F _
  have hinv {W : C.left.Opens} (z : Γ(Scheme.canonicalBundle C.hom, W)) :
      (κ α).hom.app W ((κ α).inv.app W z) = z :=
    congrArg (fun φ : Scheme.canonicalBundle C.hom ⟶ _ ↦ φ.app W z) (κ α).inv_hom_id
  have hne (p q) : sectionRes _ inf_le_left p - sectionRes _ inf_le_right q ≠
      (κ α).inv.app (U ⊓ V) c := fun e ↦ by
    refine one_ne_zero (hc.symm.trans ((ht.eq_zero_iff c).2
      ⟨(κ α).hom.app _ p, (κ α).hom.app _ q, ?_⟩))
    rw [← Scheme.Modules.app_sectionRes, ← Scheme.Modules.app_sectionRes, ← map_sub, e, hinv]
  refine ⟨_, a, _, _, _, Scheme.Modules.cocycleExtensionι_π _ U V _, ha,
    Scheme.Modules.cocycleExtension_shortExact _ _ h.sup_eq_top,
    Scheme.Modules.isEmpty_cocycleExtension_splitting _ _ hne, fun A ↦ ?_⟩
  exact (((hs A α).hasClassValue hG h ht hc ha).hasClass_inv hinj hr ht hc).isExtensionMultiple A
    (s A α) hinj hr h.sup_eq_top

include hG in
/-- **Multiples of non-split extensions add up to a root character** if the lines of the
simple roots are isomorphic to the canonical bundle. -/
theorem isRootCharacter_of_isExtensionMultiple
    (hF : ∀ α ∈ P.simpleRoots,
      Nonempty (F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom))
    {s : P.simpleRoots → ∀ A : BunUnipotentPoint P.toBorelTorus C F, A.borel.algebra}
    (hs : ∀ α, HasExtensionMultiples P F α.1 (s α)) (hsum : ∀ A, lineValue χ A = ∑ᶠ α, s α A) :
    IsRootCharacter P F χ := by
  obtain ⟨x, U, V, c, hV, h⟩ := exists_isLogDifferential_isAffineOpen C
  obtain ⟨t, ht⟩ := exists_isCechTrace h.isAffineOpen hV h.sup_eq_top
  have key (α : P.simpleRoots) : ∃ f : F.associatedBundle (FDComod.character k α.1) ≅
      Scheme.canonicalBundle C.hom, ∃ ξ a : H ⧸ P.borel, IsSimpleRootCoordinate P α.1 ξ a ∧
        ∀ A, HasClassValue ξ a U V (fun c ↦ t (f.hom.app (U ⊓ V) c)) A (s α A) := by
    obtain ⟨ξ, a, W, i, π, h', ha, hS, hsplit, hext⟩ := hs α
    have hq : (F.associatedBundle (FDComod.character k α.1)).IsQuasicoherent :=
      SchemeTorsor.isQuasicoherent_associatedBundle F _
    obtain ⟨w₀, w₁, q, hw₀, hw₁, hw, hne⟩ :=
      Scheme.Modules.exists_lift_sub hS hsplit h.isAffineOpen hV h.sup_eq_top
    obtain ⟨f⟩ := hF α α.2
    have hb : t (f.hom.app (U ⊓ V) q) ≠ 0 := fun h ↦ by
      obtain ⟨p, p', hp⟩ := (ht.eq_zero_iff _).1 h
      refine hne (f.inv.app _ p) (f.inv.app _ p') ?_
      rw [← Scheme.Modules.app_sectionRes, ← Scheme.Modules.app_sectionRes, ← map_sub, hp]
      exact congrArg (fun φ : F.associatedBundle (FDComod.character k α.1) ⟶ _ ↦ φ.app _ q)
        f.hom_inv_id
    let b : k →+* Γ(C.left, ⊤) := algebraMap k (overSections C.hom ⊤)
    refine ⟨f ≪≫ scaleIso _ (b (t (f.hom.app (U ⊓ V) q))⁻¹) (b (t (f.hom.app _ q)))
      (by rw [← map_mul, inv_mul_cancel₀ hb, map_one]), ξ, a, ha, fun A ↦ ?_⟩
    obtain ⟨f₀, f₁, hf₀, hf₁, hf'⟩ := (hext A).exists_isUnitLift hw₀ hw₁ hw
    refine ⟨f₀, f₁, 1, fun _ ↦ q, fun _ ↦ s α A, hf₀, hf₁, ?_, ?_⟩
    · rw [hf', Fin.sum_univ_one]
    · have h := ht.app_scale (t (f.hom.app _ q))⁻¹ (f.hom.app _ q)
      rw [inv_mul_cancel₀ hb] at h
      rw [Fin.sum_univ_one]
      exact (one_smul k _).symm.trans (congrArg (· • s α A) h.symm)
  choose f ξ a ha hs' using key
  exact (isRootCharacter_iff hG).2
    ⟨f, U, V, t, ht, s, fun α ↦ ⟨ξ α, a α, ha α, hs' α⟩, hsum⟩

end LanglandsStatement
