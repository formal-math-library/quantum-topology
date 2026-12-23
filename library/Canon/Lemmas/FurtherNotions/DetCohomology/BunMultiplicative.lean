import Canon.ClassicalLanglands.BorelTorus.Nilradical
import Canon.ClassicalLanglands.BunDeterminant
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunDualClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTrivialClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedFamily
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedTorsor
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Comodule.TrivialInvariant

/-!
# Determinants of cohomology of sums, duals and restrictions of representations

On a smooth projective curve the modules `P ↦ D(V_P ⊗ L)` and `P ↦ D(V_P ⊗ L) ⊗ D(V ⊗ L)⁻¹` on
`Bun_G` are multiplicative in short exact sequences of representations `V`; with twist a square
root of the canonical bundle the first does not change when `V` is replaced by its dual; and at an
induced bundle both are those of the restricted representation. So at a bundle of a reductive group
that is induced from a subgroup the determinant of the Lie algebra is a product over its summands.

## Main statements

* `FurtherNotions.nonempty_detCohomologyModule_iso_tensor`,
  `FurtherNotions.nonempty_normalisedDet_iso_tensor`.
* `FurtherNotions.nonempty_detCohomologyModule_dual_iso`.
* `FurtherNotions.nonempty_normalisedDet_induced_iso`, `FurtherNotions.nonempty_normalisedDet_borel_iso`,
  `FurtherNotions.nonempty_normalisedDet_adjoint_restrict_iso`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.3.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.DetCohomology (exists_isNaturalMultiplicativity exists_isNaturalDuality)
open AlgebraicGeometry (StackModule)

namespace FurtherNotions

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] {L : C.left.Modules}

/-- Representations have isomorphic bundles of determinants exactly when their classes agree. -/
theorem repClass_eq_iff (hL : L.IsVectorBundle) (V W : FDComod.{u, u} k H) :
    Bun.repClass C hL V = Bun.repClass C hL W ↔
      Nonempty (Bun.detCohomologyModule V L ≅ Bun.detCohomologyModule W L) := by
  rw [Bun.detCohomologyModule_eq V hL, Bun.detCohomologyModule_eq W hL]
  exact DetCohomology.StackFamily.detClass_eq_iff _ _ _

/-- The determinants of cohomology of the middle term of a short exact sequence of representations
are the products of those of the outer terms. -/
theorem nonempty_detCohomologyModule_iso_tensor (hL : L.IsVectorBundle)
    (S : ShortComplex (FDComod.{u, u} k H)) (hS : S.ShortExact) :
    Nonempty (Bun.detCohomologyModule S.X₂ L ≅
      (Bun.detCohomologyModule S.X₁ L).tensor (Bun.detCohomologyModule S.X₃ L)) := by
  obtain ⟨μ, hμ⟩ := exists_isNaturalMultiplicativity C.hom
  have h := Bun.repClass_eq_mul hL hμ S hS
  rw [Bun.detCohomologyModule_eq _ hL, Bun.detCohomologyModule_eq _ hL,
    Bun.detCohomologyModule_eq _ hL]
  exact StackModule.mk_eq_mk_iff.1 (Units.ext_iff.1 h)

/-- For a square root `θ` of the canonical bundle the determinants of cohomology with twist `θ` of
a representation and of its dual agree. -/
theorem nonempty_detCohomologyModule_dual_iso [CharZero k] {θ : C.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    (V : FDComod.{u, u} k H) :
    Nonempty (Bun.detCohomologyModule (FDComod.dual V) θ ≅ Bun.detCohomologyModule V θ) := by
  obtain ⟨ν, hν⟩ := exists_isNaturalDuality C.hom
  exact (repClass_eq_iff hθ.isVectorBundle _ _).1 (Bun.repClass_dual hθ hθω hν V)

/-- The class of the normalised determinant bundle: the determinants of a representation divided
by a power of those of the trivial line. -/
theorem class_normalisedDet_eq (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    (Bun.isLineBundle_normalisedDet V hL).class = Bun.repClass C hL V *
      (Bun.repClass C hL (FDComod.trivialRep H k) ^ Module.finrank k V)⁻¹ := by
  obtain ⟨μ, hμ⟩ := exists_isNaturalMultiplicativity C.hom
  rw [Bun.class_normalisedDet V hL, ← Bun.repClass_trivial hL V (FDComod.trivialRep H V)
    (fun _ => rfl) rfl, FDComod.eq_pow_finrank_of_trivial (Bun.repClass C hL)
    (Bun.repClass_eq_mul hL hμ) (FDComod.trivialRep H V) fun _ => rfl]
  rfl

/-- The normalised determinant bundle of the middle term of a short exact sequence of
representations is the product of those of the outer terms. -/
theorem nonempty_normalisedDet_iso_tensor (hL : L.IsVectorBundle)
    (S : ShortComplex (FDComod.{u, u} k H)) (hS : S.ShortExact) :
    Nonempty (Bun.normalisedDet S.X₂ L ≅
      (Bun.normalisedDet S.X₁ L).tensor (Bun.normalisedDet S.X₃ L)) := by
  obtain ⟨μ, hμ⟩ := exists_isNaturalMultiplicativity C.hom
  have h : (Bun.isLineBundle_normalisedDet S.X₂ hL).class =
      (Bun.isLineBundle_normalisedDet S.X₁ hL).class *
        (Bun.isLineBundle_normalisedDet S.X₃ hL).class := by
    rw [class_normalisedDet_eq, class_normalisedDet_eq, class_normalisedDet_eq,
      Bun.repClass_eq_mul hL hμ S hS, FDComod.finrank_of_shortExact hS, pow_add, mul_inv,
      mul_mul_mul_comm]
  exact StackModule.mk_eq_mk_iff.1 (Units.ext_iff.1 h)

/-- Isomorphic representations have isomorphic normalised determinant bundles. -/
theorem nonempty_normalisedDet_iso_of_iso (hL : L.IsVectorBundle) {V W : FDComod.{u, u} k H}
    (e : V ≅ W) : Nonempty (Bun.normalisedDet V L ≅ Bun.normalisedDet W L) := by
  refine (StackModule.IsLineBundle.class_eq_iff (Bun.isLineBundle_normalisedDet V hL)
    (Bun.isLineBundle_normalisedDet W hL)).1 ?_
  rw [class_normalisedDet_eq, class_normalisedDet_eq, Bun.repClass_congr hL e,
    FDComod.finrank_eq_of_iso e]

section Induced

variable {K : Type u} [CommRing K] [HopfAlgebra k K] (ϕ : H →ₐc[k] K) {S : Over (Spec (.of k))}
  {F : SchemeTorsor ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
  {h : F.tot ⟶ E.tot} (hproj : h ≫ E.proj = F.proj)
  (hact : F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec (ϕ : H →ₐ[k] K)) ≫ E.act)

include hproj hact in
omit [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] in
/-- At an induced bundle the determinant of cohomology is that of the restricted representation. -/
theorem nonempty_detCohomologyModule_induced_iso (V : FDComod.{u, u} k H) (L : C.left.Modules) :
    Nonempty ((Bun.detCohomologyModule V L).obj ⟨S, E⟩ ≅
      (Bun.detCohomologyModule (V.restrict ϕ.toCoalgHom) L).obj ⟨S, F⟩) := by
  have hea := F.changeFactor_comp_schemeAct E (𝟙 _) h (hproj.trans (Category.comp_id _).symm)
    (AlgHom.id k _) (ϕ : H →ₐ[k] K)
    (by rw [algHomEquivSpec_id, Category.comp_id, lift_fst_snd, Category.id_comp]; exact hact)
  exact ⟨DetCohomology.detCohomologyIso (Bun.inducedTwistedIso (a := ⟨S, F⟩) (AlgHom.id k _)
    (ϕ : H →ₐ[k] K) h (hproj.trans (Category.comp_id _).symm) hea (V := V)
    (V' := V.restrict ϕ.toCoalgHom) (LinearEquiv.refl k V) (fun v => by
      refine (LinearMap.congr_fun (LinearMap.lTensor_id _ _) _).trans ?_
      refine Eq.trans ?_ (LinearMap.congr_fun (LinearMap.rTensor_id _ _) _).symm
      rfl) Function.injective_id (Bun.perfectTwist L))⟩

include hproj hact in
/-- At an induced bundle the normalised determinant of a representation whose restriction splits
is the product of those of the summands. -/
theorem nonempty_normalisedDet_induced_iso (hL : L.IsVectorBundle) {V : FDComod.{u, u} k H}
    {m n n' : FDComod.{u, u} k K}
    (e : V.restrict ϕ.toCoalgHom ≅ FDComod.prod m (FDComod.prod n n')) :
    Nonempty ((Bun.normalisedDet V L).obj ⟨S, E⟩ ≅ ((Bun.normalisedDet m L).tensor
      ((Bun.normalisedDet n L).tensor (Bun.normalisedDet n' L))).obj ⟨S, F⟩) := by
  obtain ⟨i⟩ := nonempty_detCohomologyModule_induced_iso ϕ hproj hact V L
  obtain ⟨e₁⟩ := nonempty_normalisedDet_iso_of_iso (C := C) hL e
  obtain ⟨e₂⟩ := nonempty_normalisedDet_iso_tensor (C := C) hL _
    (FDComod.shortExact_prod m (FDComod.prod n n'))
  obtain ⟨e₃⟩ := nonempty_normalisedDet_iso_tensor (C := C) hL _ (FDComod.shortExact_prod n n')
  exact ⟨Scheme.Modules.tensorMapIso i (Iso.refl _) ≪≫ StackModule.isoApp
    (e₁ ≪≫ e₂ ≪≫ StackModule.tensorIsoOfIso (Iso.refl _) e₃) ⟨S, F⟩⟩

end Induced

section Borel

open HopfAlgebra

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  (hH : IsReductive k H)

include hH in
/-- Under the maximal torus the Lie algebra of a reductive group is the sum of a trivial
representation, `n` and the dual of `n`. -/
theorem exists_adjointComodule_iso_radical :
    ∃ t : FDComod.{u, u} k (AddMonoidAlgebra k X), (∀ x : t, t.coact x = TensorProduct.tmul k x 1) ∧
      Nonempty ((adjointComodule k H).restrict P.torus.toCoalgHom ≅
        FDComod.prod t (FDComod.prod P.radicalComodule (FDComod.dual P.radicalComodule))) := by
  let g := (adjointComodule k H).restrict P.torus.toCoalgHom
  exact P.exists_adjointComodule_iso hH (n := P.radicalComodule)
    (FDComod.ofHom (M := P.radicalComodule) (N := g) P.radicalLie.subtype (LinearMap.ext fun w ↦
      (FDComod.rTensor_subtype_sub_coact g P.radicalLie P.radicalLie_coact_mem w).symm))
    Subtype.val_injective fun ξ ↦
      ⟨fun ⟨w, hw⟩ ↦ hw ▸ P.mem_radicalLie.1 w.2, fun h ↦ ⟨⟨ξ, P.mem_radicalLie.2 h⟩, rfl⟩⟩

include hH in
/-- On the stack of bundles of the maximal torus the normalised determinant bundle of the Lie
algebra of a reductive group is the product of those of `n` and its dual. -/
theorem nonempty_normalisedDet_adjoint_restrict_iso (hL : L.IsVectorBundle) :
    Nonempty (Bun.normalisedDet ((adjointComodule k H).restrict P.torus.toCoalgHom) L ≅
      (Bun.normalisedDet P.radicalComodule L).tensor
        (Bun.normalisedDet (FDComod.dual P.radicalComodule) L)) := by
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_adjointComodule_iso_radical P hH
  have hc : (Bun.isLineBundle_normalisedDet
      ((adjointComodule k H).restrict P.torus.toCoalgHom) hL (C := C)).class =
      (Bun.isLineBundle_normalisedDet P.radicalComodule hL).class *
        (Bun.isLineBundle_normalisedDet (FDComod.dual P.radicalComodule) hL).class := by
    obtain ⟨μ, hμ⟩ := exists_isNaturalMultiplicativity C.hom
    have hm := Bun.repClass_eq_mul hL hμ (H := AddMonoidAlgebra k X)
    rw [class_normalisedDet_eq, class_normalisedDet_eq, class_normalisedDet_eq,
      Bun.repClass_congr hL e, hm _ (FDComod.shortExact_prod t _),
      hm _ (FDComod.shortExact_prod P.radicalComodule _),
      FDComod.eq_pow_finrank_of_trivial _ hm t ht, FDComod.finrank_eq_of_iso e,
      FDComod.finrank_of_shortExact (FDComod.shortExact_prod t _),
      FDComod.finrank_of_shortExact (FDComod.shortExact_prod P.radicalComodule _), pow_add, pow_add,
      mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul, mul_inv, mul_mul_mul_comm]
  exact StackModule.mk_eq_mk_iff.1 (Units.ext_iff.1 hc)

include hH in
/-- At a bundle of a reductive group induced from one of the maximal torus, the normalised
determinant of the Lie algebra is the product of those of `n` and its dual. -/
theorem nonempty_normalisedDet_borel_iso (hL : L.IsVectorBundle) {S : Over (Spec (.of k))}
    {F : SchemeTorsor P.torusGroup (C ⊗ S)} {E : SchemeTorsor P.ambientGroup (C ⊗ S)}
    {h : F.tot ⟶ E.tot} (hproj : h ≫ E.proj = F.proj)
    (hact : F.act ≫ h = lift (fst _ _ ≫ h)
      (snd _ _ ≫ algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) ≫ E.act) :
    Nonempty ((Bun.normalisedDet (adjointComodule k H) L).obj ⟨S, E⟩ ≅
      ((Bun.normalisedDet P.radicalComodule L).tensor
        (Bun.normalisedDet (FDComod.dual P.radicalComodule) L)).obj ⟨S, F⟩) := by
  obtain ⟨i⟩ := nonempty_detCohomologyModule_induced_iso P.torus hproj hact (adjointComodule k H) L
  obtain ⟨e⟩ := nonempty_normalisedDet_adjoint_restrict_iso (C := C) P hH hL
  exact ⟨Scheme.Modules.tensorMapIso i (Iso.refl _) ≪≫ StackModule.isoApp e ⟨S, F⟩⟩

end Borel

end FurtherNotions
