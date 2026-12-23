import Canon.Lemmas.LanglandsSatake.Convolution.ExternalProductImage
import Canon.Lemmas.LanglandsSatake.Convolution.GraphTriple

/-!
# The last lattice of a descended triple

The product of the lift of a module `A` on lattices with an equivariant module `F` on pairs of
lattices descends to triples of lattices.  If the direct image of `F` by the second lattice is a
module `C`, the direct image of the descended module by the last lattice is that of the twisted
product of `A` and `C`, naturally in `A` and `F`.

## Main results

* `LanglandsSatake.nonempty_image_graphLatticeTriple_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

/-- A natural isomorphism of composites read in steps. -/
private def stepsConjugateIso {J A B C D E : Type*} [Category* J] [Category* A] [Category* B]
    [Category* C] [Category* D] [Category* E] {M : J ⥤ A} {t : A ⥤ B} {p : B ⥤ C} {q : C ⥤ D}
    {r : B ⥤ D} {K : J ⥤ E} {z : A ⥤ E} {u : E ⥤ C} (e₁ : K ≅ M ⋙ z)
    (e₂ : M ⋙ t ⋙ p ≅ M ⋙ z ⋙ u) (e₃ : (M ⋙ t) ⋙ p ⋙ q ≅ (M ⋙ t) ⋙ r) :
    (M ⋙ t) ⋙ r ≅ (K ⋙ u) ⋙ q :=
  e₃.symm ≪≫ Functor.isoWhiskerRight e₂ q ≪≫ Functor.isoWhiskerRight e₁.symm (u ⋙ q)

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) {b N : ℕ} {J : Type*} [Category* J]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (L : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (b + N) k)))
  (F : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
  (hL : ∀ x, IsHolonomicDModule (L.obj x)) (hF : ∀ x, IsHolonomicDModule (F.obj x))
  (h₀ : ∀ x, HasModuleImage (prod.snd : pairAmbient ρ b ⟶ _) (F.obj x))

include hL hF h₀ in
/-- The direct image of the product of a lift and a module on pairs, by the second lattice. -/
private theorem liftTimesPairs_kunneth :
    (∀ x, HasModuleImage (forgetFirstLattice ρ (graphAmbient ρ b (b + N)) b)
      ((liftTimesPairs ρ b (b + N) L F).obj x)) ∧
    Nonempty (Functor.prod' (L ⋙ graphLift ρ b (b + N))
        (F ⋙ imageCohomology (prod.snd : pairAmbient ρ b ⟶ _) 0) ⋙
          Functor.uncurry.obj (externalProduct (graphAmbient ρ b (b + N)) (ρ.latticeAmbient b k)) ≅
      liftTimesPairs ρ b (b + N) L F ⋙
        imageCohomology (forgetFirstLattice ρ (graphAmbient ρ b (b + N)) b) 0) := by
  have hZ := smoothSeparated_graphAmbient ρ b (b + N)
  have hB := smoothSeparated_latticeAmbient ρ b
  have hP := smoothSeparated_prod hB hB
  have hZP := smoothSeparated_prod hZ hP
  have := hZ.2.1
  have := hB.2.1
  have := hP.2.1
  have := hP.2.2
  have := hZP.2.2
  have : CompactSpace (pairAmbient ρ b).left :=
    QuasiCompact.compactSpace_of_compactSpace (pairAmbient ρ b).hom
  have : CompactSpace (graphAmbient ρ b (b + N) ⨯ pairAmbient ρ b).left :=
    QuasiCompact.compactSpace_of_compactSpace (graphAmbient ρ b (b + N) ⨯ pairAmbient ρ b).hom
  have : Smooth (prod.snd : pairAmbient ρ b ⟶ _).left := (smooth_prod_fst_snd hB.1 hB.1).2
  have hL' (x) := (isHolonomicDModule_graphLift ρ (a := b) (hL x)).isQuasicoherent
  exact ⟨fun x => hasModuleImage_id_map _ (hL' x) (hF x).isQuasicoherent (h₀ x),
    nonempty_externalProduct_imageCohomology_iso _ (L ⋙ graphLift ρ b (b + N)) F hL'
      (fun x => (hF x).isQuasicoherent) h₀⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (P₀ : HopfAlgebra.BorelTorus k H X) {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)
  (hinv : ∀ x, IsInvariantAlong (pairJetAction ρ b) prod.fst (F.obj x))

include hG P₀ I hL hF hinv h₀ in
/-- **The direct image of a descended module by the last lattice.** -/
theorem nonempty_image_graphLatticeTriple_iso :
    Nonempty ((liftTimesPairs ρ b (b + N) L F ⋙ imageCohomology (graphLatticeTriple ρ b (b + N))
        (-(jetsDimension k H (2 * b) : ℤ))) ⋙ imageCohomology (prod.snd ≫ prod.snd) 0 ≅
      ((Functor.prod' (L ⋙ graphLift ρ b (b + N))
        (F ⋙ imageCohomology (prod.snd : pairAmbient ρ b ⟶ _) 0) ⋙
          Functor.uncurry.obj (externalProduct (graphAmbient ρ b (b + N)) (ρ.latticeAmbient b k))) ⋙
        imageCohomology (graphPair ρ b (b + N)) (-(jetsDimension k H (2 * b) : ℤ))) ⋙
          imageCohomology (prod.snd : pairAmbient ρ (b + N) ⟶ _) 0) := by
  obtain ⟨h₁, ⟨e₁⟩⟩ := liftTimesPairs_kunneth (N := N) ρ L F hL hF h₀
  obtain ⟨h₂, ⟨e₂⟩⟩ := nonempty_directImage_graphLatticeTriple_iso hG P₀ ρ b N I L F hL hF hinv h₁
  have hZ := smoothSeparated_graphAmbient ρ b (b + N)
  have hB := smoothSeparated_latticeAmbient ρ b
  have hZP := smoothSeparated_prod hZ (smoothSeparated_prod hB hB)
  have hB' := smoothSeparated_latticeAmbient ρ (b + N)
  have hT := smoothSeparated_prod hB' (smoothSeparated_prod hB' hB')
  obtain ⟨e₃⟩ := nonempty_imageCohomology_comp_iso hT (smoothSeparated_prod hB' hB') hB'
    (forgetFirstLattice ρ (ρ.latticeAmbient (b + N) k) (b + N)) prod.snd
    (liftTimesPairs ρ b (b + N) L F ⋙ imageCohomology (graphLatticeTriple ρ b (b + N))
      (-(jetsDimension k H (2 * b) : ℤ)))
    (fun x => have h := isHolonomicDModule_graphLift ρ (a := b) (hL x)
      isHolonomicDModule_imageCohomology hZP hT (graphLatticeTriple ρ b (b + N)) _
        (isHolonomicDModule_externalProduct hZP.1 h (hF x))) h₂ 0
  rw [prod.map_snd] at e₃
  exact ⟨stepsConjugateIso e₁ e₂ e₃⟩

end LanglandsSatake
