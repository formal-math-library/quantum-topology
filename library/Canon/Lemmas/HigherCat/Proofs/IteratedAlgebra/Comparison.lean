import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CartesianAlgebras
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.EnMonoidal
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.ModelProducts
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Objects
import Canon.Lemmas.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Free.PairUniversal

/-!
# `E_n`-monoidal (∞,k)-categories are iterated algebras

Let `S` be the infinity-category of (∞,k)-categories with the Cartesian symmetric monoidal
structure.  For `n ≥ 1` the `E_n`-monoidal (∞,k)-categories are the objects of `Alg^(n)(S)`, the
`n`-fold iterated associative algebras in `S`.

## Main results

* `HigherCat.EnMonoidalCategory.exists_iteratedAlgebras`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open FieldTheoryResults.DefectTriple

namespace HigherCat

section Sections

variable {M E B : SSet.{u}} {π : E ⟶ B} [InnerFibration π] [Quasicategory B] {m : M ⟶ B}
  {P : (M ⟶ E) → Prop}

/-- Sections with a property are equivalent exactly when they are naturally equivalent over the
base. -/
theorem nonempty_iso_sectionsWith_iff (x y : (sectionsWith π m P : SSet.{u}) _⦋0⦌) :
    Nonempty (hoObj x ≅ hoObj y) ↔ AreNaturallyEquivalentOver π
      ((homVertexEquiv M E).symm x.1) ((homVertexEquiv M E).symm y.1) := by
  have : Quasicategory E := quasicategory_of_innerFibration π
  constructor
  · rintro ⟨i⟩
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
    have hi : InfinityCat.IsInvertibleEdge e :=
      (isInvertibleEdge_iff_isIso_class e).2 (he ▸ i.isIso_hom)
    refine areNaturallyEquivalentOver_of_transformation (edgeFamily e) (ι₀_edgeFamily e)
      (ι₁_edgeFamily e) (by rw [edgeFamily_comp, (sectionsWith_vertex x).1]) fun k => ?_
    refine isInvertibleEdge_of_edge_eq ?_ (hi.map ((sectionsWith π m P).ι ≫ SSet.evalAt E k))
    change ((sectionsWith π m P).ι ≫ SSet.evalAt E k).app (op ⦋1⦌) e.edge =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ edgeFamily e)
    rw [edgeFamily, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
      SSet.evalAt]
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_comp]
    simp [← Category.assoc]
  · intro h
    obtain ⟨H, h₀, h₁, hH, hi⟩ := h.exists_invertibleTransformation
    obtain ⟨e, rfl⟩ := exists_sectionEdge (P := P) H (by rw [hH, (sectionsWith_vertex x).1]) h₀ h₁
    have := (isInvertibleEdge_iff_isIso_class e).1 (isInvertibleEdge_of_edgeFamily e hi)
    exact ⟨@asIso _ _ _ _ _ this⟩

/-- An isomorphism of simplicial sets preserves and reflects equivalences of vertices. -/
theorem nonempty_iso_app_iff {X Y : SSet.{u}} (φ : X ⟶ Y) [IsIso φ] (x y : X _⦋0⦌) :
    Nonempty (hoObj (φ.app _ x) ≅ hoObj (φ.app _ y)) ↔ Nonempty (hoObj x ≅ hoObj y) := by
  have h : ∀ z, (inv φ).app (op ⦋0⦌) (φ.app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) _) z
  refine ⟨fun ⟨i⟩ => ?_, fun ⟨i⟩ => ⟨(hoFunctor.map φ).toFunctor.mapIso i⟩⟩
  have j := (hoFunctor.map (inv φ)).toFunctor.mapIso i
  rw [← h x, ← h y]
  exact ⟨j⟩

end Sections

/-- Algebras are equivalent exactly when they are naturally equivalent over the base. -/
theorem nonempty_iso_algebraSections_iff (S : SymmetricMonoidalInfinityCategory.{u}) (n : ℕ)
    (x y : (algebraSections S n : SSet.{u}) _⦋0⦌) :
    Nonempty (hoObj x ≅ hoObj y) ↔ AreNaturallyEquivalentOver S.proj
      ((homVertexEquiv _ S.total).symm x.1) ((homVertexEquiv _ S.total).symm y.1) :=
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  nonempty_iso_sectionsWith_iff
    (P := fun A => ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge S.proj (A.app _ e)) x y

variable {n k : ℕ} {D : SSet.{u + 1}} {L : nerve (InftyNCat.{u} k) ⟶ D}

/-- **`E_n`-monoidal (∞,k)-categories are iterated algebras in (∞,k)-categories.**  Let `L` exhibit
`D` as the infinity-category of (∞,k)-categories and let `S` be `D` with the Cartesian symmetric
monoidal structure.  For `n ≥ 1` every `E_n`-monoidal (∞,k)-category gives an object of
`Alg^(n)(S)`, that is, an associative algebra in `Alg^(n - 1)(S)`, whose underlying object is the
underlying (∞,k)-category.  Up to equivalence every object arises in this way, and two
`E_n`-monoidal (∞,k)-categories give equivalent objects exactly when levelwise weak equivalences
join them (Lurie, *On the classification of topological field theories*, Definition 4.1.1). -/
theorem EnMonoidalCategory.exists_iteratedAlgebras (hn : n ≠ 0) (hL : InftyNCat.IsModel L)
    (S : SymmetricMonoidalInfinityCategory.{u + 1}) {π : S.total ⟶ D}
    (hπ : IsCartesianStructure (S.proj ≫ nfinIso.hom) π) :
    ∃ Φ : EnMonoidalCategory.{u} n k →
        (InfinityCat.underlying (iteratedAlgebras S n).proj : SSet.{u + 1}) _⦋0⦌,
      (∀ A, ∃ E, Nonempty (hoObj (Φ E) ≅ hoObj A)) ∧
      (∀ E E', Nonempty (hoObj (Φ E) ≅ hoObj (Φ E')) ↔
        ∃ (R : EnMonoidalCategory.{u} n k) (f : E.carrier ⟶ R.carrier)
          (g : E'.carrier ⟶ R.carrier),
          (∀ x, IsWeakEquivalence (f.app x)) ∧ ∀ x, IsWeakEquivalence (g.app x)) ∧
      ∀ E, Nonempty (hoObj (π.app _ ((iteratedAlgebras.forget S n).app _ (Φ E).1)) ≅
        hoObj (L.app _ (nerveEquiv.symm ⟨E.underlying, E.isIteratedMonoid.1 _⟩))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨_, hLoc⟩ := hL.isLocalizationAt
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have hD : ∀ (m : ℕ) (a : Fin m → D _⦋0⦌), ∃ (v : D _⦋0⦌) (g : ∀ i, hoObj v ⟶ hoObj (a i)),
      IsProductCone (Limits.Fan.mk (hoObj v) g) := fun m a => by
    obtain ⟨x, e, he⟩ := hL.exists_isProductCone_edgeFan a
    exact ⟨x, _, he⟩
  obtain ⟨φ, hφ, _⟩ := exists_iteratedAlgebras_objects_isIso S m
  choose A hA hA' hAE using fun E : EnMonoidalCategory.{u} (m + 1) k =>
    exists_algebra_of_isMonoidDiagram hπ (isMonoidDiagram_diagram hLoc hD E)
  obtain ⟨s, hs⟩ : ∃ s : EnMonoidalCategory.{u} (m + 1) k →
      (algebraSections S (m + 1) : SSet.{u + 1}) _⦋0⦌,
      ∀ E, (homVertexEquiv _ S.total).symm (s E).1 = A E :=
    ⟨fun E => sectionVertex (P := fun A => ∀ e, NDelta.IsInertEdge e →
      IsCoCartesianEdge S.proj (A.app _ e)) (A E) (hA E) (hA' E),
      fun E => Equiv.symm_apply_apply _ _⟩
  have key : ∀ E B, Nonempty (hoObj ((inv φ).app _ (s E)) ≅ hoObj ((inv φ).app _ B)) ↔
      AreNaturallyEquivalentOver S.proj (A E) ((homVertexEquiv _ S.total).symm B.1) := fun E B => by
    rw [← hs]
    exact (nonempty_iso_app_iff (inv φ) (s E) B).trans
      (nonempty_iso_algebraSections_iff S (m + 1) (s E) B)
  refine ⟨fun E => (inv φ).app _ (s E), fun B => ?_, fun E E' => (key E _).trans ?_, fun E => ?_⟩
  · let b : (algebraSections S (m + 1) : SSet.{u + 1}) _⦋0⦌ := φ.app _ B
    have hb := sectionsWith_vertex
      (P := fun A => ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge S.proj (A.app _ e)) b
    obtain ⟨E, hE⟩ := exists_areNaturallyEquivalent_diagram hLoc hD hn
      (isMonoidDiagram_comp_of_algebra hπ hb.1 hb.2)
    have hB : (inv φ).app (op ⦋0⦌) b = B :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) _) B
    exact ⟨E, hB ▸ (key E b).2 (areNaturallyEquivalentOver_of_comp_cartesian hπ (hA E) (hA' E)
      hb.1 hb.2 ((hAE E).trans hE))⟩
  · rw [hs, ← areNaturallyEquivalent_diagram_iff hLoc hD hn]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hAE E).symm.trans ((h.areNaturallyEquivalent.comp_right π).trans (hAE E'))
    · exact areNaturallyEquivalentOver_of_comp_cartesian hπ (hA E) (hA' E) (hA E') (hA' E')
        ((hAE E).trans (h.trans (hAE E').symm))
  · have hE : φ.app (op ⦋0⦌) ((inv φ).app _ (s E)) = s E :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) _) (s E)
    have h₁ : (iteratedAlgebras.forget S (m + 1)).app _ ((inv φ).app _ (s E)).1 =
        (A E).app _ (NDelta.corolla (m + 1)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌)) _).symm.trans
        ((congrArg (fun z => (evalVertex S.total (NDelta.corolla (m + 1))).app _ z.1) hE).trans
          ((evalVertex_app_vertex _ _).trans (congrArg (fun F : NDelta.{u + 1} (m + 1) ⟶ S.total =>
            F.app (op ⦋0⦌) (NDelta.corolla (m + 1))) (hs E))))
    obtain ⟨e, he⟩ := (hAE E).exists_edge (NDelta.corolla (m + 1))
    have := (isInvertibleEdge_iff_isIso_class e).1 he
    refine h₁ ▸ ⟨@asIso _ _ _ _ _ this ≪≫ eqToIso (congrArg (fun z => hoObj (L.app _ z))
      (ComposableArrows.ext₀ ?_))⟩
    exact ObjectProperty.FullSubcategory.ext (splitLevels_obj E.carrier _)

end HigherCat
