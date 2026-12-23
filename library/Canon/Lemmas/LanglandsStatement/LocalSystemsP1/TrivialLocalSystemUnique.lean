import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystem

/-!
# The trivial local system is unique

Maps into a mapping object whose adjuncts are homotopic over the base are homotopic over the
base: the homotopy of adjuncts extends along the deformation of the triples onto the pairs, and a
map out of the cylinder of triples is a map of the cylinder into the mapping object.  So two
trivial local systems are homotopic over animated algebras, and a map out of the local systems
carries every one to the diagonal as soon as it carries one there.

* `InfinityCat.mappingFibration.areNaturallyEquivalentOver_of_uncurry`
* `LanglandsStatement.areNaturallyEquivalentOver_of_trivialLocalSystem`
* `LanglandsStatement.areNaturallyEquivalentOver_comp_of_trivialLocalSystem`
* `LanglandsStatement.exists_isEquivalenceOver_trivialLocalSystem`: an equivalence into the local
  systems under which `d` becomes a trivial one has an inverse taking every trivial one to `d`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat SSet.ArrowRetraction
open SSet (ι₀ ι₁ ι₀_fst_assoc ι₁_fst_assoc)

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}} [SSet.Quasicategory S]

/-- Natural equivalence over the base survives composition with a map over the base into a left
fibration. -/
theorem areNaturallyEquivalentOver_comp_overHom {C : SSet.{u}} {P Q : Over S}
    (hQ : SSet.leftFibrations Q.hom) {F G : C ⟶ P.left} (φ : P ⟶ Q)
    (h : AreNaturallyEquivalentOver P.hom F G) :
    AreNaturallyEquivalentOver Q.hom (F ≫ φ.left) (G ≫ φ.left) := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (F ≫ P.hom)) hQ
    (H ≫ φ.left) ?_ ?_ ?_
  · rw [← Category.assoc, h₀]
  · rw [← Category.assoc, h₁]
  · exact (Category.assoc _ _ _).trans ((congrArg (H ≫ ·) (Over.w φ)).trans hH)

namespace mappingFibration

variable {N W T : Over S}

/-- The end of the cylinder of triples is the map induced by the end of the cylinder. -/
theorem ι₀_cylinderTriple {B T' Z : SSet.{u}} (q : T' ⟶ B) (z : Z ⟶ B) :
    ι₀ ≫ cylinderTriple q z Δ[1] =
      arrowTriplesMap (q := fst T' Δ[1] ≫ q) (ι₀ : T' ⟶ T' ⊗ Δ[1]) (ι₀_fst_assoc _ q) z := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, cylinderTriple_point, arrowTriplesMap, triplesLift_point]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [Category.assoc, cylinderTriple_arrow, arrowTriplesMap, triplesLift_arrow, ι₀_fst_assoc]
  · rw [Category.assoc, cylinderTriple_end, arrowTriplesMap, triplesLift_end, ι₀_fst_assoc]

/-- The other end of the cylinder of triples is the map induced by the other end. -/
theorem ι₁_cylinderTriple {B T' Z : SSet.{u}} (q : T' ⟶ B) (z : Z ⟶ B) :
    ι₁ ≫ cylinderTriple q z Δ[1] =
      arrowTriplesMap (q := fst T' Δ[1] ≫ q) (ι₁ : T' ⟶ T' ⊗ Δ[1]) (ι₁_fst_assoc _ q) z := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, cylinderTriple_point, arrowTriplesMap, triplesLift_point]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [Category.assoc, cylinderTriple_arrow, arrowTriplesMap, triplesLift_arrow, ι₁_fst_assoc]
  · rw [Category.assoc, cylinderTriple_end, arrowTriplesMap, triplesLift_end, ι₁_fst_assoc]

/-- A map out of triples is, up to homotopy over the base, its restriction to the constant arrows
composed with the retraction onto them. -/
theorem exists_retraction_adjunctMap (hT : SSet.leftFibrations T.hom)
    (hW : SSet.leftFibrations W.hom) :
    ∃ r : arrowTriples T.hom N.hom ⟶ pullback T.hom N.hom,
      ∀ f : T ⟶ mappingFibration N W,
        AreNaturallyEquivalentOver W.hom (adjunctMap f) (r ≫ (uncurry f).left) := by
  obtain ⟨r, H, -, -, h₀, h₁, hH⟩ := exists_deformation T.hom N.hom hT
  refine ⟨r, fun f ↦ SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (arrowTriples.hom T.hom N.hom)) hW (H ≫ adjunctMap f) ?_ ?_ ?_⟩
  · rw [← Category.assoc, h₀]
    exact Category.id_comp _
  · rw [← Category.assoc, h₁, Category.assoc, constTriple_adjunctMap]
  · exact (Category.assoc _ _ _).trans ((congrArg (H ≫ ·) (adjunctMap_hom f)).trans hH)

/-- **Maps into a mapping object are determined up to homotopy over the base by their adjuncts.**
-/
theorem areNaturallyEquivalentOver_of_uncurry (hT : SSet.leftFibrations T.hom)
    (hW : SSet.leftFibrations W.hom) {f g : T ⟶ mappingFibration N W}
    (h : AreNaturallyEquivalentOver W.hom (uncurry f).left (uncurry g).left) :
    AreNaturallyEquivalentOver (mappingFibration N W).hom f.left g.left := by
  have hq := SSet.leftFibrations.isCoCartesianFibration hW
  obtain ⟨r, hr⟩ := exists_retraction_adjunctMap (N := N) hT hW
  have key : AreNaturallyEquivalentOver W.hom (adjunctMap f) (adjunctMap g) :=
    CatTransfer.areNaturallyEquivalentOver_trans hq (hr f)
      (CatTransfer.areNaturallyEquivalentOver_trans hq
        (CatTransfer.areNaturallyEquivalentOver_comp_left r h)
        (CatTransfer.areNaturallyEquivalentOver_symm hq (hr g)))
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := key
  rw [adjunctMap_hom] at hH
  let w : (arrowsOut N).obj (cylinderOver T Δ[1]) ⟶ W :=
    Over.homMk (inv (cylinderTriple T.hom N.hom Δ[1]) ≫ H) (by
      rw [Category.assoc, hH, IsIso.inv_comp_eq]
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N.hom)
        (cylinderTriple_end T.hom N.hom Δ[1])).trans (Category.assoc _ _ _))).symm)
  have hend : ∀ (i : T ⟶ cylinderOver T Δ[1]) (e : arrowTriples T.hom N.hom ⟶
        arrowTriples T.hom N.hom ⊗ Δ[1]) (φ : T ⟶ mappingFibration N W),
      e ≫ cylinderTriple T.hom N.hom Δ[1] = arrowTriplesMap i.left (Over.w i) N.hom →
      e ≫ H = adjunctMap φ → i ≫ ofAdjunct w = φ := by
    intro i e φ he hφ
    refine Eq.trans (ofAdjunct_map i w).symm (Eq.trans (congrArg ofAdjunct ?_) (ofAdjunct_adjunct φ))
    refine Over.OverMorphism.ext ?_
    refine (congrArg (· ≫ w.left) (arrowsOut_map_left_eq N i)).trans ?_
    change arrowTriplesMap _ _ _ ≫ inv (cylinderTriple T.hom N.hom Δ[1]) ≫ H = adjunctMap φ
    rw [← he, Category.assoc, IsIso.hom_inv_id_assoc, hφ]
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy (leftFibrations_hom hW)
    (ofAdjunct w).left ?_ ?_ (Over.w (ofAdjunct w))
  · exact congrArg CommaMorphism.left
      (hend (Over.homMk ι₀ (ι₀_fst_assoc _ _)) ι₀ f (ι₀_cylinderTriple _ _) h₀)
  · exact congrArg CommaMorphism.left
      (hend (Over.homMk ι₁ (ι₁_fst_assoc _ _)) ι₁ g (ι₁_cylinderTriple _ _) h₁)

end mappingFibration

end InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (Z : Prestack k)

/-- **Two trivial local systems are homotopic over animated algebras.** -/
theorem areNaturallyEquivalentOver_of_trivialLocalSystem
    {τ τ' : Z.obj ⟶ (localSystems X Z).obj}
    (hτ : AreNaturallyEquivalentOver Z.obj.hom
      (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
          (schemeDeRham X).obj.hom τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (universalLocalSystem X Z).left)
      (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom))
    (hτ' : AreNaturallyEquivalentOver Z.obj.hom
      (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
          (schemeDeRham X).obj.hom τ'.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (universalLocalSystem X Z).left)
      (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom)) :
    AreNaturallyEquivalentOver (localSystems X Z).obj.hom τ.left τ'.left := by
  have := animatedAlgebras.quasicategory k
  have hq := SSet.leftFibrations.isCoCartesianFibration Z.property
  have h : ∀ σ : Z.obj ⟶ (localSystems X Z).obj,
      pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
          (schemeDeRham X).obj.hom σ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (universalLocalSystem X Z).left = (mappingFibration.uncurry σ).left := fun σ ↦ by
    refine congrArg (· ≫ (universalLocalSystem X Z).left) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans
        (pullback.lift_snd _ _ _).symm
  rw [h] at hτ hτ'
  exact mappingFibration.areNaturallyEquivalentOver_of_uncurry Z.property Z.property
    (CatTransfer.areNaturallyEquivalentOver_trans hq hτ
      (CatTransfer.areNaturallyEquivalentOver_symm hq hτ'))

/-- **A map out of local systems that carries one trivial local system to a map `d` up to
homotopy carries every one there.** -/
theorem areNaturallyEquivalentOver_comp_of_trivialLocalSystem
    {P : Over (animatedAlgebras k : SSet.{u + 1})} (hP : SSet.leftFibrations P.hom)
    (e : (localSystems X Z).obj ⟶ P) {d : Z.obj.left ⟶ P.left}
    {τ τ' : Z.obj ⟶ (localSystems X Z).obj}
    (hτ : AreNaturallyEquivalentOver Z.obj.hom
      (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
          (schemeDeRham X).obj.hom τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (universalLocalSystem X Z).left)
      (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom))
    (hτ' : AreNaturallyEquivalentOver Z.obj.hom
      (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
          (schemeDeRham X).obj.hom τ'.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (universalLocalSystem X Z).left)
      (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom))
    (hd : AreNaturallyEquivalentOver P.hom (τ ≫ e).left d) :
    AreNaturallyEquivalentOver P.hom (τ' ≫ e).left d := by
  have := animatedAlgebras.quasicategory k
  exact CatTransfer.areNaturallyEquivalentOver_trans
    (SSet.leftFibrations.isCoCartesianFibration hP)
    (areNaturallyEquivalentOver_comp_overHom hP e
      (areNaturallyEquivalentOver_of_trivialLocalSystem X Z hτ' hτ)) hd

/-- **An equivalence `g` into the local systems under which `d` becomes a trivial local system has
an inverse that takes every trivial local system to `d`.** For `g` the gluing map from the
self-intersection of the origin and `d` the diagonal this is the equivalence of the statement on
the projective line. -/
theorem exists_isEquivalenceOver_trivialLocalSystem
    {P : Over (animatedAlgebras k : SSet.{u + 1})} (hP : SSet.leftFibrations P.hom)
    (g : P ⟶ (localSystems X Z).obj)
    (hg : IsEquivalenceOver P.hom (localSystems X Z).obj.hom g.left) (d : Z.obj ⟶ P)
    (hd : AreNaturallyEquivalentOver Z.obj.hom
      (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
          (schemeDeRham X).obj.hom (d ≫ g).left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (universalLocalSystem X Z).left)
      (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom)) :
    ∃ e : (localSystems X Z).obj ⟶ P,
      IsEquivalenceOver (localSystems X Z).obj.hom P.hom e.left ∧
      ∀ τ : Z.obj ⟶ (localSystems X Z).obj,
        AreNaturallyEquivalentOver Z.obj.hom
            (pullback.map Z.obj.hom (schemeDeRham X).obj.hom (localSystems X Z).obj.hom
                (schemeDeRham X).obj.hom τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
              (universalLocalSystem X Z).left)
            (pullback.fst Z.obj.hom (schemeDeRham X).obj.hom) →
          AreNaturallyEquivalentOver P.hom (τ ≫ e).left d.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨hgP, s, hs, h₁, h₂⟩ := hg
  have hqP := SSet.leftFibrations.isCoCartesianFibration hP
  have hqL := SSet.leftFibrations.isCoCartesianFibration (localSystems X Z).property
  refine ⟨Over.homMk s hs, ⟨hs, g.left, hgP, CatTransfer.areNaturallyEquivalentOver_symm hqL h₂,
    CatTransfer.areNaturallyEquivalentOver_symm hqP h₁⟩, fun τ hτ ↦ ?_⟩
  refine areNaturallyEquivalentOver_comp_of_trivialLocalSystem X Z hP _ hd hτ ?_
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left d.left
    (CatTransfer.areNaturallyEquivalentOver_symm hqP h₁)
  rw [Category.comp_id] at h
  simpa using h

end LanglandsStatement
