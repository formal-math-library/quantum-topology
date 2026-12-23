import Canon.Algebra.Homology.Kunneth
import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.Homology.ZeroDifferential
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The Künneth map over a field

For cochain complexes of vector spaces the cross product of classes is a natural isomorphism from
the degree `n` part of the tensor product of the graded cohomologies to the cohomology of the
tensor product. The proof replaces each complex by its cohomology with zero differential, to which
it is homotopy equivalent.

* `CochainComplex.kunnethPair_fac`: the cross product on cycles.
* `CochainComplex.kunnethPair_naturality`: the cross product is natural.
* `CochainComplex.bijective_kunnethMap`: it is bijective over a field.
-/

universe u

open CategoryTheory Limits HomologicalComplex
open MonoidalCategory hiding tensorObj tensorHom

noncomputable section

namespace CochainComplex

section Ring

variable {R : Type u} [CommRing R] (X Y : CochainComplex (ModuleCat.{u} R) ℤ)

/-- On cycles the cross product is the tensor product of cycles. -/
theorem kunnethPair_fac (p q n : ℤ) (h : p + q = n) :
    (X.homologyπ p ⊗ₘ Y.homologyπ q) ≫ kunnethPair X Y p q n h =
      cyclesTensorCycles X Y p q n h ≫ (tensorObj X Y).homologyπ n := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc]
  exact (congrArg (X.cycles p ◁ Y.homologyπ q ≫ ·) (Cofork.IsColimit.π_desc' _ _ _)).trans
    (Cofork.IsColimit.π_desc' (isColimitCoforkMapOfIsColimit (tensorLeft (X.cycles p)) _
      (Y.homologyIsCokernel ((ComplexShape.up ℤ).prev q) q rfl)) _ _)

/-- The tensor product of the projections to cohomology is an epimorphism. -/
theorem epi_homologyπ_tensor (p q : ℤ) : Epi (X.homologyπ p ⊗ₘ Y.homologyπ q) := by
  rw [ModuleCat.epi_iff_surjective]
  exact TensorProduct.map_surjective ((ModuleCat.epi_iff_surjective _).1 inferInstance)
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

variable {X Y} {X' Y' : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ X') (g : Y ⟶ Y')

/-- The tensor product of cycles is natural. -/
theorem cyclesTensorCycles_naturality (p q n : ℤ) (h : p + q = n) :
    (cyclesMap f p ⊗ₘ cyclesMap g q) ≫ cyclesTensorCycles X' Y' p q n h =
      cyclesTensorCycles X Y p q n h ≫ cyclesMap (tensorHom f g) n := by
  rw [← cancel_mono ((tensorObj X' Y').iCycles n)]
  simp only [cyclesTensorCycles, Category.assoc, liftCycles_i, cyclesMap_i, liftCycles_i_assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, cyclesMap_i, cyclesMap_i,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  congr 1
  refine Eq.trans ?_ (ι_mapBifunctorMap f g (curriedTensor _) _ p q n h).symm
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  rfl

/-- The cross product is natural. -/
theorem kunnethPair_naturality (p q n : ℤ) (h : p + q = n) :
    (homologyMap f p ⊗ₘ homologyMap g q) ≫ kunnethPair X' Y' p q n h =
      kunnethPair X Y p q n h ≫ homologyMap (tensorHom f g) n := by
  have := epi_homologyπ_tensor X Y p q
  rw [← cancel_epi (X.homologyπ p ⊗ₘ Y.homologyπ q),
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, homologyπ_naturality, homologyπ_naturality,
    ← MonoidalCategory.tensorHom_comp_tensorHom_assoc, kunnethPair_fac,
    reassoc_of% kunnethPair_fac X Y p q n h, ← Category.assoc, cyclesTensorCycles_naturality,
    Category.assoc, homologyπ_naturality]

/-- The Künneth map is natural, on each summand. -/
theorem kunnethMap_lof (n : ℤ) (pq : {ij : ℤ × ℤ // ij.1 + ij.2 = n})
    (z : TensorProduct R (X.homology pq.1.1) (Y.homology pq.1.2)) :
    kunnethMap X Y n (DirectSum.lof R _ _ pq z) =
      (kunnethPair X Y pq.1.1 pq.1.2 n pq.2).hom z :=
  DirectSum.toModule_lof ..

/-- The cross product is carried along maps of complexes. -/
theorem kunnethMap_naturality (n : ℤ) :
    kunnethMap X' Y' n ∘ₗ DirectSum.lmap (fun pq : {ij : ℤ × ℤ // ij.1 + ij.2 = n} =>
        TensorProduct.map (homologyMap f pq.1.1).hom (homologyMap g pq.1.2).hom) =
      (homologyMap (tensorHom f g) n).hom ∘ₗ kunnethMap X Y n := by
  refine DirectSum.linearMap_ext R fun pq => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof, kunnethMap_lof]
  exact congrArg (fun φ => φ.hom z) (kunnethPair_naturality f g _ _ n pq.2)

/-- Homotopy equivalences tensor to a map that is invertible on cohomology. -/
theorem isIso_homologyMap_tensorHom (e : HomotopyEquiv X X') (e' : HomotopyEquiv Y Y') (n : ℤ) :
    IsIso (homologyMap (tensorHom e.hom e'.hom) n) := by
  have hcomp : ∀ {A B A' B' A'' B'' : CochainComplex (ModuleCat.{u} R) ℤ} (a : A ⟶ A')
      (b : B ⟶ B') (a' : A' ⟶ A'') (b' : B' ⟶ B''),
      tensorHom a b ≫ tensorHom a' b' = tensorHom (a ≫ a') (b ≫ b') := by
    intro A B A' B' A'' B'' a b a' b'
    refine HomologicalComplex.hom_ext _ _ fun j =>
      mapBifunctor.hom_ext (fun i₁ i₂ h => ?_)
    rw [comp_f, ι_mapBifunctorMap_assoc, ι_mapBifunctorMap, ι_mapBifunctorMap]
    change (a.f i₁ ▷ _) ≫ (_ ◁ b.f i₂) ≫ (a'.f i₁ ▷ _) ≫ (_ ◁ b'.f i₂) ≫ _ =
      ((a.f i₁ ≫ a'.f i₁) ▷ _) ≫ (_ ◁ (b.f i₂ ≫ b'.f i₂)) ≫ _
    rw [← MonoidalCategory.tensorHom_def_assoc, ← MonoidalCategory.tensorHom_def_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_def_assoc]
  have hid : ∀ A B : CochainComplex (ModuleCat.{u} R) ℤ, tensorHom (𝟙 A) (𝟙 B) = 𝟙 _ := by
    intro A B
    refine HomologicalComplex.hom_ext _ _ fun j =>
      mapBifunctor.hom_ext (fun i₁ i₂ h => ?_)
    simp
  have hinv : ∀ {A B A' B' : CochainComplex (ModuleCat.{u} R) ℤ} (a : HomotopyEquiv A A')
      (b : HomotopyEquiv B B'),
      homologyMap (tensorHom a.hom b.hom) n ≫ homologyMap (tensorHom a.inv b.inv) n = 𝟙 _ := by
    intro A B A' B' a b
    rw [← homologyMap_comp, hcomp,
      (mapBifunctorMapHomotopy₁ a.homotopyHomInvId (b.hom ≫ b.inv) (curriedTensor _)
        (ComplexShape.up ℤ)).homologyMap_eq,
      (mapBifunctorMapHomotopy₂ (𝟙 A) b.homotopyHomInvId (curriedTensor _)
        (ComplexShape.up ℤ)).homologyMap_eq]
    exact (congrArg (homologyMap · n) (hid A B)).trans (homologyMap_id _ _)
  exact ⟨homologyMap (tensorHom e.inv e'.inv) n, hinv e e', hinv e.symm e'.symm⟩

end Ring

variable {k : Type u} [Field k]

/-- A complex of vector spaces is homotopy equivalent to its cohomology with zero differential. -/
theorem exists_homotopyEquiv_zeroDiff (X : CochainComplex (ModuleCat.{u} k) ℤ) :
    ∃ A : ℤ → ModuleCat.{u} k, Nonempty (HomotopyEquiv (zeroDiff A) X) := by
  have hs : ∀ p, ∃ s : X.homology p ⟶ X.cycles p, s ≫ X.homologyπ p = 𝟙 _ := fun p => by
    obtain ⟨s, hs⟩ := (X.homologyπ p).hom.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective _).1 inferInstance))
    exact ⟨ModuleCat.ofHom s, ModuleCat.hom_ext hs⟩
  choose s hs using hs
  let H := zeroDiff fun p => X.homology p
  let φ : H ⟶ X :=
    { f := fun p => s p ≫ X.iCycles p
      comm' := fun i j _ => by simp [H, zeroDiff] }
  have hiso : ∀ p, IsIso (homologyMap φ p) := fun p => by
    have hi : IsIso (H.iCycles p) := H.isIso_iCycles p _ rfl rfl
    have : IsIso (H.homologyπ p) := H.isIso_homologyπ _ p rfl rfl
    have h : cyclesMap φ p = H.iCycles p ≫ s p := by
      rw [← cancel_mono (X.iCycles p), cyclesMap_i]; rfl
    have h' : H.homologyπ p ≫ homologyMap φ p = H.iCycles p := by
      rw [homologyπ_naturality, h]
      exact (Category.assoc _ _ _).trans
        ((congrArg (H.iCycles p ≫ ·) (hs p)).trans (Category.comp_id _))
    have : IsIso (H.homologyπ p ≫ homologyMap φ p) := by
      rw [h']
      exact hi
    exact IsIso.of_isIso_comp_left (H.homologyπ p) _
  have : QuasiIso φ := ⟨fun p => (quasiIsoAt_iff_isIso_homologyMap φ p).2 (hiso p)⟩
  obtain ⟨e, -⟩ := HomologicalComplex.nonempty_homotopyEquiv_of_quasiIso φ
  exact ⟨_, ⟨e⟩⟩

private theorem directSum_hom_ext {J : Type} [DecidableEq J] {M : J → Type u}
    [∀ j, AddCommGroup (M j)] [∀ j, Module k (M j)] {N : ModuleCat.{u} k}
    {f g : ModuleCat.of k (DirectSum J M) ⟶ N}
    (h : ∀ j, ModuleCat.ofHom (DirectSum.lof k J M j) ≫ f =
      ModuleCat.ofHom (DirectSum.lof k J M j) ≫ g) : f = g :=
  ModuleCat.hom_ext (DirectSum.linearMap_ext k fun j => congrArg ModuleCat.Hom.hom (h j))

/-- The cross product of complexes with zero differentials is bijective. -/
theorem bijective_kunnethMap_zeroDiff (A B : ℤ → ModuleCat.{u} k) (n : ℤ) :
    Function.Bijective (kunnethMap (zeroDiff A) (zeroDiff B) n) := by
  set X := zeroDiff A
  set Y := zeroDiff B
  have hd : ∀ i j, (tensorObj X Y).d i j = 0 := fun i j => mapBifunctor.hom_ext fun p q h => by
    rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, comp_zero]
    have h₁ : mapBifunctor.d₁ X Y (curriedTensor _) (ComplexShape.up ℤ) p q j = 0 := by
      by_cases hp : (ComplexShape.up ℤ).Rel p ((ComplexShape.up ℤ).next p)
      · rw [mapBifunctor.d₁_eq' X Y _ _ hp, show X.d p _ = 0 from rfl]
        simp
      · exact mapBifunctor.d₁_eq_zero X Y _ _ _ _ _ hp
    have h₂ : mapBifunctor.d₂ X Y (curriedTensor _) (ComplexShape.up ℤ) p q j = 0 := by
      by_cases hq : (ComplexShape.up ℤ).Rel q ((ComplexShape.up ℤ).next q)
      · rw [mapBifunctor.d₂_eq' X Y _ _ _ hq, show Y.d q _ = 0 from rfl]
        simp
      · exact mapBifunctor.d₂_eq_zero X Y _ _ _ _ _ hq
    rw [h₁, h₂, add_zero]
  have := (tensorObj X Y).isIso_iCycles n _ rfl (hd _ _)
  have := (tensorObj X Y).isIso_homologyπ _ n rfl (hd _ _)
  have : ∀ p, IsIso (X.iCycles p) := fun p => X.isIso_iCycles p _ rfl rfl
  have : ∀ p, IsIso (X.homologyπ p) := fun p => X.isIso_homologyπ _ p rfl rfl
  have : ∀ q, IsIso (Y.iCycles q) := fun q => Y.isIso_iCycles q _ rfl rfl
  have : ∀ q, IsIso (Y.homologyπ q) := fun q => Y.isIso_homologyπ _ q rfl rfl
  let ι : ∀ pq : {ij : ℤ × ℤ // ij.1 + ij.2 = n}, X.homology pq.1.1 ⊗ Y.homology pq.1.2 ⟶
      (tensorObj X Y).X n := fun pq =>
    ((inv (X.homologyπ _) ≫ X.iCycles _) ⊗ₘ (inv (Y.homologyπ _) ≫ Y.iCycles _)) ≫
      ιTensorObj X Y _ _ n pq.2
  let E : (tensorObj X Y).homology n ⟶ (tensorObj X Y).X n :=
    inv ((tensorObj X Y).homologyπ n) ≫ (tensorObj X Y).iCycles n
  let G : (tensorObj X Y).X n ⟶
      ModuleCat.of k (GradedModule.Tensor k (fun p => X.homology p) (fun q => Y.homology q) n) :=
    mapBifunctorDesc fun p q h => ((inv (X.iCycles p) ≫ X.homologyπ p) ⊗ₘ
      (inv (Y.iCycles q) ≫ Y.homologyπ q)) ≫
        ModuleCat.ofHom (DirectSum.lof k {ij : ℤ × ℤ // ij.1 + ij.2 = n}
          (fun pq => TensorProduct k (X.homology pq.1.1) (Y.homology pq.1.2)) ⟨(p, q), h⟩)
  let K : ModuleCat.of k (GradedModule.Tensor k (fun p => X.homology p) (fun q => Y.homology q) n) ⟶
      (tensorObj X Y).homology n := ModuleCat.ofHom (kunnethMap X Y n)
  have hι : ∀ (p q : ℤ) (h : p + q = n),
      ModuleCat.ofHom (DirectSum.lof k {ij : ℤ × ℤ // ij.1 + ij.2 = n}
          (fun pq => TensorProduct k (X.homology pq.1.1) (Y.homology pq.1.2)) ⟨(p, q), h⟩) ≫
        K ≫ E = ι ⟨(p, q), h⟩ := by
    intro p q h
    have h' : ModuleCat.ofHom (DirectSum.lof k {ij : ℤ × ℤ // ij.1 + ij.2 = n}
        (fun pq => TensorProduct k (X.homology pq.1.1) (Y.homology pq.1.2)) ⟨(p, q), h⟩) ≫ K =
          kunnethPair X Y p q n h :=
      ModuleCat.hom_ext (LinearMap.ext fun z => kunnethMap_lof n ⟨(p, q), h⟩ z)
    rw [reassoc_of% h']
    have := epi_homologyπ_tensor X Y p q
    rw [← cancel_epi (X.homologyπ p ⊗ₘ Y.homologyπ q), reassoc_of% kunnethPair_fac X Y p q n h]
    simp only [E, ι, IsIso.hom_inv_id_assoc, cyclesTensorCycles, liftCycles_i]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, IsIso.hom_inv_id_assoc,
      IsIso.hom_inv_id_assoc]
  have h₁ : G ≫ K ≫ E = 𝟙 _ := mapBifunctor.hom_ext fun p q h => by
    simp only [G, ι_mapBifunctorDesc_assoc, Category.assoc, Category.comp_id, hι]
    simp only [ι]
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp
  have h₂ : (K ≫ E) ≫ G = 𝟙 _ := by
    refine directSum_hom_ext fun pq => ?_
    have e := congrArg (· ≫ G) (hι pq.1.1 pq.1.2 pq.2)
    simp only [ι, G, Category.assoc, ι_mapBifunctorDesc] at e
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc] at e
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp] at e
    rw [Category.assoc, Category.comp_id]
    exact e
  have hKE : IsIso (K ≫ E) := ⟨G, h₂, h₁⟩
  have : IsIso K := IsIso.of_isIso_comp_right K E
  exact ConcreteCategory.bijective_of_isIso K

/-- Künneth over a field: the cross product is bijective in every degree. -/
theorem bijective_kunnethMap (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Function.Bijective (kunnethMap X Y n) := by
  obtain ⟨A, ⟨e⟩⟩ := exists_homotopyEquiv_zeroDiff X
  obtain ⟨B, ⟨e'⟩⟩ := exists_homotopyEquiv_zeroDiff Y
  have hnat := kunnethMap_naturality e.hom e'.hom n
  have := isIso_homologyMap_tensorHom e e' n
  have h := (ConcreteCategory.bijective_of_isIso (homologyMap (tensorHom e.hom e'.hom) n)).comp
    (bijective_kunnethMap_zeroDiff A B n)
  rw [← LinearMap.coe_comp] at h
  have h' : Function.Bijective (kunnethMap X Y n ∘
      DirectSum.lmap (fun pq : {ij : ℤ × ℤ // ij.1 + ij.2 = n} =>
        TensorProduct.map (homologyMap e.hom pq.1.1).hom (homologyMap e'.hom pq.1.2).hom)) := by
    rw [← LinearMap.coe_comp, hnat]
    exact h
  let L : ∀ pq : {ij : ℤ × ℤ // ij.1 + ij.2 = n}, _ ≃ₗ[k] _ := fun pq =>
    TensorProduct.congr (e.toHomologyIso pq.1.1).toLinearEquiv
      (e'.toHomologyIso pq.1.2).toLinearEquiv
  exact (Function.Bijective.of_comp_iff _ (DFinsupp.mapRange.linearEquiv L).bijective).1 h'

end CochainComplex

end
