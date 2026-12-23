import Canon.Lemmas.Checks.ClassifyingSpace
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.FurtherTheory.IntegralKernel.ClassifyingPrestack
import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Endomorphisms of the classifying prestack of a group

Homomorphisms of a group act on its classifying prestack. Up to homotopy these are all its
endomorphisms, and for a commutative group different ones are not homotopic. But each constant
endomorphism has the elements of the group as loops.

## Main definitions and results

* `FurtherTheory.IntegralKernel.classifyingFunctor`: the classifying prestack with the endomorphisms
  of the group.
* `FurtherTheory.IntegralKernel.existsUnique_edge_classifyingFunctor`: each component of the space
  of endomorphisms comes from exactly one endomorphism of a commutative group.
* `FurtherTheory.IntegralKernel.exists_retract_endomorphisms`: the loops of a constant endomorphism.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry InfinityCat SimplicialCategory

noncomputable section

namespace FurtherTheory.IntegralKernel

/-- The value of the maps over a base at a vertex. -/
def evalAt {C : SSet.{u}} {X Y : Over C} (x : X.left _⦋0⦌) : overSHom X Y ⟶ Y.left where
  app n := ↾fun a => a.1.app n (𝟙 n) (X.left.map (n.unop.const ⦋0⦌ 0).op x)
  naturality n m g := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (a.1.naturality g (𝟙 n))
      (X.left.map (n.unop.const ⦋0⦌ 0).op x))
    have e : X.left.map (m.unop.const ⦋0⦌ 0).op x =
        X.left.map g (X.left.map (n.unop.const ⦋0⦌ 0).op x) :=
      Functor.map_comp_apply X.left (n.unop.const ⦋0⦌ 0).op g x
    exact congrArg₂ (fun s t => a.1.app m s t) ((Category.comp_id g).trans
      (Category.id_comp g).symm) e

/-- A map out of a product is homotopic to its restriction to a strongly initial vertex of the first
factor. -/
theorem exists_homotopy_of_isStronglyInitial {B K L : SSet.{u}} {v : B _⦋0⦌}
    (hv : IsStronglyInitial v) (β : B ⊗ K ⟶ L) :
    ∃ γ : (B ⊗ K) ⊗ Δ[1] ⟶ L, ι₀ ≫ γ = snd B K ≫ lift (SSet.const v) (𝟙 K) ≫ β ∧ ι₁ ≫ γ = β := by
  obtain ⟨C, hC₀, hC₁, -⟩ := hv.exists_contraction
  refine ⟨lift (lift (fst (B ⊗ K) Δ[1] ≫ fst B K) (snd _ _) ≫ C) (fst (B ⊗ K) Δ[1] ≫ snd B K) ≫ β,
    ?_, ?_⟩
  · have h : ι₀ ≫ lift (lift (fst (B ⊗ K) Δ[1] ≫ fst B K) (snd _ _) ≫ C)
        (fst (B ⊗ K) Δ[1] ≫ snd B K) = lift (fst B K ≫ ι₀ ≫ C) (snd B K) := rfl
    rw [← Category.assoc, h, hC₀]
    rfl
  · have h : ι₁ ≫ lift (lift (fst (B ⊗ K) Δ[1] ≫ fst B K) (snd _ _) ≫ C)
        (fst (B ⊗ K) Δ[1] ≫ snd B K) = lift (fst B K ≫ ι₁ ≫ C) (snd B K) := rfl
    rw [← Category.assoc, h, hC₁, Category.comp_id, lift_fst_snd, Category.id_comp]

variable {k : Type u} [CommRing k] {H : Type (u + 1)} [Group H]

/-- Every endomorphism of the classifying prestack is homotopic to one given by a homomorphism. -/
theorem exists_edge_classifyingMap (f : classifyingPrestack k H ⟶ classifyingPrestack k H) :
    ∃ φ : H →* H, ∃ e : (sHom (classifyingPrestack k H) (classifyingPrestack k H)) _⦋1⦌,
      (sHom _ _).δ 1 e = homEquiv' _ _ (classifyingMap k φ) ∧
        (sHom _ _).δ 0 e = homEquiv' _ _ f := by
  obtain ⟨γ, h₀, h₁⟩ := exists_homotopy_of_isStronglyInitial
    (animatedAlgebras.isStronglyInitial_ofAlgebra (k := k)) (f.hom.left ≫ snd _ _)
  obtain ⟨φ, hφ⟩ := Checks.ClassifyingSpace.exists_eq_nerveMap
    (lift (SSet.const (animatedAlgebras.ofAlgebra k : (animatedAlgebras k) _⦋0⦌)) (𝟙 _) ≫
      f.hom.left ≫ snd _ _)
  refine ⟨φ, exists_sHomEdge_of_mapOverHomotopy (lift (fst _ Δ[1] ≫ fst _ _) γ) (lift_fst _ _)
    ?_ ?_⟩
  · exact (comp_lift _ _ _).trans (congrArg (lift (fst _ _)) (h₀.trans (congrArg (snd _ _ ≫ ·) hφ)))
  · exact (comp_lift _ _ _).trans ((congrArg (lift (fst _ _)) h₁).trans
      (CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans (Over.w f.hom).symm)
        (lift_snd _ _)))

/-- Between nerves of a commutative group only equal homomorphisms are homotopic. -/
theorem eq_of_nerve_homotopy {A : Type u} [CommGroup A] {φ ψ : A →* A}
    (q : nerve (SingleObj A) ⊗ Δ[1] ⟶ nerve (SingleObj A)) (h₀ : ι₀ ≫ q = nerveMap φ.toFunctor)
    (h₁ : ι₁ ≫ q = nerveMap ψ.toFunctor) : φ = ψ := by
  ext x
  let α := homotopyTransformation q h₀ h₁
  have h : (α.app (SingleObj.star A) : A) * φ x = ψ x * α.app (SingleObj.star A) :=
    α.naturality (X := SingleObj.star A) (Y := SingleObj.star A) x
  exact mul_right_cancel ((mul_comm _ _).trans h)

/-- For a commutative group at most one homomorphism gives a given endomorphism of the classifying
prestack up to homotopy. -/
theorem eq_of_edges {A : Type (u + 1)} [CommGroup A] {φ ψ : A →* A}
    {b : (sHom (classifyingPrestack k A) (classifyingPrestack k A)) _⦋0⦌}
    (e : Edge (homEquiv' _ _ (classifyingMap k φ)) b)
    (e' : Edge (homEquiv' _ _ (classifyingMap k ψ)) b) : φ = ψ := by
  obtain ⟨f, rfl⟩ := (homEquiv' (classifyingPrestack k A) (classifyingPrestack k A)).surjective b
  let g := lift (SSet.const (animatedAlgebras.ofAlgebra k : (animatedAlgebras k) _⦋0⦌))
    (𝟙 (nerve (SingleObj A)))
  obtain ⟨χ, hχ⟩ := Checks.ClassifyingSpace.exists_eq_nerveMap (g ≫ f.hom.left ≫ snd _ _)
  have key : ∀ θ : A →* A, Edge (homEquiv' _ _ (classifyingMap k θ)) (homEquiv' _ _ f) → θ = χ := by
    intro θ e
    obtain ⟨q, -, h₀, h₁⟩ := exists_homotopy_of_sHomEdge e.edge e.src_eq e.tgt_eq
    exact eq_of_nerve_homotopy (g ▷ Δ[1] ≫ q ≫ snd _ _)
      (congrArg (fun m : _ ⟶ animatedAlgebras k ⊗ nerve (SingleObj A) => g ≫ m ≫ snd _ _) h₀)
      ((congrArg (fun m : _ ⟶ animatedAlgebras k ⊗ nerve (SingleObj A) => g ≫ m ≫ snd _ _) h₁).trans
        hχ)
  exact (key φ e).trans (key ψ e').symm

variable (k) in
/-- The constant endomorphisms, one for each point of the value, are a retract of the space of
endomorphisms: take the value at the base point over the ground ring. -/
theorem exists_retract_endomorphisms (H : Type (u + 1)) [Group H] :
    ∃ (r : nerve (SingleObj H) ⟶ sHom (classifyingPrestack k H) (classifyingPrestack k H))
      (s : sHom (classifyingPrestack k H) (classifyingPrestack k H) ⟶ nerve (SingleObj H)),
      r ≫ s = 𝟙 _ := by
  let T := (classifyingPrestack k H).obj
  let r : nerve (SingleObj H) ⟶ overSHom T T :=
    { app _ := ↾fun κ => ⟨{ app _ f := ↾fun x => (x.1, (nerve (SingleObj H)).map f κ)
                            naturality _ _ := rfl }, fun _ _ => rfl⟩
      naturality _ _ _ := rfl }
  exact ⟨r, evalAt (X := T) (animatedAlgebras.ofAlgebra k, nerveEquiv.symm (SingleObj.star H)) ≫
    snd _ _, NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun κ =>
      Functor.map_id_apply (nerve (SingleObj H)) _ κ)⟩

/-- An endomorphism of a group, on the copy of the group in the next universe. -/
def liftEnd {G : Type u} [Group G] (φ : Monoid.End G) : ULift.{u + 1} G →* ULift.{u + 1} G :=
  MulEquiv.ulift.symm.toMonoidHom.comp (φ.comp MulEquiv.ulift.toMonoidHom)

/-- All endomorphisms of the copy arise in exactly one way. -/
theorem bijective_liftEnd {G : Type u} [Group G] : Function.Bijective (liftEnd (G := G)) :=
  ⟨fun _ _ h => MonoidHom.ext fun x => congrArg ULift.down (DFunLike.congr_fun h ⟨x⟩),
    fun φ => ⟨MulEquiv.ulift.toMonoidHom.comp (φ.comp MulEquiv.ulift.symm.toMonoidHom), rfl⟩⟩

variable (k) in
/-- The classifying prestack of a group with the endomorphisms of the group, as a functor. -/
def classifyingFunctor (G : Type u) [Group G] : SingleObj (Monoid.End G) ⥤ Prestack k where
  obj _ := classifyingPrestack k (ULift.{u + 1} G)
  map φ := classifyingMap k (liftEnd φ)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (k) in
/-- For a commutative group each component of the space of endomorphisms of the classifying prestack
comes from exactly one endomorphism of the group. -/
theorem existsUnique_edge_classifyingFunctor (G : Type u) [CommGroup G]
    (X Y : SingleObj (Monoid.End G))
    (b : (sHom ((classifyingFunctor k G).obj X) ((classifyingFunctor k G).obj Y)) _⦋0⦌) :
    ∃! φ : X ⟶ Y, Nonempty (Edge (homEquiv' _ _ ((classifyingFunctor k G).map φ)) b) := by
  obtain ⟨f, rfl⟩ := (homEquiv' (classifyingPrestack k (ULift.{u + 1} G))
    (classifyingPrestack k (ULift.{u + 1} G))).surjective b
  obtain ⟨φ, e, h₁, h₀⟩ := exists_edge_classifyingMap f
  obtain ⟨φ, rfl⟩ := bijective_liftEnd.2 φ
  exact ⟨φ, ⟨Edge.mk e h₁ h₀⟩, fun ψ ⟨e'⟩ =>
    bijective_liftEnd.1 (eq_of_edges e' (Edge.mk e h₁ h₀))⟩

end FurtherTheory.IntegralKernel
