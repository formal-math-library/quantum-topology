/-
The left action of the centre on a composite of bimodule categories.
-/
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralFactors
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.TransformBijective

/-!
# The centre acts fully on composites

Let `M` and `N` be bimodule categories over finite tensor categories `A`, `B` and `B`, `D`, and let
`P` be their composite. If the centre of `B` acts fully faithfully on `N` from the left, the unit is
the universal translate of the identity of `N`, so the transformations between central actions on
`P` are those on `M`.

* `FurtherTheory.CentreAutoequivalence.exists_actCenterMap_composite`: if the centre of `A` also
  acts fully on `M`, it acts fully on `P`.
-/

noncomputable section

namespace FurtherTheory.CentreAutoequivalence

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

variable {k : Type w} [Field k] {A B D : FinTensorCat.{w, v, v + 1} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B D} {P : FinBimodCat k A D}

/-- If the centre acts fully faithfully on `N`, the unit is the universal translate of the identity
of `N`. -/
theorem isUniversalTranslate_unit
    (hN : ∀ {z z' : Center B.carrier} (η : N.actCenterObj z ⟶ N.actCenterObj z'),
      ∃! f : z ⟶ z', N.actCenterMap f = η) :
    FinBimodCat.IsUniversalTranslate.{w, v, v + 1} (G := 𝟙 N) (G' := 𝟙 N)
      ((Bicategory.leftUnitor _).hom ≫ N.actCenterUnitIso.inv) := by
  intro Y t
  obtain ⟨φ, hφ, hu⟩ := hN ((Bicategory.leftUnitor _).inv ≫ t ≫ N.actCenterUnitIso.hom)
  have key (n : N.carrier) (x : Y.1 ⊙ₗ n ⟶ n) (g : Y.1 ⟶ 𝟙_ B.carrier) :
      g ⊵ₗ n = 𝟙 _ ≫ x ≫ (λₗ[B.carrier] n).inv ↔ g ⊵ₗ n ≫ 𝟙 _ ≫ (λₗ[B.carrier] n).hom = x := by
    rw [Category.id_comp, Category.id_comp, Iso.eq_comp_inv]
  exact ⟨φ, fun n => (key n (t.1.app n) φ.f).1 (congrArg (fun η => η.1.app n) hφ),
    fun ψ hψ => hu ψ (BimoduleFunctor.hom_ext (NatTrans.ext
      (funext fun n => (key n (t.1.app n) ψ.f).2 (hψ n))))⟩

/-- **The centre acts fully on a composite** of a bimodule category on which it acts fully with one
on which the middle centre acts fully faithfully. -/
theorem exists_actCenterMap_composite [IsAlgClosed k] [IsFusion k B.carrier]
    [IsSemisimple N.carrier] (c : FinBimodCat.Composite M N P)
    (hM : ∀ {z z' : Center A.carrier} (η : M.actCenterObj z ⟶ M.actCenterObj z'),
      ∃ f : z ⟶ z', M.actCenterMap f = η)
    (hN : ∀ {z z' : Center B.carrier} (η : N.actCenterObj z ⟶ N.actCenterObj z'),
      ∃! f : z ⟶ z', N.actCenterMap f = η)
    {z z' : Center A.carrier} (ζ : P.actCenterObj z ⟶ P.actCenterObj z') :
    ∃ f : z ⟶ z', P.actCenterMap f = ζ := by
  obtain ⟨α, hα, -⟩ := (c.isInducedIso_actCenter z).existsUnique_transform.{w, v, v + 1}
    (c.isInducedIso_actCenter z') (isUniversalTranslate_unit hN) ζ
  obtain ⟨g, hg⟩ := hM (α ≫ Bicategory.whiskerLeft _ M.actCenterRightUnitIso.inv ≫
    (Bicategory.rightUnitor _).hom)
  have hg' (m : M.carrier) : g.f ⊵ₗ m = α.1.app m ≫ (ρᵣ[B.carrier] (z'.1 ⊙ₗ m)).hom :=
    (congrArg (fun η => η.1.app m) hg).trans
      (congrArg (α.1.app m ≫ ·) (Category.comp_id _))
  refine ⟨g, BimoduleFunctor.hom_ext (NatTrans.ext (funext fun p => ?_))⟩
  refine c.isRelativeDeligneProduct.eq_of_naturality P.isFiniteAbelian.abelian
    (P.actCenterObj z).isRightExactLinear (P.actCenterObj z').isRightExactLinear
    (a := fun q => g.f ⊵ₗ q) (b := fun q => ζ.1.app q)
    (fun f => MonoidalLeftAction.action_exchange g.f f) (fun f => ζ.1.naturality f)
    (fun m n => ?_) p
  refine (cancel_mono (c.actCenterComparison z' m n).hom).1 ?_
  refine (Functor.LaxLeftLinear.μₗ_naturality_left (c.functor.functor.flip.obj n) g.f m).trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Iso.hom_inv_id_assoc (c.actCenterComparison z m n) _)
  refine Eq.trans ?_ (hα m n)
  refine (congrArg (fun f => (c.functor.functor.map f).app n) (hg' m)).trans ?_
  refine Eq.trans ?_ (congrArg (fun f => (c.functor.functor.map (α.1.app m)).app n ≫
    (c.functor.balancing (z'.1 ⊙ₗ m) (𝟙_ B.carrier) n).hom ≫
      (c.functor.functor.obj (z'.1 ⊙ₗ m)).map f) (Category.id_comp _).symm)
  exact (congrArg (fun f => NatTrans.app f n) (c.functor.functor.map_comp _ _)).trans
    (congrArg (_ ≫ ·) (c.functor.triangle (z'.1 ⊙ₗ m) n).symm)

end FurtherTheory.CentreAutoequivalence
