import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.UniversalMapFullyFaithful
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.StackSheaves
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroups
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TorsorCocycles

/-!
# The cocycle of units of a class

A functor to the trivial torsors of a group over given algebras is a cocycle with values in the
group, and two of them are isomorphic over the algebras exactly when their cocycles differ by a
coboundary.  So a class of sheaves on a prestack that is trivial at enough points is a cocycle of
units.

## Main definitions

* `LanglandsSpectral.RankOne.cocycleFunctor`: the functor of a cocycle.

## Main results

* `LanglandsSpectral.RankOne.areNaturallyEquivalentOver_cocycleFunctor_iff`: coboundaries.
* `LanglandsSpectral.RankOne.exists_sheafStack`: sheaves as maps to a stack under `pt/𝔾ₘ`.
* `LanglandsSpectral.RankOne.exists_unitCocycle`: the cocycle of a class.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open LanglandsSpectral.LineBundleMaps (componentSet)

noncomputable section

namespace LanglandsSpectral.RankOne

section Cocycles

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type (u + 1)} [Category.{u} I]

/-- The functor to the trivial torsors of a cocycle. -/
def cocycleFunctor (D : I ⥤ CommAlgCat.{u} k)
    (u : ∀ {a b : I}, (a ⟶ b) → (affineGroupFunctor k H).obj (D.obj b))
    (hu : ∀ {a b d : I} (φ : a ⟶ b) (ψ : b ⟶ d),
      u (φ ≫ ψ) = u ψ * (affineGroupFunctor k H).map (D.map ψ) (u φ)) :
    I ⥤ TrivialTorsors k H where
  obj a := ⟨D.obj a, PUnit.unit⟩
  map φ := ⟨D.map φ, u φ, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext (D.map_id a) (by
    have h := hu (𝟙 a) (𝟙 a)
    rw [Category.comp_id, D.map_id, (affineGroupFunctor k H).map_id] at h
    exact left_eq_mul.1 h)
  map_comp φ ψ := ActedFunctor.QuotientPoint.Hom.ext (D.map_comp φ ψ) (hu φ ψ)

/-- Every functor to the trivial torsors is that of a cocycle. -/
theorem exists_eq_cocycleFunctor (c : I ⥤ TrivialTorsors k H) {D : I ⥤ CommAlgCat.{u} k}
    (hc : c ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k H)).p = D) :
    ∃ (u : ∀ {a b : I}, (a ⟶ b) → (affineGroupFunctor k H).obj (D.obj b))
      (hu : ∀ {a b d : I} (φ : a ⟶ b) (ψ : b ⟶ d),
        u (φ ≫ ψ) = u ψ * (affineGroupFunctor k H).map (D.map ψ) (u φ)),
      c = cocycleFunctor D u hu := by
  subst hc
  exact ⟨fun φ => (c.map φ).elem, fun φ ψ => congrArg (·.elem) (c.map_comp φ ψ), rfl⟩

variable {S : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ S}

/-- **Cocycles give equivalent families exactly when they differ by a coboundary.** -/
theorem areNaturallyEquivalentOver_cocycleFunctor_iff (hS : leftFibrations S.hom)
    (hη : InfinityCat.IsFullyFaithful η.left) {D : I ⥤ CommAlgCat.{u} k}
    {u v : ∀ {a b : I}, (a ⟶ b) → (affineGroupFunctor k H).obj (D.obj b)}
    (hu : ∀ {a b d : I} (φ : a ⟶ b) (ψ : b ⟶ d),
      u (φ ≫ ψ) = u ψ * (affineGroupFunctor k H).map (D.map ψ) (u φ))
    (hv : ∀ {a b d : I} (φ : a ⟶ b) (ψ : b ⟶ d),
      v (φ ≫ ψ) = v ψ * (affineGroupFunctor k H).map (D.map ψ) (v φ)) :
    AreNaturallyEquivalentOver S.hom (nerveMap (cocycleFunctor D u hu) ≫ η.left)
        (nerveMap (cocycleFunctor D v hv) ≫ η.left) ↔
      ∃ w : ∀ a, (affineGroupFunctor k H).obj (D.obj a), ∀ {a b : I} (φ : a ⟶ b),
        w b * u φ = v φ * (affineGroupFunctor k H).map (D.map φ) (w a) := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := SatakeTheory.exists_torsorFunctor_hom hS hη (c := cocycleFunctor D u hu)
      (c' := cocycleFunctor D v hv) rfl h
    refine ⟨fun a => (α.app a).elem, fun {a b} φ => ?_⟩
    have e : (affineGroupFunctor k H).map (α.app b).base (u φ) = u φ :=
      (congrArg (fun f => (affineGroupFunctor k H).map f (u φ)) (hα b)).trans
        (ConcreteCategory.congr_hom ((affineGroupFunctor k H).map_id (D.obj b)) (u φ))
    exact (congrArg ((α.app b).elem * ·) e).symm.trans (congrArg (·.elem) (α.naturality φ))
  · rintro ⟨w, hw⟩
    have := animatedAlgebras.quasicategory k
    let α : cocycleFunctor D u hu ⟶ cocycleFunctor D v hv :=
      { app := fun a => ⟨𝟙 (D.obj a), w a, rfl⟩
        naturality := fun a b φ => ActedFunctor.QuotientPoint.Hom.ext
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((congrArg (w b * ·) (ConcreteCategory.congr_hom
            ((affineGroupFunctor k H).map_id (D.obj b)) (u φ))).trans (hw φ)) }
    refine areNaturallyEquivalentOver_of_overHomotopy
      (T := Over.mk (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k)) (Q := S) hS
      (nerveHomotopy α ≫ η.left) (ι₀_nerveHomotopy_assoc _ _) (ι₁_nerveHomotopy_assoc _ _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η)).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ _) ((nerveHomotopy_comp_nerveMap_eq_whiskerRight α
      (ClassicalPrestack.classifying (affineGroupFunctor k H)).p).trans
        (nerveHomotopy_eqToHom (rfl : D = D)))).trans (Category.assoc _ _ _)

/-- **A section through trivial torsors is the family of trivial torsors** over algebras, as the
ground field is initial. -/
theorem areNaturallyEquivalentOver_cocycleFunctor_one (hS : leftFibrations S.hom)
    (hη : InfinityCat.IsFullyFaithful η.left) {τ : (animatedAlgebras k : SSet.{u + 1}) ⟶ S.left}
    (hτ : τ ≫ S.hom = 𝟙 _) (hx : ∀ y, τ.app (op ⦋0⦌) y ∈ componentSet S (torsorVertex H η)) :
    AreNaturallyEquivalentOver S.hom (nerveMap (cocycleFunctor (H := H) (𝟭 (CommAlgCat.{u} k))
      (fun _ => 1) fun _ _ => by rw [map_one, mul_one]) ≫ η.left)
        (animatedAlgebras.ofAlgebraFunctor k ≫ τ) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨t, ht, h⟩ := SatakeTheory.exists_torsorFunctor (D := 𝟭 (CommAlgCat.{u} k))
    (f := animatedAlgebras.ofAlgebraFunctor k ≫ τ) hS hη ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hτ).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
    fun x => hx _
  obtain ⟨v, hv, rfl⟩ := exists_eq_cocycleFunctor t ht
  refine CatTransfer.areNaturallyEquivalentOver_trans
    (leftFibrations.isCoCartesianFibration hS) ?_ h
  let i (R : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)
  refine (areNaturallyEquivalentOver_cocycleFunctor_iff hS hη _ hv).2
    ⟨fun R => v (i R), fun {R R'} φ => (mul_one _).trans ?_⟩
  exact (congrArg v (CommAlgCat.hom_ext (Subsingleton.elim _ _) : i R ≫ φ = i R')).symm.trans
    (hv (i R) φ)

end Cocycles

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The stack of single modules** is fully faithful under the trivial torsors of the
multiplicative group, and the points where its sheaf is trivial lie in their component. -/
theorem exists_sheafStack (k : Type u) [Field k] [CharZero k] :
    ∃ (S : Prestack k) (T : (QCoh S : SSet.{u + 1}) _⦋0⦌)
      (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ S.obj) (τ : point k ⟶ S),
      InfinityCat.IsFullyFaithful η.left ∧
      (∀ {Y : Prestack k} (c : SheafClasses Y), ∃ ψ : Y ⟶ S, pullbackClass ψ (sheafClass T) = c) ∧
      (∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S),
        pullbackClass ψ (sheafClass T) = pullbackClass ψ' (sheafClass T) ↔
          AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ')) ∧
      pullbackClass τ (sheafClass T) = 1 ∧
        ∀ y, (Hom.points τ).app (op ⦋0⦌) y ∈ componentSet S.obj (torsorVertex _ η) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨S₀, η, Φ, hS, hΦ, hΦp, hloops, e₀, he₀⟩ :=
    LineBundleMaps.exists_singleModuleStack_loops k
  let S : Prestack k := ⟨S₀, hS.1⟩
  have := hS.1.innerFibration
  have : Quasicategory S₀.left := quasicategory_of_innerFibration S₀.hom
  obtain ⟨T, hT, hTe, τ, hτ, g, e, he⟩ := LineBundleMaps.exists_tautologicalSheaf (S := S) hΦ hΦp
  refine ⟨S, T, η, τ, isFullyFaithful_of_hasUniversalLoops η (isEquivalence_toAnimated k) hS.1
    hloops, hT, hTe, hτ, fun y => ?_⟩
  have hi : IsStronglyInitial (S₀.hom.app (op ⦋0⦌) (torsorVertex _ η)) := by
    refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  obtain ⟨I₀⟩ := he₀.nonempty_invStruct
  obtain ⟨I₁⟩ := he.nonempty_invStruct
  have hg : IsStronglyInitial g := by
    refine (congrArg IsStronglyInitial ?_).mp
      ((hi.of_invStruct (I₀.map S₀.hom)).of_invStruct (I₁.map S₀.hom))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj τ) (op ⦋0⦌)) g
  obtain ⟨c⟩ := hg.nonempty_edge y
  obtain ⟨d, -⟩ := InfinityCat.exists_compStruct e₀ e
  exact ⟨(InfinityCat.exists_compStruct d (c.map (Hom.points τ))).choose⟩

variable {k : Type u} [Field k] [CharZero k] {V W : ClassicalPrestack k}

/-- **The unit cocycle of a class** on `V` that is trivial at points reaching all points. -/
theorem exists_unitCocycle (G₀ : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    (hG₀ : ∀ v : V.obj, ∃ w, Nonempty (G₀.obj w ⟶ v)) {c : SheafClasses V.toPrestack}
    (hc : pullbackClass (toPrestackMap G₀) c = 1) :
    ∃ u : ∀ {a b : V.obj}, (a ⟶ b) → (V.p.obj b)ˣ,
      (∀ {a b d : V.obj} (φ : a ⟶ b) (ψ : b ⟶ d),
        u (φ ≫ ψ) = u ψ * Units.map (V.p.map ψ).hom.toRingHom.toMonoidHom (u φ)) ∧
      ∀ {Y : ClassicalPrestack k} (G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory),
        pullbackClass (toPrestackMap G) c = 1 ↔ ∃ w : ∀ y : Y.obj, (V.p.obj (G.obj y))ˣ,
          ∀ {y z : Y.obj} (φ : y ⟶ z),
            w z = u (G.map φ) * Units.map (V.p.map (G.map φ)).hom.toRingHom.toMonoidHom (w y) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨S, T, η, τ, hη, hT, hTe, hτ, hτv⟩ := exists_sheafStack k
  have := S.property.innerFibration
  have : Quasicategory S.points := quasicategory_of_innerFibration S.proj
  obtain ⟨f, rfl⟩ := hT c
  let f' : nerve V.obj ⟶ S.points := V.toPrestackUnit.left ≫ Hom.points f
  -- trivial pullbacks in terms of points
  have key : ∀ {Y : ClassicalPrestack k} (G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory),
      pullbackClass (toPrestackMap G) (pullbackClass f (sheafClass T)) = 1 ↔
        AreNaturallyEquivalentOver S.proj (nerveMap G.toFunctor ≫ f')
          ((nerveMap Y.p ≫ animatedAlgebras.ofAlgebraFunctor k) ≫ Hom.points τ) := by
    intro Y G
    have h₁ : pullbackClass (toPoint Y.toPrestack ≫ τ) (sheafClass T) = 1 := by
      rw [← pullbackClass_pullbackClass, hτ, map_one]
    have e₁ : Y.toPrestackUnit.left ≫ Hom.points (toPrestackMap G ≫ f) =
        nerveMap G.toFunctor ≫ f' :=
      (Category.assoc _ _ _).symm.trans ((congrArg (fun m => CommaMorphism.left m ≫ Hom.points f)
        (toPrestackUnit_naturality G)).trans (Category.assoc _ _ _))
    have e₂ : Y.toPrestackUnit.left ≫ Hom.points (toPoint Y.toPrestack ≫ τ) =
        (nerveMap Y.p ≫ animatedAlgebras.ofAlgebraFunctor k) ≫ Hom.points τ :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.points τ) (Over.w Y.toPrestackUnit))
    rw [pullbackClass_pullbackClass, ← h₁, hTe, ← e₁, ← e₂]
    exact ⟨CatTransfer.areNaturallyEquivalentOver_comp_left _,
      (Y.isLocalAlong_toPrestackUnit S.property).areNaturallyEquivalentOver S.property
        (f := (toPrestackMap G ≫ f).hom) (f' := (toPoint Y.toPrestack ≫ τ).hom)⟩
  -- the class on `V` is a cocycle
  have hf' : f' ≫ S.proj = nerveMap V.p ≫ animatedAlgebras.ofAlgebraFunctor k :=
    (Category.assoc _ _ _).trans ((congrArg (V.toPrestackUnit.left ≫ ·) (Hom.points_proj f)).trans
      (Over.w V.toPrestackUnit))
  have hx : ∀ x, f'.app (op ⦋0⦌) x ∈ componentSet S.obj (torsorVertex _ η) := fun x => by
    obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨w, ⟨m⟩⟩ := hG₀ v
    obtain ⟨a, -⟩ := ((key G₀).1 hc).areNaturallyEquivalent.symm.exists_edge (nerveEquiv.symm w)
    obtain ⟨b⟩ := hτv ((nerveMap W.p ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm w))
    let m' : Edge ((nerveMap G₀.toFunctor ≫ f').app (op ⦋0⦌) (nerveEquiv.symm w))
        (f'.app (op ⦋0⦌) (nerveEquiv.symm v)) :=
      ((nerve.edgeMk m).map f').ofEq (congrArg (f'.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)) rfl
    obtain ⟨d, -⟩ := InfinityCat.exists_compStruct b a
    exact ⟨(InfinityCat.exists_compStruct d m').choose⟩
  obtain ⟨c', hc', h'⟩ := SatakeTheory.exists_torsorFunctor (D := V.p) S.property hη hf' hx
  have h'' := areNaturallyEquivalentOver_cocycleFunctor_one S.property hη (Hom.points_proj τ) hτv
  obtain ⟨u, hu, rfl⟩ := exists_eq_cocycleFunctor c' hc'
  have hco := leftFibrations.isCoCartesianFibration S.property
  have key' : ∀ {Y : ClassicalPrestack k} (G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory),
      pullbackClass (toPrestackMap G) (pullbackClass f (sheafClass T)) = 1 ↔
        ∃ w : ∀ y, (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj (V.p.obj (G.obj y)),
          ∀ {y z : Y.obj} (φ : y ⟶ z), w z * 1 = u (G.map φ) *
            (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).map (V.p.map (G.map φ)) (w y) := by
    intro Y G
    let D := G.toFunctor ⋙ V.p
    have hu' {a b d : Y.obj} (φ : a ⟶ b) (ψ : b ⟶ d) :=
      (congrArg u (G.map_comp φ ψ)).trans (hu (G.map φ) (G.map ψ))
    have e₁ : AreNaturallyEquivalentOver S.proj (nerveMap (cocycleFunctor D
        (fun φ => u (G.map φ)) hu') ≫ η.left) (nerveMap G.toFunctor ≫ f') :=
      CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap G.toFunctor) h'
    have e₂ : AreNaturallyEquivalentOver S.proj (nerveMap (cocycleFunctor
        (H := AddMonoidAlgebra k ℤ) D (fun _ => 1) fun _ _ => by rw [map_one, mul_one]) ≫ η.left)
          ((nerveMap Y.p ≫ animatedAlgebras.ofAlgebraFunctor k) ≫ Hom.points τ) := by
      rw [← G.w]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap D) h''
    refine (key G).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩
      (areNaturallyEquivalentOver_cocycleFunctor_iff (D := D) (u := fun _ => 1)
        (v := fun φ => u (G.map φ)) S.property hη (fun _ _ => by rw [map_one, mul_one]) hu'))
    · exact CatTransfer.areNaturallyEquivalentOver_trans hco e₂
        (CatTransfer.areNaturallyEquivalentOver_symm hco
          (CatTransfer.areNaturallyEquivalentOver_trans hco e₁ h))
    · exact CatTransfer.areNaturallyEquivalentOver_symm hco
        (CatTransfer.areNaturallyEquivalentOver_trans hco
          (CatTransfer.areNaturallyEquivalentOver_symm hco e₂)
            (CatTransfer.areNaturallyEquivalentOver_trans hco h e₁))
  let ε (R : CommAlgCat.{u} k) : (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R ≃* Rˣ :=
    ((SatakeTheory.DerivedFoundations.affineGroupFunctorTorusIso k).app R).groupIsoToMulEquiv
  have hε {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (g) :
      ε R' ((affineGroupFunctor k (AddMonoidAlgebra k ℤ)).map φ g) =
        Units.map φ.hom.toRingHom.toMonoidHom (ε R g) :=
    ConcreteCategory.congr_hom
      ((SatakeTheory.DerivedFoundations.affineGroupFunctorTorusIso k).hom.naturality φ) g
  refine ⟨fun {a b} φ => ε (V.p.obj b) (u φ), fun φ ψ => ?_, fun {Y} G => (key' G).trans ?_⟩
  · exact (congrArg (ε _) (hu φ ψ)).trans ((map_mul _ _ _).trans (congrArg (_ * ·) (hε _ _)))
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun y => ε _ (w y), fun {y z} φ => ?_⟩
    exact (congrArg (ε _) ((mul_one _).symm.trans (hw φ))).trans
      ((map_mul _ _ _).trans (congrArg (_ * ·) (hε _ _)))
  · rintro ⟨w, hw⟩
    refine ⟨fun y => (ε _).symm (w y), fun {y z} φ => (ε _).injective ?_⟩
    rw [mul_one, MulEquiv.apply_symm_apply, map_mul, hε, MulEquiv.apply_symm_apply]
    exact hw φ

end LanglandsSpectral.RankOne

end
