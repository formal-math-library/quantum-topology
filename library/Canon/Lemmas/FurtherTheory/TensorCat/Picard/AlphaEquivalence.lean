/-
Alpha-inductions of the left factors of a braided semisimple category.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.BoxTrace
import Canon.Lemmas.FieldTheoryResults.Spherical.Dualizable.SemisimpleObjects
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.MoritaCentre.EquivalenceCriterion
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Fusion

/-!
# Full alpha-inductions are equivalences

Let `C` be a braided semisimple category over any field and `M` a module category such that
morphisms of its dual category are von Neumann regular and the endomorphisms of `𝟙` act faithfully
on some object `m`. Let `α₊` of `M` be full and let `L` be left adjoint to `- ⊙ₗ m`. The universal
morphism from the module endofunctor `Hom(m, -) ⊙ₗ n` to the image of `α₊` goes to `α₊ (L n)` and is
a split epimorphism. As morphism spaces of semisimple categories have the same dimension in the two
directions, exchanging the argument and `n` shows that it is an isomorphism. Every module
endofunctor is a retract of one of these, so `α₊` is an equivalence.

* `FurtherTheory.PicardClosure.exists_iso_genEnd`: the counting.
* `FurtherTheory.PicardClosure.isEquivalence_alphaPlus_of_full`: the equivalence.
* `FurtherTheory.PicardClosure.full_alphaPlus_of_essSurj`: `α₊` is full when `α₋` is an
  equivalence.
* `FurtherTheory.PicardClosure.isEquivalence_alphaPlus_of_product_self`: `α₊` of a left factor
  of `C` is an equivalence.
-/

noncomputable section

namespace FurtherTheory.PicardClosure

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory CategoryTheory.Limits
  MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v u v' u'

/-- Morphism spaces matched by an adjunction of linear functors have the same dimension. -/
theorem finrank_hom_adjunction {k : Type w} [Field k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
    {L : D ⥤ E} {F : E ⥤ D} (adj : L ⊣ F) [F.Additive] [F.Linear k] (x : D) (y : E) :
    Module.finrank k (L.obj x ⟶ y) = Module.finrank k (x ⟶ F.obj y) :=
  LinearEquiv.finrank_eq
    { adj.homEquiv x y with
      map_add' := fun f g => by
        change adj.homEquiv x y (f + g) = adj.homEquiv x y f + adj.homEquiv x y g
        simp [Adjunction.homEquiv_unit]
      map_smul' := fun r f => by
        change adj.homEquiv x y (r • f) = r • adj.homEquiv x y f
        simp [Adjunction.homEquiv_unit, Functor.map_smul] }

/-- Morphism spaces matched by an internal Hom have the same dimension. -/
theorem finrank_hom_internalHom {k : Type w} [Field k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] {E : Type u'} [Category.{v'} E]
    [Preadditive E] [Linear k E] [MonoidalLeftAction D E] [ActionLinear k D E] {m q : E}
    (h : InternalHom D m q) (x : D) :
    Module.finrank k (x ⊙ₗ m ⟶ q) = Module.finrank k (x ⟶ h.obj) :=
  LinearEquiv.finrank_eq
    { h.homEquiv x with
      map_add' := fun _ _ => InternalHom.homEquiv_add _
        (fun a b => ActionLinear.add_actionHomLeft (k := k) a b m) _ _
      map_smul' := fun _ _ => InternalHom.homEquiv_smul _
        (fun r _ _ a => ActionLinear.smul_actionHomLeft (k := k) r a m) _ _ }

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {M : SemisimpleModuleCat k C}

/-- If `α₊` is full and morphisms of the dual category are regular, the module endofunctors
`Hom(m, -) ⊙ₗ n` are actions of objects, by the left adjoint of `- ⊙ₗ m`. -/
theorem exists_iso_genEnd [RigidCategory C.carrier] [IsFiniteAbelian k M.carrier]
    [M.alphaPlus.Full]
    (hreg : ∀ {X Y : ModuleEnd k C.carrier M.carrier} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    {m : M.carrier} (ih : ∀ q, InternalHom C.carrier m q) :
    ∃ (L : M.carrier ⥤ C.carrier) (_ : L ⊣ actionRight C.carrier m), ∀ n : M.carrier,
      Nonempty (DoubleCentralizer.genEnd k ih n ≅ M.alphaPlus.obj (L.obj n)) := by
  have hF : IsRightExactLinear k (actionRight C.carrier m) := M.leftAction_bilinear.2 m
  obtain ⟨L, ⟨adj⟩, -⟩ := IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple hF
  obtain ⟨_, _, -⟩ := hF
  have hbM : HasFiniteBiproducts M.carrier := IsLocallyFinite.hasFiniteBiproducts k M.carrier
  have hbC : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  refine ⟨L, adj, ?_⟩
  let u (n : M.carrier) : n ⟶ L.obj n ⊙ₗ m := adj.unit.app n
  let η (n : M.carrier) : DoubleCentralizer.genEnd k ih n ⟶ M.alphaPlus.obj (L.obj n) :=
    RetractGenerator.genHom ih (X := M.alphaPlus.obj (L.obj n)) (u n)
  -- the universal morphism is a split epimorphism
  have hη : ∀ n, ∃ ξ : M.alphaPlus.obj (L.obj n) ⟶ DoubleCentralizer.genEnd k ih n,
      ξ ≫ η n = 𝟙 _ := fun n => by
    obtain ⟨ξ, hξ⟩ := hreg (η n)
    refine ⟨ξ, ?_⟩
    obtain ⟨g, hg⟩ := M.alphaPlus.map_surjective (ξ ≫ η n)
    have h1 := RetractGenerator.genHom_apply ih (X := M.alphaPlus.obj (L.obj n)) (u n)
    have h2 : (ModuleEnd.natTrans (η n)).app m ≫ g ⊵ₗ m = (ModuleEnd.natTrans (η n)).app m :=
      congrArg (fun t => (ModuleEnd.natTrans t).app m)
        (show η n ≫ M.alphaPlus.map g = η n by rw [hg, hξ])
    have h3 : u n ≫ g ⊵ₗ m = u n :=
      ((congrArg (· ≫ g ⊵ₗ m) h1).symm.trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2))))).trans h1
    have h4 : g = 𝟙 _ := by
      apply (adj.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
      exact h3.trans (Category.comp_id _).symm
    rw [← hg, h4, CategoryTheory.Functor.map_id]
  choose ξ hξ using hη
  -- its components, between objects whose morphism spaces are exchanged with the variables
  let a (n q : M.carrier) : (ih q).obj ⊙ₗ n ⟶ L.obj n ⊙ₗ q := (ModuleEnd.natTrans (η n)).app q
  let b (n q : M.carrier) : L.obj n ⊙ₗ q ⟶ (ih q).obj ⊙ₗ n := (ModuleEnd.natTrans (ξ n)).app q
  have hba (n q : M.carrier) : b n q ≫ a n q = 𝟙 _ :=
    congrArg (fun t => (ModuleEnd.natTrans t).app q) (hξ n)
  have hfin (x y : M.carrier) : Module.Finite k (x ⟶ y) := IsLocallyFinite.finite_hom x y
  have hinj (n q z : M.carrier) : Function.Injective (Linear.leftComp k z (a n q)) := by
    intro f g h
    have h' := congrArg (b n q ≫ ·) (show a n q ≫ f = a n q ≫ g from h)
    simpa only [← Category.assoc, hba, Category.id_comp] using h'
  have hcomm (n q z : M.carrier) : Module.finrank k ((ih q).obj ⊙ₗ n ⟶ z) =
      Module.finrank k (L.obj q ⊙ₗ n ⟶ z) := by
    obtain ⟨I⟩ := nonempty_internalHom M n z
    rw [finrank_hom_internalHom I, FieldTheoryResults.Spherical.finrank_hom_comm,
      ← finrank_hom_internalHom (ih q), FieldTheoryResults.Spherical.finrank_hom_comm,
      finrank_hom_internalHom I, finrank_hom_adjunction adj]
    rfl
  have hab (n q : M.carrier) : a n q ≫ b n q = 𝟙 _ := by
    obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
      (LinearMap.finrank_le_finrank_of_injective (hinj n q _))
      ((hcomm n q _).trans_le ((LinearMap.finrank_le_finrank_of_injective (hinj q n _)).trans_eq
        (hcomm q n _))))).1 (hinj n q _) (𝟙 _)
    have hg' : a n q ≫ g = 𝟙 _ := hg
    rw [← Category.comp_id (b n q), ← hg', reassoc_of% (hba n q), hg']
  exact fun n => ⟨⟨η n, ξ n, ModuleEnd.hom_ext (hab n), hξ n⟩⟩

variable {m : M.carrier} (hm : ∀ e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, e ⊵ₗ m = 0 → e = 0)

include hm in
/-- **A full alpha-induction is an equivalence**, if morphisms of the dual category are regular and
some object is acted on faithfully by the endomorphisms of the unit object. -/
theorem isEquivalence_alphaPlus_of_full [M.alphaPlus.Full]
    (hreg : ∀ {X Y : ModuleEnd k C.carrier M.carrier} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) :
    M.alphaPlus.IsEquivalence := by
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  obtain ⟨_⟩ := C.rigid
  have ih (q : M.carrier) : InternalHom C.carrier m q := (nonempty_internalHom M m q).some
  obtain ⟨u', hu⟩ := exists_retraction_unit M hm ih
  have : M.alphaPlus.Faithful := ⟨fun {x y f g} h => DoubleCentralizer.hom_ext ih hu fun n =>
    congrArg (fun t => (ModuleEnd.natTrans t).app n) h⟩
  obtain ⟨L, adj, hL⟩ := exists_iso_genEnd hreg ih
  -- the unit object is a retract of `L m`
  let r : L.obj m ⟶ 𝟙_ C.carrier := (adj.homEquiv m _).symm (λₗ m).inv
  obtain ⟨s, hs⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k r
  have hsr : s ≫ r = 𝟙 _ := by
    refine (sub_eq_zero.1 (hm (𝟙 _ - s ≫ r) ?_)).symm
    have h0 : r ≫ (𝟙 _ - s ≫ r) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, hs, sub_self]
    let u : m ⟶ L.obj m ⊙ₗ m := adj.unit.app m
    have h1 : u ≫ r ⊵ₗ m = (λₗ m).inv :=
      (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    rw [← cancel_epi (λₗ[C.carrier] m).inv, ← h1, comp_zero, Category.assoc,
      ← comp_actionHomLeft, h0, ActionLinear.zero_actionHomLeft k, comp_zero]
  have : IsIdempotentComplete C.carrier :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have : M.alphaPlus.EssSurj := MoritaCentre.essSurj_of_retract _ fun F => by
    obtain ⟨e⟩ := hL m
    obtain ⟨e'⟩ := hL (F.toFunctor.obj m)
    let t : F ⊗ M.alphaPlus.obj (L.obj m) ≅ M.alphaPlus.obj (L.obj (F.toFunctor.obj m)) :=
      whiskerLeftIso F e.symm ≪≫ DoubleCentralizer.genCompIso k ih F m ≪≫ e'
    refine ⟨_, (ρ_ F).inv ≫ F ◁ (Functor.LaxMonoidal.ε M.alphaPlus ≫ M.alphaPlus.map s) ≫ t.hom,
      t.inv ≫ F ◁ (M.alphaPlus.map r ≫ Functor.OplaxMonoidal.η M.alphaPlus) ≫ (ρ_ F).hom, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, hsr]
    simp
  exact {}

include hm in
/-- **`α₊` is full once every module endofunctor is in the image of `α₋`**, by the double
centralizer theorem. -/
theorem full_alphaPlus_of_essSurj [M.alphaMinus.EssSurj] : M.alphaPlus.Full := ⟨fun {x y} ζ => by
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  obtain ⟨_⟩ := C.rigid
  have ih (q : M.carrier) : InternalHom C.carrier m q := (nonempty_internalHom M m q).some
  obtain ⟨u', hu⟩ := exists_retraction_unit M hm ih
  let η (n : M.carrier) : x ⊙ₗ n ⟶ y ⊙ₗ n := (ModuleEnd.natTrans ζ).app n
  have hη {n n' : M.carrier} (f : n ⟶ n') : x ⊴ₗ f ≫ η n' = η n ≫ y ⊴ₗ f :=
    (ModuleEnd.natTrans ζ).naturality f
  let b (z c : C.carrier) (n : M.carrier) : c ⊙ₗ z ⊙ₗ n ≅ z ⊙ₗ c ⊙ₗ n :=
    (αₗ c z n).symm ≪≫ (actionRight C.carrier n).mapIso (β_ z c).symm ≪≫ αₗ z c n
  have hz (z : C.carrier) (n : M.carrier) :
      z ⊴ₗ η n ≫ (b z y n).inv = (b z x n).inv ≫ η (z ⊙ₗ n) :=
    (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 (ζ.2 z n)))
  obtain ⟨φ, hφ⟩ := DoubleCentralizer.exists_eq_actionHomLeft (k := k) ih hu η hη fun H n => by
    let z := M.alphaMinus.objPreimage H
    let e : M.alphaMinus.obj z ≅ H := M.alphaMinus.objObjPreimageIso H
    let e' (n : M.carrier) : z ⊙ₗ n ≅ H.toFunctor.obj n :=
      { hom := (ModuleEnd.natTrans e.hom).app n
        inv := (ModuleEnd.natTrans e.inv).app n
        hom_inv_id := congrArg (fun t => (ModuleEnd.natTrans t).app n) e.hom_inv_id
        inv_hom_id := congrArg (fun t => (ModuleEnd.natTrans t).app n) e.inv_hom_id }
    have h1 : z ⊴ₗ η n ≫ (e' (y ⊙ₗ n)).hom = (e' (x ⊙ₗ n)).hom ≫ H.toFunctor.map (η n) :=
      (ModuleEnd.natTrans e.hom).naturality (η n)
    have h2 (c : C.carrier) : (b z c n).inv ≫ c ⊴ₗ (e' n).hom =
        (e' (c ⊙ₗ n)).hom ≫ δₗ H.toFunctor c n :=
      (congrArg (· ≫ c ⊴ₗ (e' n).hom) (Category.assoc _ _ _)).trans (e.hom.2 c n)
    refine (Iso.cancel_iso_hom_left (e' (x ⊙ₗ n)) _ _).1 ?_
    rw [← reassoc_of% h1, ← h2, reassoc_of% hz, ← reassoc_of% h2, hη]
  exact ⟨φ, ModuleEnd.hom_ext hφ⟩⟩

/-- **`α₊` of a left factor of `C` is an equivalence.** -/
theorem isEquivalence_alphaPlus_of_product_self {N : SemisimpleModuleCat k C}
    (c : Product M N (self C)) : M.alphaPlus.IsEquivalence := by
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  obtain ⟨⟨m, hm⟩, -⟩ := exists_faithful c.1
  obtain ⟨R⟩ := nonempty_retractGenerator c.1
  have hreg {X Y : ModuleEnd k C.carrier M.carrier} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f :=
    R.exists_regular_moduleEnd (SemisimpleAbelian.exists_regular_of_isSemisimple k) f
  have h : @Functor.Full _ _ _ _ (@alphaPlus k _ C M (reverseBraiding C.carrier)) :=
    full_alphaMinus_of_product_self c
  have : M.alphaMinus.IsEquivalence :=
    @isEquivalence_alphaPlus_of_full k _ C (reverseBraiding C.carrier) _ M m hm h hreg
  have := full_alphaPlus_of_essSurj hm
  exact isEquivalence_alphaPlus_of_full hm hreg

end FurtherTheory.PicardClosure

end
