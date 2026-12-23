/-
A unit that is universal for 2-morphisms, without zigzags: semisimplicity and a genuine adjoint.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Dual.VectAction
import Canon.Lemmas.TensorCat.Dual.VectBimodule
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Universal units of finite bimodule categories

Let `L` be a bimodule category from `Vect` to `E`, `M` one from `E` to `Vect`, `GF` their
composite and `ω` an object of `GF`. If `L` were left adjoint to `M` with unit `k ↦ ω`, every
object of a composite `N ⊠ M` would be the image of `ω` under `f ⊠ M` for a bimodule functor
`f : L ⟶ N`, and every object of a composite `L ⊠ K` its image under `L ⊠ g` for some
`g : M ⟶ K`. These two properties mention no associativity equivalence and no zigzag, so they
can be read in any presentation of the 3-category of finite tensor categories.

When `ω` is projective they already make `M` and `L` semisimple, and then `M` has a left
adjoint in the bicategory of bimodule categories whose unit takes `k` to a projective object.

The properties are `FusionFieldTheory.IsUniversalRight` and `FusionFieldTheory.IsUniversalLeft`.

* `FusionFieldTheory.isSemisimple_right`, `FusionFieldTheory.isSemisimple_left`: semisimplicity.
* `FusionFieldTheory.exists_adjunction_projective_unit`: the adjunction with projective unit.
-/

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k] {E : FinTensorCat.{w, w, w + 1} k}
  {L : FinBimodCat k (FinTensorCat.vect k) E} {M : FinBimodCat k E (FinTensorCat.vect k)}
  {GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}

/-- An isomorphism of the balanced functors obtained from a functor gives, at each pair of
objects, an isomorphism of the values. -/
theorem exists_rightExactLinear_iso {C P T : Type (w + 1)} [Category.{w} C] [MonoidalCategory C]
    [Category.{w} P] [Preadditive P] [Linear k P] [Category.{w} T] [Preadditive T] [Linear k T]
    {U V : Type (w + 1)} [Category.{w} U] [Preadditive U] [Linear k U] [MonoidalRightAction C U]
    [Category.{w} V] [Preadditive V] [Linear k V] [MonoidalLeftAction C V]
    {B : BalancedFunctor k C U V P} (hB : IsRelativeDeligneProduct k B)
    (hT : ∃ a : Abelian T, a.toPreadditive = ‹Preadditive T›) (F : BalancedFunctor k C U V T) :
    ∃ G : P ⥤ T, ∀ (u : U) (v : V),
      Nonempty (G.obj ((B.functor.obj u).obj v) ≅ (F.functor.obj u).obj v) := by
  obtain ⟨a, ha⟩ := hT
  subst ha
  have := hB.isEquivalence T
  let e := (B.postcompFunctor T).objObjPreimageIso F
  refine ⟨((B.postcompFunctor T).objPreimage F).obj, fun u v => ⟨?_⟩⟩
  exact
    { hom := (e.hom.natTrans.app u).app v
      inv := (e.inv.natTrans.app u).app v
      hom_inv_id := congrArg (fun t => (t.natTrans.app u).app v) e.hom_inv_id
      inv_hom_id := congrArg (fun t => (t.natTrans.app u).app v) e.inv_hom_id }

set_option backward.isDefEq.respectTransparency false in
/-- When a projective object of the composite is universal on the right, every object of the
second factor is projective. -/
theorem projective_right {c : Composite L M GF} {ω : GF.carrier} (hω : Projective ω)
    (h : IsUniversalRight c ω) (g : M.carrier) : Projective g := by
  obtain ⟨Q, ⟨d⟩⟩ := exists_composite (vectRegular E) M
  obtain ⟨Ψ, hΨ⟩ := exists_rightExactLinear_iso d.isRelativeDeligneProduct
    M.isFiniteAbelian.abelian
    (BalancedFunctor.ofLeftAction k E.carrier M.carrier M.leftAction_bilinear)
  obtain ⟨f, H, ⟨e, -⟩, ⟨i⟩⟩ := h _ Q d ((d.functor.functor.obj (𝟙_ E.carrier)).obj g)
  obtain ⟨l, p, π, hp, hπ⟩ := c.exists_epi_projective ω
  let s := Projective.factorThru (𝟙 ω) π
  have hs : s ≫ π = 𝟙 ω := Projective.factorThru_comp _ _
  obtain ⟨i₁⟩ := hΨ (𝟙_ E.carrier) g
  obtain ⟨i₂⟩ := hΨ (f.toFunctor.obj l) p
  obtain ⟨hE⟩ := E.rigid
  let x : E.carrier := f.toFunctor.obj l
  have hx : Projective (x ⊙ₗ p) := Ostrik.projective_actionObj x
  let F : GF.carrier ⥤ M.carrier := H.toFunctor ⋙ Ψ
  let j₁ : F.obj ω ≅ g := Ψ.mapIso i ≪≫ i₁ ≪≫ λₗ g
  let j₂ : F.obj ((c.functor.functor.obj l).obj p) ≅ x ⊙ₗ p :=
    Ψ.mapIso (e l p) ≪≫ i₂
  exact Retract.projective
    { i := j₁.inv ≫ F.map s ≫ j₂.hom
      r := j₂.inv ≫ F.map π ≫ j₁.hom
      retract := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← F.map_comp_assoc, hs, F.map_id, Category.id_comp, Iso.inv_hom_id] }

set_option backward.isDefEq.respectTransparency false in
/-- When a projective object of the composite is universal on the left, every object of the
first factor is projective. -/
theorem projective_left {c : Composite L M GF} {ω : GF.carrier} (hω : Projective ω)
    (h : IsUniversalLeft c ω) (g : L.carrier) : Projective g := by
  obtain ⟨Q, ⟨d⟩⟩ := exists_composite L (regularVect E)
  obtain ⟨Ψ, hΨ⟩ := exists_rightExactLinear_iso d.isRelativeDeligneProduct
    L.isFiniteAbelian.abelian
    (BalancedFunctor.ofRightAction k E.carrier L.carrier L.rightAction_bilinear)
  obtain ⟨f, H, ⟨e, -⟩, ⟨i⟩⟩ := h _ Q d ((d.functor.functor.obj g).obj (𝟙_ E.carrier))
  obtain ⟨p, m, π, hp, hπ⟩ := c.exists_epi_projective_left ω
  let s := Projective.factorThru (𝟙 ω) π
  have hs : s ≫ π = 𝟙 ω := Projective.factorThru_comp _ _
  obtain ⟨i₁⟩ := hΨ g (𝟙_ E.carrier)
  obtain ⟨i₂⟩ := hΨ p (f.toFunctor.obj m)
  obtain ⟨hE⟩ := E.rigid
  let x : E.carrier := f.toFunctor.obj m
  have hx : Projective (p ⊙ᵣ x) := projective_rightActionObj p x
  let F : GF.carrier ⥤ L.carrier := H.toFunctor ⋙ Ψ
  let j₁ : F.obj ω ≅ g := Ψ.mapIso i ≪≫ i₁ ≪≫ ρᵣ g
  let j₂ : F.obj ((c.functor.functor.obj p).obj m) ≅ p ⊙ᵣ x :=
    Ψ.mapIso (e p m) ≪≫ i₂
  exact Retract.projective
    { i := j₁.inv ≫ F.map s ≫ j₂.hom
      r := j₂.inv ≫ F.map π ≫ j₁.hom
      retract := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← F.map_comp_assoc, hs, F.map_id, Category.id_comp, Iso.inv_hom_id] }

/-- When a projective object of the composite is universal on the right, the second factor is
semisimple. -/
theorem isSemisimple_right {c : Composite L M GF} {ω : GF.carrier} (hω : Projective ω)
    (h : IsUniversalRight c ω) : IsSemisimple M.carrier :=
  IsFiniteAbelian.isSemisimple_of_forall_projective k _ (projective_right hω h)

/-- When a projective object of the composite is universal on the left, the first factor is
semisimple. -/
theorem isSemisimple_left {c : Composite L M GF} {ω : GF.carrier} (hω : Projective ω)
    (h : IsUniversalLeft c ω) : IsSemisimple L.carrier :=
  IsFiniteAbelian.isSemisimple_of_forall_projective k _ (projective_left hω h)

/-- A projective object that is universal on the right gives a left adjoint of the second
factor whose unit takes the one-dimensional space to a projective object. -/
theorem exists_adjunction_projective_unit {c : Composite L M GF} {ω : GF.carrier}
    (hω : Projective ω) (h : IsUniversalRight c ω) :
    ∃ (L₀ : FinBimodCat k (FinTensorCat.vect k) E) (adj : Adjunction L₀ M),
      Projective (adj.unit.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
  have : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  have := isSemisimple_right hω h
  have hP : ∀ (P : E.carrier) (m : M.carrier), Projective P → Projective (P ⊙ₗ m) :=
    fun P m _ => projective_right hω h _
  have : M.HasExactInternalHom := ⟨M.isRightExactBilinear_ihomFunctor_of_projective hP⟩
  obtain ⟨adj⟩ := M.dualOpDualPairing.nonempty_adjunction
  have : IsSemisimple M.dualOp.carrier := M.isSemisimple_dualOp
  obtain ⟨f, H, ⟨e, he⟩, ⟨i⟩⟩ :=
    h _ adj.GF adj.compGF (adj.unit.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier))
  obtain ⟨f', ⟨af⟩⟩ := exists_rightAdjoint_of_isSemisimple f
  obtain ⟨K, e', he'⟩ := adj.compGF.isRelativeDeligneProduct.exists_isInducedFunctor
    GF.isFiniteAbelian.abelian adj.compGF.isBimoduleBalanced c.isBimoduleBalanced
    (fun a => adj.GF.leftAction_bilinear.1 a) (fun x => adj.GF.rightAction_bilinear.1 x)
    (fun a => GF.leftAction_bilinear.1 a) (fun x => GF.rightAction_bilinear.1 x) f' (𝟙 M)
  obtain ⟨aH⟩ := Composite.IsInducedIso.nonempty_adjunction (K := K) he he' af
    (Bicategory.Adjunction.id M)
  exact ⟨_, adj, Projective.of_iso i (projective_obj_of_adjunction aH hω)⟩

end FusionFieldTheory
