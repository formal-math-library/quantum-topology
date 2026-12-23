/-
Free bimodule categories over graded vector spaces that commute with changes of group.
-/
import Canon.FusionFieldTheory.GradedVect
import Canon.Lemmas.FusionFieldTheory.Boundary.Graph
import Canon.Lemmas.FusionFieldTheory.Cocycle.Functor
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeComposite
import Canon.Lemmas.FusionFieldTheory.Pivotal.FibreExchange
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.VecG.RegularCentral
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Bimodule categories over `Vec_G` commuting with change of group

A bimodule category over `Vec_H` that is free on the right on an object `m` moves the lines past
`m` by an endomorphism of `H`. Two of them that are intertwined by the graph of `Vec_H ⥤ Vec_K`,
for a group homomorphism `f`, have endomorphisms intertwined by `f` up to a conjugation.

* `FusionFieldTheory.homGraph`: the graph of a group homomorphism.
* `FusionFieldTheory.exists_monoidHom_of_free`: the endomorphism of the group.
* `FusionFieldTheory.exists_conj_of_composite`: its naturality.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat BimoduleCategory
open FusionFieldTheory.Dualizable
open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type} [Field k]

/-- A group homomorphism carries the trivial cocycle to the trivial cocycle. -/
def untwistedHom {H K : Type} [Group H] [Group K] (f : H →* K) :
    VecG.CocycleHom (1 : groupCohomology.mulCocycles₃ H kˣ)
      (1 : groupCohomology.mulCocycles₃ K kˣ) :=
  ⟨f, fun _ _ _ => rfl⟩

variable {H K : Type} [Group H] [Finite H] [Group K] [Finite K]

/-- The change of group of a homomorphism, between the finite tensor categories. -/
noncomputable def changeOfGroup (f : H →* K) :
    (gradedVect k H).carrier ⥤ (gradedVect k K).carrier :=
  VecG.pushforward (untwistedHom (k := k) f)

/-- A change of group is monoidal. -/
noncomputable instance changeOfGroup_monoidal (f : H →* K) :
    (changeOfGroup (k := k) f).Monoidal :=
  VecG.pushforward_monoidal (untwistedHom (k := k) f)

/-- A change of group is right exact and linear. -/
theorem isRightExactLinear_changeOfGroup (f : H →* K) :
    IsRightExactLinear k (changeOfGroup (k := k) f) :=
  have h := isTensorFunctor_pushforward (untwistedHom (k := k) f)
  ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- The graph of a change of group, as a bimodule category from `Vec_H` to `Vec_K`. -/
noncomputable abbrev homGraph (f : H →* K) :
    FinBimodCat k (gradedVect k H) (gradedVect k K) :=
  graphBimod (changeOfGroup f) (isRightExactLinear_changeOfGroup f)

/-- The line of degree `h`. -/
noncomputable abbrev line (k : Type) [Field k] {H : Type} [Group H] [Finite H] (h : H) :
    (gradedVect k H).carrier :=
  VecG.single k (1 : groupCohomology.mulCocycles₃ H kˣ) h

/-- The unit object in the graph of a change of group. -/
noncomputable def graphUnit (f : H →* K) : (homGraph (k := k) f).carrier :=
  show (gradedVect k K).carrier from 𝟙_ (gradedVect k K).carrier

/-- The graph is free of rank one on the right on the unit object. -/
instance isEquivalence_actionLeft_graphUnit (f : H →* K) :
    (MonoidalRightAction.actionLeft (gradedVect k K).carrier
      (graphUnit (k := k) f)).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (leftUnitorNatIso (gradedVect k K).carrier).symm
    (Functor.isEquivalence_refl (C := (gradedVect k K).carrier))

/-- A line of `H` acts on the unit of the graph as its image acts from the right. -/
noncomputable def graphLineIso (f : H →* K) (h : H) :
    line k h ⊙ₗ graphUnit (k := k) f ≅ graphUnit (k := k) f ⊙ᵣ line k (f h) :=
  (ρ_ (line k (f h))) ≪≫ (λ_ (line k (f h))).symm

/-- A line of `K` acts on the regular generator as it acts from the right. -/
noncomputable def lineMulIso (x y : K) : line k x ⊗ line k y ≅ line k (x * y) :=
  VecG.singleMul k x y

section Free

variable {A : FinTensorCat.{0, 0, 1} k} {M : FinBimodCat k A (gradedVect k K)} {m : M.carrier}

/-- Two lines give the same object of a free generator only if they are the same. -/
theorem eq_of_actionLeft_iso [(MonoidalRightAction.actionLeft (gradedVect k K).carrier
      m).IsEquivalence] {a b : K} (i : m ⊙ᵣ line k a ≅ m ⊙ᵣ line k b) : a = b :=
  VecG.single_iso_iff.1
    ⟨(MonoidalRightAction.actionLeft (gradedVect k K).carrier m).preimageIso i⟩

/-- An object that is free on the right is a line acting on any other free generator. -/
theorem exists_iso_line_of_free [(MonoidalRightAction.actionLeft (gradedVect k K).carrier
      m).IsEquivalence] (z : M.carrier)
    [(MonoidalRightAction.actionLeft (gradedVect k K).carrier z).IsEquivalence] :
    ∃ a : K, Nonempty (z ≅ m ⊙ᵣ line k a) := by
  let R := MonoidalRightAction.actionLeft (gradedVect k K).carrier m
  let x := R.objPreimage z
  let i : m ⊙ᵣ x ≅ z := R.objObjPreimageIso z
  have e : MonoidalRightAction.actionLeft (gradedVect k K).carrier (m ⊙ᵣ x) ≅
      tensorLeft x ⋙ R :=
    NatIso.ofComponents (fun c => (αᵣ m x c).symm) fun {c c'} g => by
      change (m ⊙ᵣ x) ⊴ᵣ g ≫ (αᵣ m x c').inv = (αᵣ m x c).inv ≫ m ⊴ᵣ (x ◁ g)
      simp
  have : (tensorLeft x ⋙ R).IsEquivalence :=
    Functor.isEquivalence_of_iso (((MonoidalRightAction.curriedAction (gradedVect k K).carrier
      M.carrier).flip.mapIso i.symm) ≪≫ e)
  have : (tensorLeft x).IsEquivalence := Functor.isEquivalence_of_comp_right _ R
  obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := k)
    (ω := (1 : groupCohomology.mulCocycles₃ K kˣ))
  have : Simple (line k (1 : K)) := VecG.single_simple 1
  have hs : Simple ((tensorLeft x).obj (line k (1 : K))) := simple_obj _ _
  let p : (tensorLeft x).obj (line k (1 : K)) ≅ x := whiskerLeftIso x u.symm ≪≫ ρ_ x
  have hx : Simple x := @Simple.of_iso _ _ _ _ _ hs p.symm
  obtain ⟨j, hj⟩ := @VecG.exists_iso_single_of_simple k _ K _ _ x hx
  exact ⟨x.deg j, ⟨i.symm ≪≫
    ((MonoidalRightAction.actionLeft (gradedVect k K).carrier m).mapIso
      (asIso (VecG.incl x j)).symm)⟩⟩

/-- A generator of a free bimodule category moved by a line on the left is a free generator. -/
theorem isEquivalence_actionLeft_line {Z : FinBimodCat k (gradedVect k H) (gradedVect k K)}
    (m : Z.carrier)
    [(MonoidalRightAction.actionLeft (gradedVect k K).carrier m).IsEquivalence] (h : H) :
    (MonoidalRightAction.actionLeft (gradedVect k K).carrier (line k h ⊙ₗ m)).IsEquivalence := by
  obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := k)
    (ω := (1 : groupCohomology.mulCocycles₃ H kˣ))
  -- translation by a line is an equivalence, with inverse translation by the inverse line
  let T : H → Z.carrier ⥤ Z.carrier := fun a =>
    (MonoidalLeftAction.curriedAction (gradedVect k H).carrier Z.carrier).obj (line k a)
  have hT : ∀ a b : H, a * b = 1 → Nonempty (T b ⋙ T a ≅ 𝟭 Z.carrier) := fun a b hab =>
    ⟨NatIso.ofComponents (fun z => (αₗ (line k a) (line k b) z).symm) (fun {z z'} g => by
        change line k a ⊴ₗ (line k b ⊴ₗ g) ≫ (αₗ (line k a) (line k b) z').inv =
          (αₗ (line k a) (line k b) z).inv ≫ (line k a ⊗ line k b) ⊴ₗ g
        simp) ≪≫
      (MonoidalLeftAction.curriedAction (gradedVect k H).carrier Z.carrier).mapIso
        (lineMulIso a b ≪≫ eqToIso (congrArg (line k) hab) ≪≫ u.symm) ≪≫
      NatIso.ofComponents (fun z => λₗ z) (fun {z z'} g => by
        change 𝟙_ (gradedVect k H).carrier ⊴ₗ g ≫ (λₗ z').hom = (λₗ z).hom ≫ g
        simp)⟩
  obtain ⟨η⟩ := hT h⁻¹ h (inv_mul_cancel h)
  obtain ⟨ε⟩ := hT h h⁻¹ (mul_inv_cancel h)
  have : (T h).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (T h) (T h⁻¹) η.symm ε).isEquivalence_functor
  exact Functor.isEquivalence_of_iso
    (F := MonoidalRightAction.actionLeft (gradedVect k K).carrier m ⋙ T h)
    (NatIso.ofComponents (fun c => (middleAssocIso (line k h) m c).symm) fun {c c'} g => by
      change line k h ⊴ₗ (m ⊴ᵣ g) ≫ (middleAssocIso (line k h) m c').inv =
        (middleAssocIso (line k h) m c).inv ≫ (line k h ⊙ₗ m) ⊴ᵣ g
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      simpa using (middleAssocIso_hom_naturality (𝟙 (line k h)) (𝟙 m) g).symm)

/-- A free bimodule category over `Vec_H` moves lines past its generator by an endomorphism of
the group. -/
theorem exists_monoidHom_of_free {Z : FinBimodCat k (gradedVect k H) (gradedVect k H)}
    (m : Z.carrier)
    [(MonoidalRightAction.actionLeft (gradedVect k H).carrier m).IsEquivalence] :
    ∃ φ : H →* H, ∀ h, Nonempty (line k h ⊙ₗ m ≅ m ⊙ᵣ line k (φ h)) := by
  have hex : ∀ h, ∃ a : H, Nonempty (line k h ⊙ₗ m ≅ m ⊙ᵣ line k a) := fun h =>
    have := isEquivalence_actionLeft_line m h
    exists_iso_line_of_free (m := m) _
  choose φ hφ using hex
  refine ⟨MonoidHom.mk' φ fun a b => ?_, hφ⟩
  obtain ⟨ea⟩ := hφ a
  obtain ⟨eb⟩ := hφ b
  obtain ⟨eab⟩ := hφ (a * b)
  exact eq_of_actionLeft_iso (m := m) (eab.symm ≪≫
    ((MonoidalLeftAction.curriedAction (gradedVect k H).carrier Z.carrier).mapIso
      (lineMulIso a b).symm).app m ≪≫
    αₗ (line k a) (line k b) m ≪≫
    (MonoidalLeftAction.actionLeft Z.carrier (line k a)).mapIso eb ≪≫
    (middleAssocIso (line k a) m (line k (φ b))).symm ≪≫
    (MonoidalRightAction.actionRight Z.carrier (line k (φ b))).mapIso ea ≪≫
    (αᵣ m (line k (φ a)) (line k (φ b))).symm ≪≫
    (MonoidalRightAction.actionLeft (gradedVect k H).carrier m).mapIso (lineMulIso (φ a) (φ b)))

end Free

section Composite

variable {f : H →* K} {Q : FinBimodCat k (gradedVect k H) (gradedVect k K)}

/-- In a composite of the graph with a bimodule category over `Vec_K`, free on `m`, lines of `H`
pass the product generator by `φ ∘ f`. -/
theorem nonempty_line_iso_composite_graph {Z : FinBimodCat k (gradedVect k K) (gradedVect k K)}
    (c : Composite (homGraph f) Z Q) {m : Z.carrier} {φ : K →* K}
    (hφ : ∀ a, Nonempty (line k a ⊙ₗ m ≅ m ⊙ᵣ line k (φ a))) (h : H) :
    Nonempty (line k h ⊙ₗ (c.functor.functor.obj (graphUnit f)).obj m ≅
      (c.functor.functor.obj (graphUnit f)).obj m ⊙ᵣ line k (φ (f h))) := by
  obtain ⟨e⟩ := hφ (f h)
  exact ⟨Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj m) (line k h) (graphUnit f) ≪≫
    (c.functor.functor.flip.obj m).mapIso (graphLineIso f h) ≪≫
    c.functor.balancing (graphUnit f) (line k (f h)) m ≪≫
    (c.functor.functor.obj (graphUnit f)).mapIso e ≪≫
    (Functor.RightLinear.μᵣIso (c.functor.functor.obj (graphUnit f)) m
      (line k (φ (f h)))).symm⟩

/-- In a composite of a bimodule category over `Vec_H`, free on `m`, with the graph, lines of `H`
pass the product generator by `f ∘ φ`. -/
theorem nonempty_line_iso_composite_free {Z : FinBimodCat k (gradedVect k H) (gradedVect k H)}
    (c : Composite Z (homGraph f) Q) {m : Z.carrier} {φ : H →* H}
    (hφ : ∀ a, Nonempty (line k a ⊙ₗ m ≅ m ⊙ᵣ line k (φ a))) (h : H) :
    Nonempty (line k h ⊙ₗ (c.functor.functor.obj m).obj (graphUnit f) ≅
      (c.functor.functor.obj m).obj (graphUnit f) ⊙ᵣ line k (f (φ h))) := by
  obtain ⟨e⟩ := hφ h
  exact ⟨Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj (graphUnit f)) (line k h) m ≪≫
    (c.functor.functor.flip.obj (graphUnit f)).mapIso e ≪≫
    c.functor.balancing m (line k (φ h)) (graphUnit f) ≪≫
    (c.functor.functor.obj m).mapIso (graphLineIso f (φ h)) ≪≫
    (Functor.RightLinear.μᵣIso (c.functor.functor.obj m) (graphUnit f)
      (line k (f (φ h)))).symm⟩

/-- The product of free generators is a free generator of a composite. -/
theorem isEquivalence_actionLeft_pureTensor {A B C : FinTensorCat.{0, 0, 1} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : Composite M N P) (m : M.carrier)
    [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence] (n : N.carrier)
    [(MonoidalRightAction.actionLeft C.carrier n).IsEquivalence] :
    (MonoidalRightAction.actionLeft C.carrier
      ((c.functor.functor.obj m).obj n)).IsEquivalence := by
  have : (c.functor.functor.obj m).IsEquivalence :=
    isEquivalence_obj_of_free c.isRelativeDeligneProduct N.isFiniteAbelian.abelian
      M.rightAction_bilinear N.leftAction_bilinear m
  exact Functor.isEquivalence_of_iso (actionLeftImageIso (c.functor.functor.obj m) n).symm

/-- If the graph of `f` intertwines two free bimodule categories, `f` intertwines their
endomorphisms of the groups up to a conjugation. -/
theorem exists_conj_of_composite {ZH : FinBimodCat k (gradedVect k H) (gradedVect k H)}
    {ZK : FinBimodCat k (gradedVect k K) (gradedVect k K)}
    {P P' : FinBimodCat k (gradedVect k H) (gradedVect k K)}
    (c : Composite (homGraph f) ZK P) (c' : Composite ZH (homGraph f) P')
    (E : Bicategory.Equivalence P P') (mH : ZH.carrier)
    [(MonoidalRightAction.actionLeft (gradedVect k H).carrier mH).IsEquivalence] (mK : ZK.carrier)
    [(MonoidalRightAction.actionLeft (gradedVect k K).carrier mK).IsEquivalence]
    {φH : H →* H} (hH : ∀ a, Nonempty (line k a ⊙ₗ mH ≅ mH ⊙ᵣ line k (φH a)))
    {φK : K →* K} (hK : ∀ a, Nonempty (line k a ⊙ₗ mK ≅ mK ⊙ᵣ line k (φK a))) :
    ∃ x : K, ∀ h, f (φH h) * x = x * φK (f h) := by
  let p := (c.functor.functor.obj (graphUnit f)).obj mK
  let q := (c'.functor.functor.obj mH).obj (graphUnit f)
  let F := E.hom.toFunctor
  have : F.IsEquivalence := isEquivalence_of_equivalence E
  have := isEquivalence_actionLeft_pureTensor c (graphUnit f) mK
  have : (MonoidalRightAction.actionLeft (gradedVect k K).carrier (F.obj p)).IsEquivalence :=
    Functor.isEquivalence_of_iso (actionLeftImageIso F p).symm
  have := isEquivalence_actionLeft_pureTensor c' mH (graphUnit f)
  obtain ⟨x, ⟨i⟩⟩ := exists_iso_line_of_free (m := q) (F.obj p)
  refine ⟨x, fun h => eq_of_actionLeft_iso (m := q) ?_⟩
  let T := MonoidalLeftAction.actionLeft P'.carrier (line k h)
  let eq' := Classical.choice (nonempty_line_iso_composite_free c' hH h)
  let ep := Classical.choice (nonempty_line_iso_composite_graph c hK h)
  -- both sides are the line `h` acting on `q ⊙ᵣ x ≅ F p`
  exact (MonoidalRightAction.actionLeft (gradedVect k K).carrier q).mapIso
      (lineMulIso (f (φH h)) x).symm ≪≫ αᵣ q _ _ ≪≫
    (MonoidalRightAction.actionRight P'.carrier (line k x)).mapIso eq'.symm ≪≫
    middleAssocIso (line k h) q (line k x) ≪≫ T.mapIso i.symm ≪≫
    Functor.LeftLinear.μₗIso F (line k h) p ≪≫ F.mapIso ep ≪≫
    (Functor.RightLinear.μᵣIso F p (line k (φK (f h)))).symm ≪≫
    (MonoidalRightAction.actionRight P'.carrier (line k (φK (f h)))).mapIso i ≪≫
    (αᵣ q _ _).symm ≪≫
    (MonoidalRightAction.actionLeft (gradedVect k K).carrier q).mapIso (lineMulIso x (φK (f h)))

end Composite

end FusionFieldTheory
