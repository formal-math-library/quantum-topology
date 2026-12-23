/-
Families of free bimodule categories over `Vec_G` commuting with every change of group.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.FusionFieldTheory.Dualizable.RegularInvertible
import Canon.Lemmas.FusionFieldTheory.Pivotal.ClassPreserving
import Canon.Lemmas.FusionFieldTheory.Pivotal.TwistedRegular
import Canon.Lemmas.Grothendieck.VecGGroupRing
import Canon.Lemmas.TensorCat.ModuleEndEquivalence
import Canon.Lemmas.TensorCat.VecG.Grading

/-!
# Natural families of free bimodule categories are regular

For every finite group `H` let `Z H` be a bimodule category over `Vec_H`, free of rank one on
each side, and let the graph of every change of group intertwine these bimodule categories. Then
every `Z G` is the regular bimodule category: the endomorphisms of the groups are inner because
they are natural, and the graph of `G → 1` removes the remaining twist.

* `FusionFieldTheory.exists_natIso_id_of_subsingleton`: autoequivalences of `Vec`.
* `FusionFieldTheory.nonempty_equivalence_regular_of_natural`: the statement.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat BimoduleCategory
open FusionFieldTheory.Dualizable
open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type} [Field k] {H K : Type} [Group H] [Finite H] [Group K] [Finite K]

/-- Over the trivial group every object is a sum of copies of the line. -/
theorem exists_sum_line [Subsingleton K] (X : (gradedVect k K).carrier) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → (X ⟶ line k (1 : K)))
      (q : ι → (line k (1 : K) ⟶ X)), ∑ i, p i ≫ q i = 𝟙 X :=
  ⟨X.ι, inferInstance,
    fun i => VecG.proj X i ≫ eqToHom (congrArg (line k) (Subsingleton.elim (X.deg i) 1)),
    fun i => eqToHom (congrArg (line k) (Subsingleton.elim 1 (X.deg i))) ≫ VecG.incl X i, by
      have key : ∀ {a b : (gradedVect k K).carrier} (f : X ⟶ a) (w : a = b) (w' : b = a)
          (g : a ⟶ X), (f ≫ eqToHom w) ≫ eqToHom w' ≫ g = f ≫ g := by
        intro a b f w w' g
        subst w
        simp
      exact Eq.trans (Finset.sum_congr rfl fun i _ => key _ _ _ _) (VecG.proj_incl_total X)⟩

/-- A linear autoequivalence of `Vec` is isomorphic to the identity. -/
theorem exists_natIso_id_of_subsingleton [Subsingleton K]
    (T : (gradedVect k K).carrier ⥤ (gradedVect k K).carrier) [T.Additive] [T.Linear k]
    [T.IsEquivalence] : Nonempty (T ≅ 𝟭 (gradedVect k K).carrier) := by
  let o := line k (1 : K)
  have : Simple o := VecG.single_simple 1
  obtain ⟨j, hj⟩ := @VecG.exists_iso_single_of_simple k _ K _ _ (T.obj o) (simple_obj T o)
  let e : T.obj o ≅ o :=
    (asIso (VecG.incl (T.obj o) j)).symm ≪≫
      eqToIso (congrArg (line k) (Subsingleton.elim _ _))
  -- the scalars of the line commute with the identification
  have hcomm : ∀ a : o ⟶ o, T.map a ≫ e.hom = e.hom ≫ a := fun a => by
    obtain ⟨t, rfl⟩ : ∃ t : k, t • 𝟙 o = a := ⟨_, (VecG.single_hom_eq_smul_id a).symm⟩
    rw [T.map_smul, T.map_id, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Category.comp_id]
  choose ι hι p q hpq using exists_sum_line (k := k) (K := K)
  let θ : ∀ X, T.obj X ⟶ X := fun X => ∑ i, T.map (p X i) ≫ e.hom ≫ q X i
  let θ' : ∀ X, X ⟶ T.obj X := fun X => ∑ i, p X i ≫ e.inv ≫ T.map (q X i)
  have hθ : ∀ {X Y} (f : X ⟶ Y), T.map f ≫ θ Y = θ X ≫ f := fun {X Y} f => by
    calc T.map f ≫ θ Y = ∑ j, T.map (𝟙 X ≫ f ≫ p Y j) ≫ e.hom ≫ q Y j := by
          simp [θ, Preadditive.comp_sum]
      _ = ∑ j, ∑ i, T.map (p X i) ≫ e.hom ≫ (q X i ≫ f ≫ p Y j) ≫ q Y j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hpq X, Preadditive.sum_comp, T.map_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Category.assoc, T.map_comp, Category.assoc,
            reassoc_of% (hcomm (q X i ≫ f ≫ p Y j))]
          simp only [Category.assoc]
      _ = θ X ≫ f := by
          rw [Finset.sum_comm]
          simp only [θ, Preadditive.sum_comp, Category.assoc, ← Preadditive.comp_sum]
          simp only [hpq, Category.comp_id]
  have h : θ o = e.hom := by
    calc θ o = ∑ i, e.hom ≫ p o i ≫ q o i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← reassoc_of% (hcomm (p o i))]
      _ = e.hom := by rw [← Preadditive.comp_sum, hpq, Category.comp_id]
  have hleft : ∀ X, θ' X ≫ θ X = 𝟙 X := fun X => by
    rw [← hpq X]
    simp only [θ', Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hθ (q X i), h, Iso.inv_hom_id_assoc]
  have hright : ∀ X, θ X ≫ θ' X = 𝟙 (T.obj X) := fun X => by
    rw [← T.map_id, ← hpq X, T.map_sum]
    simp only [θ', Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← reassoc_of% (hθ (p X i)), h, Iso.hom_inv_id_assoc, T.map_comp]
  have hiso : ∀ X, IsIso (θ X) := fun X => ⟨θ' X, hright X, hleft X⟩
  exact ⟨NatIso.ofComponents (fun X => @asIso _ _ _ _ (θ X) (hiso X)) fun f => hθ f⟩

/-- A bimodule category over `Vec_H` that is free on both sides moves lines past a generator by
an injective endomorphism of the group. -/
theorem exists_injective_hom_of_free {Z : FinBimodCat k (gradedVect k H) (gradedVect k H)}
    (hR : ∃ z : Z.carrier,
      (MonoidalRightAction.actionLeft (gradedVect k H).carrier z).IsEquivalence)
    (hL : ∃ z : Z.carrier,
      (MonoidalLeftAction.actionRight (gradedVect k H).carrier z).IsEquivalence) :
    ∃ (m : Z.carrier) (φ : H →* H),
      (MonoidalRightAction.actionLeft (gradedVect k H).carrier m).IsEquivalence ∧
      (MonoidalLeftAction.actionRight (gradedVect k H).carrier m).IsEquivalence ∧
      Function.Injective φ ∧ ∀ h, Nonempty (line k h ⊙ₗ m ≅ m ⊙ᵣ line k (φ h)) := by
  obtain ⟨g, hg⟩ := hR
  obtain ⟨m, hm⟩ := hL
  have : IsSemisimple (gradedVect k H).carrier := VecG.isSemisimple k _
  have hm' := isEquivalence_actionLeft_of_free g m
  obtain ⟨φ, hφ⟩ := exists_monoidHom_of_free m
  refine ⟨m, φ, hm', hm, fun a b hab => ?_, hφ⟩
  obtain ⟨ea⟩ := hφ a
  obtain ⟨eb⟩ := hφ b
  exact VecG.single_iso_iff.1 ⟨(MonoidalLeftAction.actionRight (gradedVect k H).carrier
    m).preimageIso (ea ≪≫ eqToIso (congrArg (fun t => m ⊙ᵣ line k t) hab) ≪≫ eb.symm)⟩

/-- If for every finite group `H` the bimodule category `Z H` over `Vec_H` is free of rank one on
both sides, and the graph of every change of group intertwines them, each `Z G` is the regular
bimodule category. -/
theorem nonempty_equivalence_regular_of_natural
    (Z : ∀ (H : Type) [Group H] [Finite H], FinBimodCat k (gradedVect k H) (gradedVect k H))
    (hR : ∀ (H : Type) [Group H] [Finite H], ∃ z : (Z H).carrier,
      (MonoidalRightAction.actionLeft (gradedVect k H).carrier z).IsEquivalence)
    (hL : ∀ (H : Type) [Group H] [Finite H], ∃ z : (Z H).carrier,
      (MonoidalLeftAction.actionRight (gradedVect k H).carrier z).IsEquivalence)
    (hnat : ∀ {H K : Type} [Group H] [Finite H] [Group K] [Finite K] (f : H →* K),
      ∃ P P' : FinBimodCat k (gradedVect k H) (gradedVect k K),
        Nonempty (Composite (homGraph f) (Z K) P) ∧ Nonempty (Composite (Z H) (homGraph f) P') ∧
          Nonempty (Bicategory.Equivalence P P'))
    (G : Type) [Group G] [Finite G] :
    Nonempty (Bicategory.Equivalence (regular (gradedVect k G)) (Z G)) := by
  choose m φ hmR hmL hinj hφ using fun (H : Type) [Group H] [Finite H] =>
    exists_injective_hom_of_free (hR H) (hL H)
  obtain ⟨g, hg⟩ := exists_conj_eq_of_natural φ hinj (fun {H K} _ _ _ _ f => by
    obtain ⟨P, P', ⟨c⟩, ⟨c'⟩, ⟨E⟩⟩ := hnat f
    have := hmR H
    have := hmR K
    exact exists_conj_of_composite c c' E (m H) (m K) (hφ H) (hφ K)) G
  -- a generator that commutes with every line
  let n := m G ⊙ᵣ line k g
  have := hmR G
  have hn : (MonoidalRightAction.actionLeft (gradedVect k G).carrier n).IsEquivalence := by
    have : (tensorLeft (line k g)).IsEquivalence := isEquivalence_tensorLeft_of_tensorIso
      (VecG.singleTensorIso g g⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]; rfl))
      (VecG.singleTensorIso g⁻¹ g ≪≫ eqToIso (by rw [inv_mul_cancel]; rfl))
    exact Functor.isEquivalence_of_iso
      (F := tensorLeft (line k g) ⋙ MonoidalRightAction.actionLeft (gradedVect k G).carrier (m G))
      (NatIso.ofComponents (fun x => αᵣ (m G) (line k g) x) fun {x y} t => by
        change m G ⊴ᵣ (line k g ◁ t) ≫ (αᵣ (m G) (line k g) y).hom =
          (αᵣ (m G) (line k g) x).hom ≫ (m G ⊙ᵣ line k g) ⊴ᵣ t
        simp)
  have hclass : ∀ h, Nonempty (n ⊙ᵣ line k h ≅ line k h ⊙ₗ n) := fun h => by
    obtain ⟨e⟩ := hφ G h
    exact ⟨(αᵣ (m G) (line k g) (line k h)).symm ≪≫
      (MonoidalRightAction.actionLeft (gradedVect k G).carrier (m G)).mapIso
        (lineMulIso g h ≪≫ eqToIso (congrArg (line k) (by rw [hg, inv_mul_cancel_right])) ≪≫
          (lineMulIso (φ G h) g).symm) ≪≫
      αᵣ (m G) (line k (φ G h)) (line k g) ≪≫
      (MonoidalRightAction.actionRight (Z G).carrier (line k g)).mapIso e.symm ≪≫
      middleAssocIso (line k h) (m G) (line k g)⟩
  -- the graph of `G → 1` as a left module category fixed by `Z G`
  obtain ⟨P, P', ⟨c⟩, ⟨c'⟩, ⟨E⟩⟩ := hnat (1 : G →* PUnit.{1})
  let one := graphUnit (k := k) (1 : G →* PUnit.{1})
  have := hmL PUnit.{1}
  let B := c.functor.functor.flip.obj (m PUnit.{1})
  have : B.IsEquivalence := isEquivalence_flip_obj_of_free c.isRelativeDeligneProduct
    (homGraph (k := k) (1 : G →* PUnit.{1})).isFiniteAbelian.abelian
    (homGraph (k := k) (1 : G →* PUnit.{1})).rightAction_bilinear
    (Z PUnit.{1}).leftAction_bilinear (m PUnit.{1})
  have : E.hom.toFunctor.IsEquivalence := isEquivalence_of_equivalence E
  let W := B ⋙ E.hom.toFunctor
  let _ : W.LeftLinear (gradedVect k G).carrier := compModuleStructure B E.hom.toFunctor
  let e := W.asEquivalence
  let _ : e.functor.LeftLinear (gradedVect k G).carrier := ‹W.LeftLinear _›
  let _ : e.inverse.LeftLinear (gradedVect k G).carrier := inverseLeftLinear e
  have hW : IsRightExactLinear k e.inverse := IsRightExactLinear.inverse e
    (IsRightExactLinear.comp (c.functor.isRightExactBilinear.2 (m PUnit.{1}))
      E.hom.isRightExactLinear)
  have := hW.1
  have := hW.2.1
  have : (c'.functor.functor.obj n).IsEquivalence :=
    isEquivalence_obj_of_free c'.isRelativeDeligneProduct
      (homGraph (k := k) (1 : G →* PUnit.{1})).isFiniteAbelian.abelian
      (Z G).rightAction_bilinear
      (homGraph (k := k) (1 : G →* PUnit.{1})).leftAction_bilinear n
  have hT := IsRightExactLinear.comp (c'.functor.isRightExactBilinear.1 n) hW
  have hTe : (c'.functor.functor.obj n ⋙ e.inverse).IsEquivalence := inferInstance
  obtain ⟨θ⟩ := @exists_natIso_id_of_subsingleton k _ PUnit.{1} _ _ _
    (c'.functor.functor.obj n ⋙ e.inverse) hT.1 hT.2.1 hTe
  -- faithfulness at the unit
  have : (c'.functor.functor.flip.obj one ⋙ e.inverse).Faithful := by
    let R := MonoidalRightAction.actionLeft (gradedVect k G).carrier n
    have : (MonoidalLeftAction.actionRight (gradedVect k G).carrier one).Faithful :=
      have : (changeOfGroup (k := k) (1 : G →* PUnit.{1})).Faithful :=
        (isTensorFunctor_pushforward (untwistedHom (k := k) (1 : G →* PUnit.{1}))).2.2.1
      Functor.Faithful.of_iso (F := changeOfGroup (1 : G →* PUnit.{1}))
        (NatIso.ofComponents (fun x => (ρ_ ((changeOfGroup _).obj x)).symm) fun f =>
          (rightUnitor_inv_naturality _))
    have : (R ⋙ c'.functor.functor.flip.obj one ⋙ e.inverse).Faithful :=
      Functor.Faithful.of_iso ((Functor.rightUnitor _).symm ≪≫ (Functor.isoWhiskerLeft
        (MonoidalLeftAction.actionRight (gradedVect k G).carrier one)
        θ).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (balancingNatIso c'.functor n one).symm e.inverse ≪≫
        Functor.associator _ _ _)
    have : (R.asEquivalence.functor ⋙ c'.functor.functor.flip.obj one ⋙ e.inverse).Faithful :=
      ‹(R ⋙ c'.functor.functor.flip.obj one ⋙ e.inverse).Faithful›
    exact Functor.Faithful.of_iso (Equivalence.invFunIdAssoc R.asEquivalence
      (c'.functor.functor.flip.obj one ⋙ e.inverse))
  -- the generator `one` and the scalars
  have hgen : ∀ X : (homGraph (k := k) (1 : G →* PUnit.{1})).carrier,
      ∃ (ι : Type) (_ : Fintype ι) (p : ι → (X ⟶ one)) (q : ι → (one ⟶ X)),
        ∑ i, p i ≫ q i = 𝟙 X := fun X => by
    obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := k)
      (ω := (1 : groupCohomology.mulCocycles₃ PUnit.{1} kˣ))
    obtain ⟨ι, hι, p, q, hpq⟩ := exists_sum_line (k := k) (K := PUnit.{1}) X
    refine ⟨ι, hι, fun i => p i ≫ u.inv, fun i => u.hom ≫ q i,
      Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hpq⟩
    exact (Category.assoc (p i) u.inv _).trans (congrArg _ (u.inv_hom_id_assoc (q i)))
  have hscalar : ∀ {A A' : (homGraph (k := k) (1 : G →* PUnit.{1})).carrier} (j : A ≅ A')
      (t : k) (f : A ⟶ A), j.inv ≫ f ≫ j.hom = t • 𝟙 A' → t • 𝟙 A = f := fun j t f h => by
    rw [← cancel_epi j.inv, ← cancel_mono j.hom, Category.assoc, Category.assoc, h]
    simp
  refine nonempty_equivalence_regular_of_fibreExchange c' e.inverse n θ one (fun x => ?_) hn
  refine exists_isFibreExchange c' e.inverse n θ one hgen (fun i : x.ι => line k (x.deg i))
    (fun i => VecG.proj x i) (fun i => VecG.incl x i) (VecG.proj_incl_total x)
    (fun i => hclass _) fun i f => ?_
  let j : line k (x.deg i) ⊙ₗ one ≅ line k ((1 : G →* PUnit.{1}) (x.deg i)) :=
    ρ_ (line k ((1 : G →* PUnit.{1}) (x.deg i)))
  exact ⟨_, hscalar j _ f ((VecG.singleEndEquiv _).symm_apply_apply (j.inv ≫ f ≫ j.hom)).symm⟩

end FusionFieldTheory
