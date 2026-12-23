/-
A fusion 2-category without line operators is grouplike.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CuspExchangeTwo
import Canon.Lemmas.HigherFusion.FusionTwo.DualityZero

/-!
# Fusion 2-categories without line operators

Call a fusion 2-category anisotropic if no simple 1-endomorphism `γ` of the unit other than the
identity has a nonzero 2-morphism `ev ≫ γ ⟶ ev` for a simple evaluation `ev`. Then the evaluation
`L ⊗ R ⟶ I` of every dual pair with a simple right object is an equivalence, so every simple
object is invertible for the tensor product. This applies in particular when every simple
1-endomorphism of the unit is isomorphic to the identity.

The evaluation is simple and the left object is simple, by the zigzags. If `(L, R)` and `(R, X)`
are dual pairs, the part of the evaluation of `R ⊗ X` through the summands equivalent to the unit
is, tensored with `L`, orthogonal to every summand of `L ⊗ R` killed by the evaluation of
`L ⊗ R`; the zigzag of `(R, X)` then shows that such a summand is zero.

This is the theorem of Johnson-Freyd and Yu that fusion 2-categories with no line operators are
grouplike, with an argument through the zigzags in place of theirs.

## Main results

* `HigherFusion.isEquivalence_ev_of_anisotropic`, `HigherFusion.exists_inverse_of_anisotropic`:
  in the anisotropic case evaluations at simple objects are equivalences and simple objects are
  invertible.
* `HigherFusion.isEquivalence_ev`, `HigherFusion.exists_inverse_of_simple`: the case without line
  operators.
-/

universe w w' v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B]

/-- The composite of two equivalences is an equivalence. -/
theorem isEquivalence_comp {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    (hf : IsEquivalence f) (hg : IsEquivalence g) : IsEquivalence (f ≫ g) := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  obtain ⟨g', ⟨η'⟩, ⟨ε'⟩⟩ := hg
  exact ⟨g' ≫ f',
    ⟨η ≪≫ whiskerLeftIso f ((λ_ f').symm ≪≫ whiskerRightIso η' f' ≪≫ α_ g g' f') ≪≫
      (α_ f g (g' ≫ f')).symm⟩,
    ⟨α_ g' f' (f ≫ g) ≪≫ whiskerLeftIso g' ((α_ f' f g).symm ≪≫ whiskerRightIso ε g ≪≫ λ_ g) ≪≫
      ε'⟩⟩

/-- A 1-morphism isomorphic to an equivalence is an equivalence. -/
theorem isEquivalence_of_iso {a b : B} {f f' : a ⟶ b} (e : f ≅ f') (hf : IsEquivalence f) :
    IsEquivalence f' := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨g, ⟨η ≪≫ whiskerRightIso e g⟩, ⟨whiskerLeftIso g e.symm ≪≫ ε⟩⟩

variable (M : MonoidalBicategory B)

/-- The inverse right unitor is an equivalence. -/
theorem isEquivalence_rInv (X : B) : IsEquivalence (M.rInv X) :=
  ⟨M.tensorUnit.rApp X, ⟨(M.rInvHomId X).symm⟩, ⟨M.rHomInvId X⟩⟩

/-- Tensoring an equivalence on the left with an object gives an equivalence. -/
theorem isEquivalence_tensor_right (A : B) {X Y : B} {f : X ⟶ Y} (hf : IsEquivalence f) :
    IsEquivalence (M.tensorHom (𝟙 A) f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ⟨M.tensorHom (𝟙 A) g, ⟨M.whiskerTensorLeft A η⟩,
    ⟨(M.whiskerTensorLeft A ε.symm).symm⟩⟩

/-- Tensoring with a fixed 1-morphism on the left, as a functor. -/
def tensorLeftFunctor {a b : B} (f : a ⟶ b) (X Y : B) :
    (X ⟶ Y) ⥤ (M.tensorObj a X ⟶ M.tensorObj b Y) where
  obj g := M.tensorHom f g
  map θ := M.tensor.map₂ (𝟙 f ×ₘ θ)
  map_id g := M.tensor.map₂_id (f ×ₘ g)
  map_comp θ θ' := by
    rw [← M.tensor.map₂_comp]
    congr 1
    exact Prod.ext (Category.comp_id (𝟙 f)).symm rfl

/-- Tensoring with a fixed 1-morphism on the right, as a functor. -/
def tensorRightFunctor (X Y : B) {a b : B} (g : a ⟶ b) :
    (X ⟶ Y) ⥤ (M.tensorObj X a ⟶ M.tensorObj Y b) where
  obj f := M.tensorHom f g
  map θ := M.tensor.map₂ (θ ×ₘ 𝟙 g)
  map_id f := M.tensor.map₂_id (f ×ₘ g)
  map_comp θ θ' := by
    rw [← M.tensor.map₂_comp]
    congr 1
    exact Prod.ext rfl (Category.comp_id (𝟙 g)).symm

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {M}

omit [LocallyLinear k B] in
/-- Tensoring on the left is additive on 2-morphisms. -/
theorem tensorLeftFunctor_additive (hM : M.IsLinear k) {a b : B} (f : a ⟶ b) (X Y : B) :
    (tensorLeftFunctor M f X Y).Additive where
  map_add {_ _ θ θ'} := by
    have h := hM.map₂_add_smul_right (𝟙 f) θ θ' 1
    simp only [one_smul] at h
    exact h

omit [LocallyLinear k B] in
/-- Tensoring on the right is additive on 2-morphisms. -/
theorem tensorRightFunctor_additive (hM : M.IsLinear k) (X Y : B) {a b : B} (g : a ⟶ b) :
    (tensorRightFunctor M X Y g).Additive where
  map_add {_ _ θ θ'} := by
    have h := hM.map₂_add_smul_left θ θ' (𝟙 g) 1
    simp only [one_smul] at h
    exact h

omit [LocallyLinear k B] in
/-- An object has a simple identity if an additive functor on its 1-endomorphisms takes the
identity to a simple object, kills no object other than the zero objects, and takes two
1-endomorphisms with zero composite to objects of which one is not isomorphic to the image of
the identity or the other is zero. -/
theorem simple_id_of_detecting {W : B} [IsPresemisimple (W ⟶ W)] {D : Type*} [Category D]
    [Preadditive D] (F : (W ⟶ W) ⥤ D) [F.Additive] [Simple (F.obj (𝟙 W))]
    (hdet : ∀ p, IsZero (F.obj p) → IsZero p)
    (hmul : ∀ p q : W ⟶ W, IsZero (p ≫ q) → Nonempty (F.obj q ≅ F.obj (𝟙 W)) →
      IsZero (F.obj p)) : Simple (𝟙 W) := by
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (𝟙 W)
  have hiso : ∀ i, Nonempty (F.obj (S i) ≅ F.obj (𝟙 W)) := fun i => by
    have := hS i
    exact nonempty_iso_of_retract
      ((⟨c.ι i ≫ e.hom, e.inv ≫ c.π i, by simp⟩ : Retract (S i) (𝟙 W)).map F)
      fun h => Simple.not_isZero (S i) (hdet _ h)
  have hne : ∀ i j : Fin n, i = j := fun i j => by
    by_contra hij
    have h0 : IsZero (S j ≫ S i) :=
      isZero_comp_of_retract_id (c.ι j ≫ e.hom) (e.inv ≫ c.π j) (c.ι i ≫ e.hom) (e.inv ≫ c.π i)
        (by simp) (by simp) (by simp [bicone_ι_π_ne c (Ne.symm hij)])
    have := hS j
    exact Simple.not_isZero (S j) (hdet _ (hmul _ _ h0 (hiso i)))
  rcases n with - | n
  · have hp : IsZero c.pt := (IsZero.iff_id_eq_zero _).2 (by
      rw [← IsBilimit.total hc, Finset.univ_eq_empty, Finset.sum_empty])
    exact absurd (F.map_isZero (hp.of_iso e.symm)) (Simple.not_isZero _)
  have : Subsingleton (Fin (n + 1)) := ⟨hne⟩
  have ht := IsBilimit.total hc
  rw [Fintype.sum_subsingleton _ 0] at ht
  have := hS 0
  exact Simple.of_iso (Y := S 0) ⟨e.inv ≫ c.π 0, c.ι 0 ≫ e.hom,
    by simp [reassoc_of% ht], by simp⟩

omit [LocallyLinear k B] in
/-- A 1-morphism is simple if an additive functor on its hom category takes it to a simple object
and kills no object other than the zero objects. -/
theorem simple_of_detecting {X Y : B} [IsPresemisimple (X ⟶ Y)] {e : X ⟶ Y} {D : Type*}
    [Category D] [Preadditive D] (G : (X ⟶ Y) ⥤ D) [G.Additive] [Simple (G.obj e)]
    (hdet : ∀ b, IsZero (G.obj b) → IsZero b) : Simple e := by
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨u⟩⟩ := IsPresemisimple.isSemisimpleObject e
  have key : ∀ i, G.map (u.inv ≫ c.π i ≫ c.ι i ≫ u.hom) = 𝟙 _ := fun i => by
    have := hS i
    obtain ⟨w⟩ := nonempty_iso_of_retract
      ((⟨c.ι i ≫ u.hom, u.inv ≫ c.π i, by simp⟩ : Retract (S i) e).map G)
      fun h => Simple.not_isZero (S i) (hdet _ h)
    have h2 : G.map (c.ι i ≫ u.hom) ≫ G.map (u.inv ≫ c.π i) = 𝟙 _ := by
      rw [← G.map_comp, ← G.map_id]
      simp
    have : IsIso (G.map (c.ι i ≫ u.hom)) := by
      have : Mono (G.map (c.ι i ≫ u.hom)) := SplitMono.mono ⟨_, h2⟩
      refine isIso_of_mono_of_nonzero fun h0 => Simple.not_isZero (S i) (hdet _ ?_)
      rw [IsZero.iff_id_eq_zero, ← h2, h0, zero_comp]
    rw [show u.inv ≫ c.π i ≫ c.ι i ≫ u.hom = (u.inv ≫ c.π i) ≫ (c.ι i ≫ u.hom) from
      (Category.assoc _ _ _).symm, G.map_comp, ← cancel_epi (G.map (c.ι i ≫ u.hom)),
      reassoc_of% h2, Category.comp_id]
  have hne : ∀ i j : Fin n, i = j := fun i j => by
    by_contra hij
    refine Simple.not_isZero (G.obj e) ?_
    have h := congrArg₂ (· ≫ ·) (key i) (key j)
    simp only [← G.map_comp, Category.assoc, Iso.hom_inv_id_assoc,
      reassoc_of% bicone_ι_π_ne c hij, zero_comp, comp_zero, G.map_zero, Category.id_comp] at h
    exact (IsZero.iff_id_eq_zero _).2 h.symm
  rcases n with - | n
  · have hp : IsZero c.pt := (IsZero.iff_id_eq_zero _).2 (by
      rw [← IsBilimit.total hc, Finset.univ_eq_empty, Finset.sum_empty])
    exact absurd (G.map_isZero (hp.of_iso u.symm)) (Simple.not_isZero _)
  have : Subsingleton (Fin (n + 1)) := ⟨hne⟩
  have ht := IsBilimit.total hc
  rw [Fintype.sum_subsingleton _ 0] at ht
  have := hS 0
  exact Simple.of_iso (Y := S 0) ⟨u.inv ≫ c.π 0, c.ι 0 ≫ u.hom,
    by simp [reassoc_of% ht], by simp⟩

variable (hC : IsFusionTwoCategory k M)

include hC

/-- The evaluation of a dual pair with a simple right object is simple. -/
theorem simple_ev (P : M.DualPair) [Simple (𝟙 P.right)] : Simple P.ev := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have hM := hC.isLinear
  have := (hB.isFiniteSemisimple (M.tensorObj P.left P.right) M.tensorUnit.unit).1
  have := tensorLeftFunctor_additive hM (𝟙 P.right) (M.tensorObj P.left P.right) M.tensorUnit.unit
  have := postcomp_additive k (M.tensorObj P.right (M.tensorObj P.left P.right))
    (M.tensorUnit.rApp P.right)
  have := precomp_additive k P.right
    (M.lInv P.right ≫ M.tensorHom P.coev (𝟙 P.right) ≫ M.assocApp P.right P.left P.right)
  let G : (M.tensorObj P.left P.right ⟶ M.tensorUnit.unit) ⥤ (P.right ⟶ P.right) :=
    tensorLeftFunctor M (𝟙 P.right) _ _ ⋙ postcomp _ (M.tensorUnit.rApp P.right) ⋙
      precomp _ (M.lInv P.right ≫ M.tensorHom P.coev (𝟙 P.right) ≫
        M.assocApp P.right P.left P.right)
  have : G.Additive := by infer_instance
  have : Simple (G.obj P.ev) :=
    Simple.of_iso (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫ P.cuspRight)
  refine simple_of_detecting G fun b hb => ?_
  exact (isZero_comp_left k (isZero_tensor_right hM (𝟙 P.left)
    (hb.of_iso (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)).symm)) P.ev).of_iso
      ((λ_ b).symm ≪≫ whiskerRightIso ((M.tensorIdIso _ _).symm ≪≫
        M.tensorHomIso P.cuspLeft.symm (Iso.refl (𝟙 P.right))) b ≪≫
        (cuspExchangeTwo M b P.coev M.unitorComparison P.ev).symm)

/-- The evaluation of a dual pair with a simple left object is simple. -/
theorem simple_ev_of_left (P : M.DualPair) [Simple (𝟙 P.left)] : Simple P.ev := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have hM := hC.isLinear
  have := (hB.isFiniteSemisimple (M.tensorObj P.left P.right) M.tensorUnit.unit).1
  have := tensorRightFunctor_additive hM (M.tensorObj P.left P.right) M.tensorUnit.unit (𝟙 P.left)
  have := postcomp_additive k (M.tensorObj (M.tensorObj P.left P.right) P.left)
    (M.tensorUnit.lApp P.left)
  have := precomp_additive k P.left
    (M.rInv P.left ≫ M.tensorHom (𝟙 P.left) P.coev ≫ M.assocInvApp P.left P.right P.left)
  let G : (M.tensorObj P.left P.right ⟶ M.tensorUnit.unit) ⥤ (P.left ⟶ P.left) :=
    tensorRightFunctor M _ _ (𝟙 P.left) ⋙ postcomp _ (M.tensorUnit.lApp P.left) ⋙
      precomp _ (M.rInv P.left ≫ M.tensorHom (𝟙 P.left) P.coev ≫
        M.assocInvApp P.left P.right P.left)
  have : G.Additive := by infer_instance
  have : Simple (G.obj P.ev) :=
    Simple.of_iso (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫ P.cuspLeft)
  refine simple_of_detecting G fun b hb => ?_
  exact (isZero_comp_left k (isZero_tensor_left hM
    (hb.of_iso (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)).symm) (𝟙 P.right)) P.ev).of_iso
      ((λ_ b).symm ≪≫ whiskerRightIso ((M.tensorIdIso _ _).symm ≪≫
        M.tensorHomIso (Iso.refl (𝟙 P.left)) P.cuspRight.symm) b ≪≫
        cuspExchangeTwo M P.ev P.coev M.unitorComparison b)

/-- The left object of a dual pair with a simple evaluation is simple. -/
theorem simple_left_of_simple_ev (P : M.DualPair) [Simple P.ev] : Simple (𝟙 P.left) := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have hM := hC.isLinear
  have := (hB.isFiniteSemisimple P.left P.left).1
  have := tensorRightFunctor_additive hM P.left P.left (𝟙 P.right)
  have := postcomp_additive k (M.tensorObj P.left P.right) P.ev
  let F : (P.left ⟶ P.left) ⥤ (M.tensorObj P.left P.right ⟶ M.tensorUnit.unit) :=
    tensorRightFunctor M _ _ (𝟙 P.right) ⋙ postcomp (M.tensorObj P.left P.right) P.ev
  have : F.Additive := by infer_instance
  let eF : F.obj (𝟙 P.left) ≅ P.ev :=
    whiskerRightIso (M.tensorIdIso P.left P.right) P.ev ≪≫ λ_ P.ev
  have : Simple (F.obj (𝟙 P.left)) := Simple.of_iso eF
  refine simple_id_of_detecting F (fun p hp => isZero_of_tensor_comp_ev hM P p hp)
    fun p q h0 ⟨u⟩ => ?_
  exact (isZero_comp_left k (isZero_tensor_left hM h0 (𝟙 P.right)) P.ev).of_iso
    (whiskerLeftIso _ (eF.symm ≪≫ u.symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (M.compRightId p q P.right) P.ev)

/-- The left object of a dual pair with a simple right object is simple. -/
theorem simple_left (P : M.DualPair) [Simple (𝟙 P.right)] : Simple (𝟙 P.left) :=
  haveI := simple_ev hC P
  simple_left_of_simple_ev hC P

/-- The component of a dual pair's evaluation on a simple summand is, up to equivalence, an
identity, if no simple 1-endomorphism of the unit other than the identity has a nonzero action on
the evaluation. -/
theorem exists_isEquivalence_component [IsAlgClosed k] (P : M.DualPair) [Simple P.ev]
    (hev : ∀ γ : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple γ →
      ∀ τ : P.ev ≫ γ ⟶ P.ev, τ ≠ 0 → Nonempty (γ ≅ 𝟙 _))
    (D : SimpleSummands (M.tensorObj P.left P.right)) {i : Fin D.n}
    (hi : ¬IsZero (D.ι i ≫ P.ev)) :
    ∃ u : M.tensorUnit.unit ⟶ D.obj i, IsEquivalence u ∧
      Nonempty (u ≫ D.ι i ≫ P.ev ≅ 𝟙 _) := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have := hC.simple_unit
  have := D.simple i
  have := (hB.isFiniteSemisimple M.tensorUnit.unit M.tensorUnit.unit).1
  have := (hB.isFiniteSemisimple M.tensorUnit.unit (D.obj i)).1
  have := (hB.isFiniteSemisimple (D.obj i) M.tensorUnit.unit).1
  obtain ⟨j, -, ⟨ej⟩, hothers⟩ := D.exists_iso_of_simple_out (k := k) P.ev
  obtain rfl : i = j := by_contra fun h => hi (hothers i h)
  obtain ⟨-, f, ⟨adj⟩⟩ := hB.hasAdjoints (D.ι i ≫ P.ev)
  have hf : ¬IsZero f := fun h0 => hi <| by
    have := precomp_additive k M.tensorUnit.unit (D.ι i ≫ P.ev)
    have h := adj.right_triangle
    rw [rightZigzag, (isZero_comp_left k h0 (D.ι i ≫ P.ev)).eq_zero_of_tgt adj.unit,
      show (D.ι i ≫ P.ev) ◁ (0 : 𝟙 _ ⟶ f ≫ D.ι i ≫ P.ev) = 0 from
        (precomp _ (D.ι i ≫ P.ev)).map_zero _ _] at h
    simp only [bicategoricalComp, zero_comp] at h
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (ρ_ (D.ι i ≫ P.ev)).hom, Category.comp_id, comp_zero,
      ← cancel_mono (λ_ (D.ι i ≫ P.ev)).inv, zero_comp, ← h]
  have key : ∀ γ : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple γ →
      ∀ ι : γ ⟶ f ≫ D.ι i ≫ P.ev, ι ≠ 0 → Nonempty (γ ≅ 𝟙 _) := by
    intro γ hγ ι hι
    let e := D.ι i ≫ P.ev
    let τ : e ≫ γ ⟶ e := e ◁ ι ≫ (α_ e f e).inv ≫ adj.counit ▷ e ≫ (λ_ e).hom
    have hτι : ι = (λ_ γ).inv ≫ adj.unit ▷ γ ≫ (α_ f e γ).hom ≫ f ◁ τ := by
      symm
      calc (λ_ γ).inv ≫ adj.unit ▷ γ ≫ (α_ f e γ).hom ≫ f ◁ τ
          = 𝟙 _ ⊗≫ (adj.unit ▷ γ ≫ (f ≫ e) ◁ ι) ⊗≫ f ◁ adj.counit ▷ e ⊗≫ 𝟙 _ := by
            simp only [τ]; bicategory
        _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ι ≫ adj.unit ▷ (f ≫ e)) ⊗≫ f ◁ adj.counit ▷ e ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]
        _ = 𝟙 _ ⊗≫ ι ⊗≫ (leftZigzag adj.unit adj.counit) ▷ e ⊗≫ 𝟙 _ := by
            rw [leftZigzag]; bicategory
        _ = ι := by rw [adj.left_triangle]; bicategory
    have hτ : τ ≠ 0 := fun h0 => hι <| by
      have := precomp_additive k M.tensorUnit.unit f
      rw [hτι, h0, show f ◁ (0 : e ≫ γ ⟶ e) = 0 from (precomp _ f).map_zero _ _]
      simp
    refine hev γ hγ (ej.inv ▷ γ ≫ (α_ (D.ρ i) e γ).hom ≫ D.ρ i ◁ τ ≫ ej.hom) fun h0 => hτ ?_
    have := precomp_additive k M.tensorUnit.unit (D.ρ i)
    let R := Retract.ofIso (D.unit i).symm
    refine eq_of_whiskerLeft_eq_of_section R.i R.r R.retract (l := D.ρ i) (r := D.ι i) ?_
    rw [show D.ρ i ◁ (0 : e ≫ γ ⟶ e) = 0 from (precomp _ (D.ρ i)).map_zero _ _]
    rw [← cancel_mono ej.hom, zero_comp, ← cancel_epi (α_ (D.ρ i) e γ).hom, comp_zero,
      ← cancel_epi (ej.inv ▷ γ), comp_zero]
    exact h0
  obtain ⟨u, hu, ⟨R⟩⟩ := exists_simple_retract hf
  have hu' : IsEquivalence u := isEquivalence_of_simple_of_comp hB u fun S hS t ht => by
    let t' : S ≫ f ⟶ f := S ◁ R.r ≫ t ≫ R.i
    refine key S hS ((λ_ S).inv ≫ (λ_ S).hom ≫ (ρ_ S).inv ≫ S ◁ adj.unit ≫ (α_ _ _ _).inv ≫
      t' ▷ (D.ι i ≫ P.ev)) fun h0 => ht ?_
    have := postcomp_additive k M.tensorUnit.unit (D.ι i ≫ P.ev)
    have ht' : t' = 0 := adj.homEquiv₂.injective <| by
      rw [Iso.inv_hom_id_assoc] at h0
      rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply, h0,
        show (0 : S ≫ f ⟶ f) ▷ (D.ι i ≫ P.ev) = 0 from (postcomp _ _).map_zero _ _]
      simp
    calc t = S ◁ R.i ≫ t' ≫ R.r := by
          simp only [t', Category.assoc, R.retract, Category.comp_id]
          rw [← whiskerLeft_comp_assoc, R.retract]
          simp
      _ = 0 := by rw [ht', zero_comp, comp_zero]
  obtain ⟨u', ⟨uη⟩, ⟨uε⟩⟩ := hu'
  have hy : ¬IsZero (u ≫ D.ι i ≫ P.ev) := fun h0 => hi <| (isZero_comp_right k u' h0).of_iso
    ((λ_ _).symm ≪≫ whiskerRightIso uε.symm _ ≪≫ α_ _ _ _)
  obtain ⟨s, hs, ⟨Rs⟩⟩ := exists_simple_retract hy
  let R' : Retract s (f ≫ D.ι i ≫ P.ev) := Rs.trans (R.map (postcomp _ (D.ι i ≫ P.ev)))
  obtain ⟨es⟩ := key s hs R'.i fun h0 => Simple.not_isZero s <| by
    rw [IsZero.iff_id_eq_zero, ← R'.retract, h0, zero_comp]
  have hu' : IsEquivalence u := ⟨u', ⟨uη⟩, ⟨uε⟩⟩
  have R'' : Retract u' (D.ι i ≫ P.ev) :=
    (Retract.ofIso ((ρ_ u').symm ≪≫ whiskerLeftIso u' es.symm)).trans
      ((Rs.map (precomp _ u')).trans
        (Retract.ofIso ((α_ _ _ _).symm ≪≫ whiskerRightIso uε _ ≪≫ λ_ _)))
  have : Simple (D.ι i ≫ P.ev) := by
    have := precomp_additive k M.tensorUnit.unit (D.ρ i)
    have : Simple ((precomp M.tensorUnit.unit (D.ρ i)).obj (D.ι i ≫ P.ev)) := Simple.of_iso ej
    refine simple_of_detecting (precomp M.tensorUnit.unit (D.ρ i)) fun b hb => ?_
    exact (isZero_comp_right k (D.ι i) hb).of_iso
      ((λ_ b).symm ≪≫ whiskerRightIso (D.unit i).symm b ≪≫ α_ _ _ _)
  obtain ⟨w⟩ := nonempty_iso_of_retract R'' fun h0 => Simple.not_isZero (𝟙 (D.obj i)) <|
    (isZero_comp_left k h0 u).of_iso uε.symm
  exact ⟨u, hu', ⟨whiskerLeftIso u w.symm ≪≫ uη.symm⟩⟩

variable [IsAlgClosed k]

section Anisotropic

variable (hev : ∀ Q : M.DualPair, Simple Q.ev → ∀ γ : M.tensorUnit.unit ⟶ M.tensorUnit.unit,
  Simple γ → ∀ τ : Q.ev ≫ γ ⟶ Q.ev, τ ≠ 0 → Nonempty (γ ≅ 𝟙 M.tensorUnit.unit))

include hev

/-- If no simple 1-endomorphism of the unit other than the identity has a nonzero action on a
simple evaluation, the evaluation at a simple object is an equivalence. -/
theorem isEquivalence_ev_of_anisotropic (P : M.DualPair) [Simple (𝟙 P.right)] :
    IsEquivalence P.ev := by
  have hB := hC.isFiniteSemisimpleTwoCategory
  have hM := hC.isLinear
  have := hC.simple_unit
  have hev₂ := simple_ev hC P
  have := simple_left hC P
  obtain ⟨L₂, L, ev₂, coev₂, α, β⟩ := P
  obtain ⟨⟨L', X, evQ, coevQ, αQ, βQ⟩, hQ⟩ := hC.exists_rightDual L
  obtain rfl : L' = L := hQ
  let P : M.DualPair := ⟨L₂, L', ev₂, coev₂, α, β⟩
  let Q : M.DualPair := ⟨L', X, evQ, coevQ, αQ, βQ⟩
  obtain ⟨D⟩ := exists_simpleSummands hB (M.tensorObj L' X)
  obtain ⟨E⟩ := exists_simpleSummands hB (M.tensorObj L₂ L')
  have hzero : ∀ {W : B} (ι : W ⟶ M.tensorObj L₂ L'), IsZero (ι ≫ ev₂) → IsZero ι := by
    intro W ι hι
    refine isZero_of_assoc_comp_ev hM Q ι ?_
    have := postcomp_additive k (M.tensorObj L' X) evQ
    have := tensorLeftFunctor_additive hM (𝟙 L₂) (M.tensorObj L' X) M.tensorUnit.unit
    have := precomp_additive k (M.tensorObj L₂ M.tensorUnit.unit)
      (M.tensorHom ι (𝟙 X) ≫ M.assocApp L₂ L' X)
    let G := postcomp (M.tensorObj L' X) evQ ⋙ tensorLeftFunctor M (𝟙 L₂) _ _ ⋙
      precomp (M.tensorObj L₂ M.tensorUnit.unit) (M.tensorHom ι (𝟙 X) ≫ M.assocApp L₂ L' X)
    have : G.Additive := by infer_instance
    refine (D.isZero_map_id G fun i => ?_).of_iso
      ((α_ _ _ _).symm ≪≫ whiskerLeftIso _ (M.tensorHomIso (Iso.refl _) (λ_ evQ).symm))
    by_cases hi : IsZero (D.ι i ≫ evQ)
    · exact isZero_comp_right k _ (isZero_tensor_right hM (𝟙 L₂)
        ((isZero_comp_right k (D.ρ i) hi).of_iso (α_ _ _ _)))
    -- the summand is equivalent to the unit
    have := D.simple i
    have : Simple (𝟙 Q.left) := ‹Simple (𝟙 L')›
    have hQ := simple_ev_of_left hC Q
    obtain ⟨u, hu, -⟩ := exists_isEquivalence_component hC Q (hev Q hQ) D hi
    obtain ⟨v', ⟨-⟩, ⟨hv⟩⟩ :=
      isEquivalence_comp (isEquivalence_rInv M L₂) (isEquivalence_tensor_right M L₂ hu)
    generalize M.rInv L₂ ≫ M.tensorHom (𝟙 L₂) u = v at hv
    let g := M.tensorHom ι (𝟙 X) ≫ M.assocApp L₂ L' X ≫ M.tensorHom (𝟙 L₂) (D.ρ i)
    let m := M.tensorHom (𝟙 L₂) (D.ι i) ≫ evalPath M P X
    have hgm : IsZero (g ≫ m) := by
      have hA : IsZero (M.tensorHom ι (𝟙 X) ≫ M.assocApp L₂ L' X ≫ evalPath M P X) :=
        (isZero_comp_left k (isZero_tensor_left hM hι (𝟙 X)) (M.tensorUnit.lApp X)).of_iso
          (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
              whiskerRightIso (M.assocHomInvId L₂ L' X) _ ≪≫ λ_ _) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso (M.compRightId ι ev₂ X) _)
      let K := tensorLeftFunctor M (𝟙 L₂) (M.tensorObj L' X) (M.tensorObj L' X) ⋙
        postcomp _ (evalPath M P X) ⋙
        precomp X (M.tensorHom ι (𝟙 X) ≫ M.assocApp L₂ L' X)
      have hK : IsZero (K.obj (𝟙 _)) := hA.of_iso
        (whiskerLeftIso _ (whiskerRightIso (M.tensorIdIso L₂ _) _ ≪≫ λ_ _) ≪≫ α_ _ _ _)
      refine (isZero_of_retract ((D.retract i).map K) hK).of_iso ?_
      exact α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (M.compLeftId L₂ (D.ρ i) (D.ι i)) _)) ≪≫ (α_ _ _ _).symm
    have hg : IsZero g := by
      have hgv : ¬IsZero (g ≫ v') → IsZero (v ≫ m) := fun h => by
        by_contra h'
        exact not_isZero_comp hB h h' (hgm.of_iso
          (α_ _ _ _ ≪≫ whiskerLeftIso g ((α_ _ _ _).symm ≪≫ whiskerRightIso hv m ≪≫ λ_ m)))
      by_contra hg
      have hgv' : ¬IsZero (g ≫ v') := fun h0 => hg <| (isZero_comp_left k h0 v).of_iso
        ((ρ_ g).symm ≪≫ whiskerLeftIso g hv.symm ≪≫ (α_ _ _ _).symm)
      have hm : IsZero m := (isZero_comp_right k v' (hgv hgv')).of_iso
        ((λ_ m).symm ≪≫ whiskerRightIso hv.symm m ≪≫ α_ _ _ _)
      exact hi (isZero_comp_left k (isZero_of_comp_evPath hM P (D.ι i) hm) evQ)
    exact (isZero_comp_left k hg (M.tensorHom (𝟙 L₂) (D.ι i ≫ evQ))).of_iso
      (whiskerLeftIso _ (M.tensorHomIso (Iso.refl _) (α_ _ _ _) ≪≫
        (M.compLeftId L₂ (D.ρ i) (D.ι i ≫ evQ)).symm) ≪⊗≫ Iso.refl _)
  obtain ⟨i, hi, ⟨ei⟩, hothers⟩ := E.exists_iso_of_simple_out (k := k) ev₂
  have huniq : ∀ j, j = i := fun j => by
    by_contra hj
    have := E.simple j
    exact Simple.not_isZero (𝟙 (E.obj j)) ((isZero_comp_left k (hzero _ (hothers j hj))
      (E.ρ j)).of_iso (E.unit j).symm)
  obtain ⟨eE⟩ := E.nonempty_iso_of_unique huniq
  have := E.simple i
  obtain ⟨u, ⟨u', ⟨uη⟩, ⟨uε⟩⟩, ⟨ey⟩⟩ :=
    exists_isEquivalence_component hC P (hev P hev₂) E hi
  let w : E.ρ i ≫ u' ≅ ev₂ :=
    whiskerLeftIso (E.ρ i) ((ρ_ u').symm ≪≫ whiskerLeftIso u' ey.symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso uε _ ≪≫ λ_ _) ≪≫ ei
  have he : IsEquivalence (E.ρ i ≫ u') :=
    isEquivalence_comp ⟨E.ι i, ⟨eE.symm⟩, ⟨E.unit i⟩⟩ ⟨u, ⟨uε.symm⟩, ⟨uη.symm⟩⟩
  exact isEquivalence_of_iso w he

/-- If no simple 1-endomorphism of the unit other than the identity has a nonzero action on a
simple evaluation, every simple object has a simple inverse for the tensor product. -/
theorem exists_inverse_of_anisotropic (X : B) [Simple (𝟙 X)] :
    ∃ Y : B, Simple (𝟙 Y) ∧ Equivalent B (M.tensorObj Y X) M.tensorUnit.unit ∧
      Equivalent B (M.tensorObj X Y) M.tensorUnit.unit := by
  obtain ⟨⟨Y, X', e, c, α, β⟩, rfl⟩ := hC.exists_leftDual X
  have hY := simple_left hC ⟨Y, X', e, c, α, β⟩
  have he := isEquivalence_ev_of_anisotropic hC hev ⟨Y, X', e, c, α, β⟩
  obtain ⟨⟨Z, Y', e', c', α', β'⟩, hY'⟩ := hC.exists_leftDual Y
  obtain rfl : Y' = Y := hY'
  have he' := isEquivalence_ev_of_anisotropic hC hev ⟨Z, Y', e', c', α', β'⟩
  refine ⟨Y', hY, ⟨e, he⟩, ?_⟩
  obtain ⟨e₁, ⟨η⟩, ⟨ε⟩⟩ := he'
  -- `X ≅ I ⊗ X ≅ (Z ⊗ Y) ⊗ X ≅ Z ⊗ (Y ⊗ X) ≅ Z ⊗ I ≅ Z`
  let f : X' ⟶ Z :=
    M.lInv X' ≫ M.tensorHom e₁ (𝟙 X') ≫ M.assocApp Z Y' X' ≫ M.tensorHom (𝟙 Z) e ≫
      M.tensorUnit.rApp Z
  have hf : IsEquivalence f :=
    isEquivalence_comp ⟨M.tensorUnit.lApp X', ⟨(M.lInvHomId X').symm⟩,
        ⟨(lHomInvId M X').symm⟩⟩ <|
      isEquivalence_comp ⟨M.tensorHom e' (𝟙 X'), ⟨M.whiskerTensorRight ε.symm X'⟩,
        ⟨(M.whiskerTensorRight η X').symm⟩⟩ <|
      isEquivalence_comp ⟨M.assocInvApp Z Y' X', ⟨(M.assocHomInvId Z Y' X').symm⟩,
        ⟨M.assocInvHomId Z Y' X'⟩⟩ <|
      isEquivalence_comp (isEquivalence_tensor_right M Z he)
        ⟨M.rInv Z, ⟨(M.rHomInvId Z).symm⟩, ⟨M.rInvHomId Z⟩⟩
  obtain ⟨f', ⟨ζ⟩, ⟨ξ⟩⟩ := hf
  exact ⟨M.tensorHom f (𝟙 Y') ≫ e', isEquivalence_comp
    ⟨M.tensorHom f' (𝟙 Y'), ⟨M.whiskerTensorRight ζ Y'⟩,
      ⟨(M.whiskerTensorRight ξ.symm Y').symm⟩⟩ ⟨e₁, ⟨η⟩, ⟨ε⟩⟩⟩

end Anisotropic

variable (hΩ : ∀ e : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple e →
  Nonempty (e ≅ 𝟙 M.tensorUnit.unit))

include hΩ

/-- In a fusion 2-category without line operators the evaluation at a simple object is an
equivalence. -/
theorem isEquivalence_ev (P : M.DualPair) [Simple (𝟙 P.right)] : IsEquivalence P.ev :=
  isEquivalence_ev_of_anisotropic hC (fun _ _ γ hγ _ _ => hΩ γ hγ) P

/-- In a fusion 2-category without line operators every simple object has a simple inverse for
the tensor product. -/
theorem exists_inverse_of_simple (X : B) [Simple (𝟙 X)] :
    ∃ Y : B, Simple (𝟙 Y) ∧ Equivalent B (M.tensorObj Y X) M.tensorUnit.unit ∧
      Equivalent B (M.tensorObj X Y) M.tensorUnit.unit :=
  exists_inverse_of_anisotropic hC (fun _ _ γ hγ _ _ => hΩ γ hγ) X

end HigherFusion
