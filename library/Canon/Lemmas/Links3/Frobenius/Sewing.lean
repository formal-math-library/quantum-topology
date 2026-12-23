import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius
import Canon.Lemmas.Links3.Frobenius.CircleObject
import Canon.Lemmas.Links3.Frobenius.GeneratedValues
import Canon.Lemmas.Links3.Frobenius.StrandBlocks

/-!
# Sewing

The values of surfaces for a commutative Frobenius object `A` are those of a symmetric monoidal
functor: they turn the gluing of surfaces into composition, disjoint unions into tensor products and
the cylinders that exchange circles into symmetries.

The proof takes the pair of `A` and the circle, which is a commutative Frobenius object of the
product of the two categories. Its value of a surface is the pair of the value for `A` and the
surface itself, and the morphisms that are values are closed under composition and tensor products.
So the second component of such a morphism determines the first.

## Main results

* `Published3.Frobenius.cobordismState_id`: the value of cylinders.
* `Published3.Frobenius.cobordismState_comp`: the value of a surface atop another one.
* `Published3.Frobenius.cobordismState_sideBySide`: the value of a disjoint union.
* `Published3.Frobenius.cobordismState_swapBlocks`: the value of the twist.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BarNatan BraidRep

open BarNatan.Smoothing (circles)

open BordismPresentation.NormalForm

namespace Published3.Frobenius

open TwoCob

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

attribute [-simp] BraidRep.tensorPow_succ BraidRep.tensorPow_zero

section Natural

variable {X T P : C}

omit [SymmetricCategory C] in
/-- Splitting the first factor commutes with morphisms of the other ones. -/
theorem comul_natural (d : X ⟶ X ⊗ X) (e : T ⟶ P) :
    (d ▷ T ≫ (α_ X X T).hom) ≫ X ◁ X ◁ e = X ◁ e ≫ d ▷ P ≫ (α_ X X P).hom := by
  rw [Category.assoc, ← associator_naturality_right, whisker_exchange_assoc]

/-- The exchange of the first two factors commutes with morphisms of the other ones. -/
theorem braid_natural {s : T ⟶ X ⊗ T} {s' : P ⟶ X ⊗ P} {e : T ⟶ P} (h : s ≫ X ◁ e = e ≫ s') :
    (X ◁ s ≫ (braidFirst X T).hom) ≫ X ◁ X ◁ e = X ◁ e ≫ X ◁ s' ≫ (braidFirst X P).hom := by
  rw [Category.assoc, braidFirst_naturality, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc]

omit [SymmetricCategory C] in
/-- A new first factor commutes with morphisms of the other ones. -/
theorem state_natural {v : 𝟙_ C ⟶ T} {v' : 𝟙_ C ⟶ P} {e : T ⟶ P} (h : v ≫ e = v') (g : 𝟙_ C ⟶ X) :
    ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ v)) ≫ X ◁ e = (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ v') := by
  rw [Category.assoc, tensorHom_comp_whiskerLeft, h]

omit [SymmetricCategory C] in
/-- Pairing the first two factors commutes with morphisms of the other ones. -/
theorem pairing_natural {R Q : C} {v : T ⟶ X ⊗ R} {v' : P ⟶ X ⊗ Q} {e : T ⟶ P} {e' : R ⟶ Q}
    (h : v ≫ X ◁ e' = e ≫ v') (p : X ⊗ X ⟶ 𝟙_ C) :
    (X ◁ v ≫ (α_ X X R).inv ≫ p ▷ R ≫ (λ_ R).hom) ≫ e' =
      X ◁ e ≫ X ◁ v' ≫ (α_ X X Q).inv ≫ p ▷ Q ≫ (λ_ Q).hom := by
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc]

end Natural

attribute [local instance] BraidedDualizability.ProductExtension.pairBraiding
  DefectTQFT.prodFrobenius

/-- The componentwise symmetry of the pairs of an object and a collection of circles. -/
@[instance_reducible]
def pairSymmetry : SymmetricCategory (C × TwoCob) where
  symmetry p q := Prod.ext (SymmetricCategory.symmetry p.1 q.1) (SymmetricCategory.symmetry p.2 q.2)

attribute [local instance] pairSymmetry

/-- The multiplication of the circle is commutative. -/
theorem isCommMonObj_circle : IsCommMonObj (of 1) :=
  ⟨hom_ext (by decide +kernel)⟩

variable (A : CommFrob.Obj C)

/-- The pair of a commutative Frobenius object and the circle. -/
def withCircle : CommFrob.Obj (C × TwoCob) where
  X := (A.X, of 1)
  comm := ⟨Prod.ext A.comm.mul_comm isCommMonObj_circle.mul_comm⟩

/-- The tensor powers of the pair are the pairs of the tensor powers. -/
def strandsIso : (n : ℕ) → (tensorPow (withCircle A).X n ≅ ((tensorPow A.X n, of n) : C × TwoCob))
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso (withCircle A).X (strandsIso n)

/-- The splitting of a factor for the pair. -/
theorem splitFactor_withCircle : ∀ {m : ℕ} (j : Fin m),
    splitFactor (withCircle A).X m j ≫ (strandsIso A (m + 1)).hom =
      (strandsIso A m).hom ≫ Prod.mkHom (splitFactor A.X m j)
        (forkHom (Fin.cases j id : Fin (m + 1) → Fin m))
  | m + 1, j => by
    induction j using Fin.cases with
    | zero => exact (comul_natural _ _).trans (congrArg (_ ≫ ·) (Prod.ext rfl (split_zero m)))
    | succ i =>
      exact (braid_natural (splitFactor_withCircle i)).trans
        (congrArg (_ ≫ ·) (Prod.ext rfl (split_succ i)))

/-- The states of the pair are the pairs of states. -/
theorem genusState_withCircle : ∀ g : ℕ,
    genusState (withCircle A).X g = Prod.mkHom (genusState A.X g) (genusState (of 1) g)
  | 0 => rfl
  | g + 1 => by
    rw [genusState, genusState_withCircle g]
    rfl

/-- The value of a surface for the pair is the pair of the value and the surface. -/
theorem value_withCircle : ∀ {l m : ℕ} (S : Cobordism (circles l) (circles m)),
    cobordismState (withCircle A) l m S ≫ (strandsIso A m).hom =
      (strandsIso A l).hom ≫ Prod.mkHom (cobordismState A l m S) (homMk (l := of l) (m := of m) S)
  | 0, 0, S => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    obtain ⟨s, hs⟩ : ∃ s, S.closed = s := ⟨_, rfl⟩
    induction s using Multiset.induction_on generalizing S with
    | empty =>
      refine (state_of_closed_eq_zero _ S hs).trans
        (Prod.ext (state_of_closed_eq_zero A S hs).symm (hom_ext ?_))
      have no : ∀ {P : Prop}, Port (circles 0) (circles 0) → P := fun x =>
        x.elim (fun i => i.elim0) fun i => i.elim Fin.elim0 Fin.elim0
      exact Cobordism.ext' (fun x => no x) (fun x => no x) hs.symm
    | cons h s ih =>
      let T : Cobordism (circles 0) (circles 0) :=
        ⟨S.rel, S.rel_pair, S.rel_pair', S.genus, S.genus_congr, s⟩
      refine (state_of_closed_cons _ T S h hs).trans ((congrArg (_ ≫ ·) (ih T rfl)).trans ?_)
      rw [closedComponent_eq_genusState, genusState_withCircle]
      refine Prod.ext ?_ (eq_closed T S h hs).symm
      refine Eq.trans ?_ (state_of_closed_cons A T S h hs).symm
      rw [closedComponent_eq_genusState]
      rfl
  | 0, m + 1, S => by
    by_cases h : ∃ j : Fin m, S.rel.r (circle 0) (circle j.succ)
    · obtain ⟨j, hj⟩ := h
      rw [state_of_rel _ S hj, Category.assoc, splitFactor_withCircle,
        reassoc_of% value_withCircle (dropFirst S)]
      exact congrArg (_ ≫ ·) (Prod.ext (state_of_rel A S hj).symm (eq_comp_forkHom S hj).symm)
    · have h0 := not_exists.1 h
      have ih := (value_withCircle (dropFirst S)).trans (Category.id_comp _)
      refine (congrArg (· ≫ (strandsIso A (m + 1)).hom)
        (outgoingState_succ_of_forall (withCircle A) S h0)).trans ((state_natural ih _).trans
          (Eq.trans ?_ (Category.id_comp _).symm))
      rw [genusState_withCircle]
      exact Prod.ext (outgoingState_succ_of_forall A S h0).symm (eq_genusState_tensorHom S h0).symm
  | l + 1, m, S => by
    refine (pairing_natural (value_withCircle (turnFirst S)) _).trans (congrArg (_ ≫ ·) ?_)
    exact Prod.ext rfl (homMk_eq_pairing S).symm

/-- A morphism that is generated for the pair has the value of its surface. -/
theorem eq_value_of_isGenerated {l m : ℕ}
    {f : tensorPow (withCircle A).X l ⟶ tensorPow (withCircle A).X m}
    (hf : IsGenerated (withCircle A).X f) {g : tensorPow A.X l ⟶ tensorPow A.X m}
    {S : Cobordism (circles l) (circles m)} (h : f ≫ (strandsIso A m).hom =
      (strandsIso A l).hom ≫ Prod.mkHom g (homMk (l := of l) (m := of m) S)) :
    cobordismState A l m S = g := by
  obtain ⟨T, rfl⟩ := exists_value_of_isGenerated (withCircle A) hf
  have e := (cancel_epi _).1 ((value_withCircle A T).symm.trans h)
  have e1 : cobordismState A l m T = g := congrArg Prod.fst e
  have e2 : T = S := congrArg cob (congrArg Prod.snd e)
  rw [← e2, e1]

/-- Cylinders have the value of the identity. -/
theorem cobordismState_id (n : ℕ) : cobordismState A n n (Cobordism.id (circles n)) = 𝟙 _ :=
  eq_value_of_isGenerated A (.perm (.id n)) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- **Sewing**: the value of a surface atop another one is the composite of the values. -/
theorem cobordismState_comp {l m n : ℕ} (S : Cobordism (circles l) (circles m))
    (T : Cobordism (circles m) (circles n)) :
    cobordismState A l n (S.comp T) = cobordismState A l m S ≫ cobordismState A m n T := by
  refine eq_value_of_isGenerated A ((isGenerated_value (withCircle A) S).comp
    (isGenerated_value (withCircle A) T)) ?_
  rw [Category.assoc, value_withCircle, reassoc_of% value_withCircle A S]
  rfl

/-! ### Disjoint unions -/

open TensorCat (tensorPowAdd)

omit [SymmetricCategory C] in
/-- A further first factor of a tensor product. -/
theorem add_natural {X T T' B B' P P' : C} {j : P ⟶ T ⊗ B} {j' : P' ⟶ T' ⊗ B'} {e : T ⟶ T'}
    {f : B ⟶ B'} {p : P ⟶ P'} (h : j ≫ (e ⊗ₘ f) = p ≫ j') :
    (X ◁ j ≫ (α_ X T B).inv) ≫ (X ◁ e ⊗ₘ f) = X ◁ p ≫ X ◁ j' ≫ (α_ X T' B').inv := by
  have h' := associator_inv_naturality (𝟙 X) e f
  simp only [id_tensorHom] at h'
  rw [Category.assoc, ← h', ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc]

/-- The tensor powers of the pair add as the pairs of tensor powers. -/
theorem strandsIso_add : ∀ a b : ℕ, (tensorPowAdd (withCircle A).X a b).hom ≫
    ((strandsIso A a).hom ⊗ₘ (strandsIso A b).hom) = (strandsIso A (b + a)).hom ≫
      Prod.mkHom (tensorPowAdd A.X a b).hom (𝟙 (of (b + a)) : of (b + a) ⟶ of a ⊗ of b)
  | 0, b => by
    have h0 : ∀ {T P : C × TwoCob} (e : T ⟶ P), (λ_ T).inv ≫ (𝟙 (𝟙_ (C × TwoCob)) ⊗ₘ e) =
        e ≫ (λ_ P).inv := fun e => by
      rw [id_tensorHom, leftUnitor_inv_naturality]
    refine (h0 (strandsIso A b).hom).trans (congrArg (_ ≫ ·) (Prod.ext rfl (hom_ext ?_)))
    exact ofIso_renumber_refl b
  | a + 1, b => by
    refine (add_natural (strandsIso_add a b)).trans (congrArg (_ ≫ ·) (Prod.ext rfl (hom_ext ?_)))
    have h : (sideBySide (Cobordism.id (circles 1)) (Cobordism.id (circles (b + a)))).comp
        (Cobordism.ofIso (renumber (finCongr (Nat.add_assoc b a 1)))) =
          Cobordism.id (circles (b + (a + 1))) :=
      IsProduct.eq ((IsProduct.sideBySide (isProduct_id 1) (isProduct_id (b + a))).comp ⟨_, rfl⟩)
        (isProduct_id (b + (a + 1)))
    exact h

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A composite with isomorphisms in front and behind, carried along two further ones. -/
theorem conj_natural {P P' Q Q' R R' S S' : C} {J : P ≅ Q} {J' : P' ≅ Q'} {E : P ⟶ R} {E' : P' ⟶ R'}
    {u : Q ⟶ S} {u' : Q' ⟶ S'} {K : R ⟶ S} {K' : R' ⟶ S'} (h : J.hom ≫ u = E ≫ K)
    (h' : J'.hom ≫ u' = E' ≫ K') {L' : S' ⟶ R'} (hL : K' ≫ L' = 𝟙 _) {f : Q ⟶ Q'} {p : S ⟶ S'}
    (hf : f ≫ u' = u ≫ p) : (J.hom ≫ f ≫ J'.inv) ≫ E' = E ≫ K ≫ p ≫ L' := by
  have e : J'.inv ≫ E' = u' ≫ L' := by
    rw [Iso.inv_comp_eq, reassoc_of% h', hL, Category.comp_id]
  rw [Category.assoc, Category.assoc, e, reassoc_of% hf, reassoc_of% h]

/-- A generated morphism between tensor products of tensor powers of the pair has the value of its
surface. -/
theorem eq_value_of_blocks {a b a' b' : ℕ}
    {f : tensorPow (withCircle A).X a ⊗ tensorPow (withCircle A).X a' ⟶
      tensorPow (withCircle A).X b ⊗ tensorPow (withCircle A).X b'}
    (hf : IsGenerated (withCircle A).X (n := a' + a) (m := b' + b)
      ((tensorPowAdd (withCircle A).X a a').hom ≫ f ≫ (tensorPowAdd (withCircle A).X b b').inv))
    {g : tensorPow A.X a ⊗ tensorPow A.X a' ⟶ tensorPow A.X b ⊗ tensorPow A.X b'}
    {S : Cobordism (circles (a' + a)) (circles (b' + b))}
    (h : f ≫ ((strandsIso A b).hom ⊗ₘ (strandsIso A b').hom) =
      ((strandsIso A a).hom ⊗ₘ (strandsIso A a').hom) ≫
        Prod.mkHom g (homMk (l := of a ⊗ of a') (m := of b ⊗ of b') S)) :
    cobordismState A (a' + a) (b' + b) S =
      (tensorPowAdd A.X a a').hom ≫ g ≫ (tensorPowAdd A.X b b').inv := by
  refine eq_value_of_isGenerated A hf ((conj_natural (strandsIso_add A a a') (strandsIso_add A b b')
    (L' := Prod.mkHom (tensorPowAdd A.X b b').inv (𝟙 (of (b' + b)) : of b ⊗ of b' ⟶ of (b' + b)))
      ?_ h).trans (congrArg (_ ≫ ·) ?_))
  · exact Prod.ext (Iso.hom_inv_id _) (Category.id_comp _)
  · exact Prod.ext rfl ((Category.id_comp _).trans (Category.comp_id _))

/-- **The disjoint union**: the value of a disjoint union is the tensor product of the values. -/
theorem cobordismState_sideBySide {a b a' b' : ℕ} (S : Cobordism (circles a) (circles b))
    (T : Cobordism (circles a') (circles b')) :
    cobordismState A (a' + a) (b' + b) (sideBySide S T) = (tensorPowAdd A.X a a').hom ≫
      (cobordismState A a b S ⊗ₘ cobordismState A a' b' T) ≫ (tensorPowAdd A.X b b').inv := by
  refine eq_value_of_blocks A (f := cobordismState (withCircle A) a b S ⊗ₘ
    cobordismState (withCircle A) a' b' T)
      ((isGenerated_value (withCircle A) S).tensorHom (isGenerated_value (withCircle A) T)) ?_
  · rw [tensorHom_comp_tensorHom, value_withCircle, value_withCircle, ← tensorHom_comp_tensorHom]
    rfl

/-- **The twist**: the cylinders that exchange two collections of circles have the value of the
symmetry. -/
theorem cobordismState_swapBlocks (a b : ℕ) :
    cobordismState A (b + a) (a + b) (Cobordism.ofIso (renumber (swapBlocks a b))) =
      (tensorPowAdd A.X a b).hom ≫ (β_ (tensorPow A.X a) (tensorPow A.X b)).hom ≫
        (tensorPowAdd A.X b a).inv :=
  eq_value_of_blocks A (.perm (isStrandPerm_twist b a))
    (BraidedCategory.braiding_naturality _ _).symm

end Published3.Frobenius
