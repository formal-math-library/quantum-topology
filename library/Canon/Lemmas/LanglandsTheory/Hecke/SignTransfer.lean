import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalOver
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Signs pass along universal arrows

Let a transformation of the identity of a category of operators act by minus one on one member of
a tuple and trivially on the others.  As the tensor product is additive in each variable it acts
by minus one on the product of the tuple.  So when an arrow from the tuple to the image of an
object under a map of categories of operators is universal, an intertwined transformation acts by
minus one on that object: push-forwards keep the sign.

## Main results

* `LanglandsTheory.Hecke.transHom_eq_neg_of_tuple`: the sign of a product.
* `LanglandsTheory.Hecke.transHom_eq_neg_of_isUniversalOver`: **universal arrows keep signs**.
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

/-- The endomorphism of an object over `{*, 1}` of a transformation of the identity that lies
over identities. -/
def transHom (t : 𝟭 E ⟶ 𝟭 E) (ht : ∀ a, P.map (t.app a) = 𝟙 _) (c : Colour P) : c ⟶ c :=
  ⟨t.app c.1, IsHomLift.of_fac' P _ _ c.2 c.2 (by rw [ht]; simp)⟩

/-- The underlying morphism of the endomorphism is the component of the transformation. -/
@[simp]
theorem transHom_val (t : 𝟭 E ⟶ 𝟭 E) (ht : ∀ a, P.map (t.app a) = 𝟙 _) (c : Colour P) :
    (transHom t ht c).1 = t.app c.1 :=
  rfl

/-- Minus the identity of an object over `{*, 1}`, for an additive structure on these objects. -/
def negId (hP : IsOperatorCategory P) [Preadditive (Colours hP)] (c : Colour P) : c ⟶ c :=
  (fun A : Colours hP => -𝟙 A) c

variable (hP : IsOperatorCategory P) [Preadditive (Colours hP)]
  [MonoidalPreadditive (Colours hP)] (t : 𝟭 E ⟶ 𝟭 E) (ht : ∀ a, P.map (t.app a) = 𝟙 _)

/-- **The sign of a product**: if the transformation is minus one on one member of a tuple and
trivial on the others it is minus one on the target of a universal arrow that merges the
tuple. -/
theorem transHom_eq_neg_of_tuple {n : ℕ} {x : E} {z : Fin n → Colour P}
    {π : ∀ i, x ⟶ (z i).1} (hπ : IsOperatorTuple P π) (hx : P.obj x = FinPtd.of n)
    {T : Colour P} {m : x ⟶ T.1} (hm : IsUniversalArrow P m)
    (hsel : ∀ i : Fin n, (eqToHom hx.symm ≫ selection m) i = some (0 : Fin 1))
    (j : Fin n) (hj : transHom t ht (z j) = negId hP (z j))
    (hne : ∀ i, i ≠ j → t.app (z i).1 = 𝟙 _) :
    transHom t ht T = negId hP T := by
  classical
  -- the tuple of the other members
  let s : Finset (Fin n) := Finset.univ.erase j
  let e : Fin s.card → Fin n := fun a => s.orderEmbOfFin rfl a
  have he : ∀ a, e a ≠ j := fun a => Finset.ne_of_mem_erase (s.orderEmbOfFin_mem rfl a)
  obtain ⟨x', π', hx', hπ'⟩ := hP.exists_tuple (fun a => (z (e a)).1) fun a => (z (e a)).2
  have hdis : ∀ a b, a ≠ b → Disjoint (selection (π (e a))) (selection (π (e b))) := fun a b h =>
    by
      rw [selection_proj (x := z) hπ hx (e a), selection_proj (x := z) hπ hx (e b)]
      exact (disjoint_rho fun h' => h ((s.orderEmbOfFin rfl).injective h')).comp _
  obtain ⟨h, hh⟩ := exists_into_tuple hP (x := fun a => z (e a)) hπ' hx' (fun a => π (e a)) hdis
  have htx' : t.app x' = 𝟙 x' := hπ'.hom_ext hP hx' fun a => by
    refine (t.naturality (π' a)).symm.trans ?_
    simp [hne _ (he a)]
  have huh : IsUniversalArrow P h :=
    hπ'.isUniversalArrow_of_components hP hx' h fun a => (hh a).symm ▸ hπ.isUniversalArrow (e a)
  -- their product, on which the transformation is trivial
  let χ : P.obj x' ⟶ FinPtd.of.{w} 1 := eqToHom hx' ≫ FinPtd.fold.{w} s.card
  let Q : Colour P := liftColour hP x' χ
  let q : x' ⟶ Q.1 := liftOp hP x' χ
  have hq : IsUniversalArrow P q := isUniversalArrow_liftOp hP x' χ
  have htQ : t.app Q.1 = 𝟙 Q.1 := hq.hom_ext ((ht _).trans (P.map_id _).symm) (by
    refine (t.naturality q).trans ?_
    simp [htx'])
  -- the pairing
  have hρh : ∀ a, P.map h ≫ eqToHom hx' ≫ FinPtd.rho.{w} s.card a =
      eqToHom hx ≫ FinPtd.rho.{w} n (e a) := fun a => by
    rw [← selection_proj (x := fun a => z (e a)) hπ' hx' a]
    refine (selection_comp (x := z (e a)) h (π' a)).symm.trans ?_
    rw [hh a]
    exact selection_proj (x := z) hπ hx (e a)
  have hhfold : P.map h ≫ eqToHom hx' ≫ FinPtd.fold.{w} s.card =
      eqToHom hx ≫ (fun i : Fin n => if i = j then none else some (0 : Fin 1) :
        FinPtd.of.{w} n ⟶ FinPtd.of 1) := by
    rw [← cancel_epi (eqToHom hx.symm)]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hl : ∀ a, (eqToHom hx.symm ≫ P.map h ≫ eqToHom hx') ≫ FinPtd.rho.{w} s.card a =
        FinPtd.rho.{w} n (e a) := fun a => by
      simp only [Category.assoc, hρh a, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (eqToHom _), ← Category.assoc, Category.assoc (eqToHom _)]
    revert hl
    generalize (eqToHom hx.symm ≫ P.map h ≫ eqToHom hx') = g
    intro hl
    funext i
    change (g i).bind (FinPtd.fold.{w} s.card) = _
    by_cases hij : i = j
    · rw [if_pos hij]
      rcases hg : g i with _ | a
      · rfl
      · have := congrFun (hl a) i
        change (g i).bind (FinPtd.rho.{w} s.card a) = FinPtd.rho.{w} n (e a) i at this
        rw [hg, Option.bind_some] at this
        simp [FinPtd.rho, hij, (he a).symm] at this
    · rw [if_neg hij]
      have hi : i ∈ Set.range e := by
        rw [show Set.range e = (s : Set (Fin n)) from s.range_orderEmbOfFin rfl]
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
      obtain ⟨a, rfl⟩ := hi
      have := congrFun (hl a) (e a)
      change (g (e a)).bind (FinPtd.rho.{w} s.card a) = FinPtd.rho.{w} n (e a) (e a) at this
      rcases hg : g (e a) with _ | b
      · simp [hg, FinPtd.rho] at this
      · simp [FinPtd.fold]
  have hselq : selection (h ≫ q) = eqToHom hx ≫
      (fun i : Fin n => if i = j then none else some (0 : Fin 1) :
        FinPtd.of.{w} n ⟶ FinPtd.of 1) := by
    rw [selection_comp, selection_liftOp]
    exact hhfold
  have H : Disjoint (selection (π j)) (selection (h ≫ q)) := by
    rw [selection_proj (x := z) hπ hx j, hselq]
    refine Disjoint.comp ?_ _
    intro i
    by_cases hij : i = j <;> simp [FinPtd.rho, hij]
  let c : x ⟶ (tensorColour hP (z j) Q).1 := combine hP (π j) (h ≫ q) H
  have hc : IsUniversalArrow P c :=
    isUniversalArrow_combine hP H (hπ.isUniversalArrow j) (huh.comp hq)
  have hcm : selection c = selection m := by
    rw [selection_combine, selection_proj (x := z) hπ hx j, hselq, ← comp_union,
      ← cancel_epi (eqToHom hx.symm)]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    funext i
    rw [hsel i]
    by_cases hij : i = j <;> simp [union, FinPtd.rho, hij]
  let ι : tensorColour hP (z j) Q ≅ T := descIso hc hm hcm
  -- minus one on the pair
  have htQ' : transHom t ht Q = 𝟙 Q := Subtype.ext htQ
  have htp : transHom t ht (tensorColour hP (z j) Q) =
      tensorMap hP (transHom t ht (z j)) (transHom t ht Q) := by
    refine colourHom_ext hc ?_
    refine (show c ≫ t.app _ = t.app x ≫ c from t.naturality c).trans ?_
    refine Eq.trans ?_ (combine_tensorMap hP _ _ H _ _).symm
    refine (comp_combine hP _ _ _ _).trans (combine_congr hP ?_ ?_ _)
    · exact (t.naturality (π j)).symm
    · exact (t.naturality (h ≫ q)).symm
  have hneg : ∀ A B : Colours hP,
      MonoidalCategoryStruct.tensorHom (C := Colours hP) (-𝟙 A) (𝟙 B) = -𝟙 (A ⊗ B) := fun A B => by
    rw [tensorHom_id]
    change (tensorRight B).map (-𝟙 A) = -𝟙 ((tensorRight B).obj A)
    rw [Functor.map_neg, CategoryTheory.Functor.map_id]
  have key : ∀ {A B : Colours hP} (i : A ≅ B) (a : A ⟶ A) (b : B ⟶ B),
      i.hom ≫ b = a ≫ i.hom → a = -𝟙 A → b = -𝟙 B := by
    rintro A B i a b hab rfl
    rw [← cancel_epi i.hom, hab]
    simp
  have hnat : ι.hom ≫ transHom t ht T = transHom t ht _ ≫ ι.hom :=
    Subtype.ext (t.naturality ι.hom.1)
  exact key ⟨ι.hom, ι.inv, ι.hom_inv_id, ι.inv_hom_id⟩ _ _ hnat
    ((htp.trans (by rw [hj, htQ']; rfl)).trans (hneg (z j) Q))

variable {E' : Type u'} [Category.{v'} E'] {Q : E' ⥤ FinPtd.{w}} (hQ : IsOperatorCategory Q)
  [Preadditive (Colours hQ)] (R : OperatorMap Q P) [(colourFunctor hQ hP R).Additive]
  (t' : 𝟭 E' ⟶ 𝟭 E') (ht' : ∀ a, Q.map (t'.app a) = 𝟙 _)

/-- **Universal arrows keep signs**: if an arrow from a tuple to the image of an object is
universal and a transformation is minus one on one member and trivial on the others, a
transformation intertwined with it is minus one on the object. -/
theorem transHom_eq_neg_of_isUniversalOver
    (hR : ∀ b, R.functor.map (t'.app b) = t.app (R.functor.obj b))
    {n : ℕ} {x : E} {z : Fin n → Colour P} {π : ∀ i, x ⟶ (z i).1} (hπ : IsOperatorTuple P π)
    (hx : P.obj x = FinPtd.of n) {φ : FinPtd.of.{w} n ⟶ FinPtd.of 1}
    (hφ : ∀ i : Fin n, φ i = some (0 : Fin 1))
    {y : Colour Q} (θ : x ⟶ R.functor.obj y.1) (hθ : P.IsHomLift φ θ)
    (hu : IsUniversalOver P Q R.functor φ (𝟙 (FinPtd.of.{w} 1)) θ)
    (j : Fin n) (hj : transHom t ht (z j) = negId hP (z j))
    (hne : ∀ i, i ≠ j → t.app (z i).1 = 𝟙 _) :
    transHom t' ht' y = negId hQ y := by
  let T : Colour P := liftColour hP x (eqToHom hx ≫ φ)
  let m : x ⟶ T.1 := liftOp hP x (eqToHom hx ≫ φ)
  have hm : IsUniversalArrow P m := isUniversalArrow_liftOp hP _ _
  have hselm : selection m = eqToHom hx ≫ φ := selection_liftOp hP _ _
  have hT := transHom_eq_neg_of_tuple hP t ht hπ hx hm
    (fun i => by
      rw [hselm, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      exact hφ i) j hj hne
  let θ' : T ⟶ R.colour y := desc hm (y := R.colour y) θ
    (hselm.trans (by simp [selection, IsHomLift.fac' P φ θ]))
  have hθ' : m ≫ θ'.1 = θ := fac_desc
  let N : R.colour y ⟶ R.colour y := (colourFunctor hQ hP R).map (negId hQ y)
  have hN : N = negId hP (R.colour y) := by
    have key : ∀ A : Colours hQ, (colourFunctor hQ hP R).map (-𝟙 A) =
        -𝟙 ((colourFunctor hQ hP R).obj A) := fun A => by
      rw [Functor.map_neg, CategoryTheory.Functor.map_id]
    exact key y
  have hcomm : transHom t ht T ≫ θ' = θ' ≫ N := by
    have key : ∀ {A B : Colours hP} (f : A ⟶ B), (-𝟙 A) ≫ f = f ≫ (-𝟙 B) := fun f => by simp
    rw [hT, hN]
    dsimp only [negId]
    exact key (A := T) (B := R.colour y) θ'
  have h₁ : θ ≫ R.functor.map (transHom t' ht' y).1 = θ ≫ N.1 := by
    rw [transHom_val, hR, ← hθ', Category.assoc, Category.assoc]
    exact congrArg (m ≫ ·) ((t.naturality θ'.1).trans (congrArg Subtype.val hcomm))
  refine Subtype.ext ?_
  obtain ⟨f, -, huniq⟩ := hu (θ ≫ N.1) (by
    have := N.2
    exact IsHomLift.comp P φ (𝟙 _) θ N.1)
  exact (huniq _ ⟨(transHom t' ht' y).2, h₁⟩).trans (huniq _ ⟨(negId hQ y).2, rfl⟩).symm

end LanglandsTheory.Hecke
