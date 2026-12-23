/-
The matrix model as a linear category, and its fusion channels.

* Entries of morphisms, the simple objects, the decomposition of every object into simple
  objects, finite biproducts.
* The basis vectors of the fusion channels of two simple objects, and the coefficients of the
  associativity morphism in these bases.
-/
import Canon.FusionMat.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

section LinearCategory

/-
The matrix model as a linear category: entries of morphisms, the simple objects, the
decomposition of every object into simple objects, finite biproducts.
-/

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

attribute [local instance] Obj.fintype

variable {k : Type v} [CommRing k] {S : Type u}

/-- Two morphisms with the same entries are equal. -/
theorem hom_ext {X Y : Obj k S} {f g : X ⟶ Y} (h : ∀ i j, f.1 i j = g.1 i j) : f = g :=
  Subtype.ext (Matrix.ext h)

/-- An entry of a morphism vanishes unless the two labels agree and are not `none`. -/
theorem val_eq_zero {X Y : Obj k S} (f : X ⟶ Y) {i : X.1} {j : Y.1}
    (h : ¬(X.2.2 i = Y.2.2 j ∧ X.2.2 i ≠ none)) : f.1 i j = 0 :=
  f.2 i j h

/-- The entries of a composite. -/
theorem comp_val {X Y Z : Obj k S} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.1) (l : Z.1) :
    (f ≫ g).1 i l = ∑ j, f.1 i j * g.1 j l :=
  rfl

/-- The entries of an identity morphism. -/
theorem id_val (X : Obj k S) (i j : X.1) :
    (𝟙 X : X ⟶ X).1 i j = if i = j ∧ X.2.2 i ≠ none then 1 else 0 :=
  rfl

/-- The entries of a sum of morphisms. -/
theorem add_val {X Y : Obj k S} (f g : X ⟶ Y) (i : X.1) (j : Y.1) :
    (f + g).1 i j = f.1 i j + g.1 i j :=
  rfl

/-- The entries of the zero morphism. -/
theorem zero_val {X Y : Obj k S} (i : X.1) (j : Y.1) : (0 : X ⟶ Y).1 i j = 0 :=
  rfl

/-- The entries of a scalar multiple of a morphism. -/
theorem smul_val {X Y : Obj k S} (c : k) (f : X ⟶ Y) (i : X.1) (j : Y.1) :
    (c • f).1 i j = c * f.1 i j :=
  rfl

/-- The entries of a finite sum of morphisms. -/
theorem sum_val {X Y : Obj k S} {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) (i : X.1)
    (j : Y.1) : (∑ a ∈ s, f a).1 i j = ∑ a ∈ s, (f a).1 i j := by
  have h : (∑ a ∈ s, f a).1 = ∑ a ∈ s, (f a).1 := map_sum (homSubmodule X Y).subtype f s
  rw [h, Matrix.sum_apply]

section Simple

/-- There is no non-zero morphism between the simple objects of two different labels. -/
theorem unitObj_hom_eq_zero {s t : S} (h : s ≠ t) (f : unitObj (k := k) s ⟶ unitObj t) :
    f = 0 :=
  hom_ext fun _ _ => val_eq_zero f fun hc => h (Option.some.inj hc.1)

/-- An endomorphism of a simple object is its only entry times the identity. -/
theorem unitObj_end_eq_smul (s : S) (f : unitObj (k := k) s ⟶ unitObj s)
    (i j : (unitObj (k := k) s).1) : f = f.1 i j • 𝟙 (unitObj s) := by
  refine hom_ext fun i' j' => ?_
  rw [smul_val, id_val, if_pos ⟨rfl, Option.some_ne_none s⟩, mul_one]
  rfl

/-- The only entry of a scalar multiple of the identity of a simple object is the scalar. -/
theorem unitObj_smul_id_val (s : S) (c : k) (i j : (unitObj (k := k) s).1) :
    (c • 𝟙 (unitObj (k := k) s)).1 i j = c := by
  rw [smul_val, id_val, if_pos ⟨rfl, Option.some_ne_none s⟩, mul_one]

end Simple

section Decomposition

variable (X : Obj k S)

/-- The inclusion of the summand of an object at an index of label `s`. -/
noncomputable def incl {s : S} {i : X.1} (h : X.2.2 i = some s) : unitObj s ⟶ X :=
  ⟨fun _ j => if j = i then 1 else 0, by
    intro _ j hc
    by_cases hj : j = i
    · subst hj
      exact absurd ⟨h.symm, Option.some_ne_none s⟩ hc
    · exact if_neg hj⟩

/-- The projection onto the summand of an object at an index of label `s`. -/
noncomputable def proj {s : S} {i : X.1} (h : X.2.2 i = some s) : X ⟶ unitObj s :=
  ⟨fun j _ => if j = i then 1 else 0, by
    intro j _ hc
    by_cases hj : j = i
    · subst hj
      exact absurd ⟨h, h ▸ Option.some_ne_none s⟩ hc
    · exact if_neg hj⟩

/-- The inclusion of a summand followed by its projection is the identity. -/
theorem incl_proj {s : S} {i : X.1} (h : X.2.2 i = some s) :
    incl X h ≫ proj X h = 𝟙 (unitObj s) := by
  refine hom_ext fun _ _ => ?_
  rw [comp_val, id_val, if_pos ⟨rfl, Option.some_ne_none s⟩, Finset.sum_eq_single i]
  · simp [incl, proj]
  · intro j _ hj
    simp [incl, hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The inclusion of a summand followed by the projection onto another summand is zero. -/
theorem incl_proj_of_ne {s t : S} {i j : X.1} (h : X.2.2 i = some s) (h' : X.2.2 j = some t)
    (hij : i ≠ j) : incl X h ≫ proj X h' = 0 := by
  refine hom_ext fun _ _ => ?_
  rw [comp_val, zero_val]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l = i
  · subst hl
    simp [proj, hij]
  · simp [incl, hl]

/-- The entries of a composite through a simple object. -/
theorem comp_unitObj_val {Y : Obj k S} {s : S} (f : X ⟶ unitObj s) (g : unitObj s ⟶ Y)
    (i : X.1) (j : Y.1) (p : (unitObj (k := k) s).1) : (f ≫ g).1 i j = f.1 i p * g.1 p j := by
  rw [comp_val]
  exact Fintype.sum_unique (ι := PUnit) fun q => f.1 i q * g.1 q j

/-- The label of an index whose label is not `none`. -/
def liveLabel (i : {i : X.1 // X.2.2 i ≠ none}) : S :=
  (X.2.2 i.1).get (Option.isSome_iff_ne_none.mpr i.2)

omit [CommRing k] in
/-- An index whose label is not `none` carries its label. -/
theorem liveLabel_spec (i : {i : X.1 // X.2.2 i ≠ none}) : X.2.2 i.1 = some (liveLabel X i) :=
  (Option.some_get _).symm

/-- Every object is the direct sum of its summands: the projections followed by the inclusions
add up to the identity. -/
theorem sum_proj_incl :
    ∑ i : {i : X.1 // X.2.2 i ≠ none}, proj X (liveLabel_spec X i) ≫ incl X (liveLabel_spec X i) =
      𝟙 X := by
  refine hom_ext fun a b => ?_
  rw [sum_val, id_val]
  have h : ∀ i : {i : X.1 // X.2.2 i ≠ none},
      (proj X (liveLabel_spec X i) ≫ incl X (liveLabel_spec X i)).1 a b =
        if a = i.1 ∧ b = i.1 then 1 else 0 := by
    intro i
    rw [comp_unitObj_val X _ _ a b PUnit.unit]
    by_cases h1 : a = i.1 <;> by_cases h2 : b = i.1 <;> simp [proj, incl, h1, h2]
  rw [Finset.sum_congr rfl fun i _ => h i]
  by_cases ha : X.2.2 a ≠ none
  · rw [Finset.sum_eq_single ⟨a, ha⟩]
    · by_cases hab : a = b
      · simp [hab, hab ▸ ha]
      · simp [hab, Ne.symm hab]
    · intro i _ hi
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hi (Subtype.ext h1.symm)
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  · rw [if_neg fun hc => ha hc.2]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨h1, -⟩
    exact ha (h1 ▸ i.2)

/-- Every object of the matrix model is the direct sum of a finite list of simple objects,
exhibited by inclusions and projections. -/
theorem exists_decomposition :
    ∃ (n : ℕ) (l : Fin n → S) (ι : ∀ i, unitObj (l i) ⟶ X) (π : ∀ i, X ⟶ unitObj (l i)),
      (∀ i, ι i ≫ π i = 𝟙 (unitObj (l i))) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ i, π i ≫ ι i = 𝟙 X := by
  let e := Fintype.equivFin {i : X.1 // X.2.2 i ≠ none}
  refine ⟨_, fun i => liveLabel X (e.symm i), fun i => incl X (liveLabel_spec X (e.symm i)),
    fun i => proj X (liveLabel_spec X (e.symm i)), fun i => incl_proj X _, fun i j hij => ?_, ?_⟩
  · refine incl_proj_of_ne X _ _ fun h => hij ?_
    exact e.symm.injective (Subtype.ext h)
  · rw [← sum_proj_incl X]
    exact Equiv.sum_comp e.symm fun i =>
      proj X (liveLabel_spec X i) ≫ incl X (liveLabel_spec X i)

end Decomposition

section Biproducts

open Limits

variable {J : Type} [Fintype J] (f : J → Obj k S)

/-- The direct sum of a finite family of objects: the disjoint union of the index types. -/
abbrev sumObj : Obj k S :=
  ⟨Σ j, (f j).1, inferInstance, fun p => (f p.1).2.2 p.2⟩

/-- The inclusion of a member of a finite family into the direct sum. -/
noncomputable def sumIncl (j : J) : f j ⟶ sumObj f :=
  ⟨fun i p => if p = ⟨j, i⟩ ∧ (f j).2.2 i ≠ none then 1 else 0, by
    intro i p hc
    refine if_neg ?_
    rintro ⟨rfl, hi⟩
    exact hc ⟨rfl, hi⟩⟩

/-- The projection of the direct sum of a finite family onto a member. -/
noncomputable def sumProj (j : J) : sumObj f ⟶ f j :=
  ⟨fun p i => if p = ⟨j, i⟩ ∧ (f j).2.2 i ≠ none then 1 else 0, by
    intro p i hc
    refine if_neg ?_
    rintro ⟨rfl, hi⟩
    exact hc ⟨rfl, hi⟩⟩

/-- The inclusion of a member followed by its projection is the identity. -/
theorem sumIncl_sumProj (j : J) : sumIncl f j ≫ sumProj f j = 𝟙 (f j) := by
  refine hom_ext fun i i' => ?_
  rw [comp_val, id_val, Finset.sum_eq_single ⟨j, i⟩]
  · by_cases hi : i = i'
    · subst hi
      by_cases hl : (f j).2.2 i = none <;> simp [sumIncl, sumProj, hl]
    · have h : ¬(⟨j, i⟩ : Σ j, (f j).1) = ⟨j, i'⟩ := fun h => hi (eq_of_heq (Sigma.mk.inj h).2)
      simp [sumIncl, sumProj, hi, h]
  · intro p _ hp
    simp [sumIncl, hp]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The inclusion of a member followed by the projection onto another member is zero. -/
theorem sumIncl_sumProj_of_ne {j j' : J} (h : j ≠ j') : sumIncl f j ≫ sumProj f j' = 0 := by
  refine hom_ext fun i i' => ?_
  rw [comp_val, zero_val]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h1 : p = ⟨j, i⟩
  · have h2 : ¬p = ⟨j', i'⟩ := by
      rintro rfl
      exact h (Sigma.mk.inj h1).1.symm
    simp [sumProj, h2]
  · simp [sumIncl, h1]

/-- The projections followed by the inclusions add up to the identity of the direct sum. -/
theorem sum_sumProj_sumIncl : ∑ j, sumProj f j ≫ sumIncl f j = 𝟙 (sumObj f) := by
  refine hom_ext fun p q => ?_
  obtain ⟨j, i⟩ := p
  rw [sum_val, id_val, Finset.sum_eq_single j]
  · rw [comp_val, Finset.sum_eq_single i]
    · by_cases hq : (⟨j, i⟩ : Σ j, (f j).1) = q
      · subst hq
        by_cases hl : (f j).2.2 i = none <;> simp [sumIncl, sumProj, sumObj, hl]
      · simp [sumIncl, sumProj, hq, Ne.symm hq]
    · intro i' _ hi'
      have h : ¬(⟨j, i⟩ : Σ j, (f j).1) = ⟨j, i'⟩ := fun h => hi' (eq_of_heq (Sigma.mk.inj h).2).symm
      simp [sumProj, h]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j' _ hj'
    rw [comp_val]
    refine Finset.sum_eq_zero fun i' _ => ?_
    have h : ¬(⟨j, i⟩ : Σ j, (f j).1) = ⟨j', i'⟩ := fun h => hj' (Sigma.mk.inj h).1.symm
    simp [sumProj, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The direct sum of a finite family with its inclusions and projections. -/
noncomputable def sumBicone : Bicone f where
  pt := sumObj f
  π := sumProj f
  ι := sumIncl f
  ι_π j j' := by
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl, eqToHom_refl]
      exact sumIncl_sumProj f j
    · rw [dif_neg h]
      exact sumIncl_sumProj_of_ne f h

/-- The matrix model has finite biproducts. -/
theorem hasFiniteBiproducts : HasFiniteBiproducts (Obj k S) where
  out _ := ⟨fun f => hasBiproduct_of_total (sumBicone f) (sum_sumProj_sumIncl f)⟩

end Biproducts

end FusionMat

end LinearCategory

section Channels

/-
The matrix model: the basis vectors of the fusion channels of two simple objects, and the
coefficients of the associativity morphism in these bases.
-/

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

attribute [local instance] Obj.fintype

variable {k : Type v} [CommRing k] {S : Type u}

section Index

/-- The only index of a simple object. -/
def star (s : S) : (unitObj (k := k) s).1 :=
  PUnit.unit

omit [CommRing k] in
/-- Every index of a simple object is its only index. -/
theorem eq_star {s : S} (i : (unitObj (k := k) s).1) : i = star s :=
  rfl

omit [CommRing k] in
/-- The label of the index of a simple object. -/
theorem unitObj_lbl (s : S) (i : (unitObj (k := k) s).1) : (unitObj (k := k) s).2.2 i = some s :=
  rfl

/-- A sum over the indices of a simple object has one term. -/
theorem sum_unitObj (s : S) (g : (unitObj (k := k) s).1 → k) : ∑ p, g p = g (star s) :=
  Fintype.sum_unique (ι := PUnit) g

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

/-- The index of a tensor product given by an index of each factor and a label. -/
def tidx {X Y : Obj k S} (i : X.1) (j : Y.1) (u : S) : (tensorObj N X Y).1 :=
  (i, j, u)

omit [CommRing k] [DecidableEq S] in
/-- Every index of a tensor product is a triple. -/
theorem exists_tidx {X Y : Obj k S} (p : (tensorObj N X Y).1) :
    ∃ i j u, p = tidx N i j u :=
  ⟨p.1, p.2.1, p.2.2, rfl⟩

omit [CommRing k] [DecidableEq S] in
/-- Two triples are equal exactly when their components are. -/
theorem tidx_inj {X Y : Obj k S} {i i' : X.1} {j j' : Y.1} {u u' : S} :
    tidx N i j u = tidx N i' j' u' ↔ i = i' ∧ j = j' ∧ u = u' := by
  constructor
  · intro h
    have h1 : (i, j, u) = (i', j', u') := h
    simpa using h1
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

omit [CommRing k] [DecidableEq S] in
/-- The label of an index of a tensor product. -/
theorem tensorObj_lbl_tidx {X Y : Obj k S} (i : X.1) (j : Y.1) (u : S) :
    (tensorObj N X Y).2.2 (tidx N i j u) = tensorLabel N (X.2.2 i) (Y.2.2 j) u :=
  rfl

omit [DecidableEq S] in
/-- A sum over the indices of a tensor product is a triple sum. -/
theorem sum_tensorObj {X Y : Obj k S} (g : (tensorObj N X Y).1 → k) :
    ∑ p, g p = ∑ i, ∑ j, ∑ u, g (tidx N i j u) :=
  (Fintype.sum_prod_type (f := fun p : X.1 × Y.1 × S => g p)).trans
    (Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type (f := fun q : Y.1 × S => g (i, q)))

end Index

section Entries

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

/-- The entries of the tensor product of two morphisms. -/
theorem tensorHom_tidx {X X' Y Y' : Obj k S} (f : X ⟶ X') (g : Y ⟶ Y') (i : X.1) (j : Y.1)
    (u : S) (i' : X'.1) (j' : Y'.1) (u' : S) :
    (tensorHom N f g).1 (tidx N i j u) (tidx N i' j' u') =
      if u = u' ∧ tensorLabel N (X.2.2 i) (Y.2.2 j) u ≠ none then f.1 i i' * g.1 j j' else 0 :=
  rfl

/-- The entries of the associativity morphism. -/
theorem assocHom_tidx (F : S → S → S → S → S → S → k) (X Y Z : Obj k S) (i i' : X.1)
    (j j' : Y.1) (l l' : Z.1) (x y v v' : S) :
    (assocHom N F X Y Z).1 (tidx N (tidx N i j x) l v) (tidx N i' (tidx N j' l' y) v') =
      if i = i' ∧ j = j' ∧ l = l' ∧ v = v' then adm N F (X.2.2 i) (Y.2.2 j) (Z.2.2 l) v x y
      else 0 :=
  rfl

/-- The entries of the unit morphism `X ⟶ 𝟙 ⊗ X`. -/
theorem lUnitorInv_tidx (e : S) (X : Obj k S) (i i' : X.1) (p : (unitObj (k := k) e).1) (u : S) :
    (lUnitorInv N e X).1 i' (tidx N p i u) = if i = i' ∧ X.2.2 i = some u ∧ N e u u then 1 else 0 :=
  rfl

/-- The entries of the unit morphism `X ⟶ X ⊗ 𝟙`. -/
theorem rUnitorInv_tidx (e : S) (X : Obj k S) (i i' : X.1) (p : (unitObj (k := k) e).1) (u : S) :
    (rUnitorInv N e X).1 i' (tidx N i p u) = if i = i' ∧ X.2.2 i = some u ∧ N u e u then 1 else 0 :=
  rfl

end Entries

section Channel

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

/-- The basis vector of the channel `u` of `s ⊗ t`: the inclusion of the simple object `u` as
the summand `u` of the tensor product of the simple objects `s` and `t`, and zero when `u` is
not admissible. -/
noncomputable def vec (s t u : S) : unitObj (k := k) u ⟶ tensorObj N (unitObj s) (unitObj t) :=
  ⟨fun _ p => if p.2.2 = u ∧ N s t u then 1 else 0, by
    intro i p hc
    refine if_neg fun h => hc ?_
    obtain ⟨i', j', u'⟩ := p
    obtain ⟨rfl, hN⟩ := h
    refine ⟨?_, Option.some_ne_none _⟩
    change some u' = tensorLabel N (some s) (some t) u'
    simp [tensorLabel, hN]⟩

/-- The dual basis vector of the channel `u` of `s ⊗ t`: the projection of the tensor product
of the simple objects `s` and `t` onto its summand `u`, and zero when `u` is not admissible. -/
noncomputable def covec (s t u : S) : tensorObj N (unitObj s) (unitObj t) ⟶ unitObj (k := k) u :=
  ⟨fun p _ => if p.2.2 = u ∧ N s t u then 1 else 0, by
    intro p i hc
    refine if_neg fun h => hc ?_
    obtain ⟨i', j', u'⟩ := p
    obtain ⟨rfl, hN⟩ := h
    have h1 : tensorLabel N (some s) (some t) u' = some u' := by simp [tensorLabel, hN]
    refine ⟨h1, ?_⟩
    change tensorLabel N (some s) (some t) u' ≠ none
    rw [h1]
    exact Option.some_ne_none _⟩

/-- The entries of a basis vector. -/
theorem vec_val (s t u : S) (i : (unitObj (k := k) u).1) (a : (unitObj (k := k) s).1)
    (b : (unitObj (k := k) t).1) (c : S) :
    (vec N s t u).1 i (tidx N a b c) = if c = u ∧ N s t u then 1 else 0 :=
  rfl

/-- The entries of a dual basis vector. -/
theorem covec_val (s t u : S) (i : (unitObj (k := k) u).1) (a : (unitObj (k := k) s).1)
    (b : (unitObj (k := k) t).1) (c : S) :
    (covec N s t u).1 (tidx N a b c) i = if c = u ∧ N s t u then 1 else 0 :=
  rfl

/-- The basis vector of a channel that is not admissible is zero. -/
theorem vec_eq_zero {s t u : S} (h : ¬N s t u) : vec (k := k) N s t u = 0 := by
  refine hom_ext fun i p => ?_
  obtain ⟨a, b, c, rfl⟩ := exists_tidx N p
  rw [vec_val, zero_val, if_neg fun hc => h hc.2]

/-- The dual basis vector of a channel that is not admissible is zero. -/
theorem covec_eq_zero {s t u : S} (h : ¬N s t u) : covec (k := k) N s t u = 0 := by
  refine hom_ext fun p i => ?_
  obtain ⟨a, b, c, rfl⟩ := exists_tidx N p
  rw [covec_val, zero_val, if_neg fun hc => h hc.2]

omit [DecidableEq S] in
/-- The entries of a composite through the tensor product of two simple objects. -/
theorem comp_tensor_val {X Y : Obj k S} (s t : S) (f : X ⟶ tensorObj N (unitObj s) (unitObj t))
    (g : tensorObj N (unitObj s) (unitObj t) ⟶ Y) (i : X.1) (j : Y.1) :
    (f ≫ g).1 i j = ∑ c, f.1 i (tidx N (star s) (star t) c) * g.1 (tidx N (star s) (star t) c) j := by
  rw [comp_val, sum_tensorObj, sum_unitObj, sum_unitObj]

/-- A basis vector followed by its dual basis vector is the identity. -/
theorem vec_covec {s t u : S} (h : N s t u) :
    vec (k := k) N s t u ≫ covec N s t u = 𝟙 (unitObj u) := by
  refine hom_ext fun i j => ?_
  rw [comp_tensor_val, id_val, if_pos ⟨rfl, Option.some_ne_none u⟩]
  simp [vec_val, covec_val, h]

/-- The dual basis vectors followed by the basis vectors add up to the identity of the tensor
product of two simple objects. -/
theorem sum_covec_vec (s t : S) :
    ∑ u, covec (k := k) N s t u ≫ vec N s t u = 𝟙 (tensorObj N (unitObj s) (unitObj t)) := by
  refine hom_ext fun p q => ?_
  obtain ⟨a, b, c, rfl⟩ := exists_tidx N p
  obtain ⟨a', b', c', rfl⟩ := exists_tidx N q
  rw [sum_val, id_val, tensorObj_lbl_tidx, unitObj_lbl, unitObj_lbl]
  have h : ∀ u, (covec (k := k) N s t u ≫ vec N s t u).1 (tidx N a b c) (tidx N a' b' c') =
      if c = u ∧ c' = u ∧ N s t u then 1 else 0 := by
    intro u
    rw [comp_unitObj_val _ _ _ _ _ (star u), covec_val, vec_val]
    by_cases h1 : c = u <;> by_cases h2 : c' = u <;> by_cases h3 : N s t u <;> simp [h1, h2, h3]
  have h1 : tensorLabel N (some s) (some t) c ≠ none ↔ N s t c := by
    by_cases hN : N s t c <;> simp [tensorLabel, hN]
  have h2 : (tidx N a b c = tidx N a' b' c' ∧ tensorLabel N (some s) (some t) c ≠ none) ↔
      (c = c ∧ c' = c ∧ N s t c) := by
    rw [h1, tidx_inj, eq_star a, eq_star a', eq_star b, eq_star b']
    constructor
    · rintro ⟨⟨-, -, h2⟩, h3⟩
      exact ⟨rfl, h2.symm, h3⟩
    · rintro ⟨-, h2, h3⟩
      exact ⟨⟨rfl, rfl, h2.symm⟩, h3⟩
  rw [Finset.sum_congr rfl fun u _ => h u, Finset.sum_eq_single c]
  · by_cases h3 : c = c ∧ c' = c ∧ N s t c
    · rw [if_pos h3, if_pos (h2.mpr h3)]
    · rw [if_neg h3, if_neg fun h4 => h3 (h2.mp h4)]
  · intro u _ hu
    exact if_neg fun hc => hu hc.1.symm
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- The basis vector of the channel `s` of `e ⊗ s` is the unit morphism `s ⟶ e ⊗ s`. -/
theorem vec_left (e s : S) : vec (k := k) N e s s = lUnitorInv N e (unitObj s) := by
  refine hom_ext fun i p => ?_
  obtain ⟨a, b, c, rfl⟩ := exists_tidx N p
  rw [vec_val, lUnitorInv_tidx, unitObj_lbl]
  by_cases h : c = s
  · subst h
    simp [eq_star i, eq_star b]
  · simp [h, Ne.symm h]

/-- The basis vector of the channel `s` of `s ⊗ e` is the unit morphism `s ⟶ s ⊗ e`. -/
theorem vec_right (e s : S) : vec (k := k) N s e s = rUnitorInv N e (unitObj s) := by
  refine hom_ext fun i p => ?_
  obtain ⟨a, b, c, rfl⟩ := exists_tidx N p
  rw [vec_val, rUnitorInv_tidx, unitObj_lbl]
  by_cases h : c = s
  · subst h
    simp [eq_star i, eq_star a]
  · simp [h, Ne.symm h]

/-- The entries of the left-nested basis vector of the channel `x`. -/
theorem vec_tensorHom_val (s t u v x : S) (i : (unitObj (k := k) v).1)
    (a : (unitObj (k := k) s).1) (b : (unitObj (k := k) t).1) (l : (unitObj (k := k) u).1)
    (c d : S) :
    (vec N x u v ≫ tensorHom N (vec N s t x) (𝟙 (unitObj u))).1 i (tidx N (tidx N a b c) l d) =
      if c = x ∧ d = v ∧ N s t x ∧ N x u v then 1 else 0 := by
  rw [comp_tensor_val, Finset.sum_eq_single v]
  · rw [vec_val, tensorHom_tidx, vec_val, id_val, unitObj_lbl, unitObj_lbl]
    by_cases h1 : N x u v <;> by_cases h2 : N s t x <;> by_cases h3 : c = x <;>
      by_cases h4 : d = v <;> simp [tensorLabel, h1, h2, h3, h4, eq_star l, eq_comm (a := v)]
  · intro c' _ hc'
    rw [vec_val, if_neg fun h => hc' h.1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- The entries of the right-nested dual basis vector of the channel `y`. -/
theorem tensorHom_covec_val (s t u v y : S) (j : (unitObj (k := k) v).1)
    (a : (unitObj (k := k) s).1) (b : (unitObj (k := k) t).1) (l : (unitObj (k := k) u).1)
    (c d : S) :
    (tensorHom N (𝟙 (unitObj s)) (covec N t u y) ≫ covec N s y v).1 (tidx N a (tidx N b l c) d) j =
      if c = y ∧ d = v ∧ N t u y ∧ N s y v then 1 else 0 := by
  rw [comp_tensor_val, Finset.sum_eq_single v]
  · rw [covec_val, tensorHom_tidx, covec_val, id_val, unitObj_lbl, tensorObj_lbl_tidx, unitObj_lbl,
      unitObj_lbl]
    by_cases h1 : N s y v <;> by_cases h2 : N t u y <;> by_cases h3 : c = y <;>
      by_cases h4 : d = v <;> simp [tensorLabel, h1, h2, h3, h4, eq_star a]
  · intro c' _ hc'
    rw [covec_val, if_neg fun h => hc' h.1, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ v) h

omit [DecidableEq S] in
/-- The entries of a composite through a left-nested tensor product of three simple objects. -/
theorem comp_left_val {X Y : Obj k S} (s t u : S)
    (f : X ⟶ tensorObj N (tensorObj N (unitObj s) (unitObj t)) (unitObj u))
    (g : tensorObj N (tensorObj N (unitObj s) (unitObj t)) (unitObj u) ⟶ Y) (i : X.1) (j : Y.1) :
    (f ≫ g).1 i j = ∑ c, ∑ d, f.1 i (tidx N (tidx N (star s) (star t) c) (star u) d) *
      g.1 (tidx N (tidx N (star s) (star t) c) (star u) d) j := by
  rw [comp_val, sum_tensorObj, sum_tensorObj]
  simp only [sum_unitObj]

omit [DecidableEq S] in
/-- The entries of a composite through a right-nested tensor product of three simple
objects. -/
theorem comp_right_val {X Y : Obj k S} (s t u : S)
    (f : X ⟶ tensorObj N (unitObj s) (tensorObj N (unitObj t) (unitObj u)))
    (g : tensorObj N (unitObj s) (tensorObj N (unitObj t) (unitObj u)) ⟶ Y) (i : X.1) (j : Y.1) :
    (f ≫ g).1 i j = ∑ c, ∑ d, f.1 i (tidx N (star s) (tidx N (star t) (star u) c) d) *
      g.1 (tidx N (star s) (tidx N (star t) (star u) c) d) j := by
  rw [comp_val, sum_tensorObj, sum_unitObj, sum_tensorObj, sum_unitObj, sum_unitObj]

/-- The coefficients of the associativity morphism of the matrix model in the bases of the
fusion channels are the F-symbols on admissible labels, and zero otherwise. -/
theorem vec_assocHom_covec (F : S → S → S → S → S → S → k) (s t u v x y : S) :
    (vec N x u v ≫ tensorHom N (vec N s t x) (𝟙 (unitObj u))) ≫
        assocHom N F (unitObj s) (unitObj t) (unitObj u) ≫
          tensorHom N (𝟙 (unitObj s)) (covec N t u y) ≫ covec N s y v =
      (if N s t x ∧ N x u v ∧ N t u y ∧ N s y v then F s t u v x y else 0) • 𝟙 (unitObj v) := by
  refine hom_ext fun i j => ?_
  rw [comp_left_val, unitObj_smul_id_val, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single v]
    · rw [vec_tensorHom_val, comp_right_val, Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single v]
        · have hadm : adm N F (some s) (some t) (some u) v x y =
              if N s t x ∧ N x u v ∧ N t u y ∧ N s y v then F s t u v x y else 0 := rfl
          rw [assocHom_tidx, tensorHom_covec_val, unitObj_lbl, unitObj_lbl, unitObj_lbl, hadm]
          by_cases h1 : N s t x <;> by_cases h2 : N x u v <;> by_cases h3 : N t u y <;>
            by_cases h4 : N s y v <;> simp [h1, h2, h3, h4]
        · intro d _ hd
          rw [tensorHom_covec_val, if_neg fun h => hd h.2.1, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ v) h
      · intro c _ hc
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [tensorHom_covec_val, if_neg fun h => hc h.1, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ y) h
    · intro d _ hd
      rw [vec_tensorHom_val, if_neg fun h => hd h.2.1, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ v) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [vec_tensorHom_val, if_neg fun h => hc h.1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

end Channel

end FusionMat

end Channels
