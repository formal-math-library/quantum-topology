import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.FurtherNotions.CharacterDual.ExactSequence
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Representing cohomological functors by attaching cells

Let `C` be an additive category with coproducts and a self-equivalence `S`, in which every map
`X ⟶ Y` begins an exact sequence `X ⟶ Y ⟶ Z ⟶ S X ⟶ S Y`, and whose zero objects are detected by a
small family of compact objects that is stable under `S`. A contravariant additive functor to
abelian groups that is exact on these sequences and takes coproducts to products is representable:
one attaches cells for all elements on the generators, kills the relations one step after another,
and takes the telescope (Brown).

## Main results

* `FurtherNotions.CharacterDual.IsCohomological`: the functors that are represented.
* `FurtherNotions.CharacterDual.exists_representation`: they are representable.
-/

universe w t v u

open CategoryTheory Category Limits Opposite Triangulated.CompactThick

namespace FurtherNotions.CharacterDual

variable {C : Type u} [Category.{v} C] [Preadditive C] (S : C ⥤ C)

/-- A contravariant functor to abelian groups is cohomological when it is exact at the second term
of every exact sequence and takes coproducts to products. -/
structure IsCohomological [HasCoproducts.{w} C] (H : Cᵒᵖ ⥤ AddCommGrpCat.{t}) : Prop where
  exact : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ S.obj X}, IsExact S f g δ →
    ∀ y : H.obj (op Y), (H.map f.op).hom y = 0 → ∃ z, (H.map g.op).hom z = y
  sum_ext : ∀ {J : Type w} (X : J → C) (y : H.obj (op (∐ X))),
    (∀ j, (H.map (Sigma.ι X j).op).hom y = 0) → y = 0
  exists_sum : ∀ {J : Type w} (X : J → C) (x : ∀ j, H.obj (op (X j))),
    ∃ y : H.obj (op (∐ X)), ∀ j, (H.map (Sigma.ι X j).op).hom y = x j

variable {S}

/-- The maps into an object form a cohomological functor. -/
theorem isCohomological_yoneda [HasCoproducts.{w} C] (R : C) :
    IsCohomological.{w} S (preadditiveYoneda.obj R) where
  exact h := h.out₁
  sum_ext _ _ hy := Sigma.hom_ext _ _ fun j => (hy j).trans comp_zero.symm
  exists_sum _ x := ⟨Sigma.desc x, fun j => Sigma.ι_desc x j⟩

section Pull

variable {H : Cᵒᵖ ⥤ AddCommGrpCat.{t}} [H.Additive] {R : C} (r : H.obj (op R))

/-- The homomorphism that an element of `H R` gives from the maps `X ⟶ R` to `H X`. -/
def pull (X : C) : (X ⟶ R) →+ H.obj (op X) :=
  AddMonoidHom.mk' (fun f => (H.map f.op).hom r) fun f g => by
    rw [op_add, H.map_add]
    rfl

/-- Pulling back along a composite. -/
theorem pull_comp {X Y : C} (f : X ⟶ Y) (a : Y ⟶ R) :
    pull r X (f ≫ a) = (H.map f.op).hom (pull r Y a) := by
  change (H.map (f ≫ a).op).hom r = (H.map f.op).hom ((H.map a.op).hom r)
  rw [op_comp, H.map_comp]
  rfl

/-- An isomorphism carries the bijectivity of `pull` along. -/
theorem bijective_pull_of_iso {X Y : C} (e : X ≅ Y) (h : Function.Bijective (pull r X)) :
    Function.Bijective (pull r Y) := by
  have inj (Z : C) (a : Z ⟶ R) (W : C) (i : W ≅ Z) (ha : pull r Z a = 0)
      (hW : Function.Injective (pull r W)) : a = 0 := by
    rw [← cancel_epi i.hom, comp_zero]
    refine hW ?_
    rw [pull_comp, ha, map_zero, map_zero]
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => inj Y a X e ha h.1, fun y => ?_⟩
  obtain ⟨a, ha⟩ := h.2 ((H.map e.hom.op).hom y)
  refine ⟨e.inv ≫ a, ?_⟩
  rw [pull_comp, ha]
  change (H.map e.hom.op ≫ H.map e.inv.op).hom y = y
  rw [← H.map_comp, ← op_comp, e.inv_hom_id, op_id, H.map_id]
  rfl

/-- `pull` is bijective on a coproduct when it is bijective on the summands. -/
theorem bijective_pull_sum [HasCoproducts.{w} C] (hH : IsCohomological.{w} S H) {J : Type w}
    (X : J → C) (h : ∀ j, Function.Bijective (pull r (X j))) :
    Function.Bijective (pull r (∐ X)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => Sigma.hom_ext _ _ fun j => ?_, fun y => ?_⟩
  · rw [comp_zero]
    refine (h j).1 ?_
    rw [pull_comp, ha, map_zero, map_zero]
  · choose a ha using fun j => (h j).2 ((H.map (Sigma.ι X j).op).hom y)
    refine ⟨Sigma.desc a, sub_eq_zero.1 (hH.sum_ext X _ fun j => ?_)⟩
    rw [map_sub, ← pull_comp, Sigma.ι_desc, ha, sub_self]

/-- The five lemma: `pull` is bijective at the third term of an exact sequence when it is
bijective at its neighbours. -/
theorem bijective_pull_cone [HasCoproducts.{w} C] [S.IsEquivalence] (hH : IsCohomological.{w} S H)
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ S.obj X} (h : IsExact S f g δ)
    (hX : Function.Bijective (pull r X)) (hY : Function.Bijective (pull r Y))
    (hX' : Function.Bijective (pull r (S.obj X))) (hY' : Function.Bijective (pull r (S.obj Y))) :
    Function.Bijective (pull r Z) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := h.out₂ b (hY.1 (by rw [pull_comp, hb, map_zero, map_zero]))
    obtain ⟨y', hy'⟩ := hH.exact h.rotate.rotate (pull r _ c) (by rw [← pull_comp, hb])
    obtain ⟨e, rfl⟩ := hY'.2 y'
    have : c = S.map f ≫ e := hX'.1 (by rw [pull_comp, hy'])
    rw [this, ← assoc, h.comp₃, zero_comp]
  · obtain ⟨a, ha⟩ := hY.2 ((H.map g.op).hom y)
    obtain ⟨b, rfl⟩ := h.out₁ a (hX.1 (by
      rw [pull_comp, ha, map_zero]
      change (H.map g.op ≫ H.map f.op).hom y = 0
      rw [← H.map_comp, ← op_comp, h.comp₁, op_zero, H.map_zero]
      rfl))
    obtain ⟨x, hx⟩ := hH.exact h.rotate (y - pull r Z b) (by
      rw [map_sub, ← pull_comp, ha, sub_self])
    obtain ⟨c, rfl⟩ := hX'.2 x
    exact ⟨b + δ ≫ c, by rw [map_add, pull_comp r δ c, hx, add_sub_cancel]⟩

end Pull

variable (S) [HasCoproducts.{w} C] {ι : Type w} (G : ι → C)

/-- The objects that are built from the generators by coproducts and exact sequences. -/
inductive IsCell : C → Prop
  | gen (i : ι) : IsCell (G i)
  | sum {J : Type w} (X : J → C) (hX : ∀ j, IsCell (X j)) : IsCell (∐ X)
  | cone {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ S.obj X} (h : IsExact S f g δ)
      (hX : IsCell X) (hY : IsCell Y) : IsCell Z

variable {S G} [S.IsEquivalence]

/-- A cohomological functor is represented on the generators by an object built from them. The
generators need to be suspensions of generators only as far as they map to suspensions of such
objects. -/
theorem exists_cell [LocallySmall.{w} C] (hcone : ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Z : C) (g : Y ⟶ Z) (δ : Z ⟶ S.obj X), IsExact S f g δ)
    (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdown : ∀ {i X}, IsCell S G X → ∀ f : G i ⟶ S.obj X, f ≠ 0 →
      ∃ j, Nonempty (S.obj (G j) ≅ G i))
    {H : Cᵒᵖ ⥤ AddCommGrpCat.{t}} [H.Additive] (hH : IsCohomological.{w} S H)
    [∀ i, Small.{w} (H.obj (op (G i)))] :
    ∃ (Z : C) (z : H.obj (op Z)), IsCell S G Z ∧ ∀ i, Function.Bijective (pull z (G i)) := by
  classical
  -- killing the relations of one stage
  have hstep : ∀ p : Σ X : {X : C // IsCell S G X}, H.obj (op X.1),
      ∃ (q : Σ X : {X : C // IsCell S G X}, H.obj (op X.1)) (s : p.1.1 ⟶ q.1.1),
        pull q.2 _ s = p.2 ∧ ∀ (i : ι) (g : G i ⟶ p.1.1), pull p.2 _ g = 0 → g ≫ s = 0 := by
    rintro ⟨⟨X, hX⟩, x⟩
    let I := Σ i : ι, {g : Shrink.{w} (G i ⟶ X) // pull x _ ((equivShrink _).symm g) = 0}
    let q : (∐ fun a : I => G a.1) ⟶ X := Sigma.desc fun a => (equivShrink _).symm a.2.1
    obtain ⟨X', s, δ, hT⟩ := hcone q
    have hq : pull x _ q = 0 := hH.sum_ext _ _ fun a => by
      rw [← pull_comp, Sigma.ι_desc]
      exact a.2.2
    obtain ⟨x', hx'⟩ := hH.exact hT x hq
    refine ⟨⟨⟨X', .cone hT (.sum _ fun a => .gen a.1) hX⟩, x'⟩, s, hx', fun i g hg => ?_⟩
    have h₀ : g = Sigma.ι (fun a : I => G a.1)
        ⟨i, equivShrink _ g, by rwa [Equiv.symm_apply_apply]⟩ ≫ q := by simp [q]
    rw [h₀, assoc, hT.comp₁, comp_zero]
  choose next s hs hskill using hstep
  -- the first stage hits every element
  let I₀ := Σ i : ι, Shrink.{w} (H.obj (op (G i)))
  obtain ⟨e₀, he₀⟩ := hH.exists_sum (fun a : I₀ => G a.1) fun a => (equivShrink _).symm a.2
  let seq : ℕ → Σ X : {X : C // IsCell S G X}, H.obj (op X.1) :=
    fun n => Nat.rec ⟨⟨_, .sum (fun a : I₀ => G a.1) fun a => .gen a.1⟩, e₀⟩ (fun _ p => next p) n
  let W : ℕ → C := fun n => (seq n).1.1
  let τ : ∀ n, W n ⟶ W (n + 1) := fun n => s (seq n)
  let T := fun n : ULift.{w} ℕ => W n.down
  let d : ∐ T ⟶ ∐ T := telescopeMap W τ
  obtain ⟨Z, φ, δ, hZ⟩ := hcone d
  obtain ⟨x, hx⟩ := hH.exists_sum T fun n => (seq n.down).2
  have hd : pull x _ d = 0 := hH.sum_ext _ _ fun ⟨k⟩ => by
    have : Sigma.ι T ⟨k⟩ ≫ d = Sigma.ι T ⟨k⟩ - τ k ≫ Sigma.ι T ⟨k + 1⟩ := Sigma.ι_desc _ _
    rw [← pull_comp, this, map_sub, pull_comp, sub_eq_zero]
    refine (hx ⟨k⟩).trans (Eq.trans ?_ (congrArg (H.map (τ k).op).hom (hx ⟨k + 1⟩)).symm)
    exact (hs (seq k)).symm
  obtain ⟨z, rfl⟩ := hH.exact hZ x hd
  have hφ : ∀ k : ℕ, Sigma.ι T ⟨k⟩ ≫ φ = τ k ≫ Sigma.ι T ⟨k + 1⟩ ≫ φ := fun k => by
    have h₀ : Sigma.ι T ⟨k⟩ ≫ d ≫ φ = 0 := by rw [hZ.comp₁, comp_zero]
    rw [← sub_eq_zero]
    simpa [d, telescopeMap, T, Preadditive.sub_comp] using h₀
  have hto : ∀ {k N : ℕ}, k ≤ N →
      Sigma.ι T ⟨k⟩ ≫ φ = stepTo W τ k N ≫ Sigma.ι T ⟨N⟩ ≫ φ := by
    intro k N hkN
    induction N, hkN using Nat.le_induction with
    | base => rw [stepTo_self, id_comp]
    | succ N hkN ih => rw [ih, hφ N, ← stepTo_comp W τ hkN, assoc]
  refine ⟨Z, z, .cone hZ (.sum T fun n => (seq n.down).1.2) (.sum T fun n => (seq n.down).1.2),
    fun i => ⟨(injective_iff_map_eq_zero _).2 fun g hg => ?_, fun y => ?_⟩⟩
  · have hgδ : g ≫ δ = 0 := by
      by_contra hne
      obtain ⟨j, ⟨e⟩⟩ := hdown (.sum T fun n => (seq n.down).1.2) _ hne
      obtain ⟨b, hb⟩ := S.map_surjective (e.hom ≫ g ≫ δ)
      have hbd : b ≫ d = 0 := S.map_injective (by
        rw [S.map_comp, hb, assoc, assoc, hZ.comp₃, comp_zero, comp_zero, S.map_zero])
      obtain ⟨a, ha⟩ := hG j T b
      have hproj : ∀ m : ULift.{w} ℕ, b ≫ sigmaProj T m = 0 := fun m => by
        rw [show sigmaProj T m = d ≫ telescopeTo W τ m.down from
          (telescopeMap_telescopeTo W τ m.down).symm, ← assoc, hbd, zero_comp]
      have hb0 : b = 0 := by
        rw [← ha, sigmaRestrict, Preadditive.comp_sum]
        exact Finset.sum_eq_zero fun m _ => by rw [← assoc, hproj, zero_comp]
      exact hne (by rw [← cancel_epi e.hom, ← hb, hb0, S.map_zero, comp_zero])
    obtain ⟨l, rfl⟩ := hZ.in₂ g hgδ
    obtain ⟨a, ha⟩ := hG i T l
    obtain ⟨N, hN⟩ : ∃ N, ∀ k ∈ a, k.down ≤ N :=
      ⟨a.sup (fun k => k.down),
        fun k hk => Finset.le_sup (f := fun k : ULift.{w} ℕ => k.down) hk⟩
    let h := ∑ k ∈ a, (l ≫ sigmaProj T k) ≫ stepTo W τ k.down N
    have hl : l ≫ φ = h ≫ Sigma.ι T ⟨N⟩ ≫ φ := by
      conv_lhs => rw [← ha]
      simp only [h, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp, assoc]
      exact Finset.sum_congr rfl fun k hk => by rw [hto (hN k hk)]
    rw [hl] at hg ⊢
    have hh : pull (seq N).2 _ h = 0 := by
      refine Eq.trans ?_ hg
      rw [pull_comp, pull_comp]
      exact congrArg (H.map h.op).hom (hx ⟨N⟩).symm
    rw [hφ N, ← assoc, show h ≫ τ N = 0 from hskill (seq N) i h hh, zero_comp]
  · refine ⟨Sigma.ι (fun a : I₀ => G a.1) ⟨i, equivShrink _ y⟩ ≫ Sigma.ι T ⟨0⟩ ≫ φ, ?_⟩
    rw [pull_comp, pull_comp]
    refine (congrArg _ (hx ⟨0⟩)).trans ((he₀ ⟨i, equivShrink _ y⟩).trans ?_)
    exact (equivShrink _).symm_apply_apply y

/-- On the objects built from the generators, a cohomological functor is represented by an object
that represents it on the generators. -/
theorem bijective_pull_of_isCell (hup : ∀ i, ∃ j, Nonempty (S.obj (G i) ≅ G j))
    {H : Cᵒᵖ ⥤ AddCommGrpCat.{t}} [H.Additive] (hH : IsCohomological.{w} S H) {R : C}
    {r : H.obj (op R)} (hr : ∀ i, Function.Bijective (pull r (G i))) {X : C} (hX : IsCell S G X) :
    Function.Bijective (pull r X) := by
  let P : ℕ → C → C := fun n X => Nat.rec X (fun _ Y => S.obj Y) n
  suffices ∀ n, Function.Bijective (pull r (P n X)) from this 0
  induction hX with
  | gen i =>
    suffices ∀ n, ∃ j, Nonempty (P n (G i) ≅ G j) from fun n =>
      let ⟨_, ⟨e⟩⟩ := this n
      bijective_pull_of_iso r e.symm (hr _)
    intro n
    induction n with
    | zero => exact ⟨i, ⟨Iso.refl _⟩⟩
    | succ n ih =>
      obtain ⟨j, ⟨e⟩⟩ := ih
      obtain ⟨k, ⟨e'⟩⟩ := hup j
      exact ⟨k, ⟨S.mapIso e ≪≫ e'⟩⟩
  | sum X _ ih =>
    suffices ∀ n, Nonempty (P n (∐ X) ≅ ∐ fun j => P n (X j)) from fun n =>
      let ⟨e⟩ := this n
      bijective_pull_of_iso r e.symm (bijective_pull_sum r hH _ fun j => ih j n)
    intro n
    induction n with
    | zero => exact ⟨Iso.refl _⟩
    | succ n ih' =>
      obtain ⟨e⟩ := ih'
      exact ⟨S.mapIso e ≪≫ PreservesCoproduct.iso S fun j => P n (X j)⟩
  | @cone X Y Z f g δ h _ _ ihX ihY =>
    suffices ∀ n, ∃ (f' : P n X ⟶ P n Y) (g' : P n Y ⟶ P n Z) (δ' : P n Z ⟶ S.obj (P n X)),
        IsExact S f' g' δ' from fun n =>
      let ⟨_, _, _, h'⟩ := this n
      bijective_pull_cone r hH h' (ihX n) (ihY n) (ihX (n + 1)) (ihY (n + 1))
    intro n
    induction n with
    | zero => exact ⟨f, g, δ, h⟩
    | succ n ih =>
      obtain ⟨f', g', δ', h'⟩ := ih
      exact ⟨S.map f', S.map g', S.map δ', h'.rotate.rotate.rotate⟩

omit [HasCoproducts.{w} C] in
/-- A map is an isomorphism when composing with it is bijective on the maps out of the
generators. -/
theorem isIso_of_bijective (hcone : ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Z : C) (g : Y ⟶ Z) (δ : Z ⟶ S.obj X), IsExact S f g δ)
    (hdown : ∀ i, ∃ j, Nonempty (S.obj (G j) ≅ G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (f : G i ⟶ Z), f = 0) → IsZero Z) {X Y : C} (ε : X ⟶ Y)
    (hε : ∀ i, Function.Bijective fun f : G i ⟶ X => f ≫ ε) : IsIso ε := by
  obtain ⟨K, g, δ, hK⟩ := hcone ε
  have hK0 : IsZero K := hdetect K fun i f => by
    have hf : f ≫ δ = 0 := by
      obtain ⟨j, ⟨e⟩⟩ := hdown i
      obtain ⟨b, hb⟩ := S.map_surjective (e.hom ≫ f ≫ δ)
      have hb0 : b = 0 := (hε j).1 ((S.map_injective (by
        rw [S.map_comp, hb, assoc, assoc, hK.comp₃, comp_zero, comp_zero, S.map_zero])).trans
          zero_comp.symm)
      rw [← cancel_epi e.hom, ← hb, hb0, S.map_zero, comp_zero]
    obtain ⟨f', rfl⟩ := hK.in₂ f hf
    obtain ⟨a, rfl⟩ := (hε i).2 f'
    change (a ≫ ε) ≫ g = 0
    rw [assoc, hK.comp₁, comp_zero]
  obtain ⟨v, hv⟩ := hK.in₁ (𝟙 Y) (hK0.eq_of_tgt _ _)
  refine ⟨v, sub_eq_zero.1 (S.map_injective ?_), hv⟩
  obtain ⟨v', hv'⟩ := hK.in₃ (S.map (ε ≫ v - 𝟙 X)) (by
    rw [← S.map_comp, Preadditive.sub_comp, assoc, hv, comp_id, id_comp, sub_self, S.map_zero])
  rw [← hv', hK0.eq_of_tgt v' 0, zero_comp, S.map_zero]

/-- **Brown representability**: in an additive category with coproducts, exact sequences and a
small family of compact objects that detects zero objects, cohomological functors are
representable. -/
theorem exists_representation [LocallySmall.{w} C] (hcone : ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Z : C) (g : Y ⟶ Z) (δ : Z ⟶ S.obj X), IsExact S f g δ)
    (hG : ∀ i, factorsFiniteSums.{w} C (G i)) (hup : ∀ i, ∃ j, Nonempty (S.obj (G i) ≅ G j))
    (hdown : ∀ i, ∃ j, Nonempty (S.obj (G j) ≅ G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (f : G i ⟶ Z), f = 0) → IsZero Z)
    {H : Cᵒᵖ ⥤ AddCommGrpCat.{t}} [H.Additive] (hH : IsCohomological.{w} S H)
    [∀ i, Small.{w} (H.obj (op (G i)))] :
    ∃ (Z : C) (z : H.obj (op Z)), ∀ X, Function.Bijective (pull z X) := by
  obtain ⟨Z, z, -, hz⟩ := exists_cell hcone hG (fun _ _ _ => hdown _) hH
  refine ⟨Z, z, fun X => ?_⟩
  have (i : ι) : Small.{w} ((preadditiveYoneda.obj X).obj (op (G i))) :=
    inferInstanceAs (Small.{w} (G i ⟶ X))
  obtain ⟨X', ε, hX', hε⟩ :=
    exists_cell hcone hG (fun _ _ _ => hdown _) (isCohomological_yoneda.{w} (S := S) X)
  have := isIso_of_bijective hcone hdown hdetect ε hε
  exact bijective_pull_of_iso z (asIso (X := X') (Y := X) ε)
    (bijective_pull_of_isCell hup hH hz hX')

end FurtherNotions.CharacterDual
