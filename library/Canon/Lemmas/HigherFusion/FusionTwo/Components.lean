/-
Simple objects and components of finite semisimple 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Bicategory.DirectSum.ZeroComposite
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Condensed
import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Retract

/-!
# Simple objects and components of finite semisimple 2-categories

In a finite semisimple 2-category over an algebraically closed field every object is a direct sum
of objects with simple identity. The summands detect zero 1-morphisms on both sides, and a simple
1-morphism passes through exactly one of them. Composites of nonzero 1-morphisms through a simple
object are nonzero. If every simple 1-endomorphism of an object `z` with simple identity is
isomorphic to the identity, then a nonzero 1-morphism from `z` to a simple object shows that the
two objects are equivalent.

## Main definitions and results

* `HigherFusion.SimpleSummands`: a decomposition of an object into simple objects.
* `HigherFusion.exists_simpleSummands`: such decompositions exist.
* `HigherFusion.exists_isEquivalence_retract`: the component of an object without other simple
  1-endomorphisms than the identity.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace HigherFusion

section Category

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A retract of a zero object is a zero object. -/
theorem isZero_of_retract {X Y : C} (h : Retract X Y) (hY : IsZero Y) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← h.retract, hY.eq_zero_of_tgt h.i, zero_comp]

/-- A retract of a simple object that is not zero is isomorphic to it. -/
theorem nonempty_iso_of_retract {X Y : C} [Simple Y] (h : Retract X Y) (hX : ¬IsZero X) :
    Nonempty (X ≅ Y) := by
  have : Mono h.i := mono_of_mono_fac h.retract
  have : IsIso h.i := isIso_of_mono_of_nonzero fun h0 => hX <| by
    rw [IsZero.iff_id_eq_zero, ← h.retract, h0, zero_comp]
  exact ⟨asIso h.i⟩

variable [IsPresemisimple C]

/-- In a semisimple category a nonzero morphism into a simple object has a section. -/
theorem exists_section_of_simple {X S : C} [Simple S] {f : X ⟶ S} (hf : f ≠ 0) :
    ∃ s : S ⟶ X, s ≫ f = 𝟙 S := by
  obtain ⟨T, hT, ι, hι⟩ := IsPresemisimple.exists_simple_comp_ne_zero hf
  have := IsPresemisimple.isIso_of_simple hι
  exact ⟨inv (ι ≫ f) ≫ ι, by simp⟩

/-- In a semisimple category a nonzero morphism out of a simple object has a retraction. -/
theorem exists_retraction_of_simple {X S : C} [Simple S] {f : S ⟶ X} (hf : f ≠ 0) :
    ∃ r : X ⟶ S, f ≫ r = 𝟙 S := by
  obtain ⟨T, hT, p, hp⟩ := IsPresemisimple.exists_comp_simple_ne_zero hf
  have := IsPresemisimple.isIso_of_simple hp
  exact ⟨p ≫ inv (f ≫ p), by rw [← Category.assoc]; simp⟩

/-- An object of a semisimple category that is not zero has a simple retract. -/
theorem exists_simple_retract {X : C} (hX : ¬IsZero X) :
    ∃ (S : C) (_ : Simple S), Nonempty (Retract S X) := by
  obtain ⟨T, hT, ι, hι⟩ := IsPresemisimple.exists_simple_comp_ne_zero
    (α := 𝟙 X) fun h => hX ((IsZero.iff_id_eq_zero X).2 h)
  rw [Category.comp_id] at hι
  obtain ⟨r, hr⟩ := exists_retraction_of_simple hι
  exact ⟨T, hT, ⟨⟨ι, r, hr⟩⟩⟩

end Category

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

section Linear

include k

variable (k) in
/-- Whiskering on the left with a 1-morphism is additive. -/
theorem precomp_additive {a b : B} (c : B) (f : a ⟶ b) : (precomp c f).Additive where
  map_add {_ _ η θ} := LocallyLinear.whiskerLeft_add (k := k) f η θ

variable (k) in
/-- Whiskering on the right with a 1-morphism is additive. -/
theorem postcomp_additive {b c : B} (a : B) (f : b ⟶ c) : (postcomp a f).Additive where
  map_add {_ _ η θ} := LocallyLinear.add_whiskerRight (k := k) η θ f

variable (k) in
/-- A composite with a zero second factor is zero. -/
theorem isZero_comp_right {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : IsZero g) :
    IsZero (f ≫ g) :=
  have := precomp_additive k c f
  (precomp c f).map_isZero hg

variable (k) in
/-- A composite with a zero first factor is zero. -/
theorem isZero_comp_left {a b c : B} {f : a ⟶ b} (hf : IsZero f) (g : b ⟶ c) :
    IsZero (f ≫ g) :=
  have := postcomp_additive k a g
  (postcomp a g).map_isZero hf

end Linear

/-- A decomposition of an object into objects with simple identity: inclusions and projections
whose composites are identities or zero, and a biproduct presentation of the identity. -/
structure SimpleSummands (X : B) where
  /-- The number of summands. -/
  n : ℕ
  /-- The summands. -/
  obj : Fin n → B
  /-- The inclusions. -/
  ι : ∀ i, obj i ⟶ X
  /-- The projections. -/
  ρ : ∀ i, X ⟶ obj i
  /-- Each summand has a simple identity. -/
  simple : ∀ i, Simple (𝟙 (obj i))
  /-- An inclusion followed by its projection is the identity. -/
  unit : ∀ i, ι i ≫ ρ i ≅ 𝟙 (obj i)
  /-- Different summands are orthogonal. -/
  orth : ∀ i j, i ≠ j → IsZero (ι i ≫ ρ j)
  /-- The identity as a biproduct. -/
  bicone : Bicone fun i => ρ i ≫ ι i
  /-- The bicone is a biproduct. -/
  isBilimit : bicone.IsBilimit
  /-- Its point is the identity. -/
  ptIso : bicone.pt ≅ 𝟙 X

namespace SimpleSummands

variable {X Y : B} (D : SimpleSummands X)

/-- Each composite `ρ ≫ ι` is a retract of the identity. -/
def retract (i : Fin D.n) : Retract (D.ρ i ≫ D.ι i) (𝟙 X) where
  i := D.bicone.ι i ≫ D.ptIso.hom
  r := D.ptIso.inv ≫ D.bicone.π i

/-- An additive functor on the 1-endomorphisms of a direct sum that kills every summand of the
identity kills the identity. -/
theorem isZero_map_id {D' : Type*} [Category D'] [Preadditive D'] (G : (X ⟶ X) ⥤ D')
    [G.Additive] (h : ∀ i, IsZero (G.obj (D.ρ i ≫ D.ι i))) : IsZero (G.obj (𝟙 X)) := by
  refine IsZero.of_iso ?_ (G.mapIso D.ptIso.symm)
  rw [IsZero.iff_id_eq_zero, ← G.map_id, ← IsBilimit.total D.isBilimit, G.map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [G.map_comp, (h i).eq_zero_of_tgt (G.map (D.bicone.π i)), zero_comp]

include k in
/-- A 1-morphism out of a direct sum is zero if it is zero on each summand. -/
theorem isZero_of_ι {f : X ⟶ Y} (h : ∀ i, IsZero (D.ι i ≫ f)) : IsZero f :=
  have := postcomp_additive k X f
  (D.isZero_map_id (postcomp X f)
    fun i => (isZero_comp_right k (D.ρ i) (h i)).of_iso (α_ _ _ _)).of_iso (λ_ f).symm

include k in
/-- A 1-morphism into a direct sum is zero if its projections are zero. -/
theorem isZero_of_ρ {g : Y ⟶ X} (h : ∀ i, IsZero (g ≫ D.ρ i)) : IsZero g :=
  have := precomp_additive k X g
  (D.isZero_map_id (precomp X g)
    fun i => (isZero_comp_left k (h i) (D.ι i)).of_iso (α_ _ _ _).symm).of_iso (ρ_ g).symm

/-- A direct sum with one summand is that summand. -/
theorem nonempty_iso_of_unique {i : Fin D.n} (h : ∀ j, j = i) :
    Nonempty (D.ρ i ≫ D.ι i ≅ 𝟙 X) := by
  have : Subsingleton (Fin D.n) := ⟨fun a b => (h a).trans (h b).symm⟩
  refine ⟨⟨D.bicone.ι i ≫ D.ptIso.hom, D.ptIso.inv ≫ D.bicone.π i, by simp, ?_⟩⟩
  have ht := IsBilimit.total D.isBilimit
  rw [Fintype.sum_subsingleton _ i] at ht
  simp [reassoc_of% ht]

include k in
/-- A simple 1-morphism out of a direct sum passes through exactly one summand. -/
theorem exists_iso_of_simple_out (f : X ⟶ Y) [Simple f] :
    ∃ i, ¬IsZero (D.ι i ≫ f) ∧ Nonempty (D.ρ i ≫ D.ι i ≫ f ≅ f) ∧
      ∀ j, j ≠ i → IsZero (D.ι j ≫ f) := by
  obtain ⟨i, hi⟩ : ∃ i, ¬IsZero (D.ι i ≫ f) := by
    by_contra hc
    push Not at hc
    exact Simple.not_isZero f (D.isZero_of_ι (k := k) hc)
  have R : Retract (D.ρ i ≫ D.ι i ≫ f) f :=
    (Retract.ofIso (α_ _ _ _).symm).trans
      (((D.retract i).map (postcomp X f)).trans (Retract.ofIso (λ_ f)))
  have hne : ¬IsZero (D.ρ i ≫ D.ι i ≫ f) := fun h0 => hi <|
    (isZero_comp_right k (D.ι i) h0).of_iso
      ((λ_ _).symm ≪≫ whiskerRightIso (D.unit i).symm _ ≪≫ α_ _ _ _)
  obtain ⟨e⟩ := nonempty_iso_of_retract R hne
  refine ⟨i, hi, ⟨e⟩, fun j hj => ?_⟩
  exact (isZero_comp_left k (D.orth j i hj) (D.ι i ≫ f)).of_iso
    (whiskerLeftIso (D.ι j) e.symm ≪≫ (α_ _ _ _).symm)

end SimpleSummands

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Right whiskering with a 1-morphism `r` is injective if an identity is a retract of
`r ≫ l`. -/
theorem eq_of_whiskerRight_retract {x a c : B} {r : c ⟶ a} {l : a ⟶ c}
    (h : Retract (𝟙 c) (r ≫ l)) {f f' : x ⟶ c} {θ θ' : f ⟶ f'} (e : θ ▷ r = θ' ▷ r) :
    θ = θ' := by
  have key (t : f ⟶ f') : t = (ρ_ f).inv ≫ f ◁ h.i ≫ (α_ f r l).inv ≫ (t ▷ r) ▷ l ≫
      (α_ f' r l).hom ≫ f' ◁ h.r ≫ (ρ_ f').hom := by
    calc t = (ρ_ f).inv ≫ f ◁ (h.i ≫ h.r) ≫ t ▷ 𝟙 c ≫ (ρ_ f').hom := by simp
      _ = (ρ_ f).inv ≫ f ◁ h.i ≫ t ▷ (r ≫ l) ≫ f' ◁ h.r ≫ (ρ_ f').hom := by
        rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
      _ = _ := by simp only [whiskerRight_comp, Category.assoc]
  rw [key θ, key θ', e]

variable (hB : IsFiniteSemisimpleTwoCategory B k)

include hB

/-- A simple summand of an identity is split by an object with simple identity. -/
theorem exists_simple_split [IsAlgClosed k] {X : B} {p : X ⟶ X} [Simple p]
    (h : Retract p (𝟙 X)) :
    ∃ (c : B) (ι : c ⟶ X) (ρ : X ⟶ c), Simple (𝟙 c) ∧ Nonempty (ι ≫ ρ ≅ 𝟙 c) ∧
      Nonempty (ρ ≫ ι ≅ p) := by
  let _ := retractIdMonObj (i := h.i) (q := h.r) h.retract
  obtain ⟨c, l, r, S, hS⟩ :=
    hB.separableMonadsSplit X p (isSeparableMonad_retractId h.retract)
  have hp : ∀ f : p ⟶ p, ∃ t : k, f = t • 𝟙 p :=
    SemisimpleAbelian.exists_smul_id_of_division k
      (fun f => (eq_or_ne f 0).imp_right (hB.isFiniteSemisimple X X).isIso_of_ne_zero)
      ((hB.isFiniteSemisimple X X).2.1 p p)
  have hc : Simple (𝟙 c) := simple_id_of_splitting (section_ S.adj.counit) S.adj.counit
    (IsSplitEpi.id _) S.ψ (hB.isFiniteSemisimple c c) (Simple.not_isZero p) hp
  have hm : IsIso (monadMul p) :=
    ⟨(ρ_ p).inv ≫ p ◁ h.r, retractId_mul_hom_inv h.retract, by
      change ((ρ_ p).inv ≫ p ◁ h.r) ≫ p ◁ h.i ≫ (ρ_ p).hom = 𝟙 p
      rw [Category.assoc]
      erw [(retractIdMonObj h.retract).mul_one]
      exact Iso.inv_hom_id _⟩
  have hiso : IsIso (l ◁ (S.adj.counit ▷ r)) := by
    have e := S.mul_ψ
    have : IsIso ((α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (S.adj.counit ▷ r) ≫
        l ◁ (λ_ r).hom ≫ S.ψ.hom) := by
      rw [e]
      infer_instance
    have h1 := IsIso.of_isIso_comp_left (α_ l r (l ≫ r)).hom
      (l ◁ (α_ r l r).inv ≫ l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫ S.ψ.hom)
    have h2 := IsIso.of_isIso_comp_left (l ◁ (α_ r l r).inv)
      (l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫ S.ψ.hom)
    exact IsIso.of_isIso_comp_right (l ◁ (S.adj.counit ▷ r)) (l ◁ (λ_ r).hom ≫ S.ψ.hom)
  let R : Retract (𝟙 c) (r ≫ l) := ⟨section_ S.adj.counit, S.adj.counit, IsSplitEpi.id _⟩
  have he : (S.adj.counit ≫ section_ S.adj.counit) ▷ r = 𝟙 (r ≫ l) ▷ r := by
    refine eq_of_whiskerLeft_eq_of_section R.i R.r R.retract (l := l) (r := r) ?_
    rw [← cancel_mono (l ◁ (S.adj.counit ▷ r)), ← whiskerLeft_comp, ← comp_whiskerRight]
    simp
  have e : r ≫ l ≅ 𝟙 c :=
    ⟨S.adj.counit, section_ S.adj.counit, eq_of_whiskerRight_retract R he, IsSplitEpi.id _⟩
  exact ⟨c, r, l, hc, ⟨e⟩, ⟨S.ψ⟩⟩

/-- Every object of a finite semisimple 2-category is a direct sum of simple objects. -/
theorem exists_simpleSummands [IsAlgClosed k] (X : B) : Nonempty (SimpleSummands X) := by
  have := (hB.isFiniteSemisimple X X).1
  obtain ⟨n, p, b, hp, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (𝟙 X)
  have hsplit (i : Fin n) : ∃ (c : B) (ι : c ⟶ X) (ρ : X ⟶ c), Simple (𝟙 c) ∧
      Nonempty (ι ≫ ρ ≅ 𝟙 c) ∧ Nonempty (ρ ≫ ι ≅ p i) :=
    haveI := hp i
    exists_simple_split hB ⟨b.ι i ≫ e.hom, e.inv ≫ b.π i, by simp⟩
  choose c ι ρ hc u f using hsplit
  let g (i : Fin n) : ρ i ≫ ι i ≅ p i := (f i).some
  let d : Bicone fun i => ρ i ≫ ι i :=
    { pt := b.pt
      π := fun i => b.π i ≫ (g i).inv
      ι := fun i => (g i).hom ≫ b.ι i
      ι_π := fun i j => by
        split_ifs with h
        · subst h
          simp
        · simp [reassoc_of% bicone_ι_π_ne b h] }
  have hd : d.IsBilimit := isBilimitOfTotal d <| by
    simp [d, IsBilimit.total hb]
  refine ⟨{ n := n, obj := c, ι := ι, ρ := ρ, simple := hc, unit := fun i => (u i).some,
            orth := fun i j hij => ?_, bicone := d, isBilimit := hd, ptIso := e }⟩
  have hpp : IsZero (p i ≫ p j) :=
    isZero_comp_of_retract_id (b.ι i ≫ e.hom) (e.inv ≫ b.π i) (b.ι j ≫ e.hom) (e.inv ≫ b.π j)
      (by simp) (by simp) (by simp [bicone_ι_π_ne b hij])
  exact (isZero_comp_right k (ι i) (isZero_comp_left k hpp (ρ j))).of_iso
    (whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (u i).some.symm (ι i) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (ι i) (g i)) (ρ j) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (ι i) (whiskerLeftIso (p i)
        ((ρ_ _).symm ≪≫ whiskerLeftIso (ρ j) (u j).some.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (g j) (ρ j)) ≪≫ (α_ _ _ _).symm))

omit hB in
include k in
/-- The counit of an adjunction with nonzero left adjoint is nonzero. -/
theorem counit_ne_zero {a b : B} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r) (hf : ¬IsZero f) :
    adj.counit ≠ 0 := fun h0 => hf <| by
  have := precomp_additive k b f
  have hl : f ◁ adj.counit = 0 := by
    rw [h0]
    exact (precomp b f).map_zero _ _
  have h := (adj.homEquiv₂ (g := 𝟙 a) (h := f)).symm_apply_apply (λ_ f).hom
  rw [Adjunction.homEquiv₂_symm_apply, hl, zero_comp, comp_zero, comp_zero] at h
  rw [IsZero.iff_id_eq_zero, ← (λ_ f).inv_hom_id, ← h, comp_zero]

omit hB in
include k in
/-- The unit of an adjunction with nonzero left adjoint is nonzero. -/
theorem unit_ne_zero {a b : B} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r) (hf : ¬IsZero f) :
    adj.unit ≠ 0 := fun h0 => hf <| by
  have := precomp_additive k a (𝟙 a)
  have hl : 𝟙 a ◁ adj.unit = 0 := by
    rw [h0]
    exact (precomp a (𝟙 a)).map_zero _ _
  have h : adj.homEquiv₂ (g := 𝟙 a) (h := f) (λ_ f).hom = adj.homEquiv₂ 0 := by
    rw [Adjunction.homEquiv₂_apply, Adjunction.homEquiv₂_apply, hl, zero_comp, zero_comp]
  have h' := adj.homEquiv₂.injective h
  rw [IsZero.iff_id_eq_zero, ← (λ_ f).inv_hom_id, h', comp_zero]

/-- The composite of two nonzero 1-morphisms through a simple object is nonzero. -/
theorem not_isZero_comp {X Y Z : B} [Simple (𝟙 Y)] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : ¬IsZero f) (hg : ¬IsZero g) : ¬IsZero (f ≫ g) := by
  intro hfg
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints f
  have := (hB.isFiniteSemisimple Y Y).1
  obtain ⟨s, hs⟩ := exists_section_of_simple (counit_ne_zero (k := k) adj hf)
  let R : Retract (𝟙 Y) (r ≫ f) := ⟨s, adj.counit, hs⟩
  exact hg (isZero_of_retract
    ((Retract.ofIso (λ_ g).symm).trans ((R.map (postcomp Y g)).trans (Retract.ofIso (α_ r f g))))
    (isZero_comp_right k r hfg))

/-- Let `f` be a simple 1-morphism between objects with simple identities. If a simple
1-endomorphism `e` of the source with a nonzero 2-morphism `e ≫ f ⟶ f` is always isomorphic to the
identity, then `f` is an equivalence. -/
theorem isEquivalence_of_simple_of_comp [IsAlgClosed k] {z Y : B} [Simple (𝟙 z)] [Simple (𝟙 Y)]
    (f : z ⟶ Y) [Simple f]
    (hz : ∀ e : z ⟶ z, Simple e → ∀ t : e ≫ f ⟶ f, t ≠ 0 → Nonempty (e ≅ 𝟙 z)) :
    IsEquivalence f := by
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints f
  have := (hB.isFiniteSemisimple z z).1
  have := (hB.isFiniteSemisimple Y Y).1
  have hf : ∀ t : f ⟶ f, ∃ c : k, t = c • 𝟙 f :=
    SemisimpleAbelian.exists_smul_id_of_division k
      (fun t => (eq_or_ne t 0).imp_right (hB.isFiniteSemisimple z Y).isIso_of_ne_zero)
      ((hB.isFiniteSemisimple z Y).2.1 f f)
  have hη : ∀ φ : 𝟙 z ⟶ f ≫ r, ∃ c : k, φ = c • adj.unit := fun φ => by
    obtain ⟨c, hc⟩ := hf ((λ_ f).inv ≫ adj.homEquiv₂.symm φ)
    refine ⟨c, ?_⟩
    rw [Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id] at hc
    rw [← adj.homEquiv₂.apply_symm_apply φ, hc, Adjunction.homEquiv₂_apply,
      LocallyLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
    simp [unitors_equal]
  obtain ⟨π, hπ⟩ :=
    exists_retraction_of_simple (unit_ne_zero (k := k) adj (Simple.not_isZero f))
  have hπη : π ≫ adj.unit = 𝟙 (f ≫ r) := by
    by_contra hc
    obtain ⟨S, hS, ι, hι⟩ := IsPresemisimple.exists_simple_comp_ne_zero
      (sub_ne_zero.2 hc)
    obtain ⟨u⟩ := hz S hS (adj.homEquiv₂.symm ι) fun h0 => hι <| by
      have := postcomp_additive k z r
      have h0r : (0 : S ≫ f ⟶ f) ▷ r = 0 := (postcomp z r).map_zero _ _
      rw [← adj.homEquiv₂.apply_symm_apply ι, h0, Adjunction.homEquiv₂_apply, h0r,
        comp_zero, comp_zero, comp_zero, zero_comp]
    obtain ⟨c, hc'⟩ := hη (u.inv ≫ ι)
    rw [Iso.inv_comp_eq] at hc'
    apply hι
    rw [hc', Category.assoc, Linear.smul_comp, Preadditive.comp_sub, ← Category.assoc, hπ]
    simp
  obtain ⟨s, hs⟩ :=
    exists_section_of_simple (counit_ne_zero (k := k) adj (Simple.not_isZero f))
  let R : Retract (𝟙 Y) (r ≫ f) := ⟨s, adj.counit, hs⟩
  have : IsIso (f ◁ adj.counit) := by
    have := adj.left_triangle
    rw [leftZigzag] at this
    have h : IsIso (adj.unit) := ⟨π, hπ, hπη⟩
    have e : f ◁ adj.counit = (α_ f r f).inv ≫ inv (adj.unit ▷ f) ≫
        (λ_ f).hom ≫ (ρ_ f).inv := by
      rw [← Category.assoc, ← cancel_epi ((α_ f r f).hom), ← cancel_epi (adj.unit ▷ f)]
      simpa [bicategoricalComp] using this
    rw [e]
    infer_instance
  have he : adj.counit ≫ s = 𝟙 (r ≫ f) := by
    refine eq_of_whiskerLeft_eq_of_section R.i R.r R.retract (l := f) (r := r) ?_
    rw [← cancel_mono (f ◁ adj.counit), ← whiskerLeft_comp]
    simp [hs]
  exact ⟨r, ⟨⟨adj.unit, π, hπ, hπη⟩⟩, ⟨⟨adj.counit, s, he, hs⟩⟩⟩

/-- If every simple 1-endomorphism of an object `z` with simple identity is isomorphic to the
identity, a simple 1-morphism from `z` to an object with simple identity is an equivalence. -/
theorem isEquivalence_of_simple [IsAlgClosed k] {z Y : B} [Simple (𝟙 z)] [Simple (𝟙 Y)]
    (hz : ∀ e : z ⟶ z, Simple e → Nonempty (e ≅ 𝟙 z)) (f : z ⟶ Y) [Simple f] :
    IsEquivalence f :=
  isEquivalence_of_simple_of_comp hB f fun e he _ _ => hz e he

/-- If every simple 1-endomorphism of an object `z` with simple identity is isomorphic to the
identity, an object with simple identity that receives a nonzero 1-morphism from `z` is
equivalent to `z`, by a retract of that 1-morphism. -/
theorem exists_isEquivalence_retract [IsAlgClosed k] {z Y : B} [Simple (𝟙 z)] [Simple (𝟙 Y)]
    (hz : ∀ e : z ⟶ z, Simple e → Nonempty (e ≅ 𝟙 z)) {f : z ⟶ Y} (hf : ¬IsZero f) :
    ∃ u : z ⟶ Y, IsEquivalence u ∧ Nonempty (Retract u f) := by
  have := (hB.isFiniteSemisimple z Y).1
  obtain ⟨u, hu, R⟩ := exists_simple_retract hf
  exact ⟨u, isEquivalence_of_simple hB hz u, R⟩

end HigherFusion
