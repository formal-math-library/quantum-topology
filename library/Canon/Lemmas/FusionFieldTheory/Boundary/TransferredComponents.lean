/-
The components of a composite of halves at a generator, read through one isomorphism.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularTranslations
import Canon.Lemmas.FusionFieldTheory.Boundary.TransferredLoops

/-!
# Components of transferred actions at a generator

Let endomorphisms `A g` of `u ≫ u'` have, after `x` and read through one isomorphism
`ν : (x ≫ u) ≫ u' ≅ x ≫ u ≫ u'`, no entries between the parts `S h`, `S g` of `x ≫ u` unless `h`
is `g₀`. Evaluating at an object which `x` sends to `o` gives the parts `u' (S g)` of the value of
`u ≫ u'` at `o` and the same vanishing. Out of the regular boundary parts of `x ≫ u` are the
parts of the value at the unit. So actions of loops of a half into the regular boundary, carried
back along a transfer, have at a generator the entries allowed by the absorbed translations.

## Main results

* `FusionFieldTheory.Boundary.exists_components_of_entries`: the components at an object.
* `FusionFieldTheory.Boundary.exists_parts_of_obj_unit`: parts out of the regular boundary.
* `FusionFieldTheory.Boundary.exists_transferred_components`: the actions carried back, at a
  generator.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable (HomTransfer)

open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe w w₂ v₂ u₂

variable {k : Type w} [Field k]

section Components

variable {C D : FinTensorCat.{w, w, w + 1} k} {R c M : FinBimodCat k C D} {x : R ⟶ c} {u : c ⟶ M}
  {u' : M ⟶ c} (ν : (x ≫ u) ≫ u' ≅ x ≫ u ≫ u') {G : Type*} [Fintype G]
  (A : G → (u ≫ u' ⟶ u ≫ u')) (S : G → (R ⟶ M)) (ι : ∀ g, S g ⟶ x ≫ u) (π : ∀ g, x ≫ u ⟶ S g)
  (hsum : ∑ g, π g ≫ ι g = 𝟙 (x ≫ u)) (hid : ∀ g, ι g ≫ π g = 𝟙 (S g))
  (horth : ∀ g h, g ≠ h → ι g ≫ π h = 0) (g₀ : G)
  (hentry : ∀ g h, h ≠ g₀ → ι h ▷ u' ≫ ν.hom ≫ x ◁ A g ≫ ν.inv ≫ π g ▷ u' = 0)

include hsum hid horth hentry in
/-- **The components at an object.** Parts of `x ≫ u` with vanishing entries give parts of the
value of `u ≫ u'` at an image of `x`, with vanishing entries. -/
theorem exists_components_of_entries (m : R.carrier) {o : c.carrier}
    (eo : x.toFunctor.obj m ≅ o) :
    ∃ (P : ∀ g, (u ≫ u').toFunctor.obj o ⟶ u'.toFunctor.obj ((S g).toFunctor.obj m))
      (Q : ∀ g, u'.toFunctor.obj ((S g).toFunctor.obj m) ⟶ (u ≫ u').toFunctor.obj o),
      ∑ g, P g ≫ Q g = 𝟙 ((u ≫ u').toFunctor.obj o) ∧
      (∀ g, Q g ≫ P g = 𝟙 (u'.toFunctor.obj ((S g).toFunctor.obj m))) ∧
      (∀ g h, g ≠ h → Q g ≫ P h = 0) ∧
      ∀ g h, h ≠ g₀ → Q h ≫ (A g).1.app o ≫ P g = 0 := by
  have : u'.toFunctor.Additive := u'.isRightExactLinear.1
  let n : u'.toFunctor.obj (u.toFunctor.obj (x.toFunctor.obj m)) ≅
      (u ≫ u').toFunctor.obj (x.toFunctor.obj m) :=
    { hom := ν.hom.1.app m
      inv := ν.inv.1.app m
      hom_inv_id := congrArg (fun t => t.1.app m) ν.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app m) ν.inv_hom_id }
  let e := n ≪≫ (u ≫ u').toFunctor.mapIso eo
  let p g : u.toFunctor.obj (x.toFunctor.obj m) ⟶ (S g).toFunctor.obj m := (π g).1.app m
  let q g : (S g).toFunctor.obj m ⟶ u.toFunctor.obj (x.toFunctor.obj m) := (ι g).1.app m
  let ev : (x ≫ u ⟶ x ≫ u) →+ ((x ≫ u).toFunctor.obj m ⟶ (x ≫ u).toFunctor.obj m) :=
    AddMonoidHom.mk' (fun σ => σ.1.app m) fun _ _ => rfl
  have hs : ∑ g, p g ≫ q g = 𝟙 _ :=
    ((map_sum ev _ Finset.univ).symm.trans (congrArg ev hsum) :)
  refine ⟨fun g => e.inv ≫ u'.toFunctor.map (p g), fun g => u'.toFunctor.map (q g) ≫ e.hom, ?_,
    fun g => ?_, fun g h hgh => ?_, fun g h hh => ?_⟩
  · simp only [Category.assoc, ← Functor.map_comp_assoc]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum, hs,
      CategoryTheory.Functor.map_id, Category.id_comp, e.inv_hom_id]
  · simp only [Category.assoc, e.hom_inv_id_assoc, ← Functor.map_comp]
    exact (congrArg u'.toFunctor.map
      (congrArg (fun t => t.1.app m) (hid g) : q g ≫ p g = 𝟙 _)).trans
        (u'.toFunctor.map_id _)
  · simp only [Category.assoc, e.hom_inv_id_assoc, ← Functor.map_comp]
    exact (congrArg u'.toFunctor.map
      (congrArg (fun t => t.1.app m) (horth g h hgh) : q g ≫ p h = 0)).trans
        (u'.toFunctor.map_zero _ _)
  · have hn : (u ≫ u').toFunctor.map eo.hom ≫ (A g).1.app o ≫ (u ≫ u').toFunctor.map eo.inv =
        (A g).1.app (x.toFunctor.obj m) := by
      rw [← (A g).1.naturality, ← Functor.map_comp_assoc, eo.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [e, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Category.assoc]
    rw [reassoc_of% hn]
    exact congrArg (fun t => t.1.app m) (hentry g h hh)

end Components

section Regular

variable {E : FinTensorCat.{w, w, w + 1} k} {N : FinBimodCat k (FinTensorCat.vect k) E}
  {F : vectRegular E ⟶ N} {G : Type*} [Fintype G] (S : G → (vectRegular E ⟶ N))
  (q : ∀ g, (S g).toFunctor.obj (𝟙_ E.carrier) ⟶ F.toFunctor.obj (𝟙_ E.carrier))
  (p : ∀ g, F.toFunctor.obj (𝟙_ E.carrier) ⟶ (S g).toFunctor.obj (𝟙_ E.carrier))

/-- **Parts out of the regular boundary.** Parts of the value at the unit of a functor out of the
regular boundary are parts of the functor. -/
theorem exists_parts_of_obj_unit (hsum : ∑ g, p g ≫ q g = 𝟙 (F.toFunctor.obj (𝟙_ E.carrier)))
    (hid : ∀ g, q g ≫ p g = 𝟙 _) (horth : ∀ g h, g ≠ h → q g ≫ p h = 0) :
    ∃ (ι : ∀ g, S g ⟶ F) (π : ∀ g, F ⟶ S g), ∑ g, π g ≫ ι g = 𝟙 F ∧
      (∀ g, ι g ≫ π g = 𝟙 (S g)) ∧ ∀ g h, g ≠ h → ι g ≫ π h = 0 := by
  choose ι hι _ using fun g => existsUnique_hom_of_obj_unit (q g)
  choose π hπ _ using fun g => existsUnique_hom_of_obj_unit (p g)
  have hc : ∀ g h, (ι g ≫ π h).1.app (𝟙_ E.carrier) = q g ≫ p h := fun g h => by
    rw [← hι, ← hπ]
    rfl
  refine ⟨ι, π, (existsUnique_hom_of_obj_unit _).unique ?_ rfl, fun g =>
    (existsUnique_hom_of_obj_unit _).unique ((hc g g).trans (hid g)) rfl, fun g h hgh =>
    (existsUnique_hom_of_obj_unit _).unique ((hc g h).trans (horth g h hgh)) rfl⟩
  let ev : (F ⟶ F) →+ (F.toFunctor.obj (𝟙_ E.carrier) ⟶ F.toFunctor.obj (𝟙_ E.carrier)) :=
    AddMonoidHom.mk' (fun σ => σ.1.app (𝟙_ E.carrier)) fun _ _ => rfl
  refine (map_sum ev _ Finset.univ).trans ((Finset.sum_congr rfl fun g _ => ?_).trans hsum)
  rw [← hι, ← hπ]
  rfl

end Regular

section Transfer

/-- Parts move along isomorphisms. -/
private theorem parts_conj {C : Type*} [Category C] [Preadditive C] {G : Type*} [Fintype G]
    {X Y : C} {S S' : G → C} (i : X ≅ Y) (e : ∀ g, S g ≅ S' g) (p : ∀ g, Y ⟶ S g)
    (q : ∀ g, S g ⟶ Y) (hsum : ∑ g, p g ≫ q g = 𝟙 Y) (hid : ∀ g, q g ≫ p g = 𝟙 (S g))
    (horth : ∀ g h, g ≠ h → q g ≫ p h = 0) :
    ∑ g, (i.hom ≫ p g ≫ (e g).hom) ≫ ((e g).inv ≫ q g ≫ i.inv) = 𝟙 X ∧
      (∀ g, ((e g).inv ≫ q g ≫ i.inv) ≫ (i.hom ≫ p g ≫ (e g).hom) = 𝟙 (S' g)) ∧
      ∀ g h, g ≠ h → ((e g).inv ≫ q g ≫ i.inv) ≫ (i.hom ≫ p h ≫ (e h).hom) = 0 := by
  refine ⟨?_, fun g => by simp [reassoc_of% hid g], fun g h hgh => by
    simp [reassoc_of% horth g h hgh]⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc (p _), ← Preadditive.sum_comp, hsum, Category.id_comp,
    Iso.hom_inv_id]

/-- An entry that vanishes vanishes after renaming the parts. -/
private theorem entry_conj {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {X S S' T T' : C}
    (a : S' ⟶ S) (b : T ⟶ T') {q : S ⟶ X} {m : X ⟶ X} {p : X ⟶ T} (h : q ≫ m ≫ p = 0) :
    (a ≫ q ≫ 𝟙 X) ≫ m ≫ (𝟙 X ≫ p ≫ b) = 0 := by
  simp [reassoc_of% h]

/-- Maps between renamed objects vanish when all maps between the objects do. -/
private theorem eq_zero_of_conj {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {X X' Y Y' : C} (a : X ≅ X') (b : Y ≅ Y') (h : ∀ n : X' ⟶ Y', n = 0) (m : X ⟶ Y) :
    m = 0 := by
  simpa using congrArg (fun n => a.hom ≫ n ≫ b.inv) (h (a.inv ≫ m ≫ b.hom))

variable {E : FinTensorCat.{w, w, w + 1} k} {c : FinBimodCat k (FinTensorCat.vect k) E}
  {B : Type u₂} [Bicategory.{w₂, v₂} B] {p : Fin 2 → B}
  (Φ : HomTransfer ![c, vectRegular E] p) {u : c ⟶ vectRegular E} {u' : vectRegular E ⟶ c}

/-- **Transferred actions at a generator.** Invertible actions of loops at halves `β`, `ε`
isomorphic to images of `u`, `u'`, absorbing images of translations `f g` and composing as `G` in
reverse, come from automorphisms of `u ≫ u'` which do the same; at an object `o` whose value
under `u` has parts `s g`, these have no entries between the parts `u' (s h)`, `u' (s g)` where
translations of `s h` have no maps to `s g`. -/
theorem exists_transferred_components {G : Type*} [Fintype G] [Mul G]
    {f : G → (vectRegular E ⟶ vectRegular E)} {β : p 0 ⟶ p 1} {ε : p 1 ⟶ p 0}
    {t : G → (p 1 ⟶ p 1)} (eu : (Φ.equiv 0 1).functor.obj u ≅ β)
    (eu' : (Φ.equiv 1 0).functor.obj u' ≅ ε) (θ : ∀ g, (Φ.equiv 1 1).functor.obj (f g) ≅ t g)
    (φ : ∀ g, β ≫ t g ⟶ β) (ψ : ∀ g, ε ⟶ t g ≫ ε) [∀ g, IsIso (φ g)] [∀ g, IsIso (ψ g)]
    (hmul : ∀ g h, (β ◁ ψ h ≫ (Bicategory.associator _ _ _).inv ≫ φ h ▷ ε) ≫
        (β ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ ε) =
      β ◁ ψ (g * h) ≫ (Bicategory.associator _ _ _).inv ≫ φ (g * h) ▷ ε)
    {o : c.carrier} (s : G → E.carrier) (P : ∀ g, (show E.carrier from u.toFunctor.obj o) ⟶ s g)
    (Q : ∀ g, s g ⟶ (show E.carrier from u.toFunctor.obj o)) (hsum : ∑ g, P g ≫ Q g = 𝟙 _)
    (hid : ∀ g, Q g ≫ P g = 𝟙 (s g)) (horth : ∀ g h, g ≠ h → Q g ≫ P h = 0) (g₀ : G)
    (hzero : ∀ g h, h ≠ g₀ →
      ∀ m : (show E.carrier from (f g).toFunctor.obj (s h)) ⟶ s g, m = 0) :
    ∃ (A : G → (u ≫ u' ⟶ u ≫ u'))
      (P' : ∀ g, (u ≫ u').toFunctor.obj o ⟶ u'.toFunctor.obj (s g))
      (Q' : ∀ g, u'.toFunctor.obj (s g) ⟶ (u ≫ u').toFunctor.obj o),
      (∀ g, IsIso (A g)) ∧ (∀ g h, A h ≫ A g = A (g * h)) ∧
      (∀ g, (Φ.equiv 0 0).functor.map (A g) =
        ((Φ.compIso (i := 0) (j := 1) (l := 0) u u').inv ≫
          eu.hom ▷ (Φ.equiv 1 0).functor.obj u' ≫ β ◁ eu'.hom) ≫
          (β ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ ε) ≫
            β ◁ eu'.inv ≫ eu.inv ▷ (Φ.equiv 1 0).functor.obj u' ≫
              (Φ.compIso (i := 0) (j := 1) (l := 0) u u').hom) ∧
      ∑ g, P' g ≫ Q' g = 𝟙 ((u ≫ u').toFunctor.obj o) ∧
      (∀ g, Q' g ≫ P' g = 𝟙 (u'.toFunctor.obj (s g))) ∧
      (∀ g h, g ≠ h → Q' g ≫ P' h = 0) ∧
      ∀ g h, h ≠ g₀ → Q' h ≫ (A g).1.app o ≫ P' g = 0 := by
  obtain ⟨A, hiso, hA, hmap, hν⟩ := exists_transferred_loops Φ eu eu' θ φ ψ hmul
  obtain ⟨x, ⟨ex⟩⟩ := exists_obj_unit o
  choose S eS using fun g => exists_obj_unit (N := vectRegular E) (s g)
  let eS' g := (eS g).some
  let i : (x ≫ u).toFunctor.obj (𝟙_ E.carrier) ≅ u.toFunctor.obj o := u.toFunctor.mapIso ex
  obtain ⟨k₁, k₂, k₃⟩ := parts_conj i (fun g => (eS' g).symm) P Q hsum hid horth
  obtain ⟨ι, π, hs, hi, ho⟩ := exists_parts_of_obj_unit (F := x ≫ u) S
    (fun g => (eS' g).hom ≫ Q g ≫ i.inv) (fun g => i.hom ≫ P g ≫ (eS' g).inv) k₁ k₂ k₃
  obtain ⟨ν, hν⟩ := hν (o := 1) x
  obtain ⟨P', Q', h₁, h₂, h₃, h₄⟩ := exists_components_of_entries ν A S ι π hs hi ho g₀
    (fun g h hh => hν g (ι h) (π g) fun m => (existsUnique_hom_of_obj_unit _).unique rfl
      (show (0 : S h ≫ f g ⟶ S g).1.app _ = _ from
        (eq_zero_of_conj ((f g).toFunctor.mapIso (eS' h)) (eS' g) (hzero g h hh) _).symm))
    (𝟙_ E.carrier) ex
  obtain ⟨l₁, l₂, l₃⟩ := parts_conj (Iso.refl ((u ≫ u').toFunctor.obj o))
    (fun g => u'.toFunctor.mapIso (eS' g)) P' Q' h₁ h₂ h₃
  exact ⟨A, _, _, hiso, hA, hmap, l₁, l₂, l₃, fun g h hh => entry_conj _ _ (h₄ g h hh)⟩

end Transfer

end FusionFieldTheory.Boundary

end
