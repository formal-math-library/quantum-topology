import Canon.Lemmas.HigherFusion.FusionTwo.Pointed
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Simples
import Canon.Lemmas.Semisimple.SchurMultiplicity
import Canon.Lemmas.Semisimple.MorphismFormula

/-!
# Simple objects of a finite semisimple 2-category with two lines

Let every simple object of a finite semisimple 2-category have two simple 1-endomorphisms, the
identity and a 1-endomorphism `p` that is natural in the object and whose square is the identity.
Then a simple 1-morphism between simple objects either is an equivalence or absorbs `p`, two simple
1-morphisms that absorb `p` are isomorphic, and the composite of two of them contains an
equivalence. So a component has at most two classes of simple objects.

## Main definitions and results

* `FurtherProofs.EmergentFermions.LineFamily`
* `FurtherProofs.EmergentFermions.LineFamily.isEquivalence_or_absorbs`
* `FurtherProofs.EmergentFermions.LineFamily.nonempty_iso_of_absorbs`
* `FurtherProofs.EmergentFermions.LineFamily.equivalent_of_absorbs`
-/

universe w w' v u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.EmergentFermions

/-- In a semisimple category whose simple objects are isomorphic to members of a family, every
object is a finite direct sum of members of the family. -/
theorem exists_decomposition {C : Type u} [Category.{v} C] [Preadditive C] [IsPresemisimple C]
    {I : Type w} {X : I → C} (hX : ∀ S, Simple S → ∃ i, Nonempty (S ≅ X i)) (A : C) :
    Nonempty (Semisimple.Decomposition X A) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject A
  choose i σ using fun j => hX (S j) (hS j)
  refine ⟨{ n := n
            idx := i
            ι := fun j => (σ j).some.inv ≫ b.ι j ≫ e.hom
            π := fun j => e.inv ≫ b.π j ≫ (σ j).some.hom
            ι_π := fun i => by simp
            ι_π_ne := fun i j h => by simp [reassoc_of% b.ι_π, dif_neg h]
            total := ?_ }⟩
  have key := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
  simpa [Preadditive.sum_comp, Preadditive.comp_sum] using key

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- A right adjoint of a nonzero 1-morphism to a simple object is nonzero. -/
theorem not_isZero_of_adjoint {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    [LocallyLinear k B] (hB : IsFiniteSemisimpleTwoCategory B k) {X Y : B} [Simple (𝟙 Y)]
    {u : X ⟶ Y} {r : Y ⟶ X} (adj : u ⊣ r) (hu : ¬IsZero u) : ¬IsZero r := fun h => by
  have := (hB.isFiniteSemisimple Y Y).1
  obtain ⟨s, hs⟩ := exists_section_of_simple (counit_ne_zero (k := k) adj hu)
  exact Simple.not_isZero (𝟙 Y) (isZero_of_retract ⟨s, adj.counit, hs⟩ (isZero_comp_left k h u))

variable (B) in
/-- A family of 1-endomorphisms, natural in the object and of order two up to isomorphism, such that
the simple 1-endomorphisms of an object with simple identity are the identity and the member of the
family, and these are not isomorphic. -/
structure LineFamily where
  /-- The 1-endomorphism of an object. -/
  p : ∀ X : B, X ⟶ X
  /-- The family commutes with 1-morphisms. -/
  natural : ∀ {X Y : B} (u : X ⟶ Y), Nonempty (p X ≫ u ≅ u ≫ p Y)
  /-- The square of a member is the identity. -/
  square : ∀ X, Nonempty (p X ≫ p X ≅ 𝟙 X)
  /-- On a simple object the member is not the identity. -/
  ne_id : ∀ X, Simple (𝟙 X) → IsEmpty (p X ≅ 𝟙 X)
  /-- A simple object has no other simple 1-endomorphisms. -/
  simple : ∀ X, Simple (𝟙 X) → ∀ e : X ⟶ X, Simple e → Nonempty (e ≅ 𝟙 X) ∨ Nonempty (e ≅ p X)

namespace LineFamily

variable (L : LineFamily B)

/-- A 1-morphism absorbs the family if composing with the member does not change it. -/
def Absorbs {X Y : B} (u : X ⟶ Y) : Prop :=
  Nonempty (L.p X ≫ u ≅ u)

variable {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  (hB : IsFiniteSemisimpleTwoCategory B k)

/-- Composing with the member twice does nothing. -/
theorem nonempty_iso_twice {X Y : B} (u : X ⟶ Y) : Nonempty (L.p X ≫ L.p X ≫ u ≅ u) :=
  (L.square X).map fun e => (α_ _ _ _).symm ≪≫ whiskerRightIso e u ≪≫ λ_ u

include k in
/-- A simple 1-morphism with a nonzero 2-morphism from its composite with the member absorbs the
family. -/
theorem absorbs_of_ne_zero [∀ a b : B, IsPresemisimple (a ⟶ b)] {X Y : B} {u : X ⟶ Y} [Simple u]
    {t : L.p X ≫ u ⟶ u} (ht : t ≠ 0) : L.Absorbs u := by
  obtain ⟨s, hs⟩ := exists_section_of_simple ht
  obtain ⟨e⟩ := L.nonempty_iso_twice u
  let R : Retract (L.p X ≫ u) u :=
    (Retract.map ⟨s, t, hs⟩ (precomp Y (L.p X))).trans (Retract.ofIso e)
  exact nonempty_iso_of_retract R fun h =>
    Simple.not_isZero u ((isZero_comp_right k (L.p X) h).of_iso e.symm)

include hB

/-- A simple 1-morphism between simple objects is an equivalence or absorbs the family. -/
theorem isEquivalence_or_absorbs [IsAlgClosed k] {X Y : B} [Simple (𝟙 X)] [Simple (𝟙 Y)]
    (u : X ⟶ Y) [Simple u] : IsEquivalence u ∨ L.Absorbs u := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  refine or_iff_not_imp_right.2 fun hu => isEquivalence_of_simple_of_comp hB u fun e he t ht => ?_
  refine (L.simple X inferInstance e he).resolve_right fun ⟨f⟩ => hu ?_
  refine L.absorbs_of_ne_zero (k := k) (t := f.inv ▷ u ≫ t) fun h0 => ht ?_
  rw [← cancel_epi (f.inv ▷ u), h0, comp_zero]

/-- Two simple 1-morphisms between simple objects that absorb the family are isomorphic. -/
theorem nonempty_iso_of_absorbs [IsAlgClosed k] {X Y : B} [Simple (𝟙 X)] [Simple (𝟙 Y)]
    {u u' : X ⟶ Y} [Simple u] [Simple u'] (hu : L.Absorbs u) : Nonempty (u ≅ u') := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints u
  have hr := not_isZero_of_adjoint hB adj (Simple.not_isZero u)
  obtain ⟨e, he, ⟨R⟩⟩ := exists_simple_retract
    (not_isZero_comp hB (f := u') (g := r) (Simple.not_isZero u') hr)
  have hi : R.i ≠ 0 := fun h => Simple.not_isZero e <| by
    rw [IsZero.iff_id_eq_zero, ← R.retract, h, zero_comp]
  obtain ⟨f⟩ : Nonempty (e ≫ u ≅ u) := by
    obtain f | f := L.simple X inferInstance e he
    · exact f.map fun f => whiskerRightIso f u ≪≫ λ_ u
    · exact f.elim fun f => hu.map fun g => whiskerRightIso f u ≪≫ g
  have ht : adj.homEquiv₂.symm R.i ≠ 0 := fun h0 => hi <| by
    have := postcomp_additive k X r
    have h0r : (0 : e ≫ u ⟶ u') ▷ r = 0 := (postcomp X r).map_zero _ _
    rw [← adj.homEquiv₂.apply_symm_apply R.i, h0, Adjunction.homEquiv₂_apply, h0r,
      comp_zero, comp_zero, comp_zero]
  have hne : f.inv ≫ adj.homEquiv₂.symm R.i ≠ 0 := fun h => ht <| by
    rw [← cancel_epi f.inv, h, comp_zero]
  have := IsPresemisimple.isIso_of_simple hne
  exact ⟨asIso (f.inv ≫ adj.homEquiv₂.symm R.i)⟩

/-- The member of the family at a simple object is simple. -/
theorem simple_p [IsAlgClosed k] (X : B) [Simple (𝟙 X)] : Simple (L.p X) := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  obtain ⟨s⟩ := L.square X
  have hp : ¬IsZero (L.p X) := fun h =>
    Simple.not_isZero (𝟙 X) ((isZero_comp_right k (L.p X) h).of_iso s.symm)
  obtain ⟨e, he, ⟨R⟩⟩ := exists_simple_retract hp
  obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := L.simple X inferInstance e he
  · have R' : Retract (L.p X) (𝟙 X) := (Retract.ofIso (ρ_ _).symm).trans
      ((((Retract.ofIso f.symm).trans R).map (precomp X (L.p X))).trans (Retract.ofIso s))
    exact ((L.ne_id X inferInstance).false (nonempty_iso_of_retract R' hp).some).elim
  · exact Simple.of_iso f.symm

/-- The two simple 1-endomorphisms of a simple object. -/
def lines (X : B) (i : Bool) : X ⟶ X :=
  bif i then L.p X else 𝟙 X

/-- A simple 1-morphism has scalar 2-endomorphisms. -/
theorem exists_eq_smul_id [IsAlgClosed k] {X Y : B} (u : X ⟶ Y) [Simple u] (t : u ⟶ u) :
    ∃ c : k, t = c • 𝟙 u :=
  SemisimpleAbelian.exists_smul_id_of_division k
    (fun t => (eq_or_ne t 0).imp_right (hB.isFiniteSemisimple X Y).isIso_of_ne_zero)
    ((hB.isFiniteSemisimple X Y).2.1 u u) t

/-- A simple 1-morphism has a one-dimensional space of 2-endomorphisms. -/
theorem finrank_end [IsAlgClosed k] {X Y : B} (u : X ⟶ Y) [Simple u] :
    Module.finrank k (u ⟶ u) = 1 :=
  finrank_eq_one (𝟙 u) (id_nonzero u) fun t => (exists_eq_smul_id hB u t).imp fun _ h => h.symm

omit hB in
/-- Adjunctions preserve dimensions of spaces of 2-morphisms. -/
theorem finrank_comp_adjoint {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) (g : a ⟶ b)
    (h : a ⟶ c) : Module.finrank k (g ≫ l ⟶ h) = Module.finrank k (g ⟶ h ≫ r) :=
  LinearEquiv.finrank_eq
    { adj.homEquiv₂ (g := g) (h := h) with
      map_add' := fun s t => by
        change adj.homEquiv₂ (s + t) = adj.homEquiv₂ s + adj.homEquiv₂ t
        simp only [Adjunction.homEquiv₂_apply, LocallyLinear.add_whiskerRight (k := k),
          Preadditive.comp_add]
      map_smul' := fun c t => by
        change adj.homEquiv₂ (c • t) = c • adj.homEquiv₂ t
        simp only [Adjunction.homEquiv₂_apply, LocallyLinear.smul_whiskerRight,
          Linear.comp_smul] }

/-- The two simple 1-endomorphisms of a simple object are simple. -/
theorem simple_lines [IsAlgClosed k] (X : B) [Simple (𝟙 X)] : ∀ i, Simple (L.lines X i)
  | false => inferInstanceAs (Simple (𝟙 X))
  | true => L.simple_p hB X

/-- The two simple 1-endomorphisms of a simple object have no nonzero 2-morphisms between them. -/
theorem homOrthogonal_lines [IsAlgClosed k] (X : B) [Simple (𝟙 X)] :
    HomOrthogonal (L.lines X) := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have := L.simple_lines hB X
  have hne := L.ne_id X inferInstance
  intro i j hij
  refine subsingleton_of_forall_eq 0 fun t => by_contra fun ht => ?_
  have := IsPresemisimple.isIso_of_simple ht
  have e := asIso t
  obtain _ | _ := i <;> obtain _ | _ := j
  · exact hij rfl
  · exact hne.false e.symm
  · exact hne.false e
  · exact hij rfl

/-- Two simple 1-morphisms that absorb the family compose to a 1-morphism that contains an
equivalence. -/
theorem equivalent_of_absorbs [IsAlgClosed k] {X Y Z : B} [Simple (𝟙 X)] [Simple (𝟙 Y)]
    [Simple (𝟙 Z)] {u : X ⟶ Y} {v : Y ⟶ Z} [Simple u] [Simple v] (hu : L.Absorbs u)
    (hv : L.Absorbs v) : Equivalent B X Z := by
  by_contra hXZ
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have hf {a b : B} (f g : a ⟶ b) : Module.Finite k (f ⟶ g) := (hB.isFiniteSemisimple a b).2.1 f g
  obtain ⟨w, hw, -⟩ := exists_simple_retract
    (not_isZero_comp hB (Simple.not_isZero u) (Simple.not_isZero v))
  have hab (s : X ⟶ Z) (hs : Simple s) : L.Absorbs s :=
    (L.isEquivalence_or_absorbs hB s).resolve_left fun h => hXZ ⟨s, h⟩
  obtain ⟨D⟩ := exists_decomposition (X := fun _ : Unit => w)
    (fun s hs => ⟨(), L.nonempty_iso_of_absorbs hB (hab s hs)⟩) (u ≫ v)
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints v
  have h1 := D.finrank_hom_eq_sum_mul (k := k) (fun i j h => (h rfl).elim)
    (fun _ => exists_eq_smul_id hB w) (fun _ => id_nonzero w) (u ≫ v)
  rw [Fintype.sum_unique, D.finrank_hom_comm (fun i j h => (h rfl).elim)
    (fun _ => exists_eq_smul_id hB w) (fun _ => id_nonzero w) ()] at h1
  have := L.simple_lines hB Y
  obtain ⟨E⟩ := exists_decomposition (X := L.lines Y) (fun s hs => by
    obtain h | h := L.simple Y inferInstance s hs
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩) (v ≫ r)
  have := precomp_additive k Y u
  have h2 := E.finrank_hom_map (k := k) (precomp Y u) (L.homOrthogonal_lines hB Y)
    (fun i => exists_eq_smul_id hB _) (fun i => id_nonzero _) u
  have h3 : ∀ i, Module.finrank k (L.lines Y i ⟶ v ≫ r) = 1 := by
    have h {e : Y ⟶ Y} (f : e ≫ v ≅ v) : Module.finrank k (e ⟶ v ≫ r) = 1 := by
      rw [← finrank_comp_adjoint adj, (Linear.homCongr k f (Iso.refl v)).finrank_eq,
        finrank_end hB v]
    rintro (_ | _)
    · exact h (λ_ v)
    · exact hv.elim h
  have h4 : ∀ i, Module.finrank k (u ⟶ (precomp Y u).obj (L.lines Y i)) = 1 := by
    have h {e : Y ⟶ Y} (f : u ≫ e ≅ u) : Module.finrank k (u ⟶ u ≫ e) = 1 := by
      rw [(Linear.homCongr k (Iso.refl u) f).finrank_eq, finrank_end hB u]
    rintro (_ | _)
    · exact h (ρ_ u)
    · exact (L.natural u).elim fun n => hu.elim fun f => h (n.symm ≪≫ f)
  simp only [Fintype.sum_bool, h3, h4] at h2
  have h5 : Module.finrank k (u ≫ v ⟶ u ≫ v) = 2 := by
    rw [finrank_comp_adjoint adj]
    exact (Linear.homCongr k (Iso.refl u) (α_ u v r)).finrank_eq.trans h2
  rw [h5] at h1
  have h6 : Module.finrank k (w ⟶ u ≫ v) ≤ 1 ∨ 2 ≤ Module.finrank k (w ⟶ u ≫ v) := by omega
  obtain h | h := h6 <;> nlinarith

/-- Two simple objects with a simple 1-morphism that absorbs the family are not equivalent. -/
theorem not_equivalent_of_absorbs [IsAlgClosed k] {X Y : B} [Simple (𝟙 X)] [Simple (𝟙 Y)]
    {u : X ⟶ Y} [Simple u] (hu : L.Absorbs u) : ¬Equivalent B X Y := by
  rintro ⟨f, g, ⟨η⟩, ⟨ε⟩⟩
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have hf : ¬IsZero f := fun h => Simple.not_isZero (𝟙 X) ((isZero_comp_left k h g).of_iso η)
  have hg : ¬IsZero g := fun h => Simple.not_isZero (𝟙 X) ((isZero_comp_right k f h).of_iso η)
  obtain ⟨e, he, ⟨R⟩⟩ := exists_simple_retract hf
  obtain ⟨s⟩ := L.nonempty_iso_of_absorbs hB (u' := e) hu
  obtain ⟨h⟩ := hu
  have R' : Retract (e ≫ g) (𝟙 X) := (R.map (postcomp X g)).trans (Retract.ofIso η.symm)
  obtain ⟨t⟩ := nonempty_iso_of_retract R' (not_isZero_comp hB (Simple.not_isZero e) hg)
  exact (L.ne_id X inferInstance).false ((ρ_ _).symm ≪≫ whiskerLeftIso _ t.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso _ s.symm ≪≫ h ≪≫ s) g ≪≫ t)

/-- If a simple 1-morphism from `X` to `Y` absorbs the family, every simple object with a nonzero
1-morphism from `X` is equivalent to `X` or to `Y`. -/
theorem equivalent_or_equivalent [IsAlgClosed k] {X Y Z : B} [Simple (𝟙 X)] [Simple (𝟙 Y)]
    [Simple (𝟙 Z)] {u : X ⟶ Y} [Simple u] (hu : L.Absorbs u) {f : X ⟶ Z} (hf : ¬IsZero f) :
    Equivalent B X Z ∨ Equivalent B Y Z := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  obtain ⟨v, hv, -⟩ := exists_simple_retract hf
  refine (L.isEquivalence_or_absorbs hB v).imp (fun h => ⟨v, h⟩) fun hv => ?_
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints u
  have hr := not_isZero_of_adjoint hB adj (Simple.not_isZero u)
  obtain ⟨s, hs, -⟩ := exists_simple_retract hr
  refine L.equivalent_of_absorbs hB (u := s) ((L.isEquivalence_or_absorbs hB s).resolve_left
    fun h => L.not_equivalent_of_absorbs hB hu (equivalent_symm ⟨s, h⟩)) hv

/-- An object that receives a 1-morphism from `X` with scalar 2-endomorphisms of which every
1-morphism from `X` is a sum of copies contains a simple object that receives a simple 1-morphism
from `X` absorbing the family. -/
theorem exists_absorbs [IsAlgClosed k] {X b : B} [Simple (𝟙 X)] {l : X ⟶ b}
    (h1 : Module.finrank k (l ⟶ l) = 1) (h2 : ∀ f : X ⟶ b, ∃ (n : ℕ) (t : Fin n → (f ⟶ l))
      (s : Fin n → (l ⟶ f)), ∑ i, t i ≫ s i = 𝟙 f) :
    ∃ (c : B) (_ : Simple (𝟙 c)) (σ : X ⟶ c), Simple σ ∧ L.Absorbs σ := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have h0 : 𝟙 l ≠ 0 := fun h => by
    have : Subsingleton (l ⟶ l) := ⟨fun a b => by
      rw [← Category.comp_id a, ← Category.comp_id b, h, comp_zero, comp_zero]⟩
    exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h1)
  have hl : Simple l := Reduction.simple_of_scalar_end (k := k)
    (fun h => h0 ((IsZero.iff_id_eq_zero l).1 h)) fun f =>
      ((finrank_eq_one_iff_of_nonzero' (𝟙 l) h0).1 h1 f).imp fun _ h => h.symm
  obtain ⟨e⟩ : L.Absorbs l := by
    obtain ⟨n, t, s, hts⟩ := h2 (L.p X ≫ l)
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨e⟩ := L.nonempty_iso_twice l
      refine Simple.not_isZero l ((isZero_comp_right k (L.p X) (g := L.p X ≫ l)
        ((IsZero.iff_id_eq_zero _).2 ?_)).of_iso e.symm)
      rw [← hts]
      exact Finset.sum_eq_zero fun i _ => by rw [hc i, zero_comp]
    exact L.absorbs_of_ne_zero (k := k) hi
  obtain ⟨D⟩ := exists_simpleSummands hB b
  obtain ⟨i, hi⟩ : ∃ i, ¬IsZero (l ≫ D.ρ i) := by
    by_contra hc
    push Not at hc
    exact Simple.not_isZero l (D.isZero_of_ρ (k := k) hc)
  obtain ⟨σ, hσ, ⟨R⟩⟩ := exists_simple_retract hi
  let f : σ ≅ (σ ≫ D.ι i) ≫ D.ρ i :=
    (ρ_ σ).symm ≪≫ whiskerLeftIso σ (D.unit i).symm ≪≫ (α_ _ _ _).symm
  have R' : Retract (σ ≫ D.ι i) l := (R.map (postcomp X (D.ι i))).trans
    ((Retract.ofIso (α_ _ _ _)).trans (((D.retract i).map (precomp b l)).trans
      (Retract.ofIso (ρ_ l))))
  obtain ⟨g⟩ := nonempty_iso_of_retract R' fun h =>
    Simple.not_isZero σ ((isZero_comp_left k h (D.ρ i)).of_iso f)
  exact ⟨D.obj i, D.simple i, σ, hσ, ⟨whiskerLeftIso _ (f ≪≫ whiskerRightIso g _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (e ≪≫ g.symm) _ ≪≫ f.symm⟩⟩

end LineFamily

end FurtherProofs.EmergentFermions
