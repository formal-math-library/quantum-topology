/-
Simple objects next to one with the 1-endomorphisms of an Ising category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.TwoComponents

/-!
# Simple objects next to one with the 1-endomorphisms of an Ising category

Let the simple 1-endomorphisms of an object `z` of a finite semisimple 2-category be the identity,
an involution `p` and a 1-endomorphism `s` that absorbs `p`. Let `u` be a simple 1-morphism from `z`
to a simple object. If all 2-morphisms `s ≫ u ⟶ u` and `s ≫ s ≫ u ⟶ s ≫ u` are zero, then the two
objects are equivalent.

* `FurtherProofs.EmergentFermions.IsIsingPair`: the 1-endomorphisms `p` and `s`.
* `FurtherProofs.EmergentFermions.IsIsingPair.exists_isEquivalence`: the equivalence.
-/

universe w w' v u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.EmergentFermions

/-- In a semisimple category an object whose simple retracts are isomorphic to members of a family
is a finite direct sum of members of the family. -/
theorem exists_decomposition_of_retract {C : Type u} [Category.{v} C] [Preadditive C]
    [IsPresemisimple C] {I : Type w} {X : I → C} {A : C}
    (hX : ∀ S, Simple S → Retract S A → ∃ i, Nonempty (S ≅ X i)) :
    Nonempty (Semisimple.Decomposition X A) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject A
  choose i σ using fun j => hX (S j) (hS j) ⟨b.ι j ≫ e.hom, e.inv ≫ b.π j, by simp⟩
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

/-- The transpose of a nonzero 2-morphism to a composite with a right adjoint is not zero. -/
theorem homEquiv₂_symm_ne_zero (k : Type w) [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    [LocallyLinear k B] {a b c : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r) {g : a ⟶ b} {h : a ⟶ c}
    {t : g ⟶ h ≫ r} (ht : t ≠ 0) : adj.homEquiv₂.symm t ≠ 0 := fun h0 => ht <| by
  have := postcomp_additive k a r
  have h0r : (0 : g ≫ l ⟶ h) ▷ r = 0 := (postcomp a r).map_zero _ _
  rw [← adj.homEquiv₂.apply_symm_apply t, h0, Adjunction.homEquiv₂_apply, h0r, comp_zero,
    comp_zero, comp_zero]

/-- The simple 1-endomorphisms of `z` are the identity, an involution `p` and a 1-endomorphism `s`
that absorbs `p`. -/
structure IsIsingPair {z : B} (p s : z ⟶ z) : Prop where
  square : Nonempty (p ≫ p ≅ 𝟙 z)
  isEmpty_iso : IsEmpty (p ≅ 𝟙 z)
  simple_left : Simple p
  simple_right : Simple s
  absorbs : Nonempty (s ≫ p ≅ s)
  iso_of_simple (e : z ⟶ z) : Simple e → Nonempty (e ≅ 𝟙 z) ∨ Nonempty (e ≅ p) ∨ Nonempty (e ≅ s)

namespace IsIsingPair

variable {z Y : B} {p s : z ⟶ z} (h : IsIsingPair p s)
  {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  (hB : IsFiniteSemisimpleTwoCategory B k)

include h

include k in
/-- A simple 1-morphism with a nonzero 2-morphism from its composite with the involution absorbs
it. -/
theorem nonempty_iso_of_ne_zero [∀ a b : B, IsPresemisimple (a ⟶ b)] {u : z ⟶ Y} [Simple u]
    {t : p ≫ u ⟶ u} (ht : t ≠ 0) : Nonempty (p ≫ u ≅ u) := by
  obtain ⟨r, hr⟩ := exists_section_of_simple ht
  obtain ⟨e⟩ := h.square
  let R : Retract (p ≫ u) u := (Retract.map ⟨r, t, hr⟩ (precomp Y p)).trans
    (Retract.ofIso ((α_ _ _ _).symm ≪≫ whiskerRightIso e u ≪≫ λ_ u))
  exact nonempty_iso_of_retract R fun h0 => Simple.not_isZero u
    ((isZero_comp_right k p h0).of_iso ((α_ _ _ _).symm ≪≫ whiskerRightIso e u ≪≫ λ_ u).symm)

include hB

/-- A simple 1-morphism that absorbs the involution is isomorphic to every other one to which it has
no odd 2-morphisms. -/
theorem nonempty_iso_of_absorbs [IsAlgClosed k] [Simple (𝟙 z)] [Simple (𝟙 Y)] {u u' : z ⟶ Y}
    [Simple u] [Simple u'] (hu : Nonempty (p ≫ u ≅ u)) (hs : ∀ t : s ≫ u ⟶ u', t = 0) :
    Nonempty (u ≅ u') := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints u
  have hr := not_isZero_of_adjoint hB adj (Simple.not_isZero u)
  obtain ⟨e, he, ⟨R⟩⟩ := exists_simple_retract
    (not_isZero_comp hB (f := u') (g := r) (Simple.not_isZero u') hr)
  have hi : R.i ≠ 0 := fun h => Simple.not_isZero e <| by
    rw [IsZero.iff_id_eq_zero, ← R.retract, h, zero_comp]
  have ht := homEquiv₂_symm_ne_zero k adj hi
  obtain ⟨f⟩ : Nonempty (e ≫ u ≅ u) := by
    obtain f | f | f := h.iso_of_simple e he
    · exact f.map fun f => whiskerRightIso f u ≪≫ λ_ u
    · exact f.elim fun f => hu.map fun g => whiskerRightIso f u ≪≫ g
    · refine f.elim fun f => (ht ?_).elim
      rw [← cancel_epi (f.inv ▷ u), hs (f.inv ▷ u ≫ _), comp_zero]
  have hne : f.inv ≫ adj.homEquiv₂.symm R.i ≠ 0 := fun h => ht <| by
    rw [← cancel_epi f.inv, h, comp_zero]
  have := IsPresemisimple.isIso_of_simple hne
  exact ⟨asIso (f.inv ≫ adj.homEquiv₂.symm R.i)⟩

/-- The endomorphisms of `s ≫ u` for a simple 1-morphism `u` that absorbs the involution. -/
theorem finrank_end_comp [IsAlgClosed k] [Simple (𝟙 z)] [Simple (𝟙 Y)] {u : z ⟶ Y} [Simple u]
    (hu : Nonempty (p ≫ u ≅ u)) (hs : ∀ t : s ≫ u ⟶ u, t = 0) :
    Module.finrank k (s ≫ u ⟶ s ≫ u) = 2 := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have hf {a b : B} (f g : a ⟶ b) : Module.Finite k (f ⟶ g) := (hB.isFiniteSemisimple a b).2.1 f g
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hB.hasAdjoints u
  have := h.simple_left
  have := h.simple_right
  have hl : ∀ i : Bool, Simple (bif i then p else 𝟙 z)
    | false => inferInstanceAs (Simple (𝟙 z))
    | true => inferInstanceAs (Simple p)
  have ho : HomOrthogonal fun i : Bool => bif i then p else 𝟙 z := fun i j hij =>
    subsingleton_of_forall_eq 0 fun t => by_contra fun ht => by
      have := IsPresemisimple.isIso_of_simple ht
      have e := asIso t
      obtain _ | _ := i <;> obtain _ | _ := j
      · exact hij rfl
      · exact h.isEmpty_iso.false e.symm
      · exact h.isEmpty_iso.false e
      · exact hij rfl
  obtain ⟨E⟩ := exists_decomposition_of_retract (X := fun i : Bool => bif i then p else 𝟙 z)
    (A := u ≫ r) fun S hS R => by
      obtain f | f | ⟨⟨f⟩⟩ := h.iso_of_simple S hS
      · exact ⟨false, f⟩
      · exact ⟨true, f⟩
      · have hi : R.i ≠ 0 := fun h => Simple.not_isZero S <| by
          rw [IsZero.iff_id_eq_zero, ← R.retract, h, zero_comp]
        refine (homEquiv₂_symm_ne_zero k adj hi ?_).elim
        rw [← cancel_epi (f.inv ▷ u), hs (f.inv ▷ u ≫ _), comp_zero]
  have := precomp_additive k z s
  have h2 := E.finrank_hom_map (k := k) (precomp z s) ho
    (fun i => LineFamily.exists_eq_smul_id hB _) (fun i => id_nonzero _) s
  have h3 : ∀ i : Bool, Module.finrank k ((bif i then p else 𝟙 z) ⟶ u ≫ r) = 1 := by
    have h {e : z ⟶ z} (f : e ≫ u ≅ u) : Module.finrank k (e ⟶ u ≫ r) = 1 := by
      rw [← LineFamily.finrank_comp_adjoint adj, (Linear.homCongr k f (Iso.refl u)).finrank_eq,
        LineFamily.finrank_end hB u]
    rintro (_ | _)
    · exact h (λ_ u)
    · exact hu.elim h
  have h4 : ∀ i : Bool, Module.finrank k (s ⟶ (precomp z s).obj (bif i then p else 𝟙 z)) = 1 := by
    have h' {e : z ⟶ z} (f : s ≫ e ≅ s) : Module.finrank k (s ⟶ s ≫ e) = 1 := by
      rw [(Linear.homCongr k (Iso.refl s) f).finrank_eq, LineFamily.finrank_end hB s]
    rintro (_ | _)
    · exact h' (ρ_ s)
    · exact h.absorbs.elim h'
  simp only [Fintype.sum_bool, h3, h4] at h2
  rw [LineFamily.finrank_comp_adjoint adj]
  exact (Linear.homCongr k (Iso.refl s) (α_ s u r)).finrank_eq.trans h2

/-- **A simple object that receives a simple 1-morphism `u` from `z`** is equivalent to `z`, by `u`
or by a retract of `s ≫ u`, when there are no odd 2-morphisms. -/
theorem exists_isEquivalence [IsAlgClosed k] [Simple (𝟙 z)] [Simple (𝟙 Y)] (u : z ⟶ Y) [Simple u]
    (hs : ∀ t : s ≫ u ⟶ u, t = 0) (hs' : ∀ t : s ≫ s ≫ u ⟶ s ≫ u, t = 0) :
    IsEquivalence u ∨ ∃ v : z ⟶ Y, IsEquivalence v ∧ Nonempty (Retract v (s ≫ u)) := by
  have (a b : B) : IsSemisimpleCategory (a ⟶ b) := (hB.isFiniteSemisimple a b).1
  have hf {a b : B} (f g : a ⟶ b) : Module.Finite k (f ⟶ g) := (hB.isFiniteSemisimple a b).2.1 f g
  have := h.simple_right
  by_cases hu : Nonempty (p ≫ u ≅ u)
  · obtain ⟨v, hv, ⟨R⟩⟩ := exists_simple_retract
      (not_isZero_comp hB (f := s) (g := u) (Simple.not_isZero s) (Simple.not_isZero u))
    have hodd {w : z ⟶ Y} (R' : Retract w (s ≫ u)) (t : s ≫ v ⟶ w) : t = 0 := by
      have key := hs' (s ◁ R.r ≫ t ≫ R'.i)
      rw [← cancel_mono R'.i, ← Category.id_comp (t ≫ R'.i), ← Bicategory.whiskerLeft_id,
        ← R.retract, Bicategory.whiskerLeft_comp, Category.assoc, key, comp_zero, zero_comp]
    refine .inr ⟨v, isEquivalence_of_simple_of_comp hB v fun e he t ht => ?_, ⟨R⟩⟩
    obtain f | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h.iso_of_simple e he
    · exact f
    · have hv' : Nonempty (p ≫ v ≅ v) := h.nonempty_iso_of_ne_zero (k := k) (t := f.inv ▷ v ≫ t)
        fun h0 => ht <| by rw [← cancel_epi (f.inv ▷ v), h0, comp_zero]
      obtain ⟨D⟩ := exists_decomposition_of_retract (X := fun _ : Unit => v) (A := s ≫ u)
        fun S hS R' => ⟨(), (h.nonempty_iso_of_absorbs hB hv' (hodd R')).map Iso.symm⟩
      have h1 := D.finrank_hom_eq_sum_mul (k := k) (fun i j h => (h rfl).elim)
        (fun _ => LineFamily.exists_eq_smul_id hB v) (fun _ => id_nonzero v) (s ≫ u)
      rw [Fintype.sum_unique, D.finrank_hom_comm (fun i j h => (h rfl).elim)
        (fun _ => LineFamily.exists_eq_smul_id hB v) (fun _ => id_nonzero v) (),
        h.finrank_end_comp hB hu hs] at h1
      have h6 : Module.finrank k (v ⟶ s ≫ u) ≤ 1 ∨ 2 ≤ Module.finrank k (v ⟶ s ≫ u) := by omega
      obtain h | h := h6 <;> nlinarith
    · refine (ht ?_).elim
      rw [← cancel_epi (f.inv ▷ v), hodd R (f.inv ▷ v ≫ t), comp_zero]
  · refine .inl (isEquivalence_of_simple_of_comp hB u fun e he t ht => ?_)
    obtain f | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h.iso_of_simple e he
    · exact f
    · refine (hu (h.nonempty_iso_of_ne_zero (k := k) (t := f.inv ▷ u ≫ t) fun h0 => ht ?_)).elim
      rw [← cancel_epi (f.inv ▷ u), h0, comp_zero]
    · refine (ht ?_).elim
      rw [← cancel_epi (f.inv ▷ u), hs (f.inv ▷ u ≫ t), comp_zero]

end IsIsingPair

end FurtherProofs.EmergentFermions
