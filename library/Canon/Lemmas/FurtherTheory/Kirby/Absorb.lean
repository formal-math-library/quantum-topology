/-
Arcs that absorb the identity diagram of a pair of ends.
-/
import Canon.Lemmas.FurtherTheory.Kirby.Carries
import Canon.Lemmas.Kirby.Handlebody.HandleTangles

/-!
# Absorbed pairs of ends

A class absorbs a pair of its top ends when, after any class that carries the two ends to the last
two, the bent action on these two changes nothing.  Sliding and cancelling shows that this does not
depend on the class chosen to carry them.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat Kirby.HandlebodyCat

namespace FurtherTheory.KirbyArcs

section Generic

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

theorem comp_whiskerLeft_bend [ExactPairing X X] {L M Q : C} (T : L ⟶ M ⊗ Q) (a : Q ⊗ X ⟶ X) :
    T ≫ M ◁ LoopTurn.bend a =
      LoopTurn.bendAt (T ▷ X ≫ (α_ M Q X).hom ≫ M ◁ a) :=
  calc _ = 𝟙 _ ⊗≫ (T ▷ 𝟙_ C ≫ (M ⊗ Q) ◁ η_ X X) ⊗≫ (M ◁ a) ▷ X ⊗≫ 𝟙 _ := by
        simp only [LoopTurn.bend]
        monoidal
    _ = 𝟙 _ ⊗≫ L ◁ η_ X X ⊗≫ (T ▷ X ≫ (α_ M Q X).hom ≫ M ◁ a) ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        simp only [LoopTurn.bendAt]
        monoidal

theorem bendAt_comp [ExactPairing X X] {L M N : C} (F : L ⊗ X ⟶ M ⊗ X) (G : M ⊗ X ⟶ N ⊗ X) :
    LoopTurn.bendAt (F ≫ G) =
      LoopTurn.bendAt F ≫ (α_ M X X).inv ≫ G ▷ X ≫ (α_ N X X).hom := by
  simp only [LoopTurn.bendAt]
  monoidal

theorem loopAct_leg [BraidedCategory C] {M Q : C} (a : Q ⊗ X ⟶ X) :
    (α_ (M ⊗ X) Q X).hom ≫ (M ⊗ X) ◁ a ≫ (α_ M X X).hom ≫ M ◁ (β_ X X).hom =
      slideOver X M Q ▷ X ≫ (α_ (M ⊗ Q) X X).hom ≫ (M ⊗ Q) ◁ (β_ X X).hom ≫
        (α_ (M ⊗ Q) X X).inv ≫ ((α_ M Q X).hom ≫ M ◁ a) ▷ X ≫ (α_ M X X).hom :=
  calc _ = 𝟙 _ ⊗≫ M ◁ (X ◁ a ≫ (β_ X X).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((β_ X (Q ⊗ X)).hom ≫ a ▷ X) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right]
    _ = _ := by
        simp only [slideOver]
        rw [BraidedCategory.braiding_tensor_right_hom]
        monoidal

theorem loopAct_flip [BraidedCategory C] {L M M' Q : C} (T : L ⟶ M ⊗ (X ⊗ X))
    (B : M ⊗ X ⟶ (M' ⊗ X) ⊗ Q) (a : Q ⊗ X ⟶ X) (γ : M ⊗ (X ⊗ X) ⟶ M' ⊗ (X ⊗ X))
    (h : (α_ M X X).hom ≫ γ ≫ (α_ M' X X).inv =
      B ▷ X ≫ (α_ (M' ⊗ X) Q X).hom ≫ (M' ⊗ X) ◁ a) :
    (T ≫ γ) ≫ M' ◁ (β_ X X).hom =
      ((T ≫ (α_ M X X).inv ≫ (B ≫ slideOver X M' Q) ▷ X ≫ (α_ (M' ⊗ Q) X X).hom) ≫
        (M' ⊗ Q) ◁ (β_ X X).hom) ≫
          (α_ (M' ⊗ Q) X X).inv ≫ ((α_ M' Q X).hom ≫ M' ◁ a) ▷ X ≫ (α_ M' X X).hom := by
  have hγ : γ = (α_ M X X).inv ≫
      (B ▷ X ≫ (α_ (M' ⊗ X) Q X).hom ≫ (M' ⊗ X) ◁ a) ≫ (α_ M' X X).hom := by
    rw [← h]
    simp
  rw [hγ]
  simp only [Category.assoc, loopAct_leg]
  monoidal

end Generic

attribute [local instance] strandPairing

/-- The bent action on the last two ends changes nothing. -/
def Fixed {X M : KirbyTangleCat} (T : X ⟶ M ⊗ pair) : Prop :=
  T ≫ M ◁ proj = T

theorem Fixed.comp_whiskerRight {X M N : KirbyTangleCat} {T : X ⟶ M ⊗ pair} (hT : Fixed T)
    (h : M ⟶ N) : Fixed (T ≫ h ▷ pair) := by
  rw [Fixed, Category.assoc, ← whisker_exchange, ← Category.assoc, hT]

theorem Fixed.precomp {W X M : KirbyTangleCat} {T : X ⟶ M ⊗ pair} (hT : Fixed T) (h : W ⟶ X) :
    Fixed (h ≫ T) := by
  rw [Fixed, Category.assoc, hT]

theorem fixed_bendAt {L M : KirbyTangleCat} {Φ : ∀ A, L ⊗ A ⟶ M ⊗ A} (hΦ : IsArcFamily Φ) :
    Fixed (LoopTurn.bendAt (Φ strand)) :=
  hΦ.bendAt_comp_proj

/-- A family on the first of the two ends keeps them absorbed. -/
theorem Fixed.comp_family {X M N : KirbyTangleCat} {T : X ⟶ M ⊗ pair} (hT : Fixed T)
    {Φ : ∀ A, M ⊗ A ⟶ N ⊗ A} (hΦ : IsArcFamily Φ) :
    Fixed (T ≫ (α_ M strand strand).inv ≫ Φ strand ▷ strand ≫ (α_ N strand strand).hom) := by
  have hF : IsArcFamily fun A => T ▷ A ≫ (α_ M pair A).hom ≫ M ◁ action A :=
    (isArcFamily_whiskerRight T).comp (isArcFamily_whiskerLeft_action M)
  have e : LoopTurn.bendAt (T ▷ strand ≫ (α_ M pair strand).hom ≫ M ◁ action strand) = T :=
    (comp_whiskerLeft_bend T (action strand)).symm.trans hT
  have k := fixed_bendAt (hF.comp hΦ)
  rw [bendAt_comp, e] at k
  exact k

theorem ends_tensor (A B : KirbyTangleCat) : (A ⊗ B).ends = A.ends + B.ends :=
  rfl

theorem ends_strand : strand.ends = 1 :=
  rfl

theorem carries_associator (A B D : KirbyTangleCat) {i : ℕ} (h : i < A.ends + B.ends + D.ends) :
    Carries (α_ A B D).hom i i ∧ Carries (α_ A B D).inv i i := by
  rw [KirbyTangleCat.associator_eq, eqToIso.hom, eqToIso.inv]
  exact ⟨carries_eqToHom _ h,
    carries_eqToHom _ (show i < A.ends + (B.ends + D.ends) by omega)⟩

/-- A class carrying its last end is the single strand of a family. -/
theorem Carries.exists_family {A B : KirbyTangleCat} {f : A ⊗ strand ⟶ B ⊗ strand}
    (h : Carries f A.ends B.ends) :
    ∃ Φ : ∀ Z, A ⊗ Z ⟶ B ⊗ Z, IsArcFamily Φ ∧ Φ strand = f := by
  obtain ⟨L, R, L', R', g, hA, hB, hi, hj, hg, Φ, hΦ, e⟩ := h
  obtain rfl : L = A := eq_of_ends hi
  obtain rfl : L' = B := eq_of_ends hj
  have h₁ : L.ends + 1 = L.ends + 1 + R.ends := congrArg KirbyTangleCat.ends hA
  have h₂ : L'.ends + 1 = L'.ends + 1 + R'.ends := congrArg KirbyTangleCat.ends hB
  obtain rfl : R = 𝟙_ KirbyTangleCat := eq_of_ends (show R.ends = 0 by omega)
  obtain rfl : R' = 𝟙_ KirbyTangleCat := eq_of_ends (show R'.ends = 0 by omega)
  have hf : f = (ρ_ (L ⊗ strand)).inv ≫ g ≫ (ρ_ (L' ⊗ strand)).hom := by
    refine eq_of_heq (hg.trans ?_)
    simp only [KirbyTangleCat.rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  refine ⟨_, (isArcFamily_whiskerRight (ρ_ L).inv).comp
    (hΦ.comp (isArcFamily_whiskerRight (ρ_ L').hom)), ?_⟩
  have hs : ∀ Y : KirbyTangleCat, slide Y (𝟙_ KirbyTangleCat) =
      (ρ_ (Y ⊗ strand)).hom ≫ (ρ_ Y).inv ▷ strand := by
    intro Y
    simp only [slideOver, braiding_tensorUnit_right]
    monoidal
  rw [hs, hs, Category.assoc] at e
  rw [hf, ← cancel_mono ((ρ_ L').inv ▷ strand), ← cancel_epi ((ρ_ (L ⊗ strand)).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [e]
  simp

theorem Fixed.comp_leg {X M N : KirbyTangleCat} {T : X ⟶ M ⊗ pair} (hT : Fixed T)
    {f : M ⊗ strand ⟶ N ⊗ strand} (hf : Carries f M.ends N.ends) :
    Fixed (T ≫ (α_ M strand strand).inv ≫ f ▷ strand ≫ (α_ N strand strand).hom) := by
  obtain ⟨Φ, hΦ, rfl⟩ := hf.exists_family
  exact hT.comp_family hΦ

theorem Fixed.comp_twist {X M : KirbyTangleCat} {T : X ⟶ M ⊗ pair} (hT : Fixed T) (b : Bool) :
    Fixed (T ≫ M ◁ (bundleTwist b strand ▷ strand)) := by
  have k := hT.comp_leg ((carries_bundleTwist_strand b).whiskerLeft M)
  rwa [whisker_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc] at k

theorem Fixed.comp_commute {X M : KirbyTangleCat} {T : X ⟶ M ⊗ pair} (hT : Fixed T)
    {t : pair ⟶ pair} (ht : proj ≫ t = t ≫ proj) : Fixed (T ≫ M ◁ t) := by
  rw [Fixed, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← ht,
    MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hT]

theorem braiding_strand_eq :
    (β_ strand strand).hom = antipodeTangle ≫ bundleTwist false strand ▷ strand := by
  rw [antipodeTangle, show Curl.curlRight strand = bundleTwist true strand from
    (bundleTwist_strand true).symm, Category.assoc, ← comp_whiskerRight,
    show bundleTwist true strand ≫ bundleTwist false strand = 𝟙 strand from
      bundleTwist_strand_comp true, id_whiskerRight, Category.comp_id]

theorem braiding_strand_inv_eq :
    (β_ strand strand).inv = bundleTwist true strand ▷ strand ≫ antipodeInvTangle := by
  rw [antipodeInvTangle, ← comp_whiskerRight_assoc,
    show bundleTwist true strand ≫ bundleTwist false strand = 𝟙 strand from
      bundleTwist_strand_comp true, id_whiskerRight, Category.id_comp]

/-- The two ends may be exchanged. -/
theorem fixed_flip_iff {X M : KirbyTangleCat} {T : X ⟶ M ⊗ pair} :
    Fixed (T ≫ M ◁ (β_ strand strand).hom) ↔ Fixed T := by
  constructor
  · intro h
    have k := (h.comp_twist true).comp_commute proj_comp_antipodeInvTangle
    rwa [Category.assoc (T ≫ _), ← MonoidalCategory.whiskerLeft_comp, ← braiding_strand_inv_eq,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id] at k
  · intro h
    have k := (h.comp_commute proj_comp_antipodeTangle).comp_twist false
    rwa [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← braiding_strand_eq] at k

/-- A side class carries every end of the bundle beside it. -/
theorem carries_whiskerLeft_hom {A B D : KirbyTangleCat} (h : B ⟶ D) {i : ℕ} (hi : i < A.ends) :
    Carries (A ◁ h) i i := by
  obtain ⟨L, R, rfl, rfl⟩ : ∃ L R, A = (L ⊗ strand) ⊗ R ∧ L.ends = i :=
    ⟨⟨i⟩, ⟨A.ends - i - 1⟩, eq_of_ends (show A.ends = i + 1 + (A.ends - i - 1) by omega), rfl⟩
  refine ((carries_beside_left (R ◁ h)).whiskerLeft L).congr ?_ ?_ ?_
  · exact eq_of_ends (show L.ends + (1 + (R.ends + B.ends)) = L.ends + 1 + R.ends + B.ends by omega)
  · exact eq_of_ends (show L.ends + (1 + (R.ends + D.ends)) = L.ends + 1 + R.ends + D.ends by omega)
  · refine (((tensor_whiskerLeft_heq (L ⊗ strand) R h).trans ?_)).symm
    exact tensor_whiskerLeft_heq L strand (R ◁ h)

/-- A side class carries every end of the bundle beside it. -/
theorem carries_whiskerRight_hom {A B D : KirbyTangleCat} (h : B ⟶ D) {i : ℕ} (hi : i < A.ends) :
    Carries (h ▷ A) (B.ends + i) (D.ends + i) := by
  obtain ⟨L, R, rfl, rfl⟩ : ∃ L R, A = (L ⊗ strand) ⊗ R ∧ L.ends = i :=
    ⟨⟨i⟩, ⟨A.ends - i - 1⟩, eq_of_ends (show A.ends = i + 1 + (A.ends - i - 1) by omega), rfl⟩
  refine ((carries_beside (h ▷ L)).whiskerRight R).congr ?_ ?_ ?_
  · exact eq_of_ends (show B.ends + L.ends + 1 + R.ends = B.ends + (L.ends + 1 + R.ends) by omega)
  · exact eq_of_ends (show D.ends + L.ends + 1 + R.ends = D.ends + (L.ends + 1 + R.ends) by omega)
  · refine ((whiskerRight_tensor_heq (L ⊗ strand) R h).trans ?_).symm
    exact whiskerRight_heq rfl
      (eq_of_ends (show B.ends + (L.ends + 1) = B.ends + L.ends + 1 by omega))
      (eq_of_ends (show D.ends + (L.ends + 1) = D.ends + L.ends + 1 by omega))
      (whiskerRight_tensor_heq L strand h)

/-- A crossing of bundles carries the ends of the first. -/
theorem carries_braiding_fst (A B : KirbyTangleCat) {i : ℕ} (hi : i < A.ends) :
    Carries (β_ A B).hom i (B.ends + i) ∧ Carries (β_ A B).inv (B.ends + i) i := by
  obtain ⟨L, R, rfl, rfl⟩ : ∃ L R, A = (L ⊗ strand) ⊗ R ∧ L.ends = i :=
    ⟨⟨i⟩, ⟨A.ends - i - 1⟩, eq_of_ends (show A.ends = i + 1 + (A.ends - i - 1) by omega), rfl⟩
  have a := fun (P Q W : KirbyTangleCat) k h => carries_associator P Q W (i := k) h
  have p := (carries_braiding_left B).whiskerLeft L
  have p' := (carries_braiding_inv_right B).whiskerLeft L
  have q := carries_whiskerRight_hom (A := strand) (β_ L B).hom (i := 0) one_pos
  have q' := carries_whiskerRight_hom (A := strand) (β_ L B).inv (i := 0) one_pos
  simp only [Nat.add_zero] at p p' q q'
  constructor
  · rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom]
    refine (a _ _ _ _ ?_).1.comp ((carries_whiskerLeft_hom _ ?_).comp ((a _ _ _ _ ?_).2.comp
      ((Carries.whiskerRight ((a _ _ _ _ ?_).1.comp (p.comp ((a _ _ _ _ ?_).2.comp
        (q.comp (a _ _ _ _ ?_).1)))) R).comp (a _ _ _ _ ?_).1))) <;>
      (simp only [ends_tensor, ends_strand]; omega)
  · rw [BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_left_inv]
    refine (a _ _ _ _ ?_).2.comp ((Carries.whiskerRight ((a _ _ _ _ ?_).2.comp (q'.comp
      ((a _ _ _ _ ?_).1.comp (p'.comp (a _ _ _ _ ?_).2)))) R).comp ((a _ _ _ _ ?_).1.comp
        ((carries_whiskerLeft_hom _ ?_).comp (a _ _ _ _ ?_).2))) <;>
      (simp only [ends_tensor, ends_strand]; omega)

/-- A crossing of bundles carries the ends of the second. -/
theorem carries_braiding_snd (A B : KirbyTangleCat) {i : ℕ} (hi : i < B.ends) :
    Carries (β_ A B).hom (A.ends + i) i ∧ Carries (β_ A B).inv i (A.ends + i) := by
  obtain ⟨L, R, rfl, rfl⟩ : ∃ L R, B = (L ⊗ strand) ⊗ R ∧ L.ends = i :=
    ⟨⟨i⟩, ⟨B.ends - i - 1⟩, eq_of_ends (show B.ends = i + 1 + (B.ends - i - 1) by omega), rfl⟩
  have a := fun (P Q W : KirbyTangleCat) k h => carries_associator P Q W (i := k) h
  have p := (carries_braiding_right A).whiskerLeft L
  have p' := (carries_braiding_inv_left A).whiskerLeft L
  have q := carries_whiskerRight_hom (A := strand) (β_ A L).hom (i := 0) one_pos
  have q' := carries_whiskerRight_hom (A := strand) (β_ A L).inv (i := 0) one_pos
  simp only [Nat.add_zero, ends_tensor] at p p' q q'
  constructor
  · rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom]
    rw [Nat.add_comm A.ends] at q ⊢
    refine (a _ _ _ _ ?_).2.comp ((Carries.whiskerRight ((a _ _ _ _ ?_).2.comp (q.comp
      ((a _ _ _ _ ?_).1.comp (p.comp (a _ _ _ _ ?_).2)))) R).comp ((a _ _ _ _ ?_).1.comp
        ((carries_whiskerLeft_hom _ ?_).comp (a _ _ _ _ ?_).2))) <;>
      (simp only [ends_tensor, ends_strand]; omega)
  · rw [BraidedCategory.braiding_tensor_right_inv, BraidedCategory.braiding_tensor_right_inv]
    rw [Nat.add_comm A.ends] at q' ⊢
    refine (a _ _ _ _ ?_).1.comp ((carries_whiskerLeft_hom _ ?_).comp ((a _ _ _ _ ?_).2.comp
      ((Carries.whiskerRight ((a _ _ _ _ ?_).1.comp (p'.comp ((a _ _ _ _ ?_).2.comp
        (q'.comp (a _ _ _ _ ?_).1)))) R).comp (a _ _ _ _ ?_).1))) <;>
      (simp only [ends_tensor, ends_strand]; omega)

/-- An absorbed pair stays absorbed under a class that carries both of its ends. -/
theorem Fixed.comp_carries {X M M' : KirbyTangleCat} {T : X ⟶ M ⊗ pair} (hT : Fixed T)
    {γ : M ⊗ pair ⟶ M' ⊗ pair} (h₁ : Carries γ M.ends M'.ends)
    (h₂ : Carries γ (M.ends + 1) (M'.ends + 1)) : Fixed (T ≫ γ) := by
  have hc : ∀ {k k' : ℕ}, k < M.ends + 2 → k' < M'.ends + 2 → Carries γ k k' →
      Carries ((α_ M strand strand).hom ≫ γ ≫ (α_ M' strand strand).inv) k k' := by
    intro k k' hk hk' h
    exact (carries_associator _ _ _ (show k < M.ends + 1 + 1 from hk)).1.comp
      (h.comp (carries_associator _ _ _ (show k' < M'.ends + 1 + 1 from hk')).2)
  obtain ⟨Ψ, hΨ, hγ⟩ := Carries.exists_family
    (A := M ⊗ strand) (B := M' ⊗ strand) (hc (k := M.ends + 1) (k' := M'.ends + 1)
      (by omega) (by omega) h₂)
  have hB : LoopTurn.bendAt (Ψ strand) ▷ strand ≫ (α_ (M' ⊗ strand) pair strand).hom ≫
      (M' ⊗ strand) ◁ action strand = Ψ strand := hΨ.familyLoop_eq 1
  have hB₁ : Carries (LoopTurn.bendAt (Ψ strand)) M.ends M'.ends := by
    rw [LoopTurn.bendAt, hγ]
    have hρ : Carries (ρ_ (M ⊗ strand)).inv M.ends M.ends := by
      rw [KirbyTangleCat.rightUnitor_eq, eqToIso.inv]
      exact carries_eqToHom _ (show M.ends < M.ends + 1 by omega)
    refine hρ.comp ((carries_whiskerLeft_hom _ ?_).comp ((carries_associator _ _ _ ?_).2.comp
      ((Carries.whiskerRight (hc (by omega) (by omega) h₁) strand).comp
        (carries_associator _ _ _ ?_).1))) <;> (simp only [ends_tensor, ends_strand]; omega)
  have hs : Carries (slide M' pair) M'.ends (M' ⊗ pair).ends := by
    simp only [slideOver]
    refine (carries_associator _ _ _ ?_).1.comp
      (((carries_braiding_left pair).whiskerLeft M').comp (carries_associator _ _ _ ?_).2) <;>
      (simp only [ends_tensor, ends_strand]; omega)
  obtain ⟨G, hG, eG⟩ := (hB₁.comp hs).exists_family
  have hA : IsArcFamily fun A => (α_ M' pair A).hom ≫ M' ◁ action A :=
    isArcFamily_whiskerLeft_action M'
  have k := (fixed_flip_iff.2 (hT.comp_family hG)).comp_family hA
  rw [eG] at k
  refine fixed_flip_iff.1 (cast (congrArg Fixed ?_) k)
  exact (loopAct_flip T (LoopTurn.bendAt (Ψ strand)) (action strand) γ (hγ.symm.trans hB.symm)).symm

/-- The pair of top ends `i` and `j` absorbs the bent action, wherever it is carried. -/
def Absorbs {X A : KirbyTangleCat} (T : X ⟶ A) (i j : ℕ) : Prop :=
  ∀ (M : KirbyTangleCat) (γ : A ⟶ M ⊗ pair),
    Carries γ i M.ends → Carries γ j (M.ends + 1) → Fixed (T ≫ γ)

theorem Absorbs.comp {X A B : KirbyTangleCat} {T : X ⟶ A} {g : A ⟶ B} {i j i' j' : ℕ}
    (hT : Absorbs T i j) (hi : Carries g i i') (hj : Carries g j j') :
    Absorbs (T ≫ g) i' j' := by
  intro M γ h₁ h₂
  rw [Category.assoc]
  exact hT M _ (hi.comp h₁) (hj.comp h₂)

theorem Absorbs.symm {X A : KirbyTangleCat} {T : X ⟶ A} {i j : ℕ} (hT : Absorbs T i j) :
    Absorbs T j i := by
  intro M γ h₁ h₂
  refine fixed_flip_iff.1 ?_
  rw [Category.assoc]
  exact hT M _ (h₂.comp (((carries_braiding_right strand).whiskerLeft M)))
    (h₁.comp ((carries_braiding_left strand).whiskerLeft M))

/-- One carrying isomorphism decides absorption. -/
theorem absorbs_of_iso {X A M : KirbyTangleCat} {T : X ⟶ A} (e : A ≅ M ⊗ pair) {i j : ℕ}
    (hi : Carries e.inv M.ends i) (hj : Carries e.inv (M.ends + 1) j) (h : Fixed (T ≫ e.hom)) :
    Absorbs T i j := by
  intro N γ h₁ h₂
  have k := h.comp_carries (hi.comp h₁) (hj.comp h₂)
  rwa [Category.assoc, Iso.hom_inv_id_assoc] at k

/-- An end slides to the right edge, every other end being carried. -/
theorem exists_slide (A : KirbyTangleCat) {j : ℕ} (hj : j < A.ends) :
    ∃ (B : KirbyTangleCat) (e : A ≅ B ⊗ strand),
      A.ends = B.ends + 1 ∧ Carries e.hom j B.ends ∧ Carries e.inv B.ends j ∧
        ∀ k, k < A.ends → k ≠ j →
          ∃ k', k' < B.ends ∧ Carries e.hom k k' ∧ Carries e.inv k' k := by
  obtain ⟨L, R, rfl, rfl⟩ : ∃ L R, A = (L ⊗ strand) ⊗ R ∧ L.ends = j :=
    ⟨⟨j⟩, ⟨A.ends - j - 1⟩, eq_of_ends (show A.ends = j + 1 + (A.ends - j - 1) by omega), rfl⟩
  have a := fun (P Q W : KirbyTangleCat) k h => carries_associator P Q W (i := k) h
  refine ⟨L ⊗ R, α_ L strand R ≪≫ whiskerLeftIso L (β_ strand R) ≪≫ (α_ L R strand).symm,
    ?_, ?_, ?_, fun k hk hkj => ?_⟩
  · simp only [ends_tensor, ends_strand]
    omega
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, ends_tensor]
    refine (a _ _ _ _ ?_).1.comp (((carries_braiding_left R).whiskerLeft L).comp
      (a _ _ _ _ ?_).2) <;> (simp only [ends_strand]; omega)
  · simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc, ends_tensor]
    refine (a _ _ _ _ ?_).1.comp (((carries_braiding_inv_right R).whiskerLeft L).comp
      (a _ _ _ _ ?_).2) <;> (simp only [ends_strand]; omega)
  · simp only [ends_tensor, ends_strand] at hk
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv,
      Iso.symm_inv, Category.assoc]
    rcases Nat.lt_or_gt_of_ne hkj with hlt | hgt
    · refine ⟨k, ?_, (a _ _ _ _ ?_).1.comp ((carries_whiskerLeft_hom _ hlt).comp (a _ _ _ _ ?_).2),
        (a _ _ _ _ ?_).1.comp ((carries_whiskerLeft_hom _ hlt).comp (a _ _ _ _ ?_).2)⟩ <;>
        (simp only [ends_tensor, ends_strand]; omega)
    · obtain ⟨r, rfl⟩ : ∃ r, k = L.ends + (1 + r) := ⟨k - L.ends - 1, by omega⟩
      have hb := carries_braiding_snd strand R (i := r) (by omega)
      refine ⟨L.ends + r, ?_, (a _ _ _ _ ?_).1.comp ((hb.1.whiskerLeft L).comp (a _ _ _ _ ?_).2),
        (a _ _ _ _ ?_).1.comp ((hb.2.whiskerLeft L).comp (a _ _ _ _ ?_).2)⟩ <;>
        (simp only [ends_tensor, ends_strand]; omega)

/-- Two ends slide to the right edge. -/
theorem exists_pairSlide (A : KirbyTangleCat) {i j : ℕ} (hi : i < A.ends) (hj : j < A.ends)
    (hij : i ≠ j) :
    ∃ (M : KirbyTangleCat) (e : A ≅ M ⊗ pair), A.ends = M.ends + 2 ∧
      Carries e.hom i M.ends ∧ Carries e.hom j (M.ends + 1) ∧
        Carries e.inv M.ends i ∧ Carries e.inv (M.ends + 1) j := by
  obtain ⟨B, e, hA, hj₁, hj₂, he⟩ := exists_slide A hj
  obtain ⟨i', hi', hi₁, hi₂⟩ := he i hi hij
  obtain ⟨M, e', hB, hk₁, hk₂, -⟩ := exists_slide B hi'
  have hw : ∀ {P Q : KirbyTangleCat} (f : P ⟶ Q), Carries (f ▷ strand) P.ends Q.ends :=
    fun f => carries_beside f
  refine ⟨M, e ≪≫ whiskerRightIso e' strand ≪≫ α_ M strand strand, by omega, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Category.assoc]
  · refine hi₁.comp ((hk₁.whiskerRight strand).comp (carries_associator _ _ _ ?_).1)
    simp only [ends_strand]
    omega
  · have k := hw e'.hom
    simp only [ends_tensor, ends_strand] at k
    refine hj₁.comp (k.comp (carries_associator _ _ _ ?_).1)
    simp only [ends_strand]
    omega
  · refine (carries_associator _ _ _ ?_).2.comp ((hk₂.whiskerRight strand).comp hi₂)
    simp only [ends_strand]
    omega
  · have k := hw e'.inv
    simp only [ends_tensor, ends_strand] at k
    refine (carries_associator _ _ _ ?_).2.comp (k.comp hj₂)
    simp only [ends_strand]
    omega

end FurtherTheory.KirbyArcs
