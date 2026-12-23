/-
Classes of Kirby tangles through which a strand runs monotonically.
-/
import Canon.Lemmas.Kirby.Handlebody.HandleActions
import Canon.Lemmas.Kirby.Handlebody.KnottedArc

/-!
# Carried strands

A class carries the end `i` of its bottom row to the end `j` of its top row when, after both ends
are slid to the right edge, it is the single strand of a family of parallels of a marked strand.
Carrying is kept by stacking and by strands on either side, and crossings, curls and dotted
unknots carry every end.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat

namespace FurtherTheory.KirbyArcs

section Braided

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- An object with `R` on its right slid over it to the right. -/
def slideOver (X L R : C) : (L ⊗ X) ⊗ R ⟶ (L ⊗ R) ⊗ X :=
  (α_ L X R).hom ≫ L ◁ (β_ X R).hom ≫ (α_ L R X).inv

theorem slideOver_whiskerLeft {L R L' R' : C} (P : C) {g : (L ⊗ X) ⊗ R ⟶ (L' ⊗ X) ⊗ R'}
    {φ : (L ⊗ R) ⊗ X ⟶ (L' ⊗ R') ⊗ X} (e : g ≫ slideOver X L' R' = slideOver X L R ≫ φ) :
    (((α_ P L X).hom ▷ R ≫ (α_ P (L ⊗ X) R).hom) ≫ P ◁ g ≫
        ((α_ P (L' ⊗ X) R').inv ≫ (α_ P L' X).inv ▷ R')) ≫ slideOver X (P ⊗ L') R' =
      slideOver X (P ⊗ L) R ≫ (α_ P L R).hom ▷ X ≫
        ((α_ P (L ⊗ R) X).hom ≫ P ◁ φ ≫ (α_ P (L' ⊗ R') X).inv) ≫ (α_ P L' R').inv ▷ X :=
  calc _ = 𝟙 _ ⊗≫ P ◁ (g ≫ slideOver X L' R') ⊗≫ 𝟙 _ := by
        simp only [slideOver]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (slideOver X L R ≫ φ) ⊗≫ 𝟙 _ := by rw [e]
    _ = _ := by
        simp only [slideOver]
        monoidal

theorem slideOver_whiskerRight {Q L R L' R' : C} (P : C) {g : (L ⊗ X) ⊗ R ⟶ (L' ⊗ X) ⊗ R'}
    {T : L ⊗ R ⟶ (L' ⊗ R') ⊗ Q} {a : Q ⊗ X ⟶ X}
    (e : g ≫ slideOver X L' R' = slideOver X L R ≫
      T ▷ X ≫ (α_ (L' ⊗ R') Q X).hom ≫ (L' ⊗ R') ◁ a) :
    ((α_ (L ⊗ X) R P).inv ≫ g ▷ P ≫ (α_ (L' ⊗ X) R' P).hom) ≫ slideOver X L' (R' ⊗ P) =
      slideOver X L (R ⊗ P) ≫ ((α_ L R P).inv ≫ T ▷ P ≫ (α_ (L' ⊗ R') Q P).hom ≫
        (L' ⊗ R') ◁ (β_ Q P).hom ≫ (α_ (L' ⊗ R') P Q).inv ≫ (α_ L' R' P).hom ▷ Q) ▷ X ≫
          (α_ (L' ⊗ (R' ⊗ P)) Q X).hom ≫ (L' ⊗ (R' ⊗ P)) ◁ a :=
  calc _ = 𝟙 _ ⊗≫ (g ≫ slideOver X L' R') ▷ P ⊗≫ (L' ⊗ R') ◁ (β_ X P).hom ⊗≫ 𝟙 _ := by
        simp only [slideOver]
        rw [BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ slideOver X L R ▷ P ⊗≫ T ▷ (X ⊗ P) ⊗≫
          (L' ⊗ R') ◁ (a ▷ P ≫ (β_ X P).hom) ⊗≫ 𝟙 _ := by
        rw [e]
        monoidal
    _ = 𝟙 _ ⊗≫ slideOver X L R ▷ P ⊗≫
          (T ▷ (X ⊗ P) ≫ ((L' ⊗ R') ⊗ Q) ◁ (β_ X P).hom) ⊗≫
          (L' ⊗ R') ◁ (β_ Q P).hom ▷ X ⊗≫
          (L' ⊗ R') ◁ P ◁ a ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left,
          BraidedCategory.braiding_tensor_left_hom Q X P]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [slideOver]
        rw [BraidedCategory.braiding_tensor_right_hom X R P]
        monoidal

theorem slideOver_braiding_inv_left (A : C) :
    ((λ_ X).hom ▷ A ≫ (β_ A X).inv ≫ (ρ_ (A ⊗ X)).inv) ≫ slideOver X A (𝟙_ C) =
      slideOver X (𝟙_ C) A ≫ (λ_ A).hom ▷ X ≫ ((β_ X A).inv ≫ (β_ A X).inv) ≫ (ρ_ A).inv ▷ X := by
  simp only [slideOver, braiding_tensorUnit_right]
  calc _ = 𝟙 _ ⊗≫ ((β_ X A).hom ≫ (β_ X A).inv) ⊗≫ (β_ A X).inv ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        monoidal
    _ = _ := by monoidal

theorem slideOver_braiding_inv_right (A : C) :
    ((ρ_ (A ⊗ X)).hom ≫ (β_ X A).inv ≫ (λ_ X).inv ▷ A) ≫ slideOver X (𝟙_ C) A =
      slideOver X A (𝟙_ C) ≫ ((ρ_ A).hom ≫ (λ_ A).inv) ▷ X := by
  simp only [slideOver, braiding_tensorUnit_right]
  calc _ = 𝟙 _ ⊗≫ ((β_ X A).inv ≫ (β_ X A).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]
        monoidal

end Braided

attribute [local instance] strandPairing

/-- A strand with `R` on its right slid over it to the right edge. -/
abbrev slide (L R : KirbyTangleCat) : (L ⊗ strand) ⊗ R ⟶ (L ⊗ R) ⊗ strand :=
  slideOver strand L R

/-- The marked strand runs through the class as the single strand of an arc family. -/
def IsThrough {L R L' R' : KirbyTangleCat} (g : (L ⊗ strand) ⊗ R ⟶ (L' ⊗ strand) ⊗ R') : Prop :=
  ∃ Φ : ∀ A, (L ⊗ R) ⊗ A ⟶ (L' ⊗ R') ⊗ A,
    IsArcFamily Φ ∧ g ≫ slide L' R' = slide L R ≫ Φ strand

/-- The bottom end `i` runs through the class to the top end `j`, both counted from zero. -/
def Carries {A B : KirbyTangleCat} (f : A ⟶ B) (i j : ℕ) : Prop :=
  ∃ (L R L' R' : KirbyTangleCat) (g : (L ⊗ strand) ⊗ R ⟶ (L' ⊗ strand) ⊗ R'),
    A = (L ⊗ strand) ⊗ R ∧ B = (L' ⊗ strand) ⊗ R' ∧ L.ends = i ∧ L'.ends = j ∧ HEq f g ∧
      IsThrough g

theorem eq_of_ends : ∀ {X Y : KirbyTangleCat}, X.ends = Y.ends → X = Y
  | ⟨_⟩, ⟨_⟩, h => congrArg KirbyTangleCat.mk h

theorem decomposition_unique {L R L' R' : KirbyTangleCat}
    (h : (L ⊗ strand) ⊗ R = (L' ⊗ strand) ⊗ R') (e : L.ends = L'.ends) : L = L' ∧ R = R' := by
  have h' : L.ends + 1 + R.ends = L'.ends + 1 + R'.ends := congrArg KirbyTangleCat.ends h
  exact ⟨eq_of_ends e, eq_of_ends (by omega)⟩

theorem Carries.congr {A B A' B' : KirbyTangleCat} {f : A ⟶ B} {f' : A' ⟶ B'} {i j : ℕ}
    (h : Carries f i j) (hA : A = A') (hB : B = B') (hf : HEq f f') : Carries f' i j := by
  subst hA hB hf
  exact h

theorem Carries.comp {A B C : KirbyTangleCat} {f : A ⟶ B} {g : B ⟶ C} {i j k : ℕ}
    (hf : Carries f i j) (hg : Carries g j k) : Carries (f ≫ g) i k := by
  obtain ⟨L, R, L', R', F, rfl, rfl, hi, hj, hF, Φ, hΦ, eΦ⟩ := hf
  obtain ⟨L₁, R₁, L'', R'', G, hB, rfl, hi₁, hk, hG, Ψ, hΨ, eΨ⟩ := hg
  obtain ⟨rfl, rfl⟩ := decomposition_unique hB (hj.trans hi₁.symm)
  rw [eq_of_heq hF, eq_of_heq hG]
  refine ⟨L, R, L'', R'', F ≫ G, rfl, rfl, hi, hk, HEq.rfl, _, hΦ.comp hΨ, ?_⟩
  rw [Category.assoc, eΨ, reassoc_of% eΦ]

theorem carries_id {A : KirbyTangleCat} {i : ℕ} (h : i < A.ends) : Carries (𝟙 A) i i := by
  have e : A = ((KirbyTangleCat.mk i) ⊗ strand) ⊗ ⟨A.ends - i - 1⟩ :=
    eq_of_ends (show A.ends = i + 1 + (A.ends - i - 1) by omega)
  refine ⟨⟨i⟩, _, ⟨i⟩, _, 𝟙 _, e, e, rfl, rfl, by rw [← e], _,
    isArcFamily_whiskerRight (𝟙 _), ?_⟩
  rw [id_whiskerRight, Category.id_comp, Category.comp_id]

theorem carries_eqToHom {A B : KirbyTangleCat} (h : A = B) {i : ℕ} (hi : i < A.ends) :
    Carries (eqToHom h) i i := by
  subst h
  exact carries_id hi

theorem Carries.whiskerLeft {A B : KirbyTangleCat} {f : A ⟶ B} {i j : ℕ} (hf : Carries f i j)
    (P : KirbyTangleCat) : Carries (P ◁ f) (P.ends + i) (P.ends + j) := by
  obtain ⟨L, R, L', R', g, rfl, rfl, hi, hj, hg, Φ, hΦ, e⟩ := hf
  rw [eq_of_heq hg]
  have hA : P ⊗ ((L ⊗ strand) ⊗ R) = ((P ⊗ L) ⊗ strand) ⊗ R :=
    eq_of_ends (show P.ends + (L.ends + 1 + R.ends) = P.ends + L.ends + 1 + R.ends by omega)
  have hB : P ⊗ ((L' ⊗ strand) ⊗ R') = ((P ⊗ L') ⊗ strand) ⊗ R' :=
    eq_of_ends (show P.ends + (L'.ends + 1 + R'.ends) = P.ends + L'.ends + 1 + R'.ends by omega)
  refine ⟨P ⊗ L, R, P ⊗ L', R',
    ((α_ P L strand).hom ▷ R ≫ (α_ P (L ⊗ strand) R).hom) ≫ P ◁ g ≫
      ((α_ P (L' ⊗ strand) R').inv ≫ (α_ P L' strand).inv ▷ R'), hA, hB,
    congrArg (P.ends + ·) hi, congrArg (P.ends + ·) hj, ?_, _,
    (isArcFamily_whiskerRight (α_ P L R).hom).comp
      ((hΦ.whiskerLeft P).comp (isArcFamily_whiskerRight (α_ P L' R').inv)), ?_⟩
  · simp only [KirbyTangleCat.associator_eq, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
      eqToHom_trans]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  · exact slideOver_whiskerLeft P e

theorem Carries.whiskerRight {A B : KirbyTangleCat} {f : A ⟶ B} {i j : ℕ} (hf : Carries f i j)
    (P : KirbyTangleCat) : Carries (f ▷ P) i j := by
  obtain ⟨L, R, L', R', g, rfl, rfl, hi, hj, hg, Φ, hΦ, e⟩ := hf
  rw [eq_of_heq hg]
  have hA : ((L ⊗ strand) ⊗ R) ⊗ P = (L ⊗ strand) ⊗ (R ⊗ P) :=
    eq_of_ends (show L.ends + 1 + R.ends + P.ends = L.ends + 1 + (R.ends + P.ends) by omega)
  have hB : ((L' ⊗ strand) ⊗ R') ⊗ P = (L' ⊗ strand) ⊗ (R' ⊗ P) :=
    eq_of_ends (show L'.ends + 1 + R'.ends + P.ends = L'.ends + 1 + (R'.ends + P.ends) by omega)
  let T : L ⊗ R ⟶ (L' ⊗ R') ⊗ pair := LoopTurn.bendAt (Φ strand)
  have hT : T ▷ strand ≫ (α_ (L' ⊗ R') pair strand).hom ≫ (L' ⊗ R') ◁ action strand = Φ strand :=
    hΦ.familyLoop_eq 1
  refine ⟨L, R ⊗ P, L', R' ⊗ P,
    (α_ (L ⊗ strand) R P).inv ≫ g ▷ P ≫ (α_ (L' ⊗ strand) R' P).hom, hA, hB, hi, hj, ?_, _,
    (isArcFamily_whiskerRight ((α_ L R P).inv ≫ T ▷ P ≫ (α_ (L' ⊗ R') pair P).hom ≫
      (L' ⊗ R') ◁ (β_ pair P).hom ≫ (α_ (L' ⊗ R') P pair).inv ≫
        (α_ L' R' P).hom ▷ pair)).comp (isArcFamily_whiskerLeft_action (L' ⊗ (R' ⊗ P))), ?_⟩
  · simp only [KirbyTangleCat.associator_eq, eqToIso.hom, eqToIso.inv]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  · exact slideOver_whiskerRight P (e.trans (by rw [hT]))

theorem carries_beside {A B : KirbyTangleCat} (h : A ⟶ B) :
    Carries (h ▷ strand) A.ends B.ends := by
  refine ⟨A, 𝟙_ KirbyTangleCat, B, 𝟙_ KirbyTangleCat,
    (ρ_ (A ⊗ strand)).hom ≫ h ▷ strand ≫ (ρ_ (B ⊗ strand)).inv,
    eq_of_ends rfl, eq_of_ends rfl, rfl, rfl, ?_, _,
    isArcFamily_whiskerRight ((ρ_ A).hom ≫ h ≫ (ρ_ B).inv), ?_⟩
  · simp only [KirbyTangleCat.rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  · simp only [slideOver, braiding_tensorUnit_right]
    monoidal

theorem carries_beside_left {A B : KirbyTangleCat} (h : A ⟶ B) :
    Carries (strand ◁ h) 0 0 := by
  refine ⟨𝟙_ KirbyTangleCat, A, 𝟙_ KirbyTangleCat, B,
    (λ_ strand).hom ▷ A ≫ strand ◁ h ≫ (λ_ strand).inv ▷ B,
    eq_of_ends (show 1 + A.ends = 0 + 1 + A.ends by omega),
    eq_of_ends (show 1 + B.ends = 0 + 1 + B.ends by omega), rfl, rfl, ?_, _,
    isArcFamily_whiskerRight ((λ_ A).hom ≫ h ≫ (λ_ B).inv), ?_⟩
  · simp only [KirbyTangleCat.leftUnitor_eq, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  · simp only [slideOver]
    calc _ = 𝟙 _ ⊗≫ (strand ◁ h ≫ (β_ strand B).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [BraidedCategory.braiding_naturality_right]
          monoidal

theorem carries_braiding_left (B : KirbyTangleCat) :
    Carries (β_ strand B).hom 0 B.ends := by
  refine ⟨𝟙_ KirbyTangleCat, B, B, 𝟙_ KirbyTangleCat,
    (λ_ strand).hom ▷ B ≫ (β_ strand B).hom ≫ (ρ_ (B ⊗ strand)).inv,
    eq_of_ends (show 1 + B.ends = 0 + 1 + B.ends by omega), eq_of_ends rfl, rfl, rfl, ?_, _,
    isArcFamily_whiskerRight ((λ_ B).hom ≫ (ρ_ B).inv), ?_⟩
  · simp only [KirbyTangleCat.leftUnitor_eq, KirbyTangleCat.rightUnitor_eq, eqToIso.hom,
      eqToIso.inv, eqToHom_whiskerRight]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  · simp only [slideOver, braiding_tensorUnit_right]
    monoidal

theorem carries_braiding_right (A : KirbyTangleCat) :
    Carries (β_ A strand).hom A.ends 0 := by
  have hm : IsArcFamily fun X => (β_ A X).hom ≫ (β_ X A).hom := isArcFamily_monodromy true A
  refine ⟨A, 𝟙_ KirbyTangleCat, 𝟙_ KirbyTangleCat, A,
    (ρ_ (A ⊗ strand)).hom ≫ (β_ A strand).hom ≫ (λ_ strand).inv ▷ A,
    eq_of_ends rfl, eq_of_ends (show 1 + A.ends = 0 + 1 + A.ends by omega), rfl, rfl, ?_, _,
    (isArcFamily_whiskerRight (ρ_ A).hom).comp
      (hm.comp (isArcFamily_whiskerRight (λ_ A).inv)), ?_⟩
  · simp only [KirbyTangleCat.leftUnitor_eq, KirbyTangleCat.rightUnitor_eq, eqToIso.hom,
      eqToIso.inv, eqToHom_whiskerRight]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  · simp only [slideOver, braiding_tensorUnit_right]
    monoidal

theorem carries_braiding_inv_left (A : KirbyTangleCat) :
    Carries (β_ A strand).inv 0 A.ends := by
  have hm : IsArcFamily fun X => (β_ X A).inv ≫ (β_ A X).inv := isArcFamily_monodromy false A
  refine ⟨𝟙_ KirbyTangleCat, A, A, 𝟙_ KirbyTangleCat,
    (λ_ strand).hom ▷ A ≫ (β_ A strand).inv ≫ (ρ_ (A ⊗ strand)).inv,
    eq_of_ends (show 1 + A.ends = 0 + 1 + A.ends by omega), eq_of_ends rfl, rfl, rfl, ?_, _,
    (isArcFamily_whiskerRight (λ_ A).hom).comp
      (hm.comp (isArcFamily_whiskerRight (ρ_ A).inv)), ?_⟩
  · simp only [KirbyTangleCat.leftUnitor_eq, KirbyTangleCat.rightUnitor_eq, eqToIso.hom,
      eqToIso.inv, eqToHom_whiskerRight]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  · exact slideOver_braiding_inv_left A

theorem carries_braiding_inv_right (A : KirbyTangleCat) :
    Carries (β_ strand A).inv A.ends 0 := by
  refine ⟨A, 𝟙_ KirbyTangleCat, 𝟙_ KirbyTangleCat, A,
    (ρ_ (A ⊗ strand)).hom ≫ (β_ strand A).inv ≫ (λ_ strand).inv ▷ A,
    eq_of_ends rfl, eq_of_ends (show 1 + A.ends = 0 + 1 + A.ends by omega), rfl, rfl, ?_, _,
    isArcFamily_whiskerRight ((ρ_ A).hom ≫ (λ_ A).inv), ?_⟩
  · simp only [KirbyTangleCat.leftUnitor_eq, KirbyTangleCat.rightUnitor_eq, eqToIso.hom,
      eqToIso.inv, eqToHom_whiskerRight]
    exact ((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).symm
  · exact slideOver_braiding_inv_right A

/-- A dotted unknot around all the ends carries each of them. -/
theorem carries_ringAt {A : KirbyTangleCat} {i : ℕ} (h : i < A.ends) :
    Carries (ringAt A) i i := by
  obtain ⟨R, rfl⟩ : ∃ R, A = ((KirbyTangleCat.mk i) ⊗ strand) ⊗ R :=
    ⟨⟨A.ends - i - 1⟩, eq_of_ends (show A.ends = i + 1 + (A.ends - i - 1) by omega)⟩
  let L : KirbyTangleCat := ⟨i⟩
  have hΦ : IsArcFamily fun X => ringAt ((L ⊗ R) ⊗ X) :=
    (((isArcFamily_whiskerRight (λ_ (L ⊗ R)).inv).comp
      ((isArcFamily_ring (𝟙_ KirbyTangleCat) (L ⊗ R)).comp
        (isArcFamily_whiskerRight (λ_ (L ⊗ R)).hom)))).congr fun X => by
          simp
  refine ⟨L, R, L, R, ringAt _, rfl, rfl, rfl, rfl, HEq.rfl, _, hΦ, ?_⟩
  exact ((isRingNatural_associator L strand R).comp
    (((isRingNatural_braiding strand R).whiskerLeft L).comp
      (isRingNatural_associator_inv L R strand))).ringAt_comm

/-- A curl carries its strand. -/
theorem carries_bundleTwist_strand (b : Bool) : Carries (bundleTwist b strand) 0 0 := by
  let U : KirbyTangleCat := 𝟙_ KirbyTangleCat
  refine ⟨U, U, U, U, (ρ_ _).hom ≫ U ◁ bundleTwist b strand ≫ (ρ_ _).inv,
    eq_of_ends rfl, eq_of_ends rfl, rfl, rfl, ?_, _,
    (isArcFamily_whiskerRight (ρ_ U).hom).comp
      ((isArcFamily_bundleTwist b).comp (isArcFamily_whiskerRight (ρ_ U).inv)), ?_⟩
  · simp only [KirbyTangleCat.rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    exact (((eqToHom_comp_heq_iff _ _ _).mpr (comp_eqToHom_heq _ _)).trans
      (unit_whiskerLeft_heq _)).symm
  · simp only [slideOver, U, braiding_tensorUnit_right]
    monoidal

end FurtherTheory.KirbyArcs
