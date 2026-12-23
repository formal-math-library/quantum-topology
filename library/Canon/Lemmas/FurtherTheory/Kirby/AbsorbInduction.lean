/-
Every arc between top ends absorbs the identity diagram of a pair.
-/
import Canon.Lemmas.FurtherTheory.Kirby.Absorb
import Canon.Lemmas.FurtherTheory.Kirby.ArcLabels
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Joined top ends absorb the bent action

Every class has a labelling of its ends in which two top ends with one label absorb the bent
action.  This is built up through the pieces of a diagram: a minimum gives a new absorbed pair, and
a maximum merges two absorbed pairs by the product of handles.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat Kirby.HandlebodyCat

namespace FurtherTheory.KirbyArcs

section Generic

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- A bundle between two others moved to the right edge. -/
def moveOut (P D Q : C) : (P ⊗ D) ⊗ Q ≅ (P ⊗ Q) ⊗ D :=
  α_ P D Q ≪≫ whiskerLeftIso P (β_ D Q) ≪≫ (α_ P Q D).symm

theorem moveOut_naturality (P Q : C) {D E : C} (c : D ⟶ E) :
    (P ◁ c) ▷ Q ≫ (moveOut P E Q).hom = (moveOut P D Q).hom ≫ (P ⊗ Q) ◁ c :=
  calc _ = 𝟙 _ ⊗≫ P ◁ (c ▷ Q ≫ (β_ E Q).hom) ⊗≫ 𝟙 _ := by
        simp only [moveOut, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ P ◁ ((β_ D Q).hom ≫ Q ◁ c) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left]
    _ = _ := by
        simp only [moveOut, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
        monoidal

theorem moveOut_unit (P Q : C) :
    (moveOut P (𝟙_ C) Q).hom = (ρ_ P).hom ▷ Q ≫ (ρ_ (P ⊗ Q)).inv := by
  simp only [moveOut, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, braiding_tensorUnit_left]
  monoidal

/-- Two pairs `(p, q)`, `(r, s)` in the order `p r s q`. -/
def interleave (X : C) : (X ⊗ X) ⊗ (X ⊗ X) ⟶ (X ⊗ X) ⊗ (X ⊗ X) :=
  (α_ X X (X ⊗ X)).hom ≫ X ◁ ((β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom) ≫ (α_ X X (X ⊗ X)).inv

theorem interleave_comp (c : X ⊗ X ⟶ 𝟙_ C) :
    interleave X ≫ (α_ X X (X ⊗ X)).hom ≫
        X ◁ ((α_ X X X).inv ≫ c ▷ X ≫ (λ_ X).hom) = (X ⊗ X) ◁ c ≫ (ρ_ (X ⊗ X)).hom :=
  calc _ = 𝟙 _ ⊗≫ X ◁ ((β_ X (X ⊗ X)).hom ≫ c ▷ X) ⊗≫ 𝟙 _ := by
        simp only [interleave]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (X ◁ c ≫ (β_ X (𝟙_ C)).hom) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right]
    _ = _ := by
        rw [braiding_tensorUnit_right]
        monoidal

theorem remove_middle (c : X ⊗ X ⟶ 𝟙_ C) {B N : C} (e : B ⟶ N ⊗ (X ⊗ X)) :
    e ▷ (X ⊗ X) ≫ (α_ N (X ⊗ X) (X ⊗ X)).hom ≫ N ◁ interleave X ≫
        N ◁ ((α_ X X (X ⊗ X)).hom ≫ X ◁ ((α_ X X X).inv ≫ c ▷ X ≫ (λ_ X).hom)) =
      B ◁ c ≫ (ρ_ B).hom ≫ e := by
  rw [← MonoidalCategory.whiskerLeft_comp, interleave_comp]
  calc _ = 𝟙 _ ⊗≫ (e ▷ (X ⊗ X) ≫ (N ⊗ (X ⊗ X)) ◁ c) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (B ◁ c ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

end Generic

attribute [local instance] strandPairing

theorem carries_moveOut_inner (P Q : KirbyTangleCat) {D : KirbyTangleCat} {i : ℕ}
    (h : i < D.ends) :
    Carries (moveOut P D Q).hom (P.ends + i) (P.ends + (Q.ends + i)) ∧
      Carries (moveOut P D Q).inv (P.ends + (Q.ends + i)) (P.ends + i) := by
  simp only [moveOut, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_inv, Iso.symm_inv, Category.assoc]
  refine ⟨(carries_associator _ _ _ ?_).1.comp
      (((carries_braiding_fst D Q h).1.whiskerLeft P).comp (carries_associator _ _ _ ?_).2),
    (carries_associator _ _ _ ?_).1.comp
      (((carries_braiding_fst D Q h).2.whiskerLeft P).comp (carries_associator _ _ _ ?_).2)⟩ <;>
    omega

/-- The position before a bundle of `d` ends was taken out after the first `p`. -/
def expand (p d i : ℕ) : ℕ :=
  if i < p then i else i + d

theorem carries_moveOut_outer (P Q : KirbyTangleCat) {D : KirbyTangleCat} {i : ℕ}
    (h : i < P.ends + Q.ends) :
    Carries (moveOut P D Q).hom (expand P.ends D.ends i) i ∧
      Carries (moveOut P D Q).inv i (expand P.ends D.ends i) := by
  simp only [moveOut, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_inv, Iso.symm_inv, Category.assoc, expand]
  split_ifs with hi
  · refine ⟨(carries_associator _ _ _ ?_).1.comp
        ((carries_whiskerLeft_hom _ hi).comp (carries_associator _ _ _ ?_).2),
      (carries_associator _ _ _ ?_).1.comp
        ((carries_whiskerLeft_hom _ hi).comp (carries_associator _ _ _ ?_).2)⟩ <;>
      omega
  · obtain ⟨r, rfl⟩ : ∃ r, i = P.ends + r := ⟨i - P.ends, by omega⟩
    have hb := carries_braiding_snd D Q (i := r) (by omega)
    rw [show P.ends + r + D.ends = P.ends + (D.ends + r) by omega]
    refine ⟨(carries_associator _ _ _ ?_).1.comp ((hb.1.whiskerLeft P).comp
        (carries_associator _ _ _ ?_).2),
      (carries_associator _ _ _ ?_).1.comp ((hb.2.whiskerLeft P).comp
        (carries_associator _ _ _ ?_).2)⟩ <;>
      omega

/-- A minimum gives an absorbed pair. -/
theorem absorbs_cup (P Q : KirbyTangleCat) :
    Absorbs ((P ◁ cupOne) ▷ Q) P.ends (P.ends + 1) := by
  have h₀ := (carries_moveOut_inner P Q (D := pair) (i := 0) (show 0 < 1 + 1 by omega)).2
  have h₁ := (carries_moveOut_inner P Q (D := pair) (i := 1) (show 1 < 1 + 1 by omega)).2
  simp only [Nat.add_zero, ← Nat.add_assoc] at h₀ h₁
  refine absorbs_of_iso (moveOut P pair Q) h₀ h₁ ?_
  rw [moveOut_naturality, moveOut_unit, Category.assoc]
  refine Fixed.precomp (Fixed.precomp ?_ _) _
  rw [Fixed, ← MonoidalCategory.whiskerLeft_comp, cupOne_comp_proj]

theorem proj_mul_proj :
    ((proj ⊗ₘ proj) ≫ mulTangle) ≫ proj = (proj ⊗ₘ proj) ≫ mulTangle := by
  have e : (proj ⊗ₘ proj) ≫ mulTangle = LoopTurn.bend
      ((α_ pair pair strand).hom ≫ pair ◁ action strand ≫ action strand) := by
    rw [tensorHom_def', Category.assoc,
      show proj ▷ pair ≫ mulTangle = _ from bend_whiskerRight_mulTangle (action strand)]
    simp only [proj, LoopTurn.bend]
    monoidal
  rw [e]
  exact isActionFamily_action_action.bend_comp_proj

/-- The maximum between two ends, with no unit left behind. -/
def capBetween (P Q : KirbyTangleCat) : (P ⊗ pair) ⊗ Q ⟶ P ⊗ Q :=
  (P ◁ capOne) ▷ Q ≫ (ρ_ P).hom ▷ Q

theorem capBetween_eq (P Q : KirbyTangleCat) :
    capBetween P Q = (moveOut P pair Q).hom ≫ (P ⊗ Q) ◁ capOne ≫ (ρ_ (P ⊗ Q)).hom := by
  rw [← Category.assoc, ← moveOut_naturality, moveOut_unit, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, capBetween]

theorem carries_capBetween (P Q : KirbyTangleCat) {i : ℕ} (h : i < P.ends + Q.ends) :
    Carries (capBetween P Q) (expand P.ends 2 i) i := by
  rw [capBetween_eq]
  refine (carries_moveOut_outer P Q (D := pair) h).1.comp ((carries_whiskerLeft_hom _ h).comp ?_)
  rw [KirbyTangleCat.rightUnitor_eq, eqToIso.hom]
  exact carries_eqToHom _ (show i < P.ends + Q.ends + 0 from h)

/-- A maximum merges two absorbed pairs. -/
theorem absorbs_cap {A : KirbyTangleCat} (P Q : KirbyTangleCat) (T : A ⟶ (P ⊗ pair) ⊗ Q)
    {i j : ℕ} (hi : i < P.ends + Q.ends) (hj : j < P.ends + Q.ends) (hij : i ≠ j)
    (h₁ : Absorbs T (expand P.ends 2 i) P.ends)
    (h₂ : Absorbs T (P.ends + 1) (expand P.ends 2 j)) :
    Absorbs (T ≫ capBetween P Q) i j := by
  obtain ⟨N, e, hN, hei, hej, hei', hej'⟩ := exists_pairSlide (P ⊗ Q) hi hj hij
  refine absorbs_of_iso e hei' hej' ?_
  let ν : (P ⊗ pair) ⊗ Q ⟶ N ⊗ (pair ⊗ pair) :=
    (moveOut P pair Q).hom ≫ e.hom ▷ pair ≫ (α_ N pair pair).hom ≫ N ◁ interleave strand
  have hp : pair.ends = 2 := rfl
  have a := fun (R S W : KirbyTangleCat) k h => carries_associator R S W (i := k) h
  have r0 : Carries (interleave strand) 0 0 := by
    simp only [interleave]
    refine (a _ _ _ _ ?_).1.comp ((carries_whiskerLeft_hom _ ?_).comp (a _ _ _ _ ?_).2) <;>
      (simp only [ends_tensor, ends_strand]; omega)
  have r1 : Carries (interleave strand) (1 + 0) (1 + 2) := by
    simp only [interleave]
    refine (a _ _ _ _ ?_).1.comp ((((carries_braiding_left pair).comp
      (a _ _ _ _ ?_).1).whiskerLeft strand).comp (a _ _ _ _ ?_).2) <;>
      (simp only [ends_tensor, ends_strand]; omega)
  have r2 : ∀ r, r < 2 → Carries (interleave strand) (1 + (1 + r)) (1 + r) := by
    intro r hr
    simp only [interleave]
    refine (a _ _ _ _ ?_).1.comp ((((carries_braiding_snd strand pair (i := r) hr).1.comp
      (a _ _ _ _ ?_).1).whiskerLeft strand).comp (a _ _ _ _ ?_).2) <;>
      (simp only [ends_tensor, ends_strand]; omega)
  have hν : Carries ν (expand P.ends 2 i) (N.ends + 0) ∧ Carries ν P.ends (N.ends + 1) ∧
      Carries ν (P.ends + 1) (N.ends + 2) ∧ Carries ν (expand P.ends 2 j) (N.ends + 3) := by
    have m := fun (x : ℕ) hx =>
      (carries_moveOut_outer P Q (D := pair) (i := x) hx).1
    have c := fun (x : ℕ) (hx : x < 2) => ((carries_moveOut_inner P Q (D := pair) hx).1).comp
      ((Nat.add_assoc P.ends Q.ends x) ▸ carries_whiskerRight_hom (A := pair) e.hom hx)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (m i hi).comp ((hei.whiskerRight pair).comp
        ((a _ _ _ _ (by rw [hp]; omega)).1.comp (r0.whiskerLeft N)))
    · have h := (c 0 (by omega)).comp ((a _ _ _ _ (by simp only [ends_tensor, hp]; omega)).1.comp
        (show Carries (N ◁ interleave strand) ((N ⊗ pair).ends + 0) (N.ends + 1) from
          (r2 0 (by omega)).whiskerLeft N))
      simpa only [ν, Category.assoc, Nat.add_zero] using h
    · have h := (c 1 (by omega)).comp ((a _ _ _ _ (by simp only [ends_tensor, hp]; omega)).1.comp
        (show Carries (N ◁ interleave strand) ((N ⊗ pair).ends + 1) (N.ends + 2) from
          (r2 1 (by omega)).whiskerLeft N))
      simpa only [ν, Category.assoc, Nat.add_zero] using h
    · exact (m j hj).comp ((hej.whiskerRight pair).comp
        ((a _ _ _ _ (by rw [hp]; omega)).1.comp (r1.whiskerLeft N)))
  obtain ⟨hνi, hνp, hνq, hνj⟩ := hν
  let U := T ≫ ν
  have hU₂ : U ≫ N ◁ (pair ◁ proj) = U := by
    have k := h₂ (N ⊗ pair) (ν ≫ (α_ N pair pair).inv)
      (hνq.comp (a _ _ _ _ (by rw [hp]; omega)).2) (hνj.comp (a _ _ _ _ (by rw [hp]; omega)).2)
    rw [Fixed, ← Category.assoc T, Category.assoc (T ≫ ν), ← associator_inv_naturality_right,
      ← Category.assoc] at k
    exact (cancel_mono _).1 k
  have hU₁ : U ≫ N ◁ (proj ▷ pair) = U := by
    have b := fun x (hx : x < 2) =>
      ((carries_braiding_fst pair pair (i := x) hx).1.whiskerLeft N).comp
        (a N pair pair (N.ends + (2 + x)) (by simp only [hp]; omega)).2
    have k := h₁ (N ⊗ pair) (ν ≫ N ◁ (β_ pair pair).hom ≫ (α_ N pair pair).inv)
      (hνi.comp (b 0 (by omega))) (hνp.comp (b 1 (by omega)))
    rw [Fixed, ← Category.assoc T, Category.assoc (T ≫ ν), Category.assoc (N ◁ _),
      ← associator_inv_naturality_right, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← BraidedCategory.braiding_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
      ← Category.assoc, ← Category.assoc (T ≫ ν)] at k
    exact (cancel_mono _).1 (k.trans (Category.assoc _ _ _))
  have hT : (T ≫ capBetween P Q) ≫ e.hom = U ≫ N ◁ mulTangle := by
    simp only [U, ν, capBetween_eq, Category.assoc, mulTangle]
    rw [remove_middle]
  rw [Fixed, hT]
  have hUU : U = U ≫ N ◁ (proj ⊗ₘ proj) := by
    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, reassoc_of% hU₁, hU₂]
  rw [hUU, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc _ mulTangle, proj_mul_proj,
    MonoidalCategory.whiskerLeft_comp]
  exact (Category.assoc _ _ _).symm

/-- Labels that extend to some diagram of the class. -/
def HasLabels {A B : KirbyTangleCat} (T : A ⟶ B) (x y : List ℕ) : Prop :=
  ∃ F : KirbyDiagram A.ends B.ends, homMk F = T ∧ arcLabels F x y

theorem HasLabels.length {A B : KirbyTangleCat} {T : A ⟶ B} {x y : List ℕ}
    (h : HasLabels T x y) : x.length = A.ends ∧ y.length = B.ends := by
  obtain ⟨F, -, hF⟩ := h
  exact arcLabels_length hF

theorem HasLabels.comp {A B D : KirbyTangleCat} {T : A ⟶ B} {U : B ⟶ D} {x y z : List ℕ}
    (hT : HasLabels T x y) (hU : HasLabels U y z) : HasLabels (T ≫ U) x z := by
  obtain ⟨F, rfl, hF⟩ := hT
  obtain ⟨G, rfl, hG⟩ := hU
  exact ⟨F.comp G, rfl, y, hF, hG⟩

theorem hasLabels_id {A : KirbyTangleCat} {x : List ℕ} (h : x.length = A.ends) :
    HasLabels (𝟙 A) x x :=
  ⟨KirbyDiagram.id A.ends, homMk_id _, rfl, h⟩

theorem hasLabels_eqToHom {A B : KirbyTangleCat} (e : A = B) {x : List ℕ}
    (h : x.length = A.ends) : HasLabels (eqToHom e) x x := by
  subst e
  exact hasLabels_id h

theorem HasLabels.whisker {A B : KirbyTangleCat} {f : A ⟶ B} {v v' : List ℕ}
    (h : HasLabels f v v') {P Q : KirbyTangleCat} {u w : List ℕ} (hu : u.length = P.ends)
    (hw : w.length = Q.ends) : HasLabels ((P ◁ f) ▷ Q) (u ++ v ++ w) (u ++ v' ++ w) := by
  obtain ⟨F, rfl, hF⟩ := h
  exact ⟨((KirbyDiagram.id P.ends).tensor F).tensor (KirbyDiagram.id Q.ends), rfl,
    _, _, _, _, rfl, rfl, ⟨u, v, u, v', rfl, rfl, ⟨rfl, hu⟩, hF⟩, rfl, hw⟩

theorem arcLabels_map (σ : ℕ → ℕ) {a b : ℕ} {F : KirbyDiagram a b} :
    ∀ {x y : List ℕ}, arcLabels F x y → arcLabels F (x.map σ) (y.map σ) := by
  induction F with
  | id a => rintro x y ⟨rfl, h⟩; exact ⟨rfl, by simpa using h⟩
  | comp f g hf hg => rintro x y ⟨z, h, h'⟩; exact ⟨z.map σ, hf h, hg h'⟩
  | tensor f g hf hg =>
    rintro x y ⟨x₁, x₂, y₁, y₂, rfl, rfl, h, h'⟩
    exact ⟨_, _, _, _, List.map_append, List.map_append, hf h, hg h'⟩
  | crossing a b =>
    rintro x y ⟨u, v, hu, hv, rfl, rfl⟩
    exact ⟨u.map σ, v.map σ, by simpa using hu, by simpa using hv, List.map_append, List.map_append⟩
  | crossingInv a b =>
    rintro x y ⟨u, v, hu, hv, rfl, rfl⟩
    exact ⟨u.map σ, v.map σ, by simpa using hu, by simpa using hv, List.map_append, List.map_append⟩
  | cup => rintro x y ⟨rfl, c, rfl⟩; exact ⟨rfl, σ c, rfl⟩
  | cap => rintro x y ⟨rfl, c, rfl⟩; exact ⟨rfl, σ c, rfl⟩
  | ring n => rintro x y ⟨rfl, h⟩; exact ⟨rfl, by simpa using h⟩

theorem HasLabels.map (σ : ℕ → ℕ) {A B : KirbyTangleCat} {T : A ⟶ B} {x y : List ℕ}
    (h : HasLabels T x y) : HasLabels T (x.map σ) (y.map σ) := by
  obtain ⟨F, rfl, hF⟩ := h
  exact ⟨F, rfl, arcLabels_map σ hF⟩

/-- Some labelling gives one label only to pairs of top ends which absorb the bent action. -/
def AbsorbsJoined {A B : KirbyTangleCat} (T : A ⟶ B) : Prop :=
  ∃ x y : List ℕ, HasLabels T x y ∧
    ∀ i j, i < B.ends → j < B.ends → i ≠ j → y[i]? = y[j]? → Absorbs T i j

/-- Stacking the class on top keeps the property `AbsorbsJoined`. -/
def Stable {B D : KirbyTangleCat} (g : B ⟶ D) : Prop :=
  ∀ (A : KirbyTangleCat) (T : A ⟶ B), AbsorbsJoined T → AbsorbsJoined (T ≫ g)

/-- The class moves the ends about: the top end `i` is carried from the bottom end `π i`, and
labels go along. -/
def Moves {B D : KirbyTangleCat} (g : B ⟶ D) (π : ℕ → ℕ) : Prop :=
  (∀ i, i < D.ends → π i < B.ends ∧ Carries g (π i) i) ∧
    (∀ i j, i < D.ends → j < D.ends → π i = π j → i = j) ∧
      ∀ v : List ℕ, v.length = B.ends →
        ∃ v' : List ℕ, HasLabels g v v' ∧ ∀ i, i < D.ends → v'[i]? = v[π i]?

theorem Stable.comp {B D E : KirbyTangleCat} {g : B ⟶ D} {h : D ⟶ E} (hg : Stable g)
    (hh : Stable h) : Stable (g ≫ h) := fun A T hT => by
  rw [← Category.assoc]
  exact hh A _ (hg A T hT)

theorem Moves.stable {B D : KirbyTangleCat} {g : B ⟶ D} {π : ℕ → ℕ} (hg : Moves g π) :
    Stable g := by
  intro A T hT
  obtain ⟨x, y, hxy, h⟩ := hT
  obtain ⟨y', hy, hy'⟩ := hg.2.2 y hxy.length.2
  refine ⟨x, y', hxy.comp hy, fun i j hi hj hij e => ?_⟩
  exact (h _ _ (hg.1 i hi).1 (hg.1 j hj).1 (fun k => hij (hg.2.1 i j hi hj k))
    (by rw [← hy' i hi, ← hy' j hj, e])).comp (hg.1 i hi).2 (hg.1 j hj).2

theorem moves_eqToHom {B D : KirbyTangleCat} (e : B = D) : Moves (eqToHom e) _root_.id := by
  subst e
  exact ⟨fun i hi => ⟨hi, carries_eqToHom rfl hi⟩, fun _ _ _ _ k => k,
    fun v hv => ⟨v, hasLabels_eqToHom rfl hv, fun _ _ => rfl⟩⟩

theorem stable_eqToHom {B D : KirbyTangleCat} (e : B = D) : Stable (eqToHom e) :=
  (moves_eqToHom e).stable

theorem Stable.congr {B D B' D' : KirbyTangleCat} {g : B ⟶ D} {g' : B' ⟶ D'} (h : Stable g)
    (hB : B = B') (hD : D = D') (e : HEq g g') : Stable g' := by
  subst hB hD e
  exact h

theorem Moves.whisker {B D : KirbyTangleCat} {g : B ⟶ D} {π : ℕ → ℕ} (hg : Moves g π)
    (hBD : B.ends = D.ends) (P Q : KirbyTangleCat) :
    Moves ((P ◁ g) ▷ Q) fun i =>
      if i < P.ends then i else if i < P.ends + D.ends then P.ends + π (i - P.ends) else i := by
  refine ⟨fun i hi => ?_, fun i j hi hj e => ?_, fun v hv => ?_⟩
  · simp only [ends_tensor] at hi ⊢
    split_ifs with h₁ h₂
    · exact ⟨by omega, (carries_whiskerLeft_hom g h₁).whiskerRight Q⟩
    · obtain ⟨h, c⟩ := hg.1 (i - P.ends) (by omega)
      have c' := (c.whiskerLeft P).whiskerRight Q
      rw [show P.ends + (i - P.ends) = i by omega] at c'
      exact ⟨by omega, c'⟩
    · have c := carries_whiskerRight_hom (A := Q) (P ◁ g) (i := i - (P.ends + D.ends)) (by omega)
      rw [ends_tensor, ends_tensor, hBD, show P.ends + D.ends + (i - (P.ends + D.ends)) = i by
        omega] at c
      exact ⟨by omega, c⟩
  · have hinj := hg.2.1 (i - P.ends) (j - P.ends)
    have hlt := fun x hx => (hg.1 (x - P.ends) hx).1
    have := hlt i
    have := hlt j
    simp only [ends_tensor] at hi hj
    dsimp only at e
    split_ifs at e <;> omega
  · simp only [ends_tensor] at hv
    obtain ⟨u, m, w, rfl, hu, hm, hw⟩ : ∃ u m w, v = u ++ m ++ w ∧ u.length = P.ends ∧
        m.length = B.ends ∧ w.length = Q.ends :=
      ⟨v.take P.ends, (v.drop P.ends).take B.ends, (v.drop P.ends).drop B.ends,
        by rw [List.append_assoc, List.take_append_drop, List.take_append_drop],
        by simp; omega, by simp; omega, by simp; omega⟩
    obtain ⟨m', hm', e⟩ := hg.2.2 m hm
    refine ⟨u ++ m' ++ w, hm'.whisker hu hw, fun i hi => ?_⟩
    have hl := hm'.length.2
    dsimp only
    split_ifs with h₁ h₂
    · simp only [List.append_assoc]
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · have hπ := (hg.1 (i - P.ends) (by omega)).1
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), hu,
        Nat.add_sub_cancel_left, e _ (by omega)]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp [hm, hl, hBD]

theorem moves_ringAt (A : KirbyTangleCat) : Moves (ringAt A) _root_.id :=
  ⟨fun _ hi => ⟨hi, carries_ringAt hi⟩, fun _ _ _ _ k => k,
    fun v hv => ⟨v, ⟨KirbyDiagram.ring A.ends, rfl, rfl, hv⟩, fun _ _ => rfl⟩⟩

/-- The bottom end that a crossing of bundles of `a` and `b` ends carries to a top end. -/
def crossed (a b i : ℕ) : ℕ :=
  if i < b then a + i else i - b

theorem moves_braiding (A B : KirbyTangleCat) :
    Moves (β_ A B).hom (crossed A.ends B.ends) ∧ Moves (β_ A B).inv (crossed B.ends A.ends) := by
  refine ⟨⟨fun i hi => ?_, fun i j _ _ e => ?_, fun v hv => ?_⟩,
    fun i hi => ?_, fun i j _ _ e => ?_, fun v hv => ?_⟩
  · simp only [ends_tensor, crossed] at hi ⊢
    split_ifs with h
    · exact ⟨by omega, (carries_braiding_snd A B h).1⟩
    · have c := (carries_braiding_fst A B (i := i - B.ends) (by omega)).1
      rw [show B.ends + (i - B.ends) = i by omega] at c
      exact ⟨by omega, c⟩
  · simp only [ends_tensor] at *
    simp only [crossed] at e
    split_ifs at e <;> omega
  · simp only [ends_tensor] at hv
    refine ⟨v.drop A.ends ++ v.take A.ends, ⟨KirbyDiagram.crossing A.ends B.ends, rfl,
      v.take A.ends, v.drop A.ends, by simp; omega, by simp; omega,
      (List.take_append_drop ..).symm, rfl⟩, fun i hi => ?_⟩
    simp only [ends_tensor] at hi
    simp only [crossed]
    split_ifs with h
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_take_of_lt (by simp; omega)]
      congr 1
      simp
      omega
  · simp only [ends_tensor, crossed] at hi ⊢
    split_ifs with h
    · exact ⟨by omega, (carries_braiding_fst A B h).2⟩
    · have c := (carries_braiding_snd A B (i := i - A.ends) (by omega)).2
      rw [show A.ends + (i - A.ends) = i by omega] at c
      exact ⟨by omega, c⟩
  · simp only [ends_tensor] at *
    simp only [crossed] at e
    split_ifs at e <;> omega
  · simp only [ends_tensor] at hv
    refine ⟨v.drop B.ends ++ v.take B.ends, ⟨KirbyDiagram.crossingInv A.ends B.ends, rfl,
      v.drop B.ends, v.take B.ends, by simp; omega, by simp; omega,
      (List.take_append_drop ..).symm, rfl⟩, fun i hi => ?_⟩
    simp only [ends_tensor] at hi
    simp only [crossed]
    split_ifs with h
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_take_of_lt (by simp; omega)]
      congr 1
      simp
      omega

/-- A minimum keeps the property. -/
theorem stable_cup (P Q : KirbyTangleCat) : Stable ((P ◁ cupOne) ▷ Q) := by
  intro A T hT
  obtain ⟨x, y, hxy, h⟩ := hT
  have hy : y.length = P.ends + Q.ends := hxy.length.2
  obtain ⟨u, w, rfl, hu, hw⟩ : ∃ u w, y = u ++ w ∧ u.length = P.ends ∧ w.length = Q.ends :=
    ⟨y.take P.ends, y.drop P.ends, by simp, by simp; omega, by simp; omega⟩
  let c := (u ++ w).sum + 1
  have hc : ∀ k, (u ++ w)[k]? ≠ some c := fun k e => by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_of_getElem? e)
    omega
  have hl : HasLabels ((P ◁ cupOne) ▷ Q) (u ++ [] ++ w) (u ++ [c, c] ++ w) :=
    HasLabels.whisker ⟨KirbyDiagram.cup, rfl, rfl, c, rfl⟩ hu hw
  refine ⟨x, u ++ [c, c] ++ w, hxy.comp (by simpa using hl), fun i j hi hj hij e => ?_⟩
  have hg : ∀ k, k < P.ends + Q.ends →
      Carries ((P ◁ cupOne) ▷ Q) k (expand P.ends 2 k) := by
    intro k hk
    simp only [expand]
    split_ifs with h₁
    · exact (carries_whiskerLeft_hom cupOne h₁).whiskerRight Q
    · have hcr := carries_whiskerRight_hom (A := Q) (P ◁ cupOne) (i := k - P.ends) (by omega)
      simp only [ends_tensor] at hcr
      rw [show (𝟙_ KirbyTangleCat).ends = 0 from rfl, ends_strand,
        show P.ends + 0 + (k - P.ends) = k by omega,
        show P.ends + (1 + 1) + (k - P.ends) = k + 2 by omega] at hcr
      exact hcr
  simp only [ends_tensor, ends_strand] at hi hj
  have key : ∀ k, k < P.ends + (1 + 1) + Q.ends →
      (k = P.ends ∨ k = P.ends + 1) ∧ (u ++ [c, c] ++ w)[k]? = some c ∨
      ∃ m, m < P.ends + Q.ends ∧ k = expand P.ends 2 m ∧
        (u ++ [c, c] ++ w)[k]? = (u ++ w)[m]? := by
    intro k hk
    simp only [expand]
    rcases Nat.lt_or_ge k P.ends with h₁ | h₁
    · refine .inr ⟨k, by omega, by rw [if_pos h₁], ?_⟩
      simp only [List.append_assoc]
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    rcases Nat.lt_or_ge k (P.ends + 2) with h₂ | h₂
    · refine .inl ⟨by omega, ?_⟩
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), hu]
      obtain hk | hk : k - P.ends = 0 ∨ k - P.ends = 1 := by omega
      · rw [hk]
        rfl
      · rw [hk]
        rfl
    · refine .inr ⟨k - 2, by omega, by rw [if_neg (by omega)]; omega, ?_⟩
      rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega)]
      congr 1
      simp
      omega
  rcases key i hi with ⟨hi', ei⟩ | ⟨i', hi', rfl, ei⟩ <;>
    rcases key j hj with ⟨hj', ej⟩ | ⟨j', hj', rfl, ej⟩ <;> rw [ei, ej] at e
  · intro M γ h₁ h₂
    rw [Category.assoc]
    refine Fixed.precomp ?_ T
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl hij
    · exact absorbs_cup P Q M γ h₁ h₂
    · exact (absorbs_cup P Q).symm M γ h₁ h₂
    · exact absurd rfl hij
  · exact absurd e.symm (hc j')
  · exact absurd e (hc i')
  · refine (h i' j' hi' hj'
      (fun k => hij (by rw [k])) e).comp (hg i' hi') (hg j' hj')

/-- A maximum keeps the property. -/
theorem stable_capBetween (P Q : KirbyTangleCat) : Stable (capBetween P Q) := by
  intro A T hT
  obtain ⟨x, y, hxy, h⟩ := hT
  have hy : y.length = P.ends + (1 + 1) + Q.ends := hxy.length.2
  obtain ⟨u, m, w, rfl, hu, hm, hw⟩ : ∃ u m w, y = u ++ m ++ w ∧ u.length = P.ends ∧
      m.length = 2 ∧ w.length = Q.ends :=
    ⟨y.take P.ends, (y.drop P.ends).take 2, (y.drop P.ends).drop 2,
      by rw [List.append_assoc, List.take_append_drop, List.take_append_drop],
      by simp; omega, by simp; omega, by simp; omega⟩
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hm
  let σ : ℕ → ℕ := fun z => if z = q then p else z
  have hl : HasLabels (capBetween P Q) (u.map σ ++ [p, p] ++ w.map σ) (u.map σ ++ w.map σ) := by
    refine HasLabels.comp (HasLabels.whisker (v' := []) ⟨KirbyDiagram.cap, rfl, rfl, p, rfl⟩
      (by simpa using hu) (by simpa using hw)) ?_
    rw [List.append_nil, KirbyTangleCat.rightUnitor_eq, eqToIso.hom, eqToHom_whiskerRight]
    exact hasLabels_eqToHom _ (by simp [hu, hw, ends_tensor, show (𝟙_ KirbyTangleCat).ends = 0
      from rfl])
  have hσ : σ p = p ∧ σ q = p := ⟨by simp only [σ]; split_ifs <;> rfl, by simp [σ]⟩
  refine ⟨x.map σ, (u ++ w).map σ, (hxy.map σ).comp ?_, fun i j hi hj hij e => ?_⟩
  · simpa [List.map_append, hσ] using hl
  simp only [ends_tensor] at hi hj
  have hz : ∀ k, k < P.ends + Q.ends →
      expand P.ends 2 k < P.ends + (1 + 1) + Q.ends ∧ expand P.ends 2 k ≠ P.ends ∧
      expand P.ends 2 k ≠ P.ends + 1 ∧
      (u ++ [p, q] ++ w)[expand P.ends 2 k]? = (u ++ w)[k]? ∧ ∃ z, (u ++ w)[k]? = some z := by
    intro k hk
    simp only [expand]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_,
      ⟨_, List.getElem?_eq_getElem (show k < (u ++ w).length by simp; omega)⟩⟩
    split_ifs with h₁
    · simp only [List.append_assoc]
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega)]
      congr 1
      simp
  have hpq : (u ++ [p, q] ++ w)[P.ends]? = some p ∧ (u ++ [p, q] ++ w)[P.ends + 1]? = some q :=
    ⟨by simp [hu], by simp [← hu]⟩
  obtain ⟨hi₁, hi₂, hi₃, hi₄, a, ha⟩ := hz i hi
  obtain ⟨hj₁, hj₂, hj₃, hj₄, b, hb⟩ := hz j hj
  have hne : expand P.ends 2 i ≠ expand P.ends 2 j := by
    simp only [expand]
    split_ifs <;> omega
  rw [List.getElem?_map, List.getElem?_map, ha, hb] at e
  simp only [Option.map_some, Option.some.injEq] at e
  have step : ∀ {k l z}, k < (((P ⊗ pair) ⊗ Q)).ends → l < (((P ⊗ pair) ⊗ Q)).ends → k ≠ l →
      (u ++ [p, q] ++ w)[k]? = some z → (u ++ [p, q] ++ w)[l]? = some z → Absorbs T k l :=
    fun hk hl' hkl ek el => h _ _ hk hl' hkl (ek.trans el.symm)
  by_cases hab : a = b
  · subst hab
    exact (step hi₁ hj₁ hne (hi₄.trans ha)
      (hj₄.trans hb)).comp (carries_capBetween P Q hi) (carries_capBetween P Q hj)
  have hP : P.ends < ((P ⊗ pair) ⊗ Q).ends ∧ P.ends + 1 < ((P ⊗ pair) ⊗ Q).ends := by
    simp only [ends_tensor, ends_strand]
    omega
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = p ∧ b = q ∨ a = q ∧ b = p := by
    simp only [σ] at e
    split_ifs at e <;> omega
  · exact absorbs_cap P Q T hi hj hij
      (step hi₁ hP.1 hi₂ (hi₄.trans ha) hpq.1)
      (step hP.2 hj₁ (Ne.symm hj₃) hpq.2 (hj₄.trans hb))
  · exact (absorbs_cap P Q T hj hi (Ne.symm hij)
      (step hj₁ hP.1 hj₂ (hj₄.trans hb) hpq.1)
      (step hP.2 hi₁ (Ne.symm hi₃) hpq.2 (hi₄.trans ha))).symm

theorem stable_cap (P Q : KirbyTangleCat) : Stable ((P ◁ capOne) ▷ Q) := by
  have e : (P ◁ capOne) ▷ Q = capBetween P Q ≫ (ρ_ P).inv ▷ Q := by
    rw [capBetween, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  rw [e, KirbyTangleCat.rightUnitor_eq, eqToIso.inv, eqToHom_whiskerRight]
  exact (stable_capBetween P Q).comp (stable_eqToHom _)

/-- Every diagram, among any further strands, keeps the property. -/
theorem stable_homMk {a b : ℕ} (F : KirbyDiagram a b) :
    ∀ P Q : KirbyTangleCat, Stable ((P ◁ homMk F) ▷ Q) := by
  induction F with
  | id a =>
    intro P Q
    rw [homMk_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight]
    exact stable_eqToHom rfl
  | comp f g hf hg =>
    intro P Q
    rw [homMk_comp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    exact (hf P Q).comp (hg P Q)
  | @tensor a b c d f g hf hg =>
    intro P Q
    change Stable ((P ◁ (homMk f ⊗ₘ homMk g)) ▷ Q)
    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    refine ((hf P ((KirbyTangleCat.mk c) ⊗ Q)).congr ?_ ?_ ?_).comp
      ((hg (P ⊗ (KirbyTangleCat.mk b)) Q).congr ?_ ?_ ?_)
    · exact eq_of_ends (show P.ends + a + (c + Q.ends) = P.ends + (a + c) + Q.ends by omega)
    · exact eq_of_ends (show P.ends + b + (c + Q.ends) = P.ends + (b + c) + Q.ends by omega)
    · exact (whiskerRight_tensor_heq _ _ _).trans (whiskerRight_heq rfl
        (eq_of_ends (show P.ends + a + c = P.ends + (a + c) by omega))
        (eq_of_ends (show P.ends + b + c = P.ends + (b + c) by omega))
        (whisker_assoc_heq _ _ _))
    · exact eq_of_ends (show P.ends + b + c + Q.ends = P.ends + (b + c) + Q.ends by omega)
    · exact eq_of_ends (show P.ends + b + d + Q.ends = P.ends + (b + d) + Q.ends by omega)
    · exact whiskerRight_heq rfl
        (eq_of_ends (show P.ends + b + c = P.ends + (b + c) by omega))
        (eq_of_ends (show P.ends + b + d = P.ends + (b + d) by omega))
        (tensor_whiskerLeft_heq _ _ _)
  | crossing a b =>
    intro P Q
    exact ((moves_braiding (KirbyTangleCat.mk a) ⟨b⟩).1.whisker (Nat.add_comm a b) P Q).stable
  | crossingInv a b =>
    intro P Q
    exact ((moves_braiding (KirbyTangleCat.mk a) ⟨b⟩).2.whisker (Nat.add_comm b a) P Q).stable
  | cup => exact stable_cup
  | cap => exact stable_cap
  | ring n =>
    intro P Q
    exact ((moves_ringAt (KirbyTangleCat.mk n)).whisker rfl P Q).stable

/-- Every class absorbs between joined top ends. -/
theorem absorbsJoined {A B : KirbyTangleCat} (T : A ⟶ B) : AbsorbsJoined T := by
  obtain ⟨F, rfl⟩ := homMk_surjective T
  have h₀ : AbsorbsJoined (𝟙 A) := ⟨List.range A.ends, List.range A.ends,
    hasLabels_id List.length_range, fun i j hi hj hij e => by
      rw [List.getElem?_range hi, List.getElem?_range hj, Option.some.injEq] at e
      exact absurd e hij⟩
  have hF : Stable (homMk F : A ⟶ B) :=
    (stable_homMk F (𝟙_ KirbyTangleCat) (𝟙_ KirbyTangleCat)).congr
    (eq_of_ends (show 0 + A.ends + 0 = A.ends by omega))
    (eq_of_ends (show 0 + B.ends + 0 = B.ends by omega))
    ((whiskerRight_unit_heq _).trans (unit_whiskerLeft_heq _))
  simpa using hF A (𝟙 A) h₀

end FurtherTheory.KirbyArcs
