/-
Hubs: objects with the ends of the edges around them.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.RowActions

/-!
# Hubs

A connected part of a sphere with walls has an object, the product of those at its vertices, on
which the algebras of the walls that leave the part act.  With the ends of all edges in their order
around the part it is a hub.  The order starts at any place: an end that is moved from the start to
the end of the list acts after a full turn.  Two hubs at a common edge are joined to one.

## Main definitions

* `FurtherNotions.RTDefect.Hub D A`: objects with ends `D` of edges and algebras `A` of walls.
* `FurtherNotions.RTDefect.Hub.IsTurned`: the same hub, read from another place.
* `FurtherNotions.RTDefect.Hub.join`: two hubs side by side.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

section Actions

variable {M M' R R' X X' Z : B}

/-- What acts on an object acts on isomorphic ones. -/
abbrev conjAct (e : M ≅ M') {Z : B} (a : Z ⊗ M ⟶ M) : Z ⊗ M' ⟶ M' :=
  Z ◁ e.inv ≫ a ≫ e.hom

/-- An action on the first of two objects. -/
abbrev actFirst (R : B) {Z : B} (a : Z ⊗ M ⟶ M) : Z ⊗ M ⊗ R ⟶ M ⊗ R :=
  (α_ Z M R).inv ≫ a ▷ R

theorem conjAct_refl (a : Z ⊗ M ⟶ M) : conjAct (Iso.refl M) a = a := by
  simp [conjAct]

theorem conjAct_trans {M'' : B} (e : M ≅ M') (e' : M' ≅ M'') (a : Z ⊗ M ⟶ M) :
    conjAct (e ≪≫ e') a = conjAct e' (conjAct e a) := by
  simp only [conjAct, Iso.trans_inv, Iso.trans_hom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

theorem conjAct_symm (e : M ≅ M') (a : Z ⊗ M ⟶ M) : conjAct e.symm (conjAct e a) = a := by
  rw [← conjAct_trans, Iso.self_symm_id, conjAct_refl]

theorem conjAct_actFirst (e : M ≅ M') (a : Z ⊗ M ⟶ M) :
    conjAct (whiskerRightIso e R) (actFirst R a) = actFirst R (conjAct e a) := by
  simp only [conjAct, actFirst, whiskerRightIso_inv, whiskerRightIso_hom]
  monoidal

theorem conjAct_actFirst_right (e : R ≅ R') (a : Z ⊗ M ⟶ M) :
    conjAct (whiskerLeftIso M e) (actFirst R a) = actFirst R' a := by
  simp only [conjAct, actFirst, whiskerLeftIso_inv, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((Z ⊗ M) ◁ e.inv ≫ a ▷ R) ⊗≫ M ◁ e.hom := by monoidal
    _ = 𝟙 _ ⊗≫ a ▷ R' ⊗≫ M ◁ (e.inv ≫ e.hom) := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [e.inv_hom_id]; monoidal

theorem conjAct_actFirst_actFirst (a : Z ⊗ M ⟶ M) :
    conjAct (α_ M R R') (actFirst R' (actFirst R a)) = actFirst (R ⊗ R') a := by
  simp only [conjAct, actFirst]
  monoidal

/-- The full turn of an object. -/
abbrev turnIso (θ : 𝟭 B ≅ 𝟭 B) (M : B) : M ≅ M :=
  θ.app M

/-- A full turn can be carried along isomorphisms. -/
theorem conjAct_turnIso (θ : 𝟭 B ≅ 𝟭 B) (e : M ≅ M') (a : Z ⊗ M ⟶ M) :
    conjAct (turnIso θ M') (conjAct e a) = conjAct e (conjAct (turnIso θ M) a) := by
  have h : e ≪≫ turnIso θ M' = turnIso θ M ≪≫ e := Iso.ext (θ.hom.naturality e.hom)
  rw [← conjAct_trans, h, conjAct_trans]

variable [BraidedCategory B]

theorem conjAct_braiding_actFirst (a : Z ⊗ M ⟶ M) :
    conjAct (β_ M X) (actFirst X a) = passOne false X a := by
  have h := BraidedCategory.braiding_naturality_left a X
  rw [BraidedCategory.braiding_tensor_left_hom] at h
  simp only [conjAct, actFirst, passOne, strandCrossing, Category.assoc, h]
  simp

theorem conjAct_braiding_passOne (a : Z ⊗ M ⟶ M) :
    conjAct (β_ X M) (passOne true X a) = actFirst X a := by
  have h := BraidedCategory.braiding_naturality_right X a
  rw [BraidedCategory.braiding_tensor_right_hom] at h
  simp only [conjAct, actFirst, passOne, strandCrossing, Category.assoc, h]
  simp

theorem conjAct_passOne (b : Bool) (e : M ≅ M') (a : Z ⊗ M ⟶ M) :
    conjAct (whiskerLeftIso X e) (passOne b X a) = passOne b X (conjAct e a) := by
  simp only [conjAct, passOne, whiskerLeftIso_inv, whiskerLeftIso_hom]
  calc _ = 𝟙 _ ⊗≫ ((Z ⊗ X) ◁ e.inv ≫ strandCrossing b Z X ▷ M) ⊗≫ X ◁ (a ≫ e.hom) := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem conjAct_passOne_left (b : Bool) (e : X ≅ X') (a : Z ⊗ M ⟶ M) :
    conjAct (whiskerRightIso e M) (passOne b X a) = passOne b X' a := by
  simp only [conjAct, passOne, whiskerRightIso_inv, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (Z ◁ e.inv ≫ strandCrossing b Z X) ▷ M ⊗≫ (X ◁ a ≫ e.hom ▷ M) := by monoidal
    _ = 𝟙 _ ⊗≫ strandCrossing b Z X' ▷ M ⊗≫ (e.inv ≫ e.hom) ▷ (Z ⊗ M) ⊗≫ X' ◁ a := by
      rw [strandCrossing_naturality_right, whisker_exchange]; monoidal
    _ = _ := by rw [e.inv_hom_id]; monoidal

theorem conjAct_passOne_passOne (b : Bool) (a : Z ⊗ M ⟶ M) :
    conjAct (α_ X R M).symm (passOne b X (passOne b R a)) = passOne b (X ⊗ R) a := by
  simp only [conjAct, passOne, strandCrossing_tensor_right, Iso.symm_inv, Iso.symm_hom]
  monoidal

theorem conjAct_actFirst_passOne (b : Bool) (a : Z ⊗ M ⟶ M) :
    conjAct (α_ X M R) (actFirst R (passOne b X a)) = passOne b X (actFirst R a) := by
  simp only [conjAct, passOne, actFirst]
  monoidal

/-- A strand passes the unit. -/
theorem conjAct_leftUnitor (b : Bool) (a : Z ⊗ M ⟶ M) :
    conjAct (λ_ M).symm a = passOne b (𝟙_ B) a := by
  have h : strandCrossing b Z (𝟙_ B) = (ρ_ Z).hom ≫ (λ_ Z).inv := by
    cases b <;> simp [strandCrossing]
  rw [passOne, h]
  simp only [conjAct, Iso.symm_inv, Iso.symm_hom]
  monoidal

/-- By a full turn a strand behind an object comes in front of it. -/
theorem conjAct_turnIso_passOne {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ) (a : Z ⊗ M ⟶ M) :
    conjAct (turnIso θ (X ⊗ M)) (passOne true X a) = passOne false X (conjAct (turnIso θ M) a) := by
  have h : turnIso θ (X ⊗ M) = β_ X M ≪≫ β_ M X ≪≫ whiskerRightIso (turnIso θ X) M ≪≫
      whiskerLeftIso X (turnIso θ M) := Iso.ext (by
    simpa [MonoidalCategory.tensorHom_def] using hθ X M)
  rw [h, conjAct_trans, conjAct_trans, conjAct_trans, conjAct_braiding_passOne,
    conjAct_braiding_actFirst, conjAct_passOne_left, conjAct_passOne]

end Actions

section Hubs

/-- A product of objects with the ends of the edges that leave it in their order, and a morphism for
every end and every wall, in use the action of the algebra of the wall that ends there. -/
structure Hub (D : Type*) {W : Type w} (A : W → B) where
  /-- The object. -/
  obj : B
  /-- The ends of the edges around it. -/
  ends : List D
  /-- What the walls do at these ends. -/
  act : D → ∀ i, A i ⊗ obj ⟶ obj

variable {D : Type*} {W : Type w} {A : W → B}

namespace Hub

/-- `G` is `F`, read from the end of `l` on: its ends are those of `F`, but `l` comes after `l'`,
and what acts at the ends `l` acts after a full turn of the object. -/
def IsTurnedBy (θ : 𝟭 B ≅ 𝟭 B) (l l' : List D) (F G : Hub D A) : Prop :=
  F.ends = l ++ l' ∧ G.ends = l' ++ l ∧ ∃ e : F.obj ≅ G.obj,
    (∀ x ∈ l', ∀ i, G.act x i = conjAct e (F.act x i)) ∧
      ∀ x ∈ l, ∀ i, G.act x i = conjAct e (conjAct (turnIso θ F.obj) (F.act x i))

/-- Two hubs that are the same if one of them is read from another end on. -/
def IsTurned (θ : 𝟭 B ≅ 𝟭 B) (F G : Hub D A) : Prop :=
  ∃ l l', IsTurnedBy θ l l' F G

variable {θ : 𝟭 B ≅ 𝟭 B} {F G H : Hub D A}

theorem IsTurned.refl (F : Hub D A) : IsTurned θ F F :=
  ⟨[], F.ends, rfl, (List.append_nil _).symm, Iso.refl _, fun _ _ _ => (conjAct_refl _).symm,
    fun _ h => (List.not_mem_nil h).elim⟩

theorem IsTurnedBy.symm {l l' : List D} (h : IsTurnedBy θ l l' F G) : IsTurnedBy θ l' l G F := by
  obtain ⟨h₁, h₂, e, he, he'⟩ := h
  refine ⟨h₂, h₁, e.symm ≪≫ (turnIso θ F.obj).symm, fun x hx i => ?_, fun x hx i => ?_⟩
  · rw [he' x hx, conjAct_trans, conjAct_symm, conjAct_symm]
  · rw [he x hx, conjAct_turnIso, conjAct_trans, conjAct_symm, conjAct_symm]

theorem IsTurned.symm (h : IsTurned θ F G) : IsTurned θ G F :=
  let ⟨l, l', h⟩ := h
  ⟨l', l, h.symm⟩

theorem IsTurned.trans (h : IsTurned θ F G) (h' : IsTurned θ G H) : IsTurned θ F H := by
  obtain ⟨l, l', h₁, h₂, e, he, he'⟩ := h
  obtain ⟨m, m', h₃, h₄, f, hf, hf'⟩ := h'
  rcases List.append_eq_append_iff.1 (h₂.symm.trans h₃) with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · refine ⟨n, m' ++ l', by simp [h₁], by simp [h₄], turnIso θ F.obj ≪≫ e ≪≫ f,
      fun x hx i => ?_, fun x hx i => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · rw [hf x hx, he' x (by simp [hx]), conjAct_trans, conjAct_trans]
      · rw [hf' x (by simp [hx]), he x hx, conjAct_turnIso, conjAct_trans, conjAct_trans]
    · rw [hf' x (by simp [hx]), he' x (by simp [hx]), conjAct_turnIso, conjAct_trans,
        conjAct_trans]
  · refine ⟨l ++ m, n, by simp [h₁], by simp [h₄], e ≪≫ f,
      fun x hx i => ?_, fun x hx i => ?_⟩
    · rw [hf x (by simp [hx]), he x (by simp [hx]), conjAct_trans]
    · rcases List.mem_append.1 hx with hx | hx
      · rw [hf x (by simp [hx]), he' x hx, conjAct_trans]
      · rw [hf' x hx, he x (by simp [hx]), conjAct_turnIso, conjAct_trans]

variable [BraidedCategory B]

open Classical in
/-- Two hubs side by side.  Strands to the second one pass the first in front of it. -/
def join (F G : Hub D A) : Hub D A where
  obj := F.obj ⊗ G.obj
  ends := F.ends ++ G.ends
  act x i := if x ∈ F.ends then actFirst G.obj (F.act x i) else passOne false F.obj (G.act x i)

end Hub

end Hubs

end FurtherNotions.RTDefect

end
