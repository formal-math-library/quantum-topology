/-
The rotations of the walls at a puncture.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Basic
import Canon.Lemmas.FurtherNotions.RTDefect.InclusionTwist
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureModule

/-!
# Rotations of the walls at a puncture

The walls at a puncture are listed from the tangent vector on.  With another tangent vector they are
the same in a rotated order, and there is an isomorphism of the objects that carries the actions of
the walls to those in the new order, after a full turn for the walls that are passed.

## Main definitions

* `FurtherNotions.RTDefect.mapAction`: actions of walls, carried along isomorphisms.

## Main results

* `FurtherNotions.RTDefect.exists_actions_line`: the rotations of the walls of a line.
* `FurtherNotions.RTDefect.exists_actions_wall`: those of the two sides of a point of a wall.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.RTDefect
  FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}

section Actions

variable {M N O : (regionProduct E I).carrier}

/-- An action of a wall, carried along an isomorphism. -/
def mapAction (e : M ≅ N) (x : WallAction P E M) : WallAction P E N :=
  ⟨x.1, x.2.1, conjAct e x.2.2⟩

theorem mapAction_refl (x : WallAction P E M) : mapAction (Iso.refl M) x = x :=
  congrArg (fun a => (⟨x.1, x.2.1, a⟩ : WallAction P E M)) (conjAct_refl x.2.2)

theorem mapAction_trans (e : M ≅ N) (f : N ≅ O) (x : WallAction P E M) :
    mapAction (e ≪≫ f) x = mapAction f (mapAction e x) :=
  congrArg (fun a => (⟨x.1, x.2.1, a⟩ : WallAction P E O)) (conjAct_trans e f x.2.2)

/-- An action of a wall among more regions. -/
def inclusionAction {R : Finset ι} (hR : I ⊆ R) (x : WallAction P E M) :
    WallAction P E ((regionInclusion E hR).obj M) :=
  ⟨⟨x.1.1, hR x.1.2.1, hR x.1.2.2⟩, x.2.1, (wallInclusionIso P E hR x.1.2.1 x.1.2.2).inv.app _ ▷ _ ≫
    Functor.LaxMonoidal.μ (regionInclusion E hR) _ M ≫ (regionInclusion E hR).map x.2.2⟩

theorem inclusionAction_mapAction {R : Finset ι} (hR : I ⊆ R) (e : M ≅ N) (x : WallAction P E M) :
    inclusionAction hR (mapAction e x) =
      mapAction ((regionInclusion E hR).mapIso e) (inclusionAction hR x) := by
  have key {A : (regionProduct E I).carrier} {Z : (regionProduct E R).carrier}
      (w : Z ⟶ (regionInclusion E hR).obj A) (a : A ⊗ M ⟶ M) :
      w ▷ _ ≫ Functor.LaxMonoidal.μ (regionInclusion E hR) _ N ≫
          (regionInclusion E hR).map (conjAct e a) =
        conjAct ((regionInclusion E hR).mapIso e) (w ▷ _ ≫
          Functor.LaxMonoidal.μ (regionInclusion E hR) _ M ≫ (regionInclusion E hR).map a) := by
    simp only [conjAct, Functor.mapIso_inv, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rw [whisker_exchange_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc]
  exact congrArg (fun a => (⟨⟨x.1.1, hR x.1.2.1, hR x.1.2.2⟩, x.2.1, a⟩ : WallAction P E _))
    (key _ _)

end Actions

section Lines

/-- A list that is rotated up to maps. -/
theorem ofFn_eq_rotate {α : Type*} {n j : ℕ} (hj : j ≤ n) {A : Fin n → α} {f g : α → α}
    (h : ∀ i, A i = if i + j < n then f (A ((finRotate n ^ j) i))
      else g (A ((finRotate n ^ j) i))) :
    List.ofFn A = ((List.ofFn A).drop j).map f ++ ((List.ofFn A).take j).map g := by
  have hA (i : ℕ) (hi : i < n) {l : ℕ} (hl : l < n) (h : (i + j) % n = l) :
      (finRotate n ^ j) ⟨i, hi⟩ = ⟨l, hl⟩ := Fin.ext ((val_finRotate_pow j _).trans h)
  refine List.ext_getElem (by simp; omega) fun i hi hi' => ?_
  have hi : i < n := by simpa using hi
  rw [List.getElem_ofFn, h, List.getElem_append]
  simp only [List.length_map, List.length_drop, List.length_ofFn, List.getElem_map,
    List.getElem_drop, List.getElem_take, List.getElem_ofFn]
  by_cases h' : i + j < n
  · rw [if_pos h', dif_pos (by omega), hA i hi (by omega : j + i < n)
      ((Nat.mod_eq_of_lt h').trans (Nat.add_comm i j))]
  · have hm : (i + j) % n = i - (n - j) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_neg h', dif_neg (by omega), hA i hi (by omega) hm]

/-- The walls of a line with their actions on its object. -/
def wallAt (x : LineLabel P E) (i : Fin x.size) : WallAction P E x.obj :=
  ⟨x.wall i, x.sign i, x.act i⟩

attribute [local instance] regionPivotal

/-- A rotation that does not change the list of the walls of a line. -/
theorem exists_rotation (x : LineLabel P E) {j : ℕ} (hj : j ≤ x.size)
    (h : ∀ i, (x.wall ((finRotate x.size ^ j) i), x.sign ((finRotate x.size ^ j) i)) =
      (x.wall i, x.sign i)) :
    ∃ e : x.obj ≅ x.obj, ∀ i, mapAction e (wallAt x i) =
      if i + j < x.size then wallAt x ((finRotate x.size ^ j) i)
      else mapAction (turnIso (regionProduct E _).twist x.obj)
        (wallAt x ((finRotate x.size ^ j) i)) := by
  let B := regionRibbon E _ x.isRibbon
  let alg : WallAmong P _ → Mon B.Obj := fun w => ⟨(w.algebra E x.isRibbon).obj⟩
  let T (a : WallAmong P (loopRegions x.region) × ℤˣ)
      (f : (signedAlgebra B alg a).X ⊗ x.obj ⟶ x.obj) : WallAction P E x.obj :=
    ⟨a.1, a.2, eqToHom (by simp only [signedAlgebra]; split <;> rfl) ≫ f⟩
  have hT (e : x.obj ≅ x.obj) (a) (f) : mapAction e (T a f) = T a (conjAct e f) := by
    have key {Z : B.Obj} (f : Z ⊗ x.obj ⟶ x.obj) : conjAct e (𝟙 _ ≫ f) = 𝟙 _ ≫ conjAct e f :=
      (congrArg (conjAct e) (Category.id_comp f)).trans (Category.id_comp _).symm
    obtain ⟨w, s⟩ := a
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact congrArg (fun f => (⟨w, 1, f⟩ : WallAction P E x.obj)) (key f)
    · exact congrArg (fun f => (⟨w, -1, f⟩ : WallAction P E x.obj)) (key f)
  have hw {i j} (h : (x.wall i, x.sign i) = (x.wall j, x.sign j)) :
      wallAt x i = T _ (x.multimodule.act i h).smul := by
    have key {a} (h : (x.wall i, x.sign i) = a) :
        wallAt x i = T a (x.multimodule.act i h).smul := by
      subst h
      rfl
    exact key h
  refine ⟨x.multimodule.rotation j hj h, fun i => ?_⟩
  have h₁ := (Iso.inv_comp_eq (whiskerLeftIso _ (x.multimodule.rotation j hj h))).2
    (x.multimodule.rotation_act j hj h i)
  rw [hw rfl, hT, hw (h i)]
  split_ifs with hi
  · rw [Nat.div_eq_of_lt hi] at h₁
    exact congrArg (T _) h₁
  · have hd : (i + j : ℕ) / x.size = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hd] at h₁
    exact (congrArg (T _) (h₁.trans (turnedAction_eq_conj _))).trans
      (hT (turnIso (regionProduct E _).twist x.obj) _ _).symm

/-- The same among more regions, for the list of all walls. -/
theorem exists_actions_rotate (x : {x : LineLabel P E // loopRegions x.region ⊆ I}) {j : ℕ}
    (hj : j ≤ x.1.size)
    (h : ∀ i, (x.1.wall ((finRotate x.1.size ^ j) i), x.1.sign ((finRotate x.1.size ^ j) i)) =
      (x.1.wall i, x.1.sign i)) :
    let X : StrandLabel P E I := .inl x
    ∃ e : X.obj ≅ X.obj, X.actions = (X.actions.drop j).map (mapAction e) ++
      (X.actions.take j).map (mapAction (turnIso (regionProduct E I).twist X.obj ≪≫ e)) := by
  obtain ⟨e, he⟩ := exists_rotation x.1 hj h
  let F := regionInclusion E x.2
  let A (i : Fin x.1.size) : WallAction P E (F.obj x.1.obj) := inclusionAction x.2 (wallAt x.1 i)
  have hθ : F.mapIso (turnIso (regionProduct E _).twist x.1.obj) =
      turnIso (regionProduct E I).twist (F.obj x.1.obj) :=
    Iso.ext (regionInclusion_map_twist E x.2 x.1.obj)
  have hA (i) : A i = if i + j < x.1.size then
      mapAction (F.mapIso e).symm (A ((finRotate x.1.size ^ j) i)) else
      mapAction (turnIso (regionProduct E I).twist (F.obj x.1.obj) ≪≫ (F.mapIso e).symm)
        (A ((finRotate x.1.size ^ j) i)) := by
    have h₁ : A i =
        mapAction (F.mapIso e).symm (inclusionAction x.2 (mapAction e (wallAt x.1 i))) := by
      rw [inclusionAction_mapAction, ← mapAction_trans, Iso.self_symm_id, mapAction_refl]
    rw [h₁, he]
    split_ifs
    · rfl
    · rw [inclusionAction_mapAction, hθ, mapAction_trans]
  exact ⟨(F.mapIso e).symm, ofFn_eq_rotate hj hA⟩

/-- The walls of a line after a rotation that does not change their list. -/
theorem exists_actions_line (x : {x : LineLabel P E // loopRegions x.region ⊆ I}) {j : ℕ}
    (hj : j ≤ x.1.size) (h : StrandLabel.walls (.inl x) =
      (StrandLabel.walls (.inl x)).drop j ++ (StrandLabel.walls (.inl x)).take j) :
    let X : StrandLabel P E I := .inl x
    ∃ e : X.obj ≅ X.obj, X.actions = (X.actions.drop j).map (mapAction e) ++
      (X.actions.take j).map (mapAction (turnIso (regionProduct E I).twist X.obj ≪≫ e)) := by
  refine exists_actions_rotate x hj fun i => ?_
  let L := List.ofFn fun i => ((x.1.wall i).1, x.1.sign i)
  have hL : L.length = x.1.size := List.length_ofFn
  have h : L = L.rotate j := h.trans (List.rotate_eq_drop_append_take (hL.symm ▸ hj)).symm
  have h₁ := List.getElem_of_eq h (i := i) (by simp [L])
  have hi : (finRotate x.1.size ^ j) i = ⟨(i + j) % L.length, by
      rw [hL]; exact Nat.mod_lt _ i.pos⟩ :=
    Fin.ext ((val_finRotate_pow j i).trans (congrArg ((i + j : ℕ) % ·) hL.symm))
  rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn, ← hi] at h₁
  exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h₁).1.symm) (Prod.ext_iff.1 h₁).2.symm

end Lines

section Walls

/-- The algebra of a wall acts on itself behind the row as it does in front of it, up to a full turn
at its second end. -/
theorem regularAct_true {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ) (A : Mon B) :
    regularAct θ true (-1) A = conjAct (turnIso θ A.X).symm (regularAct θ false (-1) A) := by
  have h := conj_braiding_comp hθ (μ[A.X])
  have h' : regularAct θ false (-1) A = (β_ A.X A.X).hom ≫ μ[A.X] := by
    simp [regularAct, strandCrossing]
  rw [h']
  exact h.symm

variable (w : WallAmong P I)

/-- The walls at a point of a wall with its normal or with the other one. -/
theorem exists_actions_wall {s s' : ℤˣ} {j : ℕ} (hj : j ≤ 2)
    (h : StrandLabel.walls (.inr (w, s') : StrandLabel P E I) =
      (StrandLabel.walls (.inr (w, s) : StrandLabel P E I)).drop j ++
        (StrandLabel.walls (.inr (w, s) : StrandLabel P E I)).take j) :
    let X : StrandLabel P E I := .inr (w, s)
    let X' : StrandLabel P E I := .inr (w, s')
    ∃ e : X.obj ≅ X'.obj, X'.actions = (X.actions.drop j).map (mapAction e) ++
      (X.actions.take j).map (mapAction (turnIso (regionProduct E I).twist X.obj ≪≫ e)) := by
  let θ' := turnIso (regionProduct E I).twist (w.mon E).X
  let a (b : Bool) (s : ℤˣ) : WallAction P E (w.mon E).X :=
    ⟨w, s, regularAct (regionProduct E I).twist b s _⟩
  have h₂ : a true (-1) = mapAction θ'.symm (a false (-1)) :=
    congrArg (fun f => (⟨w, -1, f⟩ : WallAction P E (w.mon E).X))
      (regularAct_true (regionProduct E I).isTwist _)
  have h₀ (x : WallAction P E (w.mon E).X) : mapAction (θ' ≪≫ θ'.symm) x = x := by
    rw [Iso.self_symm_id, mapAction_refl]
  interval_cases j
  · obtain rfl : s' = s := (Prod.ext_iff.1 (List.cons.inj (List.cons.inj h).2).1).2
    exact ⟨Iso.refl _, congrArg₂ (fun a b => [a, b]) (mapAction_refl _).symm
      (mapAction_refl _).symm⟩
  · obtain rfl : s' = -s := (Prod.ext_iff.1 (List.cons.inj (List.cons.inj h).2).1).2
    suffices ∃ e : (w.mon E).X ≅ (w.mon E).X, a true s = mapAction e (a false s) ∧
        a false (-s) = mapAction (θ' ≪≫ e) (a true (-s)) by
      obtain ⟨e, he, he'⟩ := this
      exact ⟨e, congrArg₂ (fun a b => [a, b]) ((congrArg (a true) (neg_neg s)).trans he) he'⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · refine ⟨Iso.refl _, (mapAction_refl _).symm, ?_⟩
      rw [h₂, ← mapAction_trans, Iso.trans_refl, Iso.symm_self_id, mapAction_refl]
    · exact ⟨θ'.symm, h₂, (h₀ _).symm⟩
  · obtain rfl : s' = s := (Prod.ext_iff.1 (List.cons.inj (List.cons.inj h).2).1).2
    exact ⟨θ'.symm, congrArg₂ (fun a b => [a, b]) (h₀ _).symm (h₀ _).symm⟩

end Walls

end FurtherNotions.RTDefect

end
