/-
Joins of hubs.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Basic

/-!
# Joins of hubs

Two hubs can be joined in either order, and if three hubs are joined at two places it does not
matter where one begins.

## Main definitions

* `FurtherNotions.RTDefect.Hub.insert`: a hub between two ends of another one.

## Main results

* `FurtherNotions.RTDefect.Hub.isTurnedBy_join_comm`: two hubs are joined in either order.
* `FurtherNotions.RTDefect.Hub.isTurned_join_join`: two hubs are joined to a third one in either order.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

namespace Hub

variable {D : Type*} {W : Type w} {A : W → B} {θ : 𝟭 B ≅ 𝟭 B} {F F' G G' H K K' : Hub D A}
  {l l' m m' : List D}

/-- Hubs with the same ends in the same order and the same actions at them are the same. -/
theorem IsTurnedBy.of_iso (h : F.ends = G.ends) (e : F.obj ≅ G.obj)
    (he : ∀ x ∈ F.ends, ∀ i, G.act x i = conjAct e (F.act x i)) : IsTurnedBy θ [] F.ends F G :=
  ⟨rfl, h.symm.trans (List.append_nil _).symm, e, he, fun _ hx => (List.not_mem_nil hx).elim⟩

theorem IsTurnedBy.trans_iso (h : IsTurnedBy θ l l' F G) (h' : IsTurnedBy θ [] G.ends G H) :
    IsTurnedBy θ l l' F H := by
  obtain ⟨h₁, h₂, e, he, he'⟩ := h
  obtain ⟨-, h₃, f, hf, -⟩ := h'
  refine ⟨h₁, (h₃.trans (List.append_nil _)).trans h₂, e ≪≫ f, fun x hx i => ?_, fun x hx i => ?_⟩
  · rw [hf x (h₂ ▸ List.mem_append_left _ hx), he x hx, conjAct_trans]
  · rw [hf x (h₂ ▸ List.mem_append_right _ hx), he' x hx, conjAct_trans]

/-- Hubs that are turned in the same way are the same. -/
theorem IsTurnedBy.unique (h : IsTurnedBy θ l l' F G) (h' : IsTurnedBy θ l l' F G') :
    IsTurnedBy θ [] G.ends G G' := by
  obtain ⟨-, h₁, e, he, he'⟩ := h
  obtain ⟨-, h₂, f, hf, hf'⟩ := h'
  refine .of_iso (h₁.trans h₂.symm) (e.symm ≪≫ f) fun x hx i => ?_
  rw [h₁] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rw [hf x hx, he x hx, conjAct_trans, conjAct_symm]
  · rw [hf' x hx, he' x hx, conjAct_trans, conjAct_symm]

variable (θ) in
/-- A hub can be read from any end on. -/
theorem exists_isTurnedBy (h : F.ends = l ++ l') (hF : F.ends.Nodup) :
    ∃ G, IsTurnedBy θ l l' F G := by
  classical
  exact ⟨⟨F.obj, l' ++ l, fun x i => if x ∈ l then conjAct (turnIso θ F.obj) (F.act x i)
    else F.act x i⟩, h, rfl, Iso.refl _, fun x hx i => (if_neg fun hx' =>
      List.disjoint_of_nodup_append (h ▸ hF) hx' hx).trans (conjAct_refl _).symm,
    fun x hx i => (if_pos hx).trans (conjAct_refl _).symm⟩

variable [BraidedCategory B]

theorem join_act_of_mem {x : D} (hx : x ∈ F.ends) (i : W) :
    (F.join G).act x i = actFirst G.obj (F.act x i) :=
  if_pos hx

theorem join_act_of_notMem {x : D} (hx : x ∉ F.ends) (i : W) :
    (F.join G).act x i = passOne false F.obj (G.act x i) :=
  if_neg hx

/-- Joins of the same hubs are the same. -/
theorem IsTurnedBy.join (h : IsTurnedBy θ [] F.ends F F') (h' : IsTurnedBy θ [] G.ends G G') :
    IsTurnedBy θ [] (F.join G).ends (F.join G) (F'.join G') := by
  obtain ⟨-, h₁, e, he, -⟩ := h
  obtain ⟨-, h₂, f, hf, -⟩ := h'
  rw [List.append_nil] at h₁ h₂
  let E := whiskerRightIso e G.obj ≪≫ whiskerLeftIso F'.obj f
  refine .of_iso (congrArg₂ (· ++ ·) h₁.symm h₂.symm) E fun x hx i => ?_
  by_cases hxF : x ∈ F.ends
  · have key : conjAct E (actFirst G.obj (F.act x i)) = actFirst G'.obj (F'.act x i) := by
      rw [conjAct_trans, conjAct_actFirst, conjAct_actFirst_right, he x hxF]
    exact (join_act_of_mem (h₁ ▸ hxF) i).trans
      (key.symm.trans (congrArg (conjAct E) (join_act_of_mem hxF i).symm))
  · have key : conjAct E (passOne false F.obj (G.act x i)) = passOne false F'.obj (G'.act x i) := by
      rw [conjAct_trans, conjAct_passOne_left, conjAct_passOne,
        hf x ((List.mem_append.1 hx).resolve_left hxF)]
    exact (join_act_of_notMem (h₁ ▸ hxF) i).trans
      (key.symm.trans (congrArg (conjAct E) (join_act_of_notMem hxF i).symm))

/-- Two hubs can be joined in either order. -/
theorem isTurnedBy_join_comm (hθ : IsTwist θ) (h : F.ends.Disjoint G.ends) :
    IsTurnedBy θ F.ends G.ends (F.join G) (G.join F) := by
  let E := (β_ G.obj F.obj).symm ≪≫ whiskerLeftIso G.obj (turnIso θ F.obj).symm
  refine ⟨rfl, rfl, E, fun x hx i => ?_, fun x hx i => ?_⟩
  · have key : conjAct E (passOne false F.obj (G.act x i)) = actFirst F.obj (G.act x i) := by
      rw [conjAct_trans, ← conjAct_braiding_actFirst, conjAct_symm, conjAct_actFirst_right]
    exact (join_act_of_mem hx i).trans
      (key.symm.trans (congrArg (conjAct E) (join_act_of_notMem (fun hx' => h hx' hx) i).symm))
  · have key : conjAct E (conjAct (turnIso θ (F.obj ⊗ G.obj)) (actFirst G.obj (F.act x i))) =
        passOne false G.obj (F.act x i) := by
      rw [conjAct_trans, ← conjAct_braiding_passOne, conjAct_turnIso, conjAct_symm,
        conjAct_turnIso_passOne hθ, conjAct_passOne, conjAct_symm]
    exact (join_act_of_notMem (fun hx' => h hx hx') i).trans (key.symm.trans
      (congrArg (fun a => conjAct E (conjAct (turnIso θ (F.obj ⊗ G.obj)) a))
        (join_act_of_mem hx i).symm))

open Classical in
/-- The hub `H` between the ends `l` and `l'` of `K`.  Strands to the ends `l'` go around `H`. -/
def insert (K H : Hub D A) (l l' : List D) : Hub D A where
  obj := K.obj ⊗ H.obj
  ends := l ++ (H.ends ++ l')
  act x i := if x ∈ l then actFirst H.obj (K.act x i) else
    if x ∈ H.ends then passOne false K.obj (H.act x i) else
      conjAct (β_ H.obj K.obj) (passOne false H.obj (K.act x i))

theorem insert_act_of_mem {x : D} (hx : x ∈ l) (i : W) :
    (K.insert H l l').act x i = actFirst H.obj (K.act x i) :=
  if_pos hx

theorem insert_act_of_mem_ends {x : D} (hx : x ∉ l) (hx' : x ∈ H.ends) (i : W) :
    (K.insert H l l').act x i = passOne false K.obj (H.act x i) :=
  (if_neg hx).trans (if_pos hx')

theorem insert_act_of_notMem {x : D} (hx : x ∉ l) (hx' : x ∉ H.ends) (i : W) :
    (K.insert H l l').act x i = conjAct (β_ H.obj K.obj) (passOne false H.obj (K.act x i)) :=
  (if_neg hx).trans (if_neg hx')

/-- A hub is inserted by a join, if the other hub is read from this place on. -/
theorem IsTurnedBy.insert (hθ : IsTwist θ) (h : IsTurnedBy θ l l' K F)
    (hK : (K.ends ++ H.ends).Nodup) :
    IsTurnedBy θ l' (l ++ H.ends) (F.join H) (K.insert H l l') := by
  obtain ⟨h₁, h₂, e, he, he'⟩ := h
  have hKH := List.disjoint_of_nodup_append hK
  have hll' := List.disjoint_of_nodup_append (h₁ ▸ hK.of_append_left)
  rw [h₁] at hKH
  let w := whiskerRightIso (turnIso θ K.obj ≪≫ e) H.obj
  have mem_F {x : D} : x ∈ F.ends ↔ x ∈ l' ∨ x ∈ l := by rw [h₂, List.mem_append]
  refine ⟨?_, ?_, w.symm, fun x hx i => ?_, fun x hx i => ?_⟩
  · exact (congrArg (· ++ H.ends) h₂).trans (List.append_assoc _ _ _)
  · exact (List.append_assoc _ _ _).symm
  · by_cases hxl : x ∈ l
    · have key : conjAct w.symm (actFirst H.obj (F.act x i)) = actFirst H.obj (K.act x i) := by
        rw [he' x hxl, ← conjAct_trans, ← conjAct_actFirst, conjAct_symm]
      exact (insert_act_of_mem hxl i).trans (key.symm.trans
        (congrArg (conjAct w.symm) (join_act_of_mem (mem_F.2 (.inr hxl)) i).symm))
    · have hxH := (List.mem_append.1 hx).resolve_left hxl
      have hxF : x ∉ F.ends := fun hxF => hKH (List.mem_append.2 (mem_F.1 hxF).symm) hxH
      have key : conjAct w.symm (passOne false F.obj (H.act x i)) =
          passOne false K.obj (H.act x i) := by
        rw [← conjAct_passOne_left false (turnIso θ K.obj ≪≫ e), conjAct_symm]
      exact (insert_act_of_mem_ends hxl hxH i).trans (key.symm.trans
        (congrArg (conjAct w.symm) (join_act_of_notMem hxF i).symm))
  · have key : conjAct w.symm (conjAct (turnIso θ (F.obj ⊗ H.obj)) (actFirst H.obj (F.act x i))) =
        conjAct (β_ H.obj K.obj) (passOne false H.obj (K.act x i)) := by
      have ha : conjAct (turnIso θ K.obj) (conjAct (turnIso θ K.obj).symm (K.act x i)) =
          K.act x i := conjAct_symm (turnIso θ K.obj).symm _
      have hF : F.act x i = conjAct (turnIso θ K.obj ≪≫ e)
          (conjAct (turnIso θ K.obj).symm (K.act x i)) := by rw [he x hx, conjAct_trans, ha]
      rw [hF, ← conjAct_actFirst, conjAct_turnIso, conjAct_symm, ← conjAct_braiding_passOne,
        conjAct_turnIso, conjAct_turnIso_passOne hθ, ha]
    exact (insert_act_of_notMem (fun hxl => hll' hxl hx) (fun hxH =>
      hKH (List.mem_append_right _ hx) hxH) i).trans (key.symm.trans
        (congrArg (fun a => conjAct w.symm (conjAct (turnIso θ (F.obj ⊗ H.obj)) a))
          (join_act_of_mem (mem_F.2 (.inl hx)) i).symm))

/-- Two hubs that are inserted at different places. -/
theorem isTurnedBy_insert_join (hF : F.ends = l ++ l') :
    IsTurnedBy θ [] ((F.insert H l l').join G).ends ((F.insert H l l').join G)
      ((F.join G).insert H l (l' ++ G.ends)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = α_ F.obj H.obj G.obj ≪≫ whiskerLeftIso F.obj (β_ H.obj G.obj) ≪≫
    (α_ F.obj G.obj H.obj).symm := ⟨_, rfl⟩
  have hβ : β_ H.obj (F.obj ⊗ G.obj) =
      (α_ H.obj F.obj G.obj).symm ≪≫ whiskerRightIso (β_ H.obj F.obj) G.obj ≪≫ E :=
    Iso.ext (hE ▸ BraidedCategory.braiding_tensor_right_hom _ _ _)
  refine .of_iso ?_ E fun x hx i => ?_
  · exact (List.append_assoc _ _ _).trans (congrArg (l ++ ·) (List.append_assoc _ _ _))
  by_cases hxl : x ∈ l
  · have key : conjAct E (actFirst G.obj (actFirst H.obj (F.act x i))) =
        actFirst H.obj (actFirst G.obj (F.act x i)) := by
      rw [hE, conjAct_trans, conjAct_trans, conjAct_actFirst_actFirst, conjAct_actFirst_right,
        ← conjAct_actFirst_actFirst, conjAct_symm]
    exact ((insert_act_of_mem hxl i).trans (congrArg (actFirst H.obj)
      (join_act_of_mem (hF ▸ List.mem_append_left _ hxl) i))).trans (key.symm.trans (congrArg
        (conjAct E) ((join_act_of_mem (List.mem_append_left _ hxl) i).trans
          (congrArg (actFirst G.obj) (insert_act_of_mem hxl i))).symm))
  by_cases hxH : x ∈ H.ends
  · have key : conjAct E (actFirst G.obj (passOne false F.obj (H.act x i))) =
        passOne false (F.obj ⊗ G.obj) (H.act x i) := by
      rw [hE, conjAct_trans, conjAct_trans, conjAct_actFirst_passOne, conjAct_passOne,
        conjAct_braiding_actFirst, conjAct_passOne_passOne]
    exact (insert_act_of_mem_ends hxl hxH i).trans (key.symm.trans (congrArg
      (conjAct E) ((join_act_of_mem (List.mem_append_right _ (List.mem_append_left _ hxH)) i).trans
        (congrArg (actFirst G.obj) (insert_act_of_mem_ends hxl hxH i))).symm))
  by_cases hxl' : x ∈ l'
  · have key : conjAct E (actFirst G.obj (conjAct (β_ H.obj F.obj)
        (passOne false H.obj (F.act x i)))) =
        conjAct (β_ H.obj (F.obj ⊗ G.obj)) (passOne false H.obj (actFirst G.obj (F.act x i))) := by
      rw [hβ, conjAct_trans, conjAct_trans, ← conjAct_actFirst_passOne, conjAct_symm,
        conjAct_actFirst]
    exact ((insert_act_of_notMem hxl hxH i).trans (congrArg (fun a => conjAct (β_ H.obj _)
      (passOne false H.obj a)) (join_act_of_mem (hF ▸ List.mem_append_right _ hxl') i))).trans
        (key.symm.trans (congrArg (conjAct E) ((join_act_of_mem (List.mem_append_right _
          (List.mem_append_right _ hxl')) i).trans
            (congrArg (actFirst G.obj) (insert_act_of_notMem hxl hxH i))).symm))
  · have key : conjAct E (passOne false (F.obj ⊗ H.obj) (G.act x i)) =
        conjAct (β_ H.obj (F.obj ⊗ G.obj))
          (passOne false H.obj (passOne false F.obj (G.act x i))) := by
      rw [hβ, conjAct_trans, conjAct_trans, conjAct_passOne_passOne, conjAct_passOne_left]
    have hxF : x ∉ F.ends := fun hxF => (List.mem_append.1 (hF ▸ hxF)).elim hxl hxl'
    have hxI : x ∉ (F.insert H l l').ends := fun hxI => (List.mem_append.1 hxI).elim hxl fun hxI =>
      (List.mem_append.1 hxI).elim hxH hxl'
    exact ((insert_act_of_notMem hxl hxH i).trans (congrArg (fun a => conjAct (β_ H.obj _)
      (passOne false H.obj a)) (join_act_of_notMem hxF i))).trans
        (key.symm.trans (congrArg (conjAct E) (join_act_of_notMem hxI i).symm))

/-- If two hubs are joined to a third one at two places, it does not matter which comes first. -/
theorem isTurned_join_join (hθ : IsTwist θ) (hF : IsTurnedBy θ l l' F F')
    (hK : IsTurnedBy θ l (l' ++ G.ends) (F.join G) K)
    (hK' : IsTurnedBy θ l' (l ++ H.ends) (F'.join H) K')
    (h : (F.ends ++ (G.ends ++ H.ends)).Nodup) : IsTurned θ (K.join H) (K'.join G) := by
  have h₁ := hK.insert (H := H) hθ ((List.append_assoc _ _ _).symm ▸ h)
  have h₂ := hF.insert (H := H) hθ (h.sublist (by simp))
  have h₃ := (hK'.unique h₂).join (.of_iso (G := G) rfl (Iso.refl _) fun _ _ _ =>
    (conjAct_refl _).symm)
  exact .trans ⟨_, _, h₁⟩ (.trans (.symm ⟨_, _, isTurnedBy_insert_join hF.1⟩) (.symm ⟨_, _, h₃⟩))

end Hub

end FurtherNotions.RTDefect

end
