/-
Squares and bigons of layered A2 webs in a linear category with framed tangles and vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersArcs
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersIso
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersJoinFork
import Canon.Lemmas.Skein.Spider.A2.Growth

/-!
# Bigons and squares of layered webs

A join and a fork on top of it are a combination of two strands and a crossing, so an H-shaped
piece is one of a pair of arcs and a crossing. A bigon is a multiple of a strand and a square is the
sum of two pairs of strands.

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.hPiece_run`,
  `FurtherTheorems.SLnInjective.WebFunctor.hPiece_front_run`: an H-shaped piece.
* `FurtherTheorems.SLnInjective.WebFunctor.bigon_run`,
  `FurtherTheorems.SLnInjective.WebFunctor.square_run`: a bigon and a square.
* `FurtherTheorems.SLnInjective.WebFunctor.bad_run`: both are combinations of webs with fewer vertices.
-/

open CategoryTheory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a b m r s t : List Bool}

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- An H-shaped piece is a turned pair of a join and a fork. -/
theorem hPiece_iso_turn (x : Bool) : Iso [!x, x] (hPiece 0 x)
    ((0, .cup x) :: (join 1 (!x) ++ fork 1 (!x) ++ [(2, .cap (!x))])) := by
  cases x
  · exact (((cup_join_left true).symm.shift [] [false]).append_right (join 1 false)).trans
      (Iso.append_left (p := (0, .cup false) :: join 1 true) rfl
        ((fork_cap_right true).symm.shift [false] []))
  · exact (((cup_join_left false).symm.shift [] [true]).append_right (join 1 true)).trans
      (Iso.append_left (p := (0, .cup true) :: join 1 false) rfl
        ((fork_cap_right false).symm.shift [true] []))

/-- The morphism of an arc with two upper ends. -/
theorem cup_run (x : Bool) (a b : List Bool) (hs : s = a ++ [x, !x] ++ b)
    (ht : t = a ++ [] ++ b) : F.run [(a.length, .cup x)] t s = F.map (put (capOf x) a b hs ht) :=
  F.single_run (.cup x) rfl hs ht

/-- The morphism of an arc with two lower ends. -/
theorem cap_run (x : Bool) (a b : List Bool) (hs : s = a ++ [] ++ b)
    (ht : t = a ++ [x, !x] ++ b) :
    F.run [(a.length, .cap x)] t s = F.map (put (cupOf x) a b hs ht) :=
  F.single_run (.cap x) rfl hs ht

/-- An H-shaped piece is a turned pair of a join and a fork. -/
theorem hPiece_eq_turn (u v : List Bool) (x : Bool) {k : List Bool} (hs : s = u ++ [!x, x] ++ v)
    (ht : t = u ++ [x, !x] ++ v) (hk : k = u ++ [x] ++ [!x, !x] ++ ([x] ++ v))
    (h₁ : t = u ++ [x, !x] ++ [] ++ v) (h₂ : k = u ++ [x, !x] ++ [!x, !!x] ++ v)
    (h₃ : k = u ++ [x, !x] ++ ([!x, x] ++ v)) (h₄ : s = u ++ [] ++ ([!x, x] ++ v)) :
    F.run (hPiece u.length x) s t = F.map (put (cupOf (!x)) (u ++ [x, !x]) v h₁ h₂) ≫
      F.run (join (u ++ [x]).length (!x) ++ fork (u ++ [x]).length (!x)) k k ≫
        F.map (put (capOf x) u ([!x, x] ++ v) h₃ h₄) := by
  have e₁ : exec s [(u.length, .cup x)] = some k := by
    rw [exec_cons, show s = u ++ (Kind.cup x).dom ++ ([!x, x] ++ v) by simp [hs, Kind.dom],
      act_append]
    simp [hk, Kind.cod]
  have e₂ : exec k (join (u ++ [x]).length (!x) ++ fork (u ++ [x]).length (!x)) = some k := by
    have h : exec [!x, !x] (join 0 (!x) ++ fork 0 (!x)) = some [!x, !x] := by cases x <;> rfl
    have h' := exec_shift h (u ++ [x]) ([x] ++ v)
    rw [← hk] at h'
    simpa [shift, join, fork] using h'
  have e₃ : exec s (hPiece u.length x) = some t := by
    have h : exec [!x, x] (hPiece 0 x) = some [x, !x] := by cases x <;> rfl
    have h' := exec_shift h u v
    rwa [shift_hPiece, ← hs, ← ht] at h'
  have h := (hPiece_iso_turn x).shift u v
  rw [shift_hPiece, ← hs, Nat.add_zero] at h
  rw [F.iso_run h e₃, show shift u.length ((0, Kind.cup x) :: (join 1 (!x) ++ fork 1 (!x) ++
    [(2, Kind.cap (!x))])) = [(u.length, .cup x)] ++ ((join (u ++ [x]).length (!x) ++
      fork (u ++ [x]).length (!x)) ++ [((u ++ [x, !x]).length, .cap (!x))]) by
        simp [shift, join, fork], F.append_run e₁, F.append_run e₂, Category.assoc,
    F.cap_run (!x) (u ++ [x, !x]) v h₁ h₂, F.cup_run x u ([!x, x] ++ v) h₃ h₄]

/-- A join and a fork, with the other crossing. -/
theorem joinFork_back_run (u v : List Bool) (x : Bool) (h : s = u ++ [x, x] ++ v) :
    F.run (join u.length x ++ fork u.length x) s s = (-(((p ^ 3)⁻¹ : Rˣ) : R)) •
      (𝟙 (F.obj s) + (-((p ^ 2 : Rˣ) : R)) • F.map (put (back [x] [x]) u v h h)) := by
  have h₁ : (p ^ 3 * (p ^ 2)⁻¹ : Rˣ) = p := by group
  have h₂ : ((p ^ 3)⁻¹ * p ^ 2 : Rˣ) = p⁻¹ := by group
  rw [F.joinFork_run u v x h, smul_add, smul_add, smul_smul, smul_smul, neg_mul_neg, neg_mul_neg,
    ← Units.val_mul, ← Units.val_mul, h₁, h₂, sub_eq_iff_eq_add.1 (F.crossing x h)]
  module

/-- An H-shaped piece is a combination of a pair of arcs and a crossing. -/
theorem hPiece_run (u v : List Bool) (x : Bool) (hs : s = u ++ [!x, x] ++ v)
    (ht : t = u ++ [x, !x] ++ v) (hm : m = u ++ [] ++ v) (hs' : s = u ++ [!x, !!x] ++ v) :
    F.run (hPiece u.length x) s t = (-((p ^ 3 : Rˣ) : R)) •
      (F.map (put (capOf x) u v ht hm) ≫ F.map (put (cupOf (!x)) u v hm hs') +
        (-(((p ^ 2)⁻¹ : Rˣ) : R)) • F.map (put (back [!x] [x]) u v ht hs)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = u ++ [x, !x, !x, x] ++ v := ⟨_, rfl⟩
  have h : put (cupOf (!x)) (u ++ [x, !x]) v (by simp [ht]) (by simp [hk] : k = _) ≫
      put (capOf x) u ([!x, x] ++ v) (by simp [hk]) (by simp [hs]) =
        put (capOf x) u v ht hm ≫ put (cupOf (!x)) u v hm hs' :=
    (put_comm (capOf x) (cupOf (!x)) [] (by simp) (by simp) (by simp) (by simp)).symm
  rw [F.hPiece_eq_turn u v x (k := k) hs ht (by simp [hk]) (by simp [ht]) (by simp [hk])
    (by simp [hk]) (by simp [hs]), F.joinFork_run (s := k) (u ++ [x]) ([x] ++ v) (!x)
      (by simp [hk])]
  simp only [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp,
    Category.id_comp, ← F.map_comp, turn_front x (h₇ := ht) (h₈ := hs), h]

/-- An H-shaped piece, with the other crossing. -/
theorem hPiece_front_run (u v : List Bool) (x : Bool) (hs : s = u ++ [!x, x] ++ v)
    (ht : t = u ++ [x, !x] ++ v) (hm : m = u ++ [] ++ v) (hs' : s = u ++ [!x, !!x] ++ v) :
    F.run (hPiece u.length x) s t = (-(((p ^ 3)⁻¹ : Rˣ) : R)) •
      (F.map (put (capOf x) u v ht hm) ≫ F.map (put (cupOf (!x)) u v hm hs') +
        (-((p ^ 2 : Rˣ) : R)) • F.map (put (front [x] [!x]) u v ht hs)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = u ++ [x, !x, !x, x] ++ v := ⟨_, rfl⟩
  have h : put (cupOf (!x)) (u ++ [x, !x]) v (by simp [ht]) (by simp [hk] : k = _) ≫
      put (capOf x) u ([!x, x] ++ v) (by simp [hk]) (by simp [hs]) =
        put (capOf x) u v ht hm ≫ put (cupOf (!x)) u v hm hs' :=
    (put_comm (capOf x) (cupOf (!x)) [] (by simp) (by simp) (by simp) (by simp)).symm
  rw [F.hPiece_eq_turn u v x (k := k) hs ht (by simp [hk]) (by simp [ht]) (by simp [hk])
    (by simp [hk]) (by simp [hs]), F.joinFork_back_run (s := k) (u ++ [x]) ([x] ++ v) (!x)
      (by simp [hk])]
  simp only [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp,
    Category.id_comp, ← F.map_comp, turn_back x (h₇ := ht) (h₈ := hs), h]

/-- The cup of the dual strand. -/
theorem map_cupOf_front (x : Bool) (hs : s = a ++ [] ++ b) (ht : t = a ++ [x, !x] ++ b)
    (hr : r = a ++ ([!x] ++ [x]) ++ b) (hr' : r = a ++ [!x, !!x] ++ b) :
    F.map (put (cupOf x) a b hs ht) ≫ F.map (put (front [x] [!x]) a b ht hr) =
      (((p ^ 8)⁻¹ : Rˣ) : R) • F.map (put (cupOf (!x)) a b hs hr') := by
  have hx : t = a ++ [x] ++ ([!x] ++ b) := by simp [ht]
  rw [← put_cupOf_front x hs ht hx hr hr', F.map_comp, F.map_comp, F.kink x hx, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, smul_smul, Units.inv_mul, one_smul]

/-- The cap of the dual strand. -/
theorem map_front_capOf (x : Bool) (hs : s = a ++ [x, !x] ++ b)
    (ht : t = a ++ ([!x] ++ [x]) ++ b) (ht' : t = a ++ [!x, !!x] ++ b) (hr : r = a ++ [] ++ b) :
    F.map (put (front [x] [!x]) a b hs ht) ≫ F.map (put (capOf (!x)) a b ht' hr) =
      (((p ^ 8)⁻¹ : Rˣ) : R) • F.map (put (capOf x) a b hs hr) := by
  have hx : s = a ++ [x] ++ ([!x] ++ b) := by simp [hs]
  rw [← put_front_capOf x hs hx ht ht' hr, F.map_comp, F.map_comp, F.kink x hx, Linear.smul_comp,
    Category.id_comp, smul_smul, Units.inv_mul, one_smul]

/-- A bigon is a turned pair of a join and a fork. -/
theorem bigon_iso (x : Bool) : Iso [!x] (fork 0 x ++ join 0 x)
    ((1, .cup (!x)) :: (join 0 (!x) ++ fork 0 (!x) ++ [(1, .cap (!x))])) := by
  cases x
  · exact ((cup_join_right true).symm.append_right (join 0 false)).trans
      (Iso.append_left (p := (1, .cup true) :: join 0 true) rfl (fork_cap_right true).symm)
  · exact ((cup_join_right false).symm.append_right (join 0 true)).trans
      (Iso.append_left (p := (1, .cup false) :: join 0 false) rfl (fork_cap_right false).symm)

/-- **A bigon** is a multiple of a strand. -/
theorem bigon_run (u v : List Bool) (x : Bool) (hs : s = u ++ [!x] ++ v) :
    F.run (fork u.length x ++ join u.length x) s s =
      (-(((p ^ 3 : Rˣ) : R) + (((p ^ 3)⁻¹ : Rˣ) : R))) • 𝟙 (F.obj s) := by
  obtain ⟨k, hk⟩ : ∃ k, k = u ++ [!x, !x, x] ++ v := ⟨_, rfl⟩
  have e₁ : exec s [((u ++ [!x]).length, .cup (!x))] = some k := by
    rw [exec_cons, show s = u ++ [!x] ++ (Kind.cup (!x)).dom ++ v by simp [hs, Kind.dom],
      act_append]
    simp [hk, Kind.cod]
  have e₂ : exec k (join u.length (!x) ++ fork u.length (!x)) = some k := by
    have h : exec [!x, !x] (join 0 (!x) ++ fork 0 (!x)) = some [!x, !x] := by cases x <;> rfl
    have h' := exec_shift h u ([x] ++ v)
    rw [show u ++ [!x, !x] ++ ([x] ++ v) = k by simp [hk]] at h'
    simpa [shift, join, fork] using h'
  have e₃ : exec s (fork u.length x ++ join u.length x) = some s := by
    have h : exec [!x] (fork 0 x ++ join 0 x) = some [!x] := by cases x <;> rfl
    have h' := exec_shift h u v
    rw [← hs] at h'
    simpa [shift, join, fork] using h'
  have h := (bigon_iso x).shift u v
  rw [← hs, show shift u.length (fork 0 x ++ join 0 x) = fork u.length x ++ join u.length x by
    simp [shift, join, fork]] at h
  rw [F.iso_run h e₃, show shift u.length ((1, Kind.cup (!x)) :: (join 0 (!x) ++ fork 0 (!x) ++
    [(1, Kind.cap (!x))])) = [((u ++ [!x]).length, .cup (!x))] ++ ((join u.length (!x) ++
      fork u.length (!x)) ++ [((u ++ [!x]).length, .cap (!x))]) by
        simp [shift, join, fork], F.append_run e₁, F.append_run e₂, Category.assoc,
    F.joinFork_run (s := k) u ([!!x] ++ v) (!x) (by simp [hk]),
    F.cap_run (!x) (u ++ [!x]) v (s := s) (t := k) (by simp [hs]) (by simp [hk]),
    F.cup_run (!x) (u ++ [!x]) v (s := k) (t := s) (by simp [hk]) (by simp [hs])]
  have h₁ : F.map (put (cupOf (!x)) (u ++ [!x]) v (by simp [hs]) (by simp [hk] : k = _)) ≫
      F.map (put (capOf (!x)) (u ++ [!x]) v (by simp [hk]) (by simp [hs] : s = _)) =
        (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • 𝟙 (F.obj s) := by
    rw [← F.map_comp, put_comp, F.circle]
  have h₂ : F.map (put (cupOf (!x)) (u ++ [!x]) v (by simp [hs]) (by simp [hk] : k = _)) ≫
      F.map (put (front [!x] [!x]) u ([!!x] ++ v) (by simp [hk]) (by simp [hk] : k = _)) ≫
        F.map (put (capOf (!x)) (u ++ [!x]) v (by simp [hk]) (by simp [hs] : s = _)) =
          ((p ^ 8 : Rˣ) : R) • 𝟙 (F.obj s) := by
    rw [← F.map_comp, ← F.map_comp, put_front_closed (!x) hs, F.kink]
  have h₃ : ((p ^ 3 : Rˣ) : R) * (p ^ 6 : Rˣ) = (p ^ 9 : Rˣ) := by rw [← Units.val_mul, ← pow_add]
  have h₄ : ((p ^ 3 : Rˣ) : R) * ((p ^ 6)⁻¹ : Rˣ) = ((p ^ 3)⁻¹ : Rˣ) := by
    rw [← Units.val_mul]
    congr 1
    group
  have h₅ : ((p ^ 3 : Rˣ) : R) * ((p ^ 2)⁻¹ : Rˣ) * (p ^ 8 : Rˣ) = (p ^ 9 : Rˣ) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  rw [Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp, Preadditive.comp_add,
    Category.id_comp, Linear.smul_comp, Linear.comp_smul, h₁, h₂, smul_smul, ← add_smul, smul_smul]
  congr 1
  linear_combination h₅ - h₃ - h₄

/-- **A square** is the sum of two pairs of strands. -/
theorem square_run (u v : List Bool) (x : Bool) (hs : s = u ++ [!x, x] ++ v)
    (hs' : s = u ++ [!x, !!x] ++ v) (hm : m = u ++ [] ++ v) :
    F.run (hPiece u.length x ++ hPiece u.length (!x)) s s =
      𝟙 (F.obj s) +
        F.map (put (capOf (!x)) u v hs' hm) ≫ F.map (put (cupOf (!x)) u v hm hs') := by
  obtain ⟨t, ht⟩ : ∃ t, t = u ++ [x, !x] ++ v := ⟨_, rfl⟩
  have e₁ : exec s (hPiece u.length x) = some t := by
    have h : exec [!x, x] (hPiece 0 x) = some [x, !x] := by cases x <;> rfl
    have h' := exec_shift h u v
    rwa [shift_hPiece, ← hs, ← ht] at h'
  have h₁ := F.hPiece_run (s := t) (t := s) u v (!x) (by simp [ht]) hs' hm (by simp [ht])
  rw [put_apply cupOf (Bool.not_not x), put_apply (fun y => back [y] [!x]) (Bool.not_not x)] at h₁
  have h₂ := F.hPiece_front_run u v x hs ht hm hs'
  have h₃ : F.map (put (cupOf x) u v hm ht) ≫ F.map (put (capOf x) u v ht hm) =
      (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • 𝟙 (F.obj m) := by
    rw [← F.map_comp, put_comp, F.circle]
  have h₄ := F.map_cupOf_front x hm ht hs hs'
  have h₅ : F.map (put (back [x] [!x]) u v hs ht) ≫ F.map (put (front [x] [!x]) u v ht hs) =
      𝟙 (F.obj s) := by
    rw [← F.map_comp, put_back_front, eqToHom_refl, F.map_id]
  have h₆ : F.map (put (back [x] [!x]) u v hs ht) ≫ F.map (put (capOf x) u v ht hm) =
      ((p ^ 8 : Rˣ) : R) • F.map (put (capOf (!x)) u v hs' hm) := by
    have h := congrArg (F.map (put (back [x] [!x]) u v hs ht) ≫ ·)
      (F.map_front_capOf x ht hs hs' hm)
    simp only [← Category.assoc, h₅, Category.id_comp, Linear.comp_smul] at h
    rw [h, smul_smul, Units.mul_inv, one_smul]
  have e₂ := congrArg (· ≫ F.map (put (cupOf (!x)) u v hm hs')) h₃
  have e₃ := congrArg (· ≫ F.map (put (cupOf (!x)) u v hm hs')) h₆
  simp only [Linear.smul_comp, Category.id_comp, Category.assoc] at e₂ e₃
  have k₁ : (p ^ 3 * (p ^ 3)⁻¹ : Rˣ) = 1 := by group
  have k₂ : ((p ^ 2)⁻¹ * p ^ 8 : Rˣ) = p ^ 6 := by group
  have k₃ : (p ^ 2 * (p ^ 8)⁻¹ : Rˣ) = (p ^ 6)⁻¹ := by group
  have k₄ : (p ^ 2 * (p ^ 2)⁻¹ : Rˣ) = 1 := by group
  rw [F.append_run e₁, h₁, h₂, Linear.smul_comp, Linear.comp_smul, smul_smul, neg_mul_neg,
    ← Units.val_mul, k₁, Units.val_one, one_smul]
  simp only [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, e₂, e₃, h₄, h₅, smul_add, smul_smul, neg_mul, mul_neg, neg_neg,
    ← Units.val_mul, k₂, k₃, k₄, Units.val_one, one_smul]
  module

/-- **Bigons and squares** are combinations of webs with fewer vertices. -/
theorem bad_run (u v : List Bool) {d : List Bool} {B : List Layer} (h : Bad d B)
    (hs : s = u ++ d ++ v) :
    F.run (shift u.length B) s s ∈ Submodule.span R
      ((fun l => F.run l s s) '' {l | exec s l = some s ∧ vertices l < vertices B}) := by
  cases h with
  | bigon x =>
    rw [shift_append, shift_fork, shift_join, Nat.add_zero, F.bigon_run u v x hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], ⟨rfl, (by decide : 0 < 2)⟩,
      F.nil_run s⟩)
  | square x =>
    have hs' : s = u ++ [!x, !!x] ++ v := by simp [hs]
    have e₁ : exec s [(u.length, .cap (!x))] = some (u ++ [] ++ v) := by
      rw [exec_cons, show s = u ++ (Kind.cap (!x)).dom ++ v from hs', act_append]
      rfl
    have e₂ : exec (u ++ [] ++ v) [(u.length, .cup (!x))] = some s := by
      rw [exec_cons, show u ++ [] ++ v = u ++ (Kind.cup (!x)).dom ++ v from rfl, act_append]
      exact congrArg some hs'.symm
    rw [shift_append, shift_hPiece, shift_hPiece, Nat.add_zero, F.square_run u v x hs hs' rfl]
    refine add_mem (Submodule.subset_span ⟨[], ⟨rfl, (by decide : 0 < 4)⟩, F.nil_run s⟩)
      (Submodule.subset_span ⟨[(u.length, .cap (!x))] ++ [(u.length, .cup (!x))], ⟨?_, ?_⟩, ?_⟩)
    · rw [exec_append, e₁, Option.bind_some, e₂]
    · exact (by decide : 0 < 4)
    · exact (F.append_run e₁).trans (congrArg₂ (· ≫ ·) (F.cup_run (!x) u v hs' rfl)
        (F.cap_run (!x) u v rfl hs'))

end WebFunctor

end FurtherTheorems.SLnInjective
