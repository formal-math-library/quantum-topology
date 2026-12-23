/-
Forks of layered A2 webs in a linear category with framed tangles and vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceFunctional
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersArcs
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersIso
import Canon.Lemmas.Skein.Spider.A2.Pieces

/-!
# Forks of layered webs

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.fork_run`: a fork is a new vertex at the right end of the
  word that passes in front of the other strands and has two of its strands capped.
-/

open CategoryTheory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a b m r s t u v : List Bool}

/-- Three nested caps are two nested caps and a third. -/
theorem threeCaps_eq (x : Bool) :
    threeCaps x = put (twoCaps x) [x] [!x] rfl rfl ≫ capOf x := by
  have h := put_comp' (put (capOf x) [x] [!x] (rfl : [x, x, !x, !x] = _) rfl) (capOf x) [x] [!x]
    (rfl : [x, x, x, !x, !x, !x] = _) (rfl : [x, !x] = _)
  rw [put_put] at h
  exact ((congrArg (· ≫ capOf x) h).trans (Category.assoc ..)).symm

/-- The outer of three nested caps is straightened by a cup. -/
theorem put_cupOf_threeCaps (x : Bool) (h₁ : s = a ++ [] ++ ([x, x, !x, !x, !x] ++ b))
    (h₂ : t = a ++ [!x, !!x] ++ ([x, x, !x, !x, !x] ++ b))
    (h₃ : t = a ++ [!x] ++ ([x, x, x] ++ [!x, !x, !x]) ++ b) (h₄ : r = a ++ [!x] ++ [] ++ b)
    (h₅ : s = a ++ [x, x, !x, !x] ++ ([!x] ++ b)) (h₆ : r = a ++ [] ++ ([!x] ++ b)) :
    put (cupOf (!x)) a ([x, x, !x, !x, !x] ++ b) h₁ h₂ ≫ put (threeCaps x) (a ++ [!x]) b h₃ h₄ =
      put (twoCaps x) a ([!x] ++ b) h₅ h₆ := by
  obtain ⟨k, hk⟩ : ∃ k, k = a ++ [!x, x, !x] ++ b := ⟨_, rfl⟩
  have e₁ : put (cupOf (!x)) a ([x, x, !x, !x, !x] ++ b) h₁ h₂ ≫
      put (twoCaps x) (a ++ [!x, x]) ([!x] ++ b) (by simp [h₃]) (by simp [hk] : k = _) =
        put (twoCaps x) a ([!x] ++ b) h₅ h₆ ≫
          put (cupOf (!x)) a ([!x] ++ b) (by simp [h₆]) (by simp [hk] : k = _) :=
    put_comm _ _ [] (by simp) (by simp) (by simp) (by simp)
  have e₂ : put (cupOf (!x)) a ([!x] ++ b) (by simp [h₆]) (by simp [hk] : k = _) ≫
      put (capOf x) (a ++ [!x]) b (by simp [hk]) h₄ = 𝟙 (FT.of r) := by
    rw [← put_apply capOf (Bool.not_not x) (by simp [hk]) h₄]
    exact put_cupOf_capOf (!x) rfl rfl
  have e₃ : put (threeCaps x) (a ++ [!x]) b h₃ h₄ =
      put (twoCaps x) (a ++ [!x, x]) ([!x] ++ b) (by simp [h₃]) (by simp [hk] : k = _) ≫
        put (capOf x) (a ++ [!x]) b (by simp [hk]) h₄ := by
    rw [threeCaps_eq, put_comp', put_put]
    exact comp_eq_comp _ _ _ _ (by simp [hk]) (heq_put_put _ _ _ _ _ (by simp) (by simp))
      (heq_put_put _ _ _ _ _ rfl rfl)
  rw [e₃, ← Category.assoc, e₁, Category.assoc, e₂, Category.comp_id]

/-- Three strands, one of them bent by a cup, pass in front of others and are capped. -/
theorem put_cup_front_threeCaps (x : Bool) {k n : List Bool}
    (h₁ : s = u ++ [] ++ ([x, x] ++ v ++ [!x, !x, !x]))
    (h₂ : k = u ++ [!x, !!x] ++ ([x, x] ++ v ++ [!x, !x, !x]))
    (h₃ : k = u ++ [!x] ++ ([x, x, x] ++ v) ++ [!x, !x, !x])
    (h₄ : n = u ++ [!x] ++ (v ++ [x, x, x]) ++ [!x, !x, !x])
    (h₅ : n = u ++ [!x] ++ v ++ ([x, x, x] ++ [!x, !x, !x]) ++ [])
    (h₆ : t = u ++ [!x] ++ v ++ [] ++ [])
    (h₇ : s = u ++ [x, x] ++ (v ++ [!x, !x, !x]) ++ [])
    (h₈ : m = u ++ [x, x] ++ ([!x, !x, !x] ++ v) ++ [])
    (h₉ : m = u ++ [x, x, !x, !x] ++ ([!x] ++ v)) (h : t = u ++ [] ++ ([!x] ++ v)) :
    put (cupOf (!x)) u ([x, x] ++ v ++ [!x, !x, !x]) h₁ h₂ ≫
        put (front [x, x, x] v) (u ++ [!x]) [!x, !x, !x] h₃ h₄ ≫
          put (threeCaps x) (u ++ [!x] ++ v) [] h₅ h₆ =
      put (back [!x, !x, !x] v) (u ++ [x, x]) [] h₇ h₈ ≫ put (twoCaps x) u ([!x] ++ v) h₉ h := by
  obtain ⟨l, hl⟩ : ∃ l, l = u ++ [!x] ++ [x, x, x] ++ ([!x, !x, !x] ++ v) ++ [] := ⟨_, rfl⟩
  have e₁ : put (front [x, x, x] v) (u ++ [!x]) [!x, !x, !x] h₃ h₄ ≫
      put (threeCaps x) (u ++ [!x] ++ v) [] h₅ h₆ =
        put (back [!x, !x, !x] v) (u ++ [!x] ++ [x, x, x]) [] (by simp [h₃]) hl ≫
          put (threeCaps x) (u ++ [!x]) v (by simp [hl]) (by simp [h₆]) := by
    subst hl
    refine (put_front_cap (threeCaps x) v h₃ h₄ h₅ h₆ rfl rfl).trans ?_
    exact congrArg (_ ≫ ·) (put_congr _ _ _ rfl (by simp))
  have e₂ : put (cupOf (!x)) u ([x, x] ++ v ++ [!x, !x, !x]) h₁ h₂ ≫
      put (back [!x, !x, !x] v) (u ++ [!x] ++ [x, x, x]) [] (by simp [h₃]) hl =
        put (back [!x, !x, !x] v) (u ++ [x, x]) [] h₇ h₈ ≫
          put (cupOf (!x)) u ([x, x, !x, !x, !x] ++ v) (by simp [h₈]) (by simp [hl]) :=
    put_comm _ _ [x, x] (by simp) (by simp) (by simp) (by simp)
  rw [e₁, ← Category.assoc, e₂, Category.assoc, put_cupOf_threeCaps]

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- **A fork** is a new vertex with two of its strands capped. -/
theorem fork_run (u v : List Bool) (x : Bool) (hs : s = u ++ [x, x] ++ v)
    (ht : t = u ++ [!x] ++ v) (h₁ : s ++ [!x, !x, !x] = u ++ [x, x] ++ (v ++ [!x, !x, !x]) ++ [])
    (h₂ : m = u ++ [x, x] ++ ([!x, !x, !x] ++ v) ++ [])
    (h₃ : m = u ++ [x, x, !x, !x] ++ ([!x] ++ v)) (h₄ : t = u ++ [] ++ ([!x] ++ v)) :
    F.run (fork u.length x) t s = F.create (!x) (rfl : s ++ [!x, !x, !x] = _) ≫
      F.map (put (back [!x, !x, !x] v) (u ++ [x, x]) [] h₁ h₂ ≫
        put (twoCaps x) u ([!x] ++ v) h₃ h₄) := by
  obtain ⟨k, hk⟩ : ∃ k, k = u ++ [!x, x, x, x] ++ v := ⟨_, rfl⟩
  have e₁ : exec t (fork u.length x) = some s := by rw [ht, hs, exec_fork]
  have e₂ := (fork_iso x).shift u v
  rw [shift_fork, ← ht, Nat.add_zero] at e₂
  have e₃ : F.run (shift u.length [(1, .vert x), (0, .cap (!x))]) t s =
      F.map (put (cupOf (!x)) u ([x, x] ++ v) (by simp [hs]) (by simp [hk] : k = _)) ≫
        F.vert x (u ++ [!x]) v (by simp [hk]) ht :=
    (F.cons_eq_run (.vert x) (a := u ++ [!x]) (b := v) (m := k) [(u.length + 0, .cap (!x))]
      (by simp) (by simp [hk, Kind.cod]) (by simp [ht, Kind.dom])).trans
        (congrArg (· ≫ _) (F.single_run (.cap (!x)) (a := u) (b := [x, x] ++ v) (by simp)
          (by simp [hs, Kind.cod]) (by simp [hk, Kind.dom])))
  rw [F.iso_run e₂ e₁, e₃, vert, absorb, ← Category.assoc, ← Category.assoc, ← F.map_comp,
    F.create_natural (!x) (rfl : s ++ [!x, !x, !x] = _) rfl, Category.assoc, ← F.map_comp]
  refine congrArg (fun f => F.create (!x) rfl ≫ F.map f) ?_
  subst ht
  rw [put_comp', put_put, put_put, Category.assoc]
  exact put_cup_front_threeCaps x _ _ _ _ _ _ _ _ _ _

end WebFunctor

end FurtherTheorems.SLnInjective
