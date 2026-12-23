/-
Crossings that are turned or closed by cups and caps.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersCaps
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersKinks

/-!
# Crossings next to cups and caps

## Main results

* `FurtherTheorems.SLnInjective.turn_front`, `FurtherTheorems.SLnInjective.turn_back`: turned crossings.
* `FurtherTheorems.SLnInjective.put_front_closed`: a crossing that is closed on its right.
* `FurtherTheorems.SLnInjective.put_cupOf_front`, `FurtherTheorems.SLnInjective.put_front_capOf`: the cup
  and the cap of dual strands.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a a' a₁ b b' b₁ d e m r s t v : List Bool}

/-- A crossing turned by a cup and a cap is a crossing with the dual strand. -/
theorem turn_front (x : Bool) {h₁ : s = a ++ [x, !x] ++ [] ++ b}
    {h₂ : m = a ++ [x, !x] ++ [!x, !!x] ++ b} {h₃ : m = a ++ [x] ++ ([!x] ++ [!x]) ++ ([x] ++ b)}
    {h₄ : t = a ++ [x] ++ ([!x] ++ [!x]) ++ ([x] ++ b)} {h₅ : t = a ++ [x, !x] ++ ([!x, x] ++ b)}
    {h₆ : r = a ++ [] ++ ([!x, x] ++ b)} {h₇ : s = a ++ ([x] ++ [!x]) ++ b}
    {h₈ : r = a ++ ([!x] ++ [x]) ++ b} :
    put (cupOf (!x)) (a ++ [x, !x]) b h₁ h₂ ≫ put (front [!x] [!x]) (a ++ [x]) ([x] ++ b) h₃ h₄ ≫
      put (capOf x) a ([!x, x] ++ b) h₅ h₆ = put (back [!x] [x]) a b h₇ h₈ := by
  obtain ⟨k, hk⟩ : ∃ k, k = a ++ ([!x] ++ [x]) ++ ([!x] ++ ([x] ++ b)) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = a ++ [!x, x] ++ b := ⟨_, rfl⟩
  have e₁ : put (front [!x] [!x]) (a ++ [x]) ([x] ++ b) h₃ h₄ ≫
      put (capOf x) a ([!x, x] ++ b) h₅ h₆ =
      put (back [!x] [x]) a ([!x, x] ++ b) (by simp [h₃]) (by simp [hk] : k = _) ≫
        put (capOf x) (a ++ [!x]) ([x] ++ b) (by simp [hk]) (by simp [h₆]) := by
    subst hk
    exact put_cap_front (c := [x]) (d := [!x]) (capOf x) [!x] h₃ h₄ h₅ h₆ rfl rfl
  have e₂ : put (back [!x] [x]) a b h₇ (by simp [hl] : l = _) ≫
        put (cupOf (!x)) (a ++ [!x, x]) b (by simp [hl]) (by simp [hk] : k = _) =
      put (cupOf (!x)) (a ++ [x, !x]) b h₁ h₂ ≫
        put (back [!x] [x]) a ([!x, x] ++ b) (by simp [h₃]) (by simp [hk]) :=
    put_comm _ _ [] (by simp) (by simp) (by simp) (by simp)
  have e₃ : put (cupOf (!x)) (a ++ [!x, x]) b (by simp [hl]) (by simp [hk] : k = _) ≫
      put (capOf x) (a ++ [!x]) ([x] ++ b) (by simp [hk]) (by simp [h₆]) =
        eqToHom (congrArg FT.of (show l = r by simp [hl, h₆])) :=
    put_cupOf_capOf' x (by simp) (by simp)
  obtain rfl : l = r := by simp [hl, h₆]
  rw [e₁, ← Category.assoc, ← e₂, Category.assoc, e₃, eqToHom_refl, Category.comp_id]

/-- A crossing of the other sign turned by a cup and a cap. -/
theorem turn_back (x : Bool) {h₁ : s = a ++ [x, !x] ++ [] ++ b}
    {h₂ : m = a ++ [x, !x] ++ [!x, !!x] ++ b} {h₃ : m = a ++ [x] ++ ([!x] ++ [!x]) ++ ([x] ++ b)}
    {h₄ : t = a ++ [x] ++ ([!x] ++ [!x]) ++ ([x] ++ b)} {h₅ : t = a ++ [x, !x] ++ ([!x, x] ++ b)}
    {h₆ : r = a ++ [] ++ ([!x, x] ++ b)} {h₇ : s = a ++ ([x] ++ [!x]) ++ b}
    {h₈ : r = a ++ ([!x] ++ [x]) ++ b} :
    put (cupOf (!x)) (a ++ [x, !x]) b h₁ h₂ ≫ put (back [!x] [!x]) (a ++ [x]) ([x] ++ b) h₃ h₄ ≫
      put (capOf x) a ([!x, x] ++ b) h₅ h₆ = put (front [x] [!x]) a b h₇ h₈ := by
  obtain ⟨k, hk⟩ : ∃ k, k = a ++ [!x, x, !x, x] ++ b := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = a ++ [!x, x] ++ b := ⟨_, rfl⟩
  have e₁ : put (front [x] [!x]) a ([!x, x] ++ b) (by simp [h₃]) (by simp [hk] : k = _) ≫
        put (capOf x) (a ++ [!x]) ([x] ++ b) (by simp [hk]) (by simp [h₆]) =
      put (back [!x] [!x]) (a ++ [x]) ([x] ++ b) h₃ h₄ ≫
        put (capOf x) a ([!x, x] ++ b) h₅ h₆ := by
    subst h₄
    exact put_front_cap (c := [x]) (d := [!x]) (capOf x) [!x] _ _ _ _ rfl rfl
  have e₂ : put (front [x] [!x]) a b h₇ (by simp [hl] : l = _) ≫
        put (cupOf (!x)) (a ++ [!x, x]) b (by simp [hl]) (by simp [hk] : k = _) =
      put (cupOf (!x)) (a ++ [x, !x]) b h₁ h₂ ≫
        put (front [x] [!x]) a ([!x, x] ++ b) (by simp [h₃]) (by simp [hk]) :=
    put_comm _ _ [] (by simp) (by simp) (by simp) (by simp)
  have e₃ : put (cupOf (!x)) (a ++ [!x, x]) b (by simp [hl]) (by simp [hk] : k = _) ≫
      put (capOf x) (a ++ [!x]) ([x] ++ b) (by simp [hk]) (by simp [h₆]) =
        eqToHom (congrArg FT.of (show l = r by simp [hl, h₆])) :=
    put_cupOf_capOf' x (by simp) (by simp)
  obtain rfl : l = r := by simp [hl, h₆]
  rw [← e₁, ← Category.assoc, ← e₂, Category.assoc, e₃, eqToHom_refl, Category.comp_id]

/-- A tangle that depends on a direction, between strands. -/
theorem put_apply {c d : Bool → List Bool} (f : ∀ y, FT.of (c y) ⟶ FT.of (d y)) {x y : Bool}
    (h : y = x) (hs : s = a ++ c y ++ b) (ht : t = a ++ d y ++ b) :
    put (f y) a b hs ht = put (f x) a b (by rw [hs, h]) (by rw [ht, h]) := by
  subst h
  rfl

/-- A crossing that is closed on its right is a kink. -/
theorem put_front_closed (x : Bool) (hs : s = a ++ [x] ++ b) (h₁ : s = a ++ [x] ++ [] ++ b)
    (h₂ : t = a ++ [x] ++ [x, !x] ++ b) (h₃ : t = a ++ ([x] ++ [x]) ++ ([!x] ++ b)) :
    put (cupOf x) (a ++ [x]) b h₁ h₂ ≫ put (front [x] [x]) a ([!x] ++ b) h₃ h₃ ≫
      put (capOf x) (a ++ [x]) b h₂ h₁ = put (curl x) a b hs hs := by
  obtain rfl : t = a ++ [x, x, !x] ++ b := by simp [h₂]
  rw [← rightPartialTrace_eq_curl, rightPartialTrace_front, put_comp', put_comp', put_put, put_put,
    put_put, put_congr (a := a ++ []) (front [x] [x]) (a' := a) _ _ (by simp) rfl]
  rfl

/-- A cup with a crossing and a kink between strands. -/
theorem put_cupOf_front (x : Bool) (hs : s = a ++ [] ++ b) (ht : t = a ++ [x, !x] ++ b)
    (hx : t = a ++ [x] ++ ([!x] ++ b)) (hr : r = a ++ ([!x] ++ [x]) ++ b)
    (hr' : r = a ++ [!x, !!x] ++ b) :
    put (cupOf x) a b hs ht ≫ put (curl x) a ([!x] ++ b) hx hx ≫
      put (front [x] [!x]) a b ht hr = put (cupOf (!x)) a b hs hr' := by
  have h := congrArg (fun f => put f a b hs hr) (cupOf_comp_front x (by simp))
  obtain rfl : t = a ++ [x, !x] ++ b := ht
  rw [put_comp', put_comp', put_put, put_put] at h
  rw [put_congr (a := a ++ []) (curl x) (a' := a) _ _ (by simp) rfl,
    put_congr (a := a ++ []) (b := [] ++ b) (cupOf (!x)) (a' := a) _ _ (by simp) rfl] at h
  exact h

/-- A cap with a crossing and a kink between strands. -/
theorem put_front_capOf (x : Bool) (hs : s = a ++ [x, !x] ++ b) 
    (hx : s = a ++ [x] ++ ([!x] ++ b)) (ht : t = a ++ ([!x] ++ [x]) ++ b)
    (ht' : t = a ++ [!x, !!x] ++ b) (hr : r = a ++ [] ++ b) :
    put (curl x) a ([!x] ++ b) hx hx ≫ put (front [x] [!x]) a b hs ht ≫
      put (capOf (!x)) a b ht' hr = put (capOf x) a b hs hr := by
  have h := congrArg (fun f => put f a b hs hr) (front_comp_capOf x (by simp))
  obtain rfl : t = a ++ ([!x] ++ [x]) ++ b := ht
  obtain rfl : s = a ++ [x, !x] ++ b := hs
  rw [put_comp', put_comp', put_put, put_put] at h
  rw [put_congr (a := a ++ []) (curl x) (a' := a) _ _ (by simp) rfl,
    put_congr (a := a ++ []) (b := [] ++ b) (capOf (!x)) (a' := a) _ _ (by simp) rfl] at h
  exact h

end FurtherTheorems.SLnInjective
