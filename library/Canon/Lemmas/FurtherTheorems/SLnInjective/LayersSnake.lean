/-
Three nested cups and three nested caps; a new vertex from a vertex that takes strands.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersMoves

/-!
# The snake of three strands

## Main results

* `FurtherTheorems.SLnInjective.threeCups_comp_threeCaps`: three bent strands are straightened.
* `FurtherTheorems.SLnInjective.WebFunctor.threeCups_comp_absorb`: a new vertex is a vertex that takes
  the turned ends of three new strands.
-/

open CategoryTheory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {m s t : List Bool}

/-- Three nested cups beside three strands. -/
theorem put_threeCups (x : Bool) :
    put (threeCups x) [] [x, x, x] rfl (rfl : [x, x, x, !x, !x, !x, x, x, x] = _) =
      put (cupOf x) [] [x, x, x] rfl (rfl : [x, !x, x, x, x] = _) ≫
        put (cupOf x) [x] [!x, x, x, x] rfl (rfl : [x, x, !x, !x, x, x, x] = _) ≫
          put (cupOf x) [x, x] [!x, !x, x, x, x] rfl rfl := by
  refine (put_comp' (cupOf x) (put (cupOf x) [x] [!x] rfl rfl ≫
    put (cupOf x) [x, x] [!x, !x] rfl rfl) [] [x, x, x] rfl rfl).trans ?_
  refine congrArg (put (cupOf x) [] [x, x, x] _ _ ≫ ·) ?_
  refine (put_comp' (put (cupOf x) [x] [!x] rfl rfl)
    (put (cupOf x) [x, x] [!x, !x] rfl rfl) [] [x, x, x] rfl rfl).trans ?_
  exact congrArg₂ (· ≫ ·) (put_put ..) (put_put ..)

/-- Three nested caps beside three strands. -/
theorem put_threeCaps (x : Bool) :
    put (threeCaps (!x)) [x, x, x] [] (by simp : [x, x, x, !x, !x, !x, x, x, x] = _) rfl =
      put (capOf (!x)) [x, x, x, !x, !x] [x, x] (by simp)
        (by simp : [x, x, x, !x, !x, x, x] = _) ≫
        put (capOf (!x)) [x, x, x, !x] [x] (by simp) (by simp : [x, x, x, !x, x] = _) ≫
          put (capOf (!x)) [x, x, x] [] (by simp) (by simp) := by
  have h₀ := put_nil_nil (capOf (!x)) rfl rfl
  have h₁ : threeCaps (!x) = put (capOf (!x)) [!x, !x] [!!x, !!x] rfl rfl ≫
      put (capOf (!x)) [!x] [!!x] rfl rfl ≫ put (capOf (!x)) [] [] rfl rfl :=
    congrArg (fun f => put (capOf (!x)) [!x, !x] [!!x, !!x] rfl rfl ≫
      put (capOf (!x)) [!x] [!!x] rfl rfl ≫ f) h₀.symm
  rw [h₁, put_comp', put_comp', put_put, put_put, put_put]
  cases x <;> rfl

/-- Three nested cups followed by three nested caps are three vertical strands. -/
theorem threeCups_comp_threeCaps (x : Bool) :
    put (threeCups x) [] [x, x, x] rfl (rfl : [x, x, x, !x, !x, !x, x, x, x] = _) ≫
      put (threeCaps (!x)) [x, x, x] [] (by simp) rfl = 𝟙 (FT.of [x, x, x]) := by
  rw [put_threeCups, put_threeCaps]
  have e₁ : put (cupOf x) [x, x] [!x, !x, x, x, x] rfl (rfl : [x, x, x, !x, !x, !x, x, x, x] = _) ≫
      put (capOf (!x)) [x, x, x, !x, !x] [x, x] (by simp) (by simp : [x, x, x, !x, !x, x, x] = _) =
      put (capOf (!x)) [x, x, !x] [x, x] (by simp) (by simp : [x, x, !x, x, x] = _) ≫
        put (cupOf x) [x, x] [!x, x, x] rfl rfl :=
    put_comm (cupOf x) (capOf (!x)) [!x] (by simp) rfl rfl rfl
  have e₂ : put (cupOf x) [x] [!x, x, x, x] rfl (rfl : [x, x, !x, !x, x, x, x] = _) ≫
      put (capOf (!x)) [x, x, !x] [x, x] (by simp) (by simp : [x, x, !x, x, x] = _) =
      put (capOf (!x)) [x] [x, x] (by simp) (by simp : [x, x, x] = _) ≫
        put (cupOf x) [x] [x, x] rfl rfl :=
    put_comm (cupOf x) (capOf (!x)) [] (by simp) rfl rfl rfl
  have e₃ : put (cupOf x) [] [x, x, x] rfl (rfl : [x, !x, x, x, x] = _) ≫
      put (capOf (!x)) [x] [x, x] (by simp) (by simp : [x, x, x] = _) = 𝟙 _ :=
    put_cupOf_capOf x rfl rfl
  have e₄ : put (cupOf x) [x, x] [!x, x, x] rfl (rfl : [x, x, x, !x, !x, x, x] = _) ≫
      put (capOf (!x)) [x, x, x, !x] [x] (by simp) (by simp : [x, x, x, !x, x] = _) =
      put (capOf (!x)) [x, x] [x] (by simp) (by simp : [x, x, x] = _) ≫
        put (cupOf x) [x, x] [x] rfl rfl :=
    put_comm (cupOf x) (capOf (!x)) [] (by simp) rfl rfl rfl
  have e₅ : put (cupOf x) [x] [x, x] rfl (rfl : [x, x, !x, x, x] = _) ≫
      put (capOf (!x)) [x, x] [x] (by simp) (by simp : [x, x, x] = _) = 𝟙 _ :=
    put_cupOf_capOf x rfl rfl
  have e₆ : put (cupOf x) [x, x] [x] rfl (rfl : [x, x, x, !x, x] = _) ≫
      put (capOf (!x)) [x, x, x] [] (by simp) (by simp : [x, x, x] = _) = 𝟙 _ :=
    put_cupOf_capOf x rfl rfl
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, reassoc_of% e₄, reassoc_of% e₅, e₆]
  rfl

/-- **The snake of three strands.** A new vertex is a vertex that takes the turned ends of three new
strands. -/
theorem WebFunctor.threeCups_comp_absorb {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A]
    [Preadditive A] [Linear R A] (F : WebFunctor p A) (x : Bool) (h : t = s ++ [x, x, x])
    (h' : m = t ++ [!x, !x, !x]) :
    F.map (put (threeCups x) s [] (by simp) (by simp [h, h'])) ≫ F.absorb (!x) h' =
      F.create x h := by
  have e : F.absorb (!x) h' = F.create x (rfl : m ++ [x, x, x] = _) ≫
      F.map (put (threeCaps (!x)) t [] (by simp [h']) (by simp)) := by
    cases x <;> rfl
  have k := congrArg (fun f => put f s [] (s := t) (t := t) (by simp [h]) (by simp [h]))
    (threeCups_comp_threeCaps x)
  rw [put_comp', put_put, put_put] at k
  rw [e, ← Category.assoc, F.create_natural x h rfl, Category.assoc, ← F.map_comp, put_put]
  refine (congrArg (F.create x h ≫ F.map ·) (Eq.trans ?_ (k.trans (put_id ..)))).trans ?_
  · exact comp_eq_comp _ _ _ _ (by simp [h, h']) (heq_put_put _ _ _ _ _ (by simp) (by simp))
      (heq_put_put _ _ _ _ _ h (by simp))
  · rw [eqToHom_refl, F.map_id, Category.comp_id]

end FurtherTheorems.SLnInjective
