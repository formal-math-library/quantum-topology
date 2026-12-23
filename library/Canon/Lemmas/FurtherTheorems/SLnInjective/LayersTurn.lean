/-
A vertex in a linear category with framed tangles and vertices may be turned.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersCaps

/-!
# Turning a vertex

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.lay_turn`: the last strand of a vertex
  may come from the left.
-/

open CategoryTheory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {r s t e : List Bool}

/-- Three strands pass in front of the last of them, which is closed on its left: two crossings and
a closed crossing. -/
theorem put_front_turn {x y z : Bool} (h : z = x) (k : FT.of [] ⟶ FT.of [y, z])
    (l : FT.of [y, z] ⟶ FT.of []) :
    put k [] [x, x, x] (rfl : [x, x, x] = _) (by simp [h] : [y, x, x, x, x] = _) ≫
      put (front [x, x, x] [x]) [y] [] rfl (rfl : [y, x, x, x, x] = _) ≫
        put l [] [x, x, x] (by simp [h]) (rfl : [x, x, x] = _) =
      put (front [x] [x]) [x] [] rfl (rfl : [x, x, x] = _) ≫
        put (front [x] [x]) [] [x] rfl (rfl : [x, x, x] = _) ≫
          put (put k [] [x] rfl (by simp [h]) ≫
            put (front [x] [x]) [y] [] (rfl : [y, x, x] = _) (rfl : [y, x, x] = _) ≫
              put l [] [x] (by simp [h]) (rfl : [x] = _)) [] [x, x] rfl rfl := by
  subst h
  have e₁ := put_append_front [z] [z, z] [z] [y] [] (u := [z, z, z]) rfl
    (rfl : [y, z, z, z, z] = _) (rfl : [y, z, z, z, z] = _)
  have e₂ := put_append_front [z] [z] [z] [y, z] [] (u := [z, z]) rfl
    (rfl : [y, z, z, z, z] = _) (rfl : [y, z, z, z, z] = _)
  have e₃ := put_swap k (front [z] [z]) (a := []) (b := [z, z, z]) (a' := [y, z, z]) (b' := [])
    (s := [z, z, z]) (t := [y, z, z, z, z]) (r := [y, z, z, z, z]) [z] rfl rfl rfl rfl rfl rfl
  have e₄ := put_swap k (front [z] [z]) (a := []) (b := [z, z, z]) (a' := [y, z]) (b' := [z])
    (s := [z, z, z]) (t := [y, z, z, z, z]) (r := [y, z, z, z, z]) [] rfl rfl rfl rfl rfl rfl
  have e₅ := e₁.trans (congrArg (· ≫ _) e₂)
  rw [e₅, put_comp', put_comp', put_put, put_put, put_put, Category.assoc, Category.assoc]
  refine ((reassoc_of% e₃) _).trans (congrArg (put (front [z] [z]) [z] [] rfl rfl ≫ ·) ?_)
  exact (reassoc_of% e₄) _

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- A vertex whose last strand comes from the left. -/
theorem vert_turn {y z : Bool} {u v : List Bool} {x : Bool} (h : z = x)
    (k : FT.of [] ⟶ FT.of [y, z]) (l : FT.of [y, z] ⟶ FT.of [])
    (hs : s = u ++ [x, x, x] ++ v) (hs' : s = u ++ [] ++ ([x, x, x] ++ v))
    (hr : r = u ++ [y, z] ++ ([x, x, x] ++ v)) (hr' : r = u ++ [y] ++ [x, x, x] ++ (x :: v))
    (he : e = u ++ [y] ++ (x :: v)) (he' : e = u ++ [y, z] ++ v) (ht : t = u ++ v)
    (ht' : t = u ++ [] ++ v) (hx : s = u ++ [x] ++ ([x, x] ++ v))
    (hk : F.map (put (put k [] [x] rfl (by simp [h]) ≫
      put (front [x] [x]) [y] [] (rfl : [y, x, x] = _) (rfl : [y, x, x] = _) ≫
        put l [] [x] (by simp [h]) (rfl : [x] = _)) u ([x, x] ++ v) hx hx) =
          ((p ^ 8 : Rˣ) : R) • 𝟙 (F.obj s)) :
    F.map (put k u ([x, x, x] ++ v) hs' hr) ≫ F.vert x (u ++ [y]) (x :: v) hr' he ≫
        F.map (put l u v he' ht') = F.vert x u v hs ht := by
  subst h hs
  obtain rfl : r = u ++ [y, z, z, z, z] ++ v := by simp [hr]
  have e₁ := (put_front_append [z, z, z] [z] v (u ++ [y]) [] (u := z :: v) rfl
    (s := u ++ [y, z, z, z, z] ++ v) (by simp)
    (rfl : u ++ [y] ++ (z :: v ++ [z, z, z]) ++ [] = _)).trans
      (put_mid (m := u ++ [y, z, z, z, z] ++ v) _ _ _ _ _ _ (by simp) (by simp))
  have e₂ := (put_swap l (front [z, z, z] v) (a := u) (b := [z, z, z] ++ v) (a' := u) (b' := [])
    (r := u ++ (v ++ [z, z, z]) ++ []) [] hr hs' (by simp) rfl (by simp) (by simp)).trans
      (put_mid (m := u ++ [y] ++ (z :: v ++ [z, z, z]) ++ []) _ _ _ _ _ _ (by simp) (by simp))
  have e₃ := F.absorb_natural z (put l u v he' ht') (s := u ++ [y] ++ (z :: v ++ [z, z, z]) ++ [])
    (u := u ++ (v ++ [z, z, z]) ++ []) (by simp [he]) (by simp [ht])
  rw [put_congr (a := u ++ [y, z] ++ []) _ (a' := u ++ [y] ++ [z]) (b' := []) _ _ (by simp) rfl,
    put_congr (a := u) (b := [] ++ (v ++ [z, z, z]) ++ []) l (a' := [] ++ u)
      (b' := v ++ [z, z, z]) _ _ rfl (by simp)] at e₂
  have e₀ := put_front_turn rfl k l
  generalize put k [] [z] _ _ ≫ put (front [z] [z]) [y] [] _ _ ≫ put l [] [z] _ _ = K at e₀ hk
  have e₄ := congrArg (fun f => F.map (put f u v rfl rfl)) e₀
  simp only [put_comp', put_put, F.map_comp] at e₄
  rw [put_congr (a := u ++ []) k (a' := u) (b' := [z, z, z] ++ v) _ _ (by simp) rfl,
    put_congr (a := u ++ []) l (a' := u) (b' := [z, z, z] ++ v) _ _ (by simp) rfl,
    put_congr (b := [] ++ v) _ (a' := u ++ [y]) (b' := v ++ []) _ _ rfl (by simp),
    put_congr (b := [] ++ v) _ (a' := u ++ [z]) (b' := v) _ _ rfl rfl,
    put_congr (b := [z] ++ v) _ (a' := u) (b' := [z] ++ v) _ _ (by simp) rfl,
    put_congr K (a' := u) (b' := [z, z] ++ v) _ _ (by simp) rfl, hk] at e₄
  rw [vert, Category.assoc, ← e₃, put_put, e₁, F.map_comp, Category.assoc, ← Category.assoc
    (F.map (put (front [z, z, z] v) _ _ _ _)), ← F.map_comp, ← e₂, F.map_comp, Category.assoc]
  refine Eq.trans ?_ ((congrArg (· ≫ F.vert z u v rfl ht) e₄).trans ?_)
  · simp only [vert, Category.assoc]
  · rw [Category.assoc, Category.assoc, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      F.crossing_left_vert, Linear.comp_smul, Linear.comp_smul, F.crossing_right_vert, smul_smul,
      smul_smul]
    have h : (p ^ 8 * (p ^ 4)⁻¹ * (p ^ 4)⁻¹ : Rˣ) = 1 := by group
    rw [mul_neg, mul_neg, neg_mul, neg_neg, ← Units.val_mul, ← Units.val_mul, h, Units.val_one,
      one_smul]

/-- **A vertex may be turned.**  The last of its three strands may come from the left. -/
theorem lay_turn (u v : List Bool) (x : Bool)
    (hs : s = u ++ [x, x, x] ++ v) (hr : r = u ++ [!x, !!x, x, x, x] ++ v)
    (he : e = u ++ [!x, !!x] ++ v) (ht : t = u ++ v) :
    F.lay (.cap (!x)) u ([x, x, x] ++ v) (by simpa [Kind.cod] using hs)
        (by simpa [Kind.dom] using hr) ≫
      F.lay (.vert x) (u ++ [!x]) (x :: v) (by simpa [Kind.cod] using hr)
          (by simpa [Kind.dom] using he) ≫
        F.lay (.cup (!x)) u v (by simpa [Kind.cod] using he) (by simpa [Kind.dom] using ht) =
      F.lay (.vert x) u v hs (by simpa [Kind.dom] using ht) :=
  F.vert_turn (r := r) (e := e) (Bool.not_not x) (FramedHom.cup (!x)) (FramedHom.cap' (!x)) hs
    (by simp [hs]) (by simp [hr]) (by simp [hr]) (by simp [he]) he ht (by simp [ht]) (by simp [hs])
    (F.kink x (by simp [hs]))

end WebFunctor

end FurtherTheorems.SLnInjective
