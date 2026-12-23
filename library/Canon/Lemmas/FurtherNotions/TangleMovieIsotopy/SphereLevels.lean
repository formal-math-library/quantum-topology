/-
The levels of cobordisms in which circles are born and die beside a link.
-/
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.BirthAt

/-!
# The levels of caps beside a link

Circles are born beside a link and die again, between relabellings of the diagrams.  The cobordism
is a stack of many pieces, most of which are products.  Its level at a given time is the link with
the levels of caps at other times.  While a circle is born and dies, the time of its cap runs from
`0` to `1` and back.

## Main definitions and results

* `FurtherNotions.inTurn`: one function of the time after another.
* `FurtherNotions.sphereTime`: the time of the cap while a circle is born and dies.
* `FurtherNotions.HasLevels`: the levels of a cobordism are those of a family, at other times.
* `FurtherNotions.HasLevels.stack`: the levels of a stack.
* `FurtherNotions.HasTwoLevels`: the levels of a cobordism are a link and the levels of two caps.
* `FurtherNotions.isPiece_still`: an elementary cobordism between products is a piece of a movie.
-/

open Diagram Knot Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-! ### Times -/

/-- The function `f` followed by the function `g`, each in one half of the time. -/
def inTurn {ι : Type} (f g : ℝ → ι) (t : ℝ) : ι := if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)

theorem continuous_inTurn {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 1 = g 0) :
    Continuous (inTurn f g) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => ?_
  rw [show t = 1 / 2 from ht]
  norm_num
  exact h

theorem inTurn_const {ι : Type} (a : ι) : inTurn (fun _ => a) (fun _ => a) = fun _ => a :=
  funext fun _ => ite_self a

theorem inTurn_prodMk (f g f' g' : ℝ → ℝ) : inTurn (fun t => (f t, g t)) (fun t => (f' t, g' t)) =
    fun t => (inTurn f f' t, inTurn g g' t) :=
  funext fun t => by
    unfold inTurn
    split <;> rfl

/-- The time of the cap while a circle is born and dies, between relabellings. -/
def sphereTime : ℝ → ℝ :=
  inTurn (inTurn (inTurn (inTurn (inTurn (fun _ => 0) (inTurn (inTurn (fun _ => 0) id) fun _ => 1))
    fun _ => 1) fun _ => 1) (inTurn (inTurn (fun _ => 1) fun t => 1 - t) fun _ => 0)) fun _ => 0

theorem continuous_sphereTime : Continuous sphereTime := by
  have hb : Continuous (inTurn (inTurn (fun _ => 0) id) fun _ => 1) :=
    continuous_inTurn (continuous_inTurn continuous_const continuous_id rfl) continuous_const
      (by norm_num [inTurn])
  have hd : Continuous (inTurn (inTurn (fun _ => 1) fun t => 1 - t) fun _ => 0) :=
    continuous_inTurn (continuous_inTurn continuous_const (by fun_prop) (by norm_num))
      continuous_const (by norm_num [inTurn])
  refine continuous_inTurn (continuous_inTurn (continuous_inTurn (continuous_inTurn
    (continuous_inTurn continuous_const hb ?_) continuous_const ?_) continuous_const ?_) hd ?_)
    continuous_const ?_ <;> norm_num [inTurn]

theorem sphereTime_lt {t : ℝ} (ht : t ∉ Icc (11 / 256) (11 / 32)) : sphereTime t < 1 / 2 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  simp only [sphereTime, inTurn, id]
  rcases ht with ht | ht <;> split_ifs <;> linarith

theorem lt_sphereTime {t : ℝ} (ht : t ∈ Ioo (11 / 256) (11 / 32)) : 1 / 2 < sphereTime t := by
  obtain ⟨h1, h2⟩ := ht
  simp only [sphereTime, inTurn, id]
  split_ifs <;> linarith

/-! ### Levels -/

variable {n n₀ n₁ n₂ : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {c : EuclideanSpace ℝ (Fin 2)}

/-- At the time `t` the cobordism `S` shows the level `Ψ (f t)`. -/
def HasLevels {ι : Type} (Ψ : ι → Set (EuclideanSpace ℝ (Fin 3))) (S : LinkCobordism L₀ L₁)
    (f : ℝ → ι) : Prop :=
  ∀ x t, (x, t) ∈ S.carrier ↔ x ∈ Ψ (f t)

/-- The cobordism `S` between two products, in which nothing moves. -/
def still (S : LinkCobordism L₀ L₁) : LinkCobordism L₀ L₁ :=
  ((LinkCobordism.cylinder L₀).stack S).stack (LinkCobordism.cylinder L₁)

theorem isPiece_still {X Y : Σ P : PD, P.Orientation} {s : MovieStep X Y} {F : Frame X}
    {G : Frame Y} {E : LinkCobordism F.link G.link} (h : s.IsRealizedBy F G E) :
    s.IsPiece F G (still E) :=
  ⟨F, G, _, E, _, F.isPlanarIsotopy_cylinder, h, G.isPlanarIsotopy_cylinder, rfl⟩

section HasLevels

variable {ι : Type} {Ψ : ι → Set (EuclideanSpace ℝ (Fin 3))} {S : LinkCobordism L₀ L₁} {f g : ℝ → ι}

theorem HasLevels.stack {S' : LinkCobordism L₁ L₂} (h : HasLevels Ψ S f) (h' : HasLevels Ψ S' g) :
    HasLevels Ψ (S.stack S') (inTurn f g) := by
  intro x t
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier) ∨ (1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ S'.carrier) ↔ _
  unfold inTurn
  split_ifs with ht
  · rw [← h]
    refine ⟨?_, fun hx => .inl ⟨ht, hx⟩⟩
    rintro (⟨-, hx⟩ | ⟨ht', hx⟩)
    · exact hx
    · obtain rfl : t = 1 / 2 := le_antisymm ht ht'
      rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, S'.mem_carrier_zero] at hx
      rwa [show 2 * (1 / 2 : ℝ) = 1 by norm_num, S.mem_carrier_one]
  · rw [← h', or_iff_right fun h => ht h.1]
    exact and_iff_right (not_le.1 ht).le

theorem HasLevels.still (h : HasLevels Ψ S f) :
    HasLevels Ψ (still S) (inTurn (inTurn (fun _ => f 0) f) fun _ => f 1) :=
  ((HasLevels.stack (S := LinkCobordism.cylinder L₀) (f := fun _ => f 0)
    (fun x _ => (S.mem_carrier_zero x).symm.trans (h x 0)) h).stack
      (S' := LinkCobordism.cylinder L₁) (g := fun _ => f 1)
        fun x _ => (S.mem_carrier_one x).symm.trans (h x 1))

end HasLevels

/-- At the time `t` the cobordism `S` shows the link `L`, the level of the cap at the time `f t`,
and, with the centre `c`, the one at the time `g t`. -/
def HasTwoLevels (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (S : LinkCobordism L₀ L₁) (c : EuclideanSpace ℝ (Fin 2)) (f g : ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ S.carrier ↔
    x ∈ L.carrier ∨ IsLevel (capProfile (f t)) x ∨ IsLevel (capProfile (g t)) (x - toR3 c)

/-- At the time `0` the cap has no point yet. -/
theorem not_isLevel_zero (x : EuclideanSpace ℝ (Fin 3)) : ¬ IsLevel (capProfile 0) x := fun h => by
  nlinarith [h.2, capProfile_neg (t := 0) (by norm_num), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The levels of one cap around the origin. -/
theorem hasTwoLevels_of_birth {S : LinkCobordism L₀ L₁} (h : ∀ x t, (x, t) ∈ S.carrier ↔
    x ∈ L₀.carrier ∨ IsLevel (capProfile t) (x - toR3 0)) : HasTwoLevels L₀ S c id fun _ => 0 := by
  intro x t
  have h0 : x - toR3 0 = x := by
    ext i
    fin_cases i <;> simp [toR3]
  rw [h, h0, or_iff_left (not_isLevel_zero (x - toR3 c))]
  rfl

theorem HasTwoLevels.stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    {f g f' g' : ℝ → ℝ} (h : HasTwoLevels L S c f g) (h' : HasTwoLevels L S' c f' g') :
    HasTwoLevels L (S.stack S') c (inTurn f f') (inTurn g g') := by
  have h0 := HasLevels.stack (f := fun t => (f t, g t)) (g := fun t => (f' t, g' t))
    (Ψ := fun a : ℝ × ℝ => {x | x ∈ L.carrier ∨ IsLevel (capProfile a.1) x ∨
      IsLevel (capProfile a.2) (x - toR3 c)}) h h'
  rwa [inTurn_prodMk] at h0

/-- The product shows the same level at all times. -/
theorem hasTwoLevels_cylinder {a b : ℝ} (h : ∀ x, x ∈ L₀.carrier ↔
      x ∈ L.carrier ∨ IsLevel (capProfile a) x ∨ IsLevel (capProfile b) (x - toR3 c)) :
    HasTwoLevels L (LinkCobordism.cylinder L₀) c (fun _ => a) fun _ => b := fun x _ => h x

theorem HasTwoLevels.still {S : LinkCobordism L₀ L₁} {f g : ℝ → ℝ} (h : HasTwoLevels L S c f g) :
    HasTwoLevels L (still S) c (inTurn (inTurn (fun _ => f 0) f) fun _ => f 1)
      (inTurn (inTurn (fun _ => g 0) g) fun _ => g 1) :=
  ((hasTwoLevels_cylinder fun x => (S.mem_carrier_zero x).symm.trans (h x 0)).stack h).stack
    (hasTwoLevels_cylinder fun x => (S.mem_carrier_one x).symm.trans (h x 1))

end FurtherNotions

end
