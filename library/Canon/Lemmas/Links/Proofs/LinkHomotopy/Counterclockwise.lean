/-
Points in counterclockwise order on a circle.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Rigidity
import Canon.Lemmas.LinkHomotopy.Decide.Standard

/-!
# Points in counterclockwise order on a circle

Any two families of points that lie on the circle of radius one half in counterclockwise order are
joined by a motion along the circle.  So the chord generators `LinkHomotopy.gen` over one family
satisfy all relations that hold over the other.

## Main definition and results

* `IsCcw`: the points lie on the circle in counterclockwise order.
* `IsCcw.carriesGen`: a homomorphism carries the generators over one family to those over another.
* `isCcw_stdPoints`: the rational points `LinkHomotopy.stdPoints` are in this order.
-/

open Set Function Metric
open scoped unitInterval Real
open DiscStringLink (openDisc centres)

noncomputable section

namespace Published.Links.LinkHomotopyRelations

open _root_.LinkHomotopy

variable {m n : ℕ} {p q : Fin n ↪ openDisc}

/-- The points lie on the circle of radius one half in counterclockwise order, by increasing
angles within one turn. -/
def IsCcw (p : Fin n ↪ openDisc) : Prop :=
  ∃ θ : Fin n → ℝ, StrictMono θ ∧ (∀ i j, θ i < θ j + 2 * π) ∧
    ∀ i, centres p i = circleMap 0 (1 / 2) (θ i)

/-- Points in counterclockwise order lie on the circle. -/
theorem IsCcw.onCircle (hp : IsCcw p) : OnCircle p := by
  obtain ⟨θ, -, -, h⟩ := hp
  intro i
  rw [h, norm_circleMap_zero]
  norm_num

/-- Some of the points in counterclockwise order, in order. -/
theorem IsCcw.trans (hp : IsCcw p) {f : Fin m ↪ Fin n} (hf : StrictMono f) :
    IsCcw (f.trans p) := by
  obtain ⟨θ, h1, h2, h3⟩ := hp
  exact ⟨fun i => θ (f i), h1.comp hf, fun i j => h2 _ _, fun i => h3 _⟩

/-- **Points in counterclockwise order carry the generators to each other.** -/
theorem IsCcw.carriesGen (hp : IsCcw p) (hq : IsCcw q) : CarriesGen p q := by
  obtain ⟨θ, a1, a2, a3⟩ := hp
  obtain ⟨η, b1, b2, b3⟩ := hq
  let t : I → Fin n → ℝ := fun u i => (1 - (u : ℝ)) * θ i + u * η i
  have hcomb : ∀ (u : I) {a b c d : ℝ}, a < b → c < d →
      (1 - (u : ℝ)) * a + u * c < (1 - (u : ℝ)) * b + u * d := fun u a b c d h h' => by
    rcases u.2.1.eq_or_lt with e | e
    · simpa [← e] using h
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 u.2.2))
        (mul_lt_mul_of_pos_left h' e)
  have ht : ∀ u i j, t u i < t u j + 2 * π := fun u i j =>
    (hcomb u (a2 i j) (b2 i j)).trans_eq (by simp only [t]; ring)
  have hinj : ∀ u, Injective fun i => circleMap 0 (1 / 2) (t u i) := fun u i j e =>
    (StrictMono.injective fun i j hij => hcomb u (a1 hij) (b1 hij)) <|
      eq_of_circleMap_eq (by norm_num) (abs_lt.2 ⟨by linarith [ht u j i], by linarith [ht u i j]⟩) e
  have hnorm : ∀ x : ℝ, ‖circleMap 0 (1 / 2) x‖ = 1 / 2 := fun x => by
    rw [norm_circleMap_zero]
    norm_num
  let P : I → Fin n ↪ openDisc := fun u =>
    ⟨fun i => ⟨circleMap 0 (1 / 2) (t u i), mem_ball_zero_iff.2 ((hnorm _).trans_lt (by norm_num))⟩,
      fun i j e => hinj u (congrArg Subtype.val e)⟩
  have h0 : P 0 = p := Embedding.ext fun i => Subtype.ext <| by
    refine Eq.trans ?_ (a3 i).symm
    simp [P, t]
  have h1 : P 1 = q := Embedding.ext fun i => Subtype.ext <| by
    refine Eq.trans ?_ (b3 i).symm
    simp [P, t]
  rw [← h0, ← h1]
  exact carriesGen_of_path (fun u i => hnorm _) fun i =>
    (continuous_circleMap 0 (1 / 2)).comp (by fun_prop)

/-- The rational parametrisation of the circle in terms of the angle. -/
theorem ratPoint_eq_circleMap (t : ℝ) :
    ratPoint t = circleMap 0 (1 / 2) (2 * Real.arctan t) := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  refine Complex.ext ?_ ?_
  · rw [circleMap_zero_re, Real.cos_two_mul, Real.cos_sq_arctan, ratPoint]
    field_simp
    ring
  · rw [circleMap_zero_im, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, ratPoint]
    field_simp
    rw [Real.sq_sqrt h.le]

/-- **The rational points are in counterclockwise order.** -/
theorem isCcw_stdPoints (n : ℕ) : IsCcw (stdPoints n) := by
  refine ⟨fun i => 2 * Real.arctan (i : ℕ), fun i j hij => ?_, fun i j => ?_,
    fun i => ratPoint_eq_circleMap _⟩
  · have h : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    linarith [Real.arctan_strictMono h]
  · linarith [Real.arctan_lt_pi_div_two (i : ℕ), Real.neg_pi_div_two_lt_arctan (j : ℕ)]

end Published.Links.LinkHomotopyRelations

end
