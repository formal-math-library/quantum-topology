import Canon.Lemmas.FoundationalLemmas.LittleCubes.Rectilinear
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The categories of little cubes in dimension zero and above

For `k = 0` a morphism is its map of pointed sets, which is injective away from the base point
(Example 5.1.0.6 of Lurie's Higher Algebra).  For `k ≥ 1` every map of pointed sets underlies a
morphism; two cubes in one output can be swapped along a path for `k ≥ 2` and not for `k = 1`.

## Main results

* `existsUnique_hom_index_zero`: dimension zero.
* `exists_hom_index`: every map of pointed sets in positive dimension.
* `joined_swap`: swapping two cubes in dimension at least two.
* `exists_not_joined_swap`: no such path in dimension one.
-/

noncomputable section

namespace FoundationalLemmas.LittleCubes

open Operad Operad.LittleCubesTensor Topology unitInterval

variable {k m n : ℕ}

/-- Two boxes have disjoint interiors exactly when some coordinate separates them. -/
theorem disjoint_openBox_iff_exists (c d : LittleCube k) :
    Disjoint c.openBox d.openBox ↔ ∃ i, c.hi i ≤ d.lo i ∨ d.hi i ≤ c.lo i := by
  constructor
  · intro h
    by_contra hne
    simp only [not_exists, not_or, not_le] at hne
    let x : Fin k → ℝ := fun i => (max (c.lo i) (d.lo i) + min (c.hi i) (d.hi i)) / 2
    have hx : ∀ e : LittleCube k, (∀ i, e.lo i < x i ∧ x i < e.hi i) → x ∈ e.openBox :=
      fun e he => Set.mem_univ_pi.2 he
    refine Set.disjoint_left.1 h (hx c fun i => ?_) (hx d fun i => ?_) <;>
    · obtain ⟨h1, h2⟩ := hne i
      have hlt : max (c.lo i) (d.lo i) < min (c.hi i) (d.hi i) :=
        lt_min (max_lt (c.lo_lt_hi i) h1) (max_lt h2 (d.lo_lt_hi i))
      simp only [x]
      constructor <;> linarith [le_max_left (c.lo i) (d.lo i), le_max_right (c.lo i) (d.lo i),
        min_le_left (c.hi i) (d.hi i), min_le_right (c.hi i) (d.hi i)]
  · rintro ⟨i, hi | hi⟩ <;> refine Set.disjoint_left.2 fun x hx hy => ?_ <;>
    · have h1 := Set.mem_univ_pi.1 hx i
      have h2 := Set.mem_univ_pi.1 hy i
      linarith [h1.1, h1.2, h2.1, h2.2]

/-- A morphism is determined by its map of pointed sets and its cubes. -/
theorem hom_ext {f g : Hom k m n} (h : index f = index g) (hc : cube f = cube g) : f = g :=
  Subtype.ext <| funext fun a => by rw [eq_map_cube f a, eq_map_cube g a, h, hc]

/-- In dimension zero the map of pointed sets is injective away from the base point. -/
theorem eq_of_index_eq_some {f : Hom 0 m n} {a b : Fin m} {j : Fin n} (ha : index f a = some j)
    (hb : index f b = some j) : a = b := by
  by_contra hab
  obtain ⟨i, -⟩ := (disjoint_openBox_iff_exists _ _).1
    (f.2 a b j _ _ hab (apply_eq_some f ha) (apply_eq_some f hb))
  exact i.elim0

/-- In dimension zero the morphisms are the maps of pointed sets that are injective away from
the base point. -/
theorem existsUnique_hom_index_zero (α : Fin m → Option (Fin n)) :
    (∃! f : Hom 0 m n, index f = α) ↔
      ∀ a b j, α a = some j → α b = some j → a = b := by
  constructor
  · rintro ⟨f, rfl, -⟩ a b j ha hb
    exact eq_of_index_eq_some ha hb
  · intro hα
    refine ⟨⟨fun a => (α a).map fun j => (j, LittleCube.unit), ?_⟩, ?_, fun g hg => ?_⟩
    · intro a b j c d hab ha hb
      obtain ⟨i, hi, hc⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨i', hi', hd⟩ := Option.map_eq_some_iff.1 hb
      simp only [Prod.mk.injEq] at hc hd
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := hd
      exact absurd (hα a b _ hi hi') hab
    · funext a
      simp [index, Option.map_map, Function.comp_def]
    · refine hom_ext (hg.trans ?_) (funext fun a => LittleCube.ext (funext fun i => i.elim0)
        (funext fun i => i.elim0))
      funext a
      simp [index, Option.map_map, Function.comp_def]

/-- The `a`-th of `m` consecutive slices of the cube along the first coordinate. -/
def slice (a : Fin m) : LittleCube (k + 1) where
  lo i := if i = 0 then (a : ℝ) / m else 0
  hi i := if i = 0 then ((a : ℝ) + 1) / m else 1
  zero_le_lo i := by split_ifs <;> positivity
  lo_lt_hi i := by
    have : (0 : ℝ) < m := by exact_mod_cast (Fin.pos a)
    split_ifs
    · exact div_lt_div_of_pos_right (by linarith) this
    · exact zero_lt_one
  hi_le_one i := by
    have : (0 : ℝ) < m := by exact_mod_cast (Fin.pos a)
    split_ifs
    · rw [div_le_one this]
      exact_mod_cast a.2
    · exact le_rfl

/-- In positive dimension every map of pointed sets underlies a morphism. -/
theorem exists_hom_index (α : Fin m → Option (Fin n)) :
    ∃ f : Hom (k + 1) m n, index f = α := by
  refine ⟨⟨fun a => (α a).map fun j => (j, slice a), ?_⟩, funext fun a => ?_⟩
  · intro a b j c d hab ha hb
    obtain ⟨i, -, hc⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨i', -, hd⟩ := Option.map_eq_some_iff.1 hb
    simp only [Prod.mk.injEq] at hc hd
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨-, rfl⟩ := hd
    refine (disjoint_openBox_iff_exists _ _).2 ⟨0, ?_⟩
    have key : ∀ {u v : Fin m}, u < v → (slice (k := k) u).hi 0 ≤ (slice (k := k) v).lo 0 :=
      fun {u v} huv => by
        simp only [slice, if_pos]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
        exact_mod_cast Fin.lt_def.1 huv
    exact (lt_or_gt_of_ne hab).imp key key
  · simp [index, Option.map_map, Function.comp_def]

/-- The corners `(1 - t) c + t d` between two cubes. -/
def lerp (c d : LittleCube k) (t : I) : LittleCube k where
  lo i := (1 - (t : ℝ)) * c.lo i + t * d.lo i
  hi i := (1 - (t : ℝ)) * c.hi i + t * d.hi i
  zero_le_lo i := add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (c.zero_le_lo i))
    (mul_nonneg t.2.1 (d.zero_le_lo i))
  lo_lt_hi i := by
    rcases t.2.1.eq_or_lt with h | h
    · simpa [← h] using c.lo_lt_hi i
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (c.lo_lt_hi i).le
        (sub_nonneg.2 t.2.2)) (mul_lt_mul_of_pos_left (d.lo_lt_hi i) h)
  hi_le_one i := by nlinarith [c.hi_le_one i, d.hi_le_one i, t.2.1, t.2.2]

/-- Morphisms with the same map of pointed sets whose cubes over each output are separated in the
same coordinate and the same order are joined by the segment between their corners. -/
theorem joined_of_separated {f g : Hom k m n} (h : index f = index g)
    (hs : ∀ a b j, a ≠ b → index f a = some j → index f b = some j → ∃ i,
      ((cube f a).hi i ≤ (cube f b).lo i ∧ (cube g a).hi i ≤ (cube g b).lo i) ∨
      ((cube f b).hi i ≤ (cube f a).lo i ∧ (cube g b).hi i ≤ (cube g a).lo i)) :
    Joined f g := by
  let γ : I → Hom k m n := fun t =>
    ⟨fun a => (index f a).map fun j => (j, lerp (cube f a) (cube g a) t), by
      intro a b j c d hab ha hb
      obtain ⟨i, hi, hc⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨i', hi', hd⟩ := Option.map_eq_some_iff.1 hb
      simp only [Prod.mk.injEq] at hc hd
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := hd
      obtain ⟨l, hl | hl⟩ := hs a b _ hab hi hi' <;>
        refine (disjoint_openBox_iff_exists _ _).2 ⟨l, ?_⟩
      · exact Or.inl (add_le_add (mul_le_mul_of_nonneg_left hl.1 (sub_nonneg.2 t.2.2))
          (mul_le_mul_of_nonneg_left hl.2 t.2.1))
      · exact Or.inr (add_le_add (mul_le_mul_of_nonneg_left hl.1 (sub_nonneg.2 t.2.2))
          (mul_le_mul_of_nonneg_left hl.2 t.2.1))⟩
  have hγ : Continuous γ := by
    refine continuous_induced_rng.2 (continuous_pi fun a => ?_)
    have hl : Continuous fun t : I => lerp (cube f a) (cube g a) t :=
      continuous_induced_rng.2 (.prodMk (continuous_pi fun i => by simp only [lerp]; fun_prop)
        (continuous_pi fun i => by simp only [lerp]; fun_prop))
    rcases hi : index f a with _ | j
    · refine (continuous_const (y := Sum.inr PUnit.unit)).congr fun t => ?_
      change _ = Equiv.optionEquivSumPUnit.{0} _ ((index f a).map _)
      rw [hi]
      rfl
    · refine (continuous_inl.comp ((continuous_const (y := j)).prodMk hl)).congr fun t => ?_
      change _ = Equiv.optionEquivSumPUnit.{0} _ ((index f a).map _)
      rw [hi]
      rfl
  refine ⟨⟨⟨γ, hγ⟩, ?_, ?_⟩⟩
  · refine Subtype.ext (funext fun a => ?_)
    rw [eq_map_cube f a]
    change (index f a).map _ = _
    congr! 3 with j
    ext i <;> simp [lerp]
  · refine Subtype.ext (funext fun a => ?_)
    rw [eq_map_cube g a, ← h]
    change (index f a).map _ = _
    congr! 3 with j
    ext i <;> simp [lerp]

/-- Two cubes over one output can be exchanged along a path in dimension at least two. -/
theorem joined_swap (k : ℕ) : ∃ f g : Hom (k + 2) 2 1, index f = (fun _ => some 0) ∧
    g.1 0 = f.1 1 ∧ g.1 1 = f.1 0 ∧ f ≠ g ∧ Joined f g := by
  let low : Bool → LittleCube (k + 2) := fun v =>
    { lo := fun i => if i = 0 then (if v then 1 / 2 else 0) else 0
      hi := fun i => if i = 0 then (if v then 1 else 1 / 2) else 1
      zero_le_lo := fun i => by split_ifs <;> norm_num
      lo_lt_hi := fun i => by split_ifs <;> norm_num
      hi_le_one := fun i => by split_ifs <;> norm_num }
  let quad : Bool → Bool → LittleCube (k + 2) := fun u v =>
    { lo := fun i => if i = 0 then (if u then 1 / 2 else 0)
        else if i = 1 then (if v then 1 / 2 else 0) else 0
      hi := fun i => if i = 0 then (if u then 1 else 1 / 2)
        else if i = 1 then (if v then 1 else 1 / 2) else 1
      zero_le_lo := fun i => by split_ifs <;> norm_num
      lo_lt_hi := fun i => by split_ifs <;> norm_num
      hi_le_one := fun i => by split_ifs <;> norm_num }
  let mk : ∀ c d : LittleCube (k + 2), Disjoint c.openBox d.openBox → Hom (k + 2) 2 1 :=
    fun c d h => ⟨![some (0, c), some (0, d)], by
      intro a b j c' d' hab ha hb
      fin_cases a <;> fin_cases b <;> simp_all
      exact h.symm⟩
  have hidx : ∀ c d h, index (mk c d h) = fun _ => some 0 := fun c d h =>
    funext fun a => by fin_cases a <;> rfl
  have hd0 : ∀ v, Disjoint (low v).openBox (low !v).openBox := fun v =>
    (disjoint_openBox_iff_exists _ _).2 ⟨0, by cases v <;> simp [low]⟩
  have hd1 : ∀ u v, Disjoint (quad u v).openBox (quad (!u) !v).openBox := fun u v =>
    (disjoint_openBox_iff_exists _ _).2 ⟨0, by cases u <;> simp [quad]⟩
  let A := mk (low false) (low true) (hd0 false)
  let M := mk (quad false false) (quad true true) (hd1 false false)
  let M' := mk (quad true false) (quad false true) (hd1 true false)
  let A' := mk (low true) (low false) (hd0 true)
  have step : ∀ c d h c' d' h', (∃ i, (c.hi i ≤ d.lo i ∧ c'.hi i ≤ d'.lo i) ∨
      (d.hi i ≤ c.lo i ∧ d'.hi i ≤ c'.lo i)) → Joined (mk c d h) (mk c' d' h') := by
    intro c d h c' d' h' hi
    refine joined_of_separated ((hidx c d h).trans (hidx c' d' h').symm) fun a b j hab _ _ => ?_
    obtain ⟨i, hi⟩ := hi
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨i, hi⟩
    · exact ⟨i, hi.symm⟩
    · exact absurd rfl hab
  refine ⟨A, A', hidx _ _ (hd0 false), rfl, rfl, fun e => ?_, ?_⟩
  · have := congrArg (fun f => (cube f 0).lo 0) e
    simp [A, A', mk, cube, low] at this
  · have h₁ : Joined A M := step _ _ (hd0 false) _ _ (hd1 false false)
      ⟨0, Or.inl (by simp [low, quad])⟩
    have h₂ : Joined M M' := step _ _ (hd1 false false) _ _ (hd1 true false)
      ⟨1, Or.inl (by simp [quad])⟩
    have h₃ : Joined M' A' := step _ _ (hd1 true false) _ _ (hd0 true)
      ⟨0, Or.inr (by simp [low, quad])⟩
    exact (h₁.trans h₂).trans h₃

/-- In dimension one two intervals in one output keep their order along every path. -/
theorem not_joined_of_lo_lt {f g : Hom 1 2 1} (hf : index f = fun _ => some 0)
    (h : (cube f 0).lo 0 < (cube f 1).lo 0) (h' : (cube g 1).lo 0 < (cube g 0).lo 0) :
    ¬ Joined f g := by
  rintro ⟨γ⟩
  have hidx : ∀ t, index (γ t) = fun _ => some 0 := fun t => by
    have hc : IsLocallyConstant fun t => index (γ t) :=
      (IsLocallyConstant.iff_isOpen_fiber.2 isOpen_index_eq).comp_continuous γ.continuous
    rw [hc.apply_eq_of_preconnectedSpace t 0, γ.source, hf]
  let d : I → ℝ := fun t => (cube (γ t) 1).lo 0 - (cube (γ t) 0).lo 0
  have hd : Continuous d := by
    have h0 : Continuous fun c : LittleCube 1 => (c.lo, c.hi) := continuous_induced_dom
    have hlo : ∀ a, Continuous fun t => (cube (γ t) a).lo 0 := fun a =>
      (continuous_apply 0).comp ((continuous_fst.comp h0).comp
        ((continuous_apply a).comp (continuous_cube.comp γ.continuous)))
    exact (hlo 1).sub (hlo 0)
  obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ (1 : I))
    (Set.mem_univ 0) hd.continuousOn (show (0 : ℝ) ∈ Set.Icc (d 1) (d 0) by
      simp only [d, γ.source, γ.target]
      constructor <;> linarith)
  obtain ⟨i, hi⟩ := (disjoint_openBox_iff_exists _ _).1 ((γ t).2 0 1 0 _ _ (by decide)
    (apply_eq_some (γ t) (congrFun (hidx t) 0)) (apply_eq_some (γ t) (congrFun (hidx t) 1)))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h0 := (cube (γ t) 0).lo_lt_hi 0
  have h1 := (cube (γ t) 1).lo_lt_hi 0
  simp only [d] at ht
  rcases hi with hi | hi <;> linarith

/-- Two intervals over one output cannot be exchanged along a path. -/
theorem exists_not_joined_swap : ∃ f g : Hom 1 2 1, index f = (fun _ => some 0) ∧
    g.1 0 = f.1 1 ∧ g.1 1 = f.1 0 ∧ ¬ Joined f g := by
  let c : Fin 2 → LittleCube 1 := fun a => slice a
  have hd : Pairwise fun a b => Disjoint (c a).openBox (c b).openBox := fun a b hab =>
    (disjoint_openBox_iff_exists _ _).2
      ⟨0, by fin_cases a <;> fin_cases b <;> simp_all [c, slice]⟩
  let f : Hom 1 2 1 := ⟨fun a => some (0, c a), fun a b j x y hab ha hb => by
    simp only [Option.some.injEq, Prod.mk.injEq] at ha hb
    exact ha.2 ▸ hb.2 ▸ hd hab⟩
  let g : Hom 1 2 1 := ⟨fun a => some (0, c a.rev), fun a b j x y hab ha hb => by
    simp only [Option.some.injEq, Prod.mk.injEq] at ha hb
    exact ha.2 ▸ hb.2 ▸ hd (Fin.rev_injective.ne hab)⟩
  refine ⟨f, g, rfl, rfl, rfl, not_joined_of_lo_lt rfl ?_ ?_⟩ <;>
    simp [f, g, c, cube, slice]

end FoundationalLemmas.LittleCubes
