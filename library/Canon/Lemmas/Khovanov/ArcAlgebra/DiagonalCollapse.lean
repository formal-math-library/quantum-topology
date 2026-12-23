import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Homotopy.Equiv

/-!
# Thickening unions of diagonals in a cube

Let `X` be a set of points of the cube `[0,1]^ι` that is invariant under applying one monotone
map of `[0,1]`, fixing the two ends, to all coordinates at once.  A union of diagonals, each
given by equalities between coordinates, has an open neighbourhood in `X` into which its
inclusion is a homotopy equivalence.  The retraction collapses every interval between
coordinates at distance less than `δ`: it reparametrises `[0,1]` by the integral of a weight that
vanishes within `δ` of the coordinates.

## Main definitions

* `DiagonalCollapse.collapse x σ`: the monotone map of the line used at time `σ`.
* `DiagonalCollapse.linkedSet X R`: the neighbourhood of the union of the diagonals `R`.

## Main results

* `DiagonalCollapse.isOpen_linkedSet`: the neighbourhood is open in `X`.
* `DiagonalCollapse.diagonalHomotopyEquiv`: the inclusion of the union of diagonals into it is a
  homotopy equivalence.
-/

open MeasureTheory Set Topology

namespace DiagonalCollapse

variable {ι : Type*}

/-- The radius of the collapse of configurations with coordinates indexed by `ι`. -/
noncomputable def radius (ι : Type*) [Fintype ι] : ℝ :=
  1 / (4 * (Fintype.card ι + 1))

variable [Fintype ι]

/-- The radius is positive. -/
theorem radius_pos (ι : Type*) [Fintype ι] : 0 < radius ι := by
  unfold radius; positivity

/-- The weight of `s` for the configuration `x`: zero within the radius of a coordinate, positive
beyond it. -/
noncomputable def weight (x : ι → ℝ) (s : ℝ) : ℝ :=
  ∏ p, max (|s - x p| - radius ι) 0

/-- The weight is non-negative. -/
theorem weight_nonneg (x : ι → ℝ) (s : ℝ) : 0 ≤ weight x s :=
  Finset.prod_nonneg fun _ _ => le_max_right _ _

/-- The weight vanishes within the radius of a coordinate. -/
theorem weight_eq_zero {x : ι → ℝ} {s : ℝ} (p : ι) (h : |s - x p| ≤ radius ι) :
    weight x s = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ p) (max_eq_right (by linarith))

/-- The weight is continuous in the configuration and the point. -/
@[fun_prop]
theorem continuous_weight : Continuous (Function.uncurry (weight (ι := ι))) := by
  unfold weight Function.uncurry
  fun_prop

/-- The weight of a configuration is continuous in the point. -/
theorem continuous_weight_apply (x : ι → ℝ) : Continuous (weight x) := by
  unfold weight
  fun_prop

/-- The total weight of the unit interval. -/
noncomputable def totalWeight (x : ι → ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, weight x s

/-- The total weight is positive: the balls about the coordinates cannot cover the interval. -/
theorem totalWeight_pos (x : ι → ℝ) : 0 < totalWeight x := by
  classical
  obtain ⟨c, hc, hc'⟩ : ∃ c ∈ Icc (0:ℝ) 1, 0 < weight x c := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    set N : ℕ := Fintype.card ι + 1 with hN
    have hNpos : (0 : ℝ) < N := by positivity
    have hex : ∀ j : Fin N, ∃ p, |((j : ℕ) : ℝ) / N - x p| ≤ radius ι := by
      intro j
      have hmem : ((j : ℕ) : ℝ) / N ∈ Icc (0:ℝ) 1 := by
        refine ⟨by positivity, (div_le_one hNpos).mpr ?_⟩
        exact_mod_cast j.2.le
      have h0 := le_antisymm (hno _ hmem) (weight_nonneg x _)
      obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.mp h0
      refine ⟨p, ?_⟩
      have := le_max_left (|((j : ℕ) : ℝ) / N - x p| - radius ι) 0
      rw [hp] at this
      linarith
    choose p hp using hex
    obtain ⟨j, k, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp [hN])
    have hr : radius ι = 1 / (4 * (N : ℝ)) := by simp [radius, hN]
    have h1 := hp j
    have h2 := hp k
    rw [he] at h1
    have h3 : |((j : ℕ) : ℝ) / N - ((k : ℕ) : ℝ) / N| ≤ 2 * radius ι := by
      have := abs_sub_le (((j : ℕ) : ℝ) / N) (x (p k)) (((k : ℕ) : ℝ) / N)
      rw [abs_sub_comm (x (p k))] at this
      linarith
    rw [← sub_div, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, hr] at h3
    field_simp at h3
    have h4 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (fun e : (j : ℕ) = k => hne (Fin.ext e)) with h | h
      · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    linarith
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := (0:ℝ))
    (b := 1) (f := fun _ => (0:ℝ)) (g := weight x) one_pos continuousOn_const
    (continuous_weight_apply x).continuousOn (fun s _ => weight_nonneg x s) ⟨c, hc, hc'⟩
  simpa [totalWeight] using this

/-- The map of the line at time `σ` for the configuration `x`: the affine path from the identity
to the weight up to a point divided by the total weight. -/
noncomputable def collapse (x : ι → ℝ) (σ t : ℝ) : ℝ :=
  (1 - σ) * t + σ * ((∫ s in (0:ℝ)..t, weight x s) / totalWeight x)

/-- The collapse fixes the left end. -/
theorem collapse_zero (x : ι → ℝ) (σ : ℝ) : collapse x σ 0 = 0 := by simp [collapse]

/-- The collapse fixes the right end. -/
theorem collapse_one (x : ι → ℝ) (σ : ℝ) : collapse x σ 1 = 1 := by
  have := (totalWeight_pos x).ne'
  simp only [collapse, mul_one]
  rw [← totalWeight, div_self this]
  ring

/-- At time zero the collapse is the identity. -/
theorem collapse_time_zero (x : ι → ℝ) (t : ℝ) : collapse x 0 t = t := by simp [collapse]

/-- The collapse is continuous in all its arguments. -/
@[fun_prop]
theorem continuous_collapse :
    Continuous fun q : (ι → ℝ) × ℝ × ℝ => collapse q.1 q.2.1 q.2.2 := by
  have hw : Continuous (Function.uncurry fun (q : (ι → ℝ) × ℝ × ℝ) (s : ℝ) => weight q.1 s) :=
    continuous_weight.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  have h1 : Continuous fun q : (ι → ℝ) × ℝ × ℝ => ∫ s in (0:ℝ)..q.2.2, weight q.1 s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hw (by fun_prop)
  have h2 : Continuous fun q : (ι → ℝ) × ℝ × ℝ => totalWeight q.1 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hw 0 1
  unfold collapse
  exact ((continuous_const.sub (by fun_prop)).mul (by fun_prop)).add
    ((show Continuous fun q : (ι → ℝ) × ℝ × ℝ => q.2.1 by fun_prop).mul
      (h1.div h2 fun q => (totalWeight_pos q.1).ne'))

/-- For a time in `[0,1]` the collapse is monotone. -/
theorem monotone_collapse (x : ι → ℝ) {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) :
    Monotone (collapse x σ) := by
  intro s t hst
  have hint : ∀ u v, IntervalIntegrable (weight x) volume u v := fun u v =>
    (continuous_weight_apply x).intervalIntegrable u v
  have h : (∫ u in (0:ℝ)..t, weight x u) - ∫ u in (0:ℝ)..s, weight x u =
      ∫ u in s..t, weight x u :=
    intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 s)
  have hnn : 0 ≤ ∫ u in s..t, weight x u :=
    intervalIntegral.integral_nonneg hst fun u _ => weight_nonneg x u
  unfold collapse
  have := hσ.1
  have := hσ.2
  exact add_le_add (mul_le_mul_of_nonneg_left hst (by linarith))
    (mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right (totalWeight_pos x)).mpr (by linarith)) (by linarith))

/-- On an interval between two coordinates closer than the radius the collapse contracts by the
factor `1 - σ`. -/
theorem collapse_sub_of_near (x : ι → ℝ) (σ : ℝ) {p q : ι} (h : |x p - x q| < radius ι) :
    collapse x σ (x p) - collapse x σ (x q) = (1 - σ) * (x p - x q) := by
  have hint : ∀ u v, IntervalIntegrable (weight x) volume u v := fun u v =>
    (continuous_weight_apply x).intervalIntegrable u v
  have h0 : ∫ u in (x q)..(x p), weight x u = 0 := by
    rw [← intervalIntegral.integral_zero (a := x q) (b := x p)]
    refine intervalIntegral.integral_congr fun u hu => weight_eq_zero q ?_
    exact le_trans (abs_sub_left_of_mem_uIcc hu) h.le
  have h1 := intervalIntegral.integral_interval_sub_left (hint 0 (x p)) (hint 0 (x q))
  rw [h0, sub_eq_zero] at h1
  unfold collapse
  rw [h1]
  ring

/-- A configuration moved by the collapse at time `σ`. -/
noncomputable def moved (x : ι → ℝ) (σ : ℝ) : ι → ℝ :=
  fun p => collapse x σ (x p)

/-- The moved configuration is continuous in the configuration and the time. -/
@[fun_prop]
theorem continuous_moved : Continuous fun q : (ι → ℝ) × ℝ => moved q.1 q.2 :=
  continuous_pi fun p =>
    continuous_collapse.comp (continuous_fst.prodMk
      (continuous_snd.prodMk ((continuous_apply p).comp continuous_fst)))

/-- Two coordinates are linked when a chain of coordinates with steps smaller than the radius
connects them. -/
def Linked (x : ι → ℝ) (p q : ι) : Prop :=
  Relation.ReflTransGen (fun i j => |x i - x j| < radius ι) p q

/-- Linked coordinates are moved to the same value at time one. -/
theorem Linked.moved_one_eq {x : ι → ℝ} {p q : ι} (h : Linked x p q) :
    moved x 1 p = moved x 1 q := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    have := collapse_sub_of_near x 1 hs
    rw [sub_self, zero_mul, sub_eq_zero] at this
    exact ih.trans this

/-- Linked coordinates stay linked during the collapse. -/
theorem Linked.moved {x : ι → ℝ} {p q : ι} (h : Linked x p q) {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) :
    Linked (moved x σ) p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail i j _ hij ih =>
  refine ih.tail ?_
  show |collapse x σ (x i) - collapse x σ (x j)| < radius ι
  rw [collapse_sub_of_near x σ hij, abs_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ?_) hij
  rw [abs_of_nonneg (by linarith [hσ.2])]
  linarith [hσ.1]

/-- Being linked is an open condition on the configuration. -/
theorem isOpen_setOf_linked (p q : ι) : IsOpen {x : ι → ℝ | Linked x p q} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  induction hx with
  | refl => exact Filter.univ_mem' fun y => Relation.ReflTransGen.refl
  | @tail i j _ hs ih =>
    have hopen : IsOpen {y : ι → ℝ | |y i - y j| < radius ι} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ih, hopen.mem_nhds hs] with y h1 h2 using h1.tail h2

/-- A set of configurations is invariant under monotone maps of the interval fixing its ends. -/
structure Invariant (X : Set (ι → ℝ)) : Prop where
  /-- Composing a configuration with such a map stays in the set. -/
  comp_mem : ∀ x ∈ X, ∀ f : ℝ → ℝ, Monotone f → f 0 = 0 → f 1 = 1 → (fun p => f (x p)) ∈ X

/-- The collapse keeps an invariant set. -/
theorem Invariant.moved_mem {X : Set (ι → ℝ)} (hX : Invariant X) {x : ι → ℝ} (hx : x ∈ X)
    {σ : ℝ} (hσ : σ ∈ Icc (0:ℝ) 1) : moved x σ ∈ X :=
  hX.comp_mem x hx _ (monotone_collapse x hσ) (collapse_zero x σ) (collapse_one x σ)

variable {κ : Type*}

/-- The union of the diagonals `R k`, each a list of equalities between coordinates, in `X`. -/
def diagonalSet (X : Set (ι → ℝ)) (R : κ → Set (ι × ι)) : Set (ι → ℝ) :=
  {x | x ∈ X ∧ ∃ k, ∀ pq ∈ R k, x pq.1 = x pq.2}

/-- The neighbourhood of a union of diagonals: some diagonal has all its equalities linked. -/
def linkedSet (X : Set (ι → ℝ)) (R : κ → Set (ι × ι)) : Set (ι → ℝ) :=
  {x | x ∈ X ∧ ∃ k, ∀ pq ∈ R k, Linked x pq.1 pq.2}

/-- A union of diagonals lies in its neighbourhood. -/
theorem diagonalSet_subset_linkedSet (X : Set (ι → ℝ)) (R : κ → Set (ι × ι)) :
    diagonalSet X R ⊆ linkedSet X R := fun x hx =>
  ⟨hx.1, hx.2.imp fun k hk pq hpq => Relation.ReflTransGen.single
    (by rw [hk pq hpq, sub_self, abs_zero]; exact radius_pos ι)⟩

/-- The neighbourhood is open in the invariant set. -/
theorem isOpen_linkedSet (X : Set (ι → ℝ)) (R : κ → Set (ι × ι)) :
    IsOpen ((Subtype.val : X → (ι → ℝ)) ⁻¹' linkedSet X R) := by
  have h : ((Subtype.val : X → (ι → ℝ)) ⁻¹' linkedSet X R) =
      Subtype.val ⁻¹' ⋃ k, ⋂ pq ∈ R k, {x | Linked x pq.1 pq.2} := by
    ext x
    simp [linkedSet]
  rw [h]
  exact (isOpen_iUnion fun k => (Set.toFinite (R k)).isOpen_biInter fun pq _ =>
    isOpen_setOf_linked pq.1 pq.2).preimage continuous_subtype_val

variable {X : Set (ι → ℝ)} {R : κ → Set (ι × ι)}

/-- The collapse keeps a union of diagonals. -/
theorem moved_mem_diagonalSet (hX : Invariant X) {x : ι → ℝ} (hx : x ∈ diagonalSet X R) {σ : ℝ}
    (hσ : σ ∈ Icc (0:ℝ) 1) : moved x σ ∈ diagonalSet X R :=
  ⟨hX.moved_mem hx.1 hσ, hx.2.imp fun _ hk pq hpq => congrArg (collapse x σ) (hk pq hpq)⟩

/-- The collapse keeps the neighbourhood. -/
theorem moved_mem_linkedSet (hX : Invariant X) {x : ι → ℝ} (hx : x ∈ linkedSet X R) {σ : ℝ}
    (hσ : σ ∈ Icc (0:ℝ) 1) : moved x σ ∈ linkedSet X R :=
  ⟨hX.moved_mem hx.1 hσ, hx.2.imp fun _ hk pq hpq => (hk pq hpq).moved hσ⟩

/-- At time one the collapse takes the neighbourhood into the union of diagonals. -/
theorem moved_one_mem (hX : Invariant X) {x : ι → ℝ} (hx : x ∈ linkedSet X R) :
    moved x 1 ∈ diagonalSet X R :=
  ⟨hX.moved_mem hx.1 ⟨zero_le_one, le_rfl⟩,
    hx.2.imp fun _ hk pq hpq => (hk pq hpq).moved_one_eq⟩

/-- The collapse of a set that it keeps, as a homotopy from the identity. -/
noncomputable def collapseHomotopy (S : Set (ι → ℝ))
    (hS : ∀ x ∈ S, ∀ σ ∈ Icc (0:ℝ) 1, moved x σ ∈ S) :
    ContinuousMap.Homotopy (ContinuousMap.id S)
      ⟨fun x => ⟨moved x 1, hS x x.2 1 ⟨zero_le_one, le_rfl⟩⟩,
        Continuous.subtype_mk (continuous_moved.comp (Continuous.prodMk continuous_subtype_val
          continuous_const)) _⟩ where
  toFun q := ⟨moved q.2 q.1, hS q.2 q.2.2 q.1 q.1.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_moved.comp
    (Continuous.prodMk (by fun_prop) (by fun_prop))) _
  map_zero_left x := Subtype.ext (funext fun p => collapse_time_zero (x : ι → ℝ) _)
  map_one_left _ := rfl

/-- The inclusion of a union of diagonals into its neighbourhood is a homotopy equivalence, with
the collapse at time one as inverse. -/
noncomputable def diagonalHomotopyEquiv (hX : Invariant X) (R : κ → Set (ι × ι)) :
    ContinuousMap.HomotopyEquiv (diagonalSet X R) (linkedSet X R) where
  toFun := ⟨Set.inclusion (diagonalSet_subset_linkedSet X R),
    continuous_inclusion (diagonalSet_subset_linkedSet X R)⟩
  invFun := ⟨fun x => ⟨moved x 1, moved_one_mem hX x.2⟩,
    Continuous.subtype_mk (continuous_moved.comp (Continuous.prodMk continuous_subtype_val
      continuous_const)) _⟩
  left_inv := ContinuousMap.Homotopic.symm
    ⟨collapseHomotopy _ fun _ hx _ hσ => moved_mem_diagonalSet hX hx hσ⟩
  right_inv := ContinuousMap.Homotopic.symm
    ⟨collapseHomotopy _ fun _ hx _ hσ => moved_mem_linkedSet hX hx hσ⟩

end DiagonalCollapse
