/-
The homology of a product with the plane off the origin.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Suspension

/-!
# Classes that turn about the origin

Every class of the product of a space `S` with the plane off the origin that dies in the product
with the plane is swept out by a cycle of `S` on a full turn about the origin.

## Main definitions

* `HandleCalculus.Gompf.axisTurn`: the full turn.

## Main results

* `HandleCalculus.Gompf.prism_sub_prism`: the chains that a cycle sweeps out under two homotopic
  homotopies.
* `HandleCalculus.Gompf.exists_prism_axisTurn_eq`: classes that die turn about the origin.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp
open Published2.Links.LocalCoefficients (bot_eq_twistedWithin_empty)

noncomputable section

namespace HandleCalculus.Gompf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

/-- The cycles of a space with constant coefficients. -/
abbrev trivialCycles (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (k : ℕ) :
    Submodule R (TwistedChains X R k) :=
  relCycles (EdgeTwist.trivial X R).boundary (twistedWithin R univ) (fun _ => ⊥) k

/-- The boundary of the chain that a cycle sweeps out. -/
theorem boundary_prism_trivial (K : C(unitInterval × X, Y)) {z : TwistedChains X R k}
    (hz : z ∈ trivialCycles X R k) : (EdgeTwist.trivial Y R).boundary k
      ((EdgeTwist.trivial Y R).prism K k z) =
        pushTwisted R (K.curry 1) k z - pushTwisted R (K.curry 0) k z := by
  have h : (EdgeTwist.trivial Y R).pushEnd K k z = pushTwisted R (K.curry 1) k z := by
    rw [pushEnd_eq_smul K _ (u := 1) fun _ => rfl, Units.val_one, one_smul]
  rw [← h]
  obtain _ | k := k
  · exact boundary_prism_zero K _ z
  · exact boundary_prism_of_boundary_eq_zero K _ ((Submodule.mem_bot R).1 hz.2)

/-- The chains that a cycle sweeps out under two homotopic homotopies. -/
theorem prism_sub_prism (H : C(unitInterval × (unitInterval × X), Y)) {z : TwistedChains X R k}
    (hz : z ∈ trivialCycles X R k) :
    (EdgeTwist.trivial Y R).prism (H.curry 1) k z - (EdgeTwist.trivial Y R).prism (H.curry 0) k z =
      (EdgeTwist.trivial Y R).boundary (k + 1) ((EdgeTwist.trivial Y R).prism H (k + 1)
        ((EdgeTwist.trivial (unitInterval × X) R).prism (ContinuousMap.id _) k z)) +
      ((EdgeTwist.trivial Y R).prism
          (H.comp ((ContinuousMap.id _).prodMap ((ContinuousMap.id _).curry 1))) k z -
        (EdgeTwist.trivial Y R).prism
          (H.comp ((ContinuousMap.id _).prodMap ((ContinuousMap.id _).curry 0))) k z) := by
  have h := boundary_prism H (EdgeTwist.trivial Y R)
    ((EdgeTwist.trivial (unitInterval × X) R).prism (ContinuousMap.id _) k z)
  have h1 : ∀ g : C(unitInterval × X, Y), pushTwisted R g (k + 1)
      ((EdgeTwist.trivial (unitInterval × X) R).prism (ContinuousMap.id _) k z) =
        (EdgeTwist.trivial Y R).prism g k z := fun g =>
    pushTwisted_prism (EdgeTwist.trivial Y R) g (ContinuousMap.id _) z
  rw [pushEnd_eq_smul H _ (u := 1) fun _ => rfl, Units.val_one, one_smul, h1, h1] at h
  rw [← h, ← prism_pushTwisted, ← prism_pushTwisted, ← map_sub, ← boundary_prism_trivial _ hz]
  rfl

/-- The chains between equal affine maps vanish. -/
theorem affinePrism_self {m N : ℕ} (w : Fin (m + 1) → ClosedSimplex N) :
    ∀ (k : ℕ) (c : AffineChains m k), affinePrism w w k c = 0 := by
  intro k
  induction k with
  | zero =>
    intro c
    simp [affinePrism, linearCombination_apply]
  | succ k ih =>
    intro c
    simp [affinePrism, ih, linearCombination_apply]

/-- A cycle that stands still sweeps out nothing. -/
theorem prism_eq_zero {K : C(unitInterval × X, Y)} (hK : ∀ q, K q = K (0, q.2))
    (z : TwistedChains X R k) : (EdgeTwist.trivial Y R).prism K k z = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single σ a =>
    have h1 : homotopyPrism K σ =
        ((K.curry 0).comp σ).comp (affineSimplex (onEnds simplexVertex simplexVertex)) :=
      ContinuousMap.ext fun t => hK _
    have h2 := realize_mapAffine (EdgeTwist.trivial Y R) ((K.curry 0).comp σ)
      (onEnds simplexVertex simplexVertex : Fin (k + 1 + k + 1) → ClosedSimplex k)
      (affinePrism (lowerEnd k) (upperEnd k) k (idAffine k))
    have h3 : affineSimplex (onEnds simplexVertex simplexVertex) ∘ lowerEnd k = simplexVertex :=
      funext (affineSimplex_lowerEnd _ _)
    have h4 : affineSimplex (onEnds simplexVertex simplexVertex) ∘ upperEnd k = simplexVertex :=
      funext (affineSimplex_upperEnd _ _)
    rw [mapAffine_affinePrism, h3, h4, affinePrism_self, map_zero] at h2
    rw [prism, linearCombination_single, h1]
    refine (congrArg (a • ·) ?_).trans (smul_zero a)
    exact (one_smul R _).symm.trans h2.symm

/-- The part of the product with the plane off the positive half of the last axis. -/
abbrev offHalf (S : Type) : Set ((S × ℝ) × ℝ) := belowSlice (offSlice (∅ : Set S))

/-- The full turn about the axis. -/
def turnLines (S : Type) [TopologicalSpace S] : C(unitInterval × S, (S × ℝ) × ℝ) :=
  ⟨fun q => ((q.2, -Real.sin (2 * Real.pi * q.1)), -Real.cos (2 * Real.pi * q.1)), by fun_prop⟩

/-- The straight way past the axis. -/
def crossLine (S : Type) [TopologicalSpace S] : C(unitInterval × S, S × ℝ) :=
  ⟨fun q => (q.2, 2 * (q.1 : ℝ) - 1), by fun_prop⟩

variable {S : Type} [TopologicalSpace S]

/-- The ways between the full turn and the straight way past the axis. -/
def turnToCross (S : Type) [TopologicalSpace S] :
    C(unitInterval × (unitInterval × S), (S × ℝ) × ℝ) :=
  ⟨fun q => ((q.2.2, (1 - (q.1 : ℝ)) * -Real.sin (2 * Real.pi * q.2.1) +
      q.1 * (2 * (q.2.1 : ℝ) - 1)),
    (1 - (q.1 : ℝ)) * -Real.cos (2 * Real.pi * q.2.1) + q.1), by fun_prop⟩

/-- The ways between the full turn and the straight way stay off the axis. -/
theorem turnToCross_mem_offAxis (q : unitInterval × (unitInterval × S)) :
    turnToCross S q ∈ offAxis S := by
  obtain ⟨⟨u, hu0, hu1⟩, ⟨⟨τ, hτ0, hτ1⟩, s⟩⟩ := q
  have hπ := Real.pi_pos
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * τ)
  by_contra h
  obtain ⟨hb, ha⟩ := not_or.1 h
  replace hb : (1 - u) * -Real.cos (2 * Real.pi * τ) + u = 0 := not_not.1 hb
  replace ha : (1 - u) * -Real.sin (2 * Real.pi * τ) + u * (2 * τ - 1) = 0 :=
    not_not.1 (not_or.1 ha).1
  obtain h2 | h2 | h2 := lt_trichotomy τ (1 / 2)
  · have h3 : 0 ≤ Real.sin (2 * Real.pi * τ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have h4 : u * (1 - 2 * τ) = 0 := by nlinarith
    obtain rfl | h4 := mul_eq_zero.1 h4
    · nlinarith
    · linarith
  · subst h2
    have h3 : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
      rw [← Real.cos_pi]
      congr 1
      ring
    rw [h3] at hb
    linarith
  · have h3 : Real.sin (2 * Real.pi * τ) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
    have h4 : u * (2 * τ - 1) = 0 := by nlinarith
    obtain rfl | h4 := mul_eq_zero.1 h4
    · nlinarith
    · linarith

/-- The ends of the ways between the full turn and the straight way lie off a half of the axis. -/
theorem turnToCross_mem_offHalf (u : unitInterval) (s : S) :
    turnToCross S (u, (0, s)) ∈ offHalf S ∧ turnToCross S (u, (1, s)) ∈ offHalf S := by
  have h : u = 0 ∨ (u : ℝ) ≠ 0 := (em _).imp_right fun h h' => h (Subtype.ext h')
  constructor <;> obtain rfl | h := h
  · left
    simp [turnToCross]
  · right
    left
    simp [turnToCross, h]
  · left
    simp [turnToCross]
  · right
    left
    simp [turnToCross, h]
    norm_num

/-- The turn sweeps out cycles. -/
theorem prism_turnLines_mem {z : TwistedChains S R k} (hz : z ∈ trivialCycles S R k) :
    (EdgeTwist.trivial ((S × ℝ) × ℝ) R).prism (turnLines S) k z ∈
      relCycles (EdgeTwist.trivial ((S × ℝ) × ℝ) R).boundary (twistedWithin R (offAxis S))
        (fun _ => ⊥) (k + 1) := by
  refine ⟨prism_mem_within _ _ (fun t s _ => ?_) (twistedWithin_univ (R := R).ge
    (Submodule.mem_top (x := z))), (Submodule.mem_bot R).2 ?_⟩
  · have h := turnToCross_mem_offAxis (S := S) (0, (t, s))
    simpa [turnToCross, turnLines] using h
  · refine (boundary_prism_trivial _ hz).trans (sub_eq_zero.2 ?_)
    congr 2
    ext s <;> simp [turnLines]

/-- What a turn sweeps out bounds across the axis. -/
theorem exists_boundary_eq_prism_turnLines {z : TwistedChains S R k}
    (hz : z ∈ trivialCycles S R k) : ∃ w, (EdgeTwist.trivial ((S × ℝ) × ℝ) R).boundary (k + 1) w =
      (EdgeTwist.trivial ((S × ℝ) × ℝ) R).prism (turnLines S) k z := by
  let H : C(unitInterval × (unitInterval × S), (S × ℝ) × ℝ) :=
    ⟨fun q => ((q.2.2, (1 - (q.1 : ℝ)) * -Real.sin (2 * Real.pi * q.2.1)),
      (1 - (q.1 : ℝ)) * -Real.cos (2 * Real.pi * q.2.1) - q.1), by fun_prop⟩
  have h := prism_sub_prism (R := R) H hz
  have h0 : H.curry 0 = turnLines S := by ext q <;> simp [H, turnLines]
  have h1 : (EdgeTwist.trivial ((S × ℝ) × ℝ) R).prism (H.curry 1) k z = 0 :=
    prism_eq_zero (fun q => by simp [H]) z
  have h2 : H.comp ((ContinuousMap.id _).prodMap ((ContinuousMap.id _).curry 1)) =
      H.comp ((ContinuousMap.id _).prodMap ((ContinuousMap.id _).curry 0)) := by
    ext q <;> simp [H]
  rw [h0, h1, h2, sub_self, add_zero, zero_sub] at h
  exact ⟨_, (map_neg _ _).trans (neg_eq_iff_eq_neg.2 h.symm)⟩

/-- The straight way past the axis gives the classes of the suspension. -/
theorem prism_crossLine_mem {z : TwistedChains S R k} (hz : z ∈ trivialCycles S R k) :
    (EdgeTwist.trivial (S × ℝ) R).prism (crossLine S) k z ∈
      relCycles (EdgeTwist.trivial (S × ℝ) R).boundary (twistedWithin R univ)
        (twistedWithin R (offSlice (∅ : Set S))) (k + 1) := by
  refine ⟨twistedWithin_univ (R := R).ge Submodule.mem_top, ?_⟩
  change (EdgeTwist.trivial (S × ℝ) R).boundary k _ ∈ twistedWithin R (offSlice (∅ : Set S)) k
  rw [boundary_prism_trivial _ hz]
  have hz' : z ∈ twistedWithin R (univ : Set S) k := mem_of_mem_relCycles hz
  refine sub_mem (pushTwisted_mem_within _ (fun s _ => .inl ?_) hz')
    (pushTwisted_mem_within _ (fun s _ => .inl ?_) hz')
  · simp [crossLine]
    norm_num
  · simp [crossLine]

/-- **Every class off the axis that dies turns about the axis.** -/
theorem exists_prism_turnLines_eq
    {x : (EdgeTwist.trivial ((S × ℝ) × ℝ) R).Homology (offAxis S) (k + 1)}
    (hx : relInclusion (fun _ => twistedWithin_mono (subset_univ _)) (fun _ => le_rfl) (k + 1) x =
      (0 : (EdgeTwist.trivial ((S × ℝ) × ℝ) R).Homology univ (k + 1))) :
    ∃ (z : TwistedChains S R k) (hz : z ∈ trivialCycles S R k),
      relClass _ _ _ (k + 1) ⟨_, prism_turnLines_mem hz⟩ = x := by
  have hS : IsOpen (offSlice (∅ : Set S)) := isOpen_offSlice isOpen_empty
  let T := EdgeTwist.trivial ((S × ℝ) × ℝ) R
  obtain ⟨b, rfl⟩ := (exact_connecting_inclusion (d := T.boundary) (fun _ => T.boundary_boundary)
    (T := twistedWithin R univ) (U := twistedWithin R (offAxis S)) (S := fun _ => ⊥)
    (fun _ => bot_le) (fun _ => twistedWithin_mono (subset_univ _)) (k + 1) x).1 hx
  obtain ⟨a, ha⟩ := (suspSlice_bijective T hS (k + 1)).2 (suspConnecting T (offSlice ∅) (k + 1) b)
  obtain ⟨c, hc⟩ := (suspSlice_bijective (T.comap (unitSlice (S × ℝ))) isOpen_empty k).2
    (suspConnecting (T.comap (unitSlice (S × ℝ))) ∅ k a)
  obtain ⟨⟨z, hz₀⟩, rfl⟩ := relClass_surjective c
  have hz : z ∈ trivialCycles S R k := by
    obtain _ | k := k
    · exact hz₀
    · exact ⟨hz₀.1, (bot_eq_twistedWithin_empty (R := R) k).ge hz₀.2⟩
  refine ⟨z, hz, ?_⟩
  -- the class of the straight way past the axis
  have ha' : a = relClass _ _ _ (k + 1) ⟨_, prism_crossLine_mem hz⟩ := by
    refine (suspConnecting_bijective (T.comap (unitSlice (S × ℝ))) ∅ k).1 (hc.symm.trans ?_)
    refine relClass_eq ⟨0, zero_mem _, ?_⟩
    have h1 : (crossLine S).curry 1 = unitSlice S := by
      ext s
      · rfl
      · simp [crossLine, unitSlice]
        norm_num
    have h2 := boundary_prism_trivial (crossLine S) hz
    rw [h1] at h2
    change pushTwisted R (unitSlice S) k z - (EdgeTwist.trivial (S × ℝ) R).boundary k
      ((EdgeTwist.trivial (S × ℝ) R).prism (crossLine S) k z) - _ ∈ twistedWithin R (belowSlice ∅) k
    have h3 : (T.comap (unitSlice (S × ℝ))).boundary k 0 = 0 := map_zero _
    rw [h2, sub_sub_cancel, h3, sub_zero]
    exact pushTwisted_mem_within _ (fun s _ => .inl (by simp [crossLine])) (mem_of_mem_relCycles hz)
  -- the turn crosses the axis once, as the straight way does
  have hb : ∃ w ∈ twistedWithin R (offAxis S) (k + 2), T.prism (turnLines S) k z -
      pushTwisted R (unitSlice (S × ℝ)) (k + 1)
        ((EdgeTwist.trivial (S × ℝ) R).prism (crossLine S) k z) -
          T.boundary (k + 1) w ∈ twistedWithin R (offHalf S) (k + 1) := by
    have h1 := prism_sub_prism (R := R) (turnToCross S) hz
    have h2 : (turnToCross S).curry 0 = turnLines S := by ext q <;> simp [turnToCross, turnLines]
    have h3 : (turnToCross S).curry 1 = (unitSlice (S × ℝ)).comp (crossLine S) := by
      ext q <;> simp [turnToCross, crossLine, unitSlice]
    rw [h2, h3, ← pushTwisted_prism] at h1
    refine ⟨-T.prism (turnToCross S) (k + 1)
      ((EdgeTwist.trivial (unitInterval × S) R).prism (ContinuousMap.id _) k z),
      neg_mem (prism_mem_within _ _ (fun t q _ => turnToCross_mem_offAxis (t, q))
        (twistedWithin_univ (R := R).ge Submodule.mem_top)), ?_⟩
    have h4 := congrArg Neg.neg h1
    rw [neg_sub, neg_add, ← map_neg] at h4
    change T.prism (turnLines S) k z - pushTwisted R (unitSlice (S × ℝ)) (k + 1)
      ((EdgeTwist.trivial (S × ℝ) R).prism (crossLine S) k z) = _ at h4
    rw [h4, add_sub_cancel_left]
    have hz' : z ∈ twistedWithin R (univ : Set S) k := mem_of_mem_relCycles hz
    exact neg_mem (sub_mem
      (prism_mem_within _ _ (fun u s _ => (turnToCross_mem_offHalf u s).2) hz')
      (prism_mem_within _ _ (fun u s _ => (turnToCross_mem_offHalf u s).1) hz'))
  -- so the difference of the class and the turn comes from the part off a half of the axis
  have hle : ∀ k, twistedWithin R (offHalf S) k ≤ twistedWithin R (offAxis S) k := fun _ =>
    twistedWithin_mono (belowSlice_union_aboveSlice.subset.trans' subset_union_left)
  let t : T.Homology (offAxis S) (k + 1) := relClass _ _ _ (k + 1) ⟨_, prism_turnLines_mem hz⟩
  let x : T.Homology (offAxis S) (k + 1) := relConnecting (fun _ => T.boundary_boundary)
    (twistedWithin R univ) (twistedWithin R (offAxis S)) (fun _ => ⊥) (k + 1) b
  have h1 : relInclusion (d := T.boundary) (T := twistedWithin R (offAxis S)) (S := fun _ => ⊥)
      (S₂ := twistedWithin R (offHalf S)) (fun _ => le_rfl) (fun _ => bot_le) (k + 1)
        (t - x) = 0 := by
    rw [map_sub, sub_eq_zero]
    have h2 : relInclusion (d := T.boundary) (T := twistedWithin R (offAxis S)) (S := fun _ => ⊥)
      (S₂ := twistedWithin R (offHalf S)) (fun _ => le_rfl) (fun _ => bot_le) (k + 1) x =
        suspConnecting T (offSlice ∅) (k + 1) b := by
      obtain ⟨b, rfl⟩ := relClass_surjective b
      rfl
    rw [h2, ← ha, ha']
    exact relClass_eq hb
  obtain ⟨y, hy⟩ := (exact_inclusion_projection (d := T.boundary) (fun _ => T.boundary_boundary)
    (T := twistedWithin R (offAxis S)) (U := twistedWithin R (offHalf S)) (S := fun _ => ⊥)
    (fun _ => bot_le) hle (k + 1) (t - x)).1 h1
  have huniv : ∀ (A : Set ((S × ℝ) × ℝ)) k, twistedWithin R A k ≤ twistedWithin R univ k :=
    fun _ _ => twistedWithin_mono (subset_univ _)
  have h3 : relInclusion (d := T.boundary) (S := fun _ => ⊥) (huniv (offHalf S)) (fun _ => le_rfl)
      (k + 1) y = 0 := by
    have h4 : relInclusion (d := T.boundary) (S := fun _ => ⊥) (huniv (offHalf S)) (fun _ => le_rfl)
      (k + 1) y = relInclusion (d := T.boundary) (S := fun _ => ⊥) (huniv (offAxis S))
        (fun _ => le_rfl) (k + 1) (t - x) := by
      rw [← hy]
      obtain ⟨y, rfl⟩ := relClass_surjective y
      rfl
    rw [h4, map_sub, hx, sub_zero]
    obtain ⟨w, hw⟩ := exists_boundary_eq_prism_turnLines (R := R) hz
    refine relClass_eq_zero.2 ⟨w, twistedWithin_univ (R := R).ge Submodule.mem_top, ?_⟩
    exact (Submodule.mem_bot R).2 (sub_eq_zero.2 hw.symm)
  obtain ⟨v, rfl⟩ := (exact_connecting_inclusion (d := T.boundary) (fun _ => T.boundary_boundary)
    (T := twistedWithin R univ) (U := twistedWithin R (offHalf S)) (S := fun _ => ⊥)
    (fun _ => bot_le) (huniv _) (k + 1) y).1 h3
  rw [(subsingleton_pairHomology_belowSlice T (k + 1 + 1)).elim v 0, map_zero, map_zero, eq_comm,
    sub_eq_zero] at hy
  exact hy

/-- The full turn about the origin of the plane. -/
def axisTurn (S : Type) [TopologicalSpace S] :
    C(unitInterval × S, S × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) where
  toFun q := (q.2, ⟨!₂[Real.cos (2 * Real.pi * q.1), Real.sin (2 * Real.pi * q.1)], fun h => by
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * q.1)
    have h2 := congrFun (congrArg WithLp.ofLp h)
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at h2
    have h3 := h2 0
    have h4 := h2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3 h4
    rw [h3, h4] at h1
    norm_num at h1⟩)
  continuous_toFun := by fun_prop

/-- The part off the axis in the coordinates of two lines. -/
def offAxisLines (S : Type) [TopologicalSpace S] :
    C(S × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}, (S × ℝ) × ℝ) :=
  ⟨fun p => (planeHomeomorph S).symm (p.1, p.2), by fun_prop⟩

/-- The part off the axis is embedded. -/
theorem isEmbedding_offAxisLines : IsEmbedding (offAxisLines S) :=
  (planeHomeomorph S).symm.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

/-- The range is the part off the axis. -/
theorem range_offAxisLines : range (offAxisLines S) = offAxis S := by
  ext q
  rw [mem_offAxis]
  constructor
  · rintro ⟨p, rfl⟩
    change ((planeHomeomorph S) ((planeHomeomorph S).symm (p.1, p.2.1))).2 ≠ 0
    rw [(planeHomeomorph S).apply_symm_apply]
    exact p.2.2
  · intro h
    exact ⟨(q.1.1, ⟨_, h⟩), (planeHomeomorph S).symm_apply_apply q⟩

/-- The turn sweeps out cycles. -/
theorem prism_axisTurn_mem {z : TwistedChains S R k} (hz : z ∈ trivialCycles S R k) :
    (EdgeTwist.trivial (S × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) R).prism (axisTurn S) k z ∈
      trivialCycles (S × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) R (k + 1) := by
  refine ⟨twistedWithin_univ (R := R).ge Submodule.mem_top, (Submodule.mem_bot R).2 ?_⟩
  refine (boundary_prism_trivial _ hz).trans (sub_eq_zero.2 ?_)
  congr 2
  ext s
  · rfl
  · simp [axisTurn]

/-- **Every class off the origin of the plane that dies in the plane turns about the origin.** -/
theorem exists_prism_axisTurn_eq {x : (EdgeTwist.trivial
      (S × {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) R).Homology univ (k + 1)}
    (hx : (EdgeTwist.trivial (S × EuclideanSpace ℝ (Fin 2)) R).pushHomology
      ((ContinuousMap.id S).prodMap ⟨Subtype.val, continuous_subtype_val⟩) (k + 1) x = 0) :
    ∃ (z : TwistedChains S R k) (hz : z ∈ trivialCycles S R k),
      relClass _ _ _ (k + 1) ⟨_, prism_axisTurn_mem hz⟩ = x := by
  let T := EdgeTwist.trivial ((S × ℝ) × ℝ) R
  have hb := pushSubset_bijective T (isEmbedding_offAxisLines (S := S)) range_offAxisLines (k + 1)
  obtain ⟨z, hz, h⟩ := exists_prism_turnLines_eq (S := S) (R := R) (k := k)
    (x := pushSubset T (offAxisLines S) (fun p _ => range_offAxisLines (S := S) ▸ mem_range_self p)
      (k + 1) x) (by
      obtain ⟨c, rfl⟩ := relClass_surjective x
      obtain ⟨w, -, hw⟩ := relClass_eq_zero.1 hx
      let e : C(S × EuclideanSpace ℝ (Fin 2), (S × ℝ) × ℝ) := (planeHomeomorph S).symm
      refine relClass_eq_zero.2 ⟨pushTwisted R e (k + 2) w,
        twistedWithin_univ (R := R).ge Submodule.mem_top,
        (Submodule.mem_bot R).2 (sub_eq_zero.2 ?_)⟩
      change pushTwisted R (e.comp ((ContinuousMap.id S).prodMap ⟨Subtype.val,
        continuous_subtype_val⟩)) (k + 1) c.1 = T.boundary (k + 1) (pushTwisted R e (k + 2) w)
      refine (pushTwisted_comp e _ c.1).trans (Eq.trans ?_ (T.boundary_pushTwisted e w))
      exact congrArg _ (sub_eq_zero.1 ((Submodule.mem_bot R).1 hw)))
  refine ⟨z, hz, hb.1 (Eq.trans ?_ h)⟩
  refine congrArg (relClass _ _ _ (k + 1)) (Subtype.ext ?_)
  refine (pushTwisted_prism T (offAxisLines S) (axisTurn S) z).trans ?_
  have h2 : (offAxisLines S).comp (axisTurn S) = turnLines S := by
    ext q <;> simp [offAxisLines, axisTurn, turnLines, planeHomeomorph]
  rw [h2]

end HandleCalculus.Gompf
