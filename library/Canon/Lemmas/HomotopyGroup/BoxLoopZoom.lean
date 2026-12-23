import Canon.Lemmas.HomotopyGroup.BoxLoop

/-!
# Every loop in a collapsed cube is a box loop

Let `ℓ : I^k → T` be a generalized loop onto a Hausdorff space that identifies two points only
when both lie on the boundary of the cube, so that `T` is the cube with its boundary collapsed.
Every generalized loop `f : I^k → T` is then homotopic to the loop of an admissible pair
`(A, g)`: zooming in on the half cube around the centre is a self-map of `T` homotopic to the
identity, and its composite with `f` is given on the preimage `A` of the half cube by a map to
Euclidean space and sends the rest of the cube to the base point.

## Main results

* `BoxLoop.exists_lift_of_collapse`: maps out of `P × I^k` that do not depend on the point of the
  boundary of the cube descend to `P × T`.
* `BoxLoop.exists_homotopic_loop`: every loop is homotopic to the loop of an admissible pair.
-/

open Set
open scoped unitInterval Topology Topology.Homotopy

namespace BoxLoop

variable {k : ℕ}

/-- The centred coordinates `x ↦ 2 x - 1` of the cube, with values in `[-1, 1]^k`. -/
def centre (x : Fin k → I) : Fin k → ℝ :=
  fun i => 2 * (x i : ℝ) - 1

/-- The centred coordinates `x ↦ 2 x - 1` of the cube are continuous. -/
theorem continuous_centre : Continuous (centre : (Fin k → I) → Fin k → ℝ) :=
  continuous_pi fun i =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const

/-- The squashing map takes the centred coordinates of a point of the cube back to the point. -/
theorem squash_centre_eq (x : Fin k → I) : squash (centre x) = x :=
  squash_centre x

/-- The centred coordinates of a point of the cube have norm at most one. -/
theorem norm_centre_le (x : Fin k → I) : ‖centre x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h0 := (x i).2.1
  have h1 := (x i).2.2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> simp only [centre] <;> linarith

/-- The centred coordinates of a point of the boundary of the cube have sup norm one. -/
theorem norm_centre_of_mem_boundary {x : Fin k → I} (hx : x ∈ Cube.boundary (Fin k)) :
    ‖centre x‖ = 1 := by
  refine le_antisymm (norm_centre_le x) ?_
  obtain ⟨i, hi⟩ := hx
  refine le_trans ?_ (norm_le_pi_norm (centre x) i)
  rw [Real.norm_eq_abs]
  rcases hi with hi | hi
  · simp [centre, hi]
  · simp [centre, hi]
    norm_num

/-- The clamping map `ℝ^k → I^k`, which cuts every coordinate off at `0` and `1`. -/
noncomputable def clamp (z : Fin k → ℝ) : Fin k → I :=
  fun i => projIcc 0 1 zero_le_one (z i)

/-- The clamping map `ℝ^k → I^k` is continuous. -/
theorem continuous_clamp : Continuous (clamp : (Fin k → ℝ) → Fin k → I) :=
  continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)

/-- The clamping map fixes the points of the cube. -/
theorem clamp_coe (x : Fin k → I) : clamp (fun i => (x i : ℝ)) = x := by
  funext i
  exact projIcc_val zero_le_one (x i)

/-- The clamping map takes a point of `ℝ^k` with a coordinate that is at most `0` or at least `1`
into the boundary of the cube. -/
theorem clamp_mem_boundary {z : Fin k → ℝ} {i : Fin k} (hi : z i ≤ 0 ∨ 1 ≤ z i) :
    clamp z ∈ Cube.boundary (Fin k) :=
  ⟨i, hi.imp (fun h => projIcc_of_le_left zero_le_one h)
    (fun h => projIcc_of_right_le zero_le_one h)⟩

section Collapse

variable {T : Type*} [TopologicalSpace T] {y : T}

/-- A loop sends to the base point every point whose centred coordinates, multiplied by `c`, have
norm at least one. -/
theorem apply_squash_smul_centre (ℓ : Ω^ (Fin k) T y) {c : ℝ} (hc : 0 ≤ c) {u : Fin k → I}
    (h : 1 ≤ c * ‖centre u‖) : ℓ (squash (c • centre u)) = y :=
  ℓ.2 _ (squash_mem_boundary (by rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]))

variable [T2Space T]

/-- Let `ℓ : I^k → T` be a loop onto a Hausdorff space that identifies two points only when both
lie on the boundary of the cube, and let `P` be a compact Hausdorff space.  A map out of
`P × I^k` whose value at `(p, u)` does not depend on the point `u` of the boundary of the cube
descends to `P × T`. -/
theorem exists_lift_of_collapse (ℓ : Ω^ (Fin k) T y) (hsurj : Function.Surjective ℓ)
    (hinj : ∀ u u', ℓ u = ℓ u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u')
    {P Z : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P] [TopologicalSpace Z]
    (φ : C(P × (Fin k → I), Z))
    (hφ : ∀ p u u', u ∈ Cube.boundary (Fin k) → u' ∈ Cube.boundary (Fin k) →
      φ (p, u) = φ (p, u')) :
    ∃ ψ : C(P × T, Z), ∀ p u, ψ (p, ℓ u) = φ (p, u) := by
  let Q : C(P × (Fin k → I), P × T) :=
    ⟨fun p => (p.1, ℓ p.2), continuous_fst.prodMk (ℓ.1.continuous.comp continuous_snd)⟩
  have hQs : Function.Surjective Q := by
    rintro ⟨p, t⟩
    obtain ⟨u, hu⟩ := hsurj t
    exact ⟨(p, u), Prod.ext rfl hu⟩
  have hQ : Topology.IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  have hfac : Function.FactorsThrough φ Q := by
    rintro ⟨p, u⟩ ⟨p', u'⟩ hp
    have hpp : p = p' := congrArg Prod.fst hp
    have hu : ℓ u = ℓ u' := congrArg Prod.snd hp
    subst hpp
    rcases hinj u u' hu with ⟨hb, hb'⟩ | rfl
    · exact hφ p u u' hb hb'
    · rfl
  exact ⟨hQ.lift φ hfac, fun p u =>
    congrArg (fun F : C(P × (Fin k → I), Z) => F (p, u)) (hQ.lift_comp φ hfac)⟩

/-- Let `ℓ : I^k → T` be a loop onto a Hausdorff space that identifies two points only when both
lie on the boundary of the cube.  A map out of the cube that is constant on the boundary descends
to `T`. -/
theorem exists_lift_of_collapse' (ℓ : Ω^ (Fin k) T y) (hsurj : Function.Surjective ℓ)
    (hinj : ∀ u u', ℓ u = ℓ u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u')
    {Z : Type*} [TopologicalSpace Z] (φ : C(Fin k → I, Z))
    (hφ : ∀ u u', u ∈ Cube.boundary (Fin k) → u' ∈ Cube.boundary (Fin k) → φ u = φ u') :
    ∃ ψ : C(T, Z), ∀ u, ψ (ℓ u) = φ u := by
  obtain ⟨ψ, hψ⟩ := exists_lift_of_collapse ℓ hsurj hinj (P := Unit)
    (φ.comp ⟨Prod.snd, continuous_snd⟩) fun _ u u' hu hu' => hφ u u' hu hu'
  exact ⟨ψ.comp ⟨fun t => ((), t), continuous_const.prodMk continuous_id⟩, fun u => hψ () u⟩

/-- **Zoom.** Let `ℓ : I^k → T` be a loop onto a Hausdorff space that identifies two points only
when both lie on the boundary of the cube.  Every loop `f : I^k → T` is homotopic to the loop of
an admissible pair `(A, g)`: here `A` is the set of the points of the cube that `f` sends into
the image of the half cube around the centre, and on `A` the map `g` is twice the centred
coordinates of the value of `f`. -/
theorem exists_homotopic_loop (ℓ : Ω^ (Fin k) T y) (hsurj : Function.Surjective ℓ)
    (hinj : ∀ u u', ℓ u = ℓ u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u')
    (f : Ω^ (Fin k) T y) :
    ∃ (A : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → Fin k → ℝ) (h : IsAdmissible A g),
      GenLoop.Homotopic f (loop ℓ h) := by
  -- the norm of the centred coordinates, as a function on `T`
  obtain ⟨ν, hν⟩ := exists_lift_of_collapse' ℓ hsurj hinj
    (⟨fun x => ‖centre x‖, continuous_centre.norm⟩ : C(Fin k → I, ℝ))
    fun u u' hu hu' =>
      (norm_centre_of_mem_boundary hu).trans (norm_centre_of_mem_boundary hu').symm
  -- twice the centred coordinates on the half cube, cut off towards the boundary
  obtain ⟨G, hG⟩ := exists_lift_of_collapse' ℓ hsurj hinj
    (⟨fun x => (4 * min (1 / 2) (1 - ‖centre x‖)) • centre x,
      (continuous_const.mul (continuous_const.min
        (continuous_const.sub continuous_centre.norm))).smul continuous_centre⟩ :
      C(Fin k → I, Fin k → ℝ))
    fun u u' hu hu' => by
      simp [norm_centre_of_mem_boundary hu, norm_centre_of_mem_boundary hu']
  have hh : Continuous fun z : Fin k → ℝ => ν (f (clamp z)) :=
    ν.continuous.comp (f.1.continuous.comp continuous_clamp)
  have hcl : IsClosed (Icc (0 : Fin k → ℝ) 1 ∩ {z | ν (f (clamp z)) ≤ 1 / 2}) :=
    isClosed_Icc.inter (isClosed_le hh continuous_const)
  have hA : IsAdmissible (Icc (0 : Fin k → ℝ) 1 ∩ {z | ν (f (clamp z)) ≤ 1 / 2})
      fun z => G (f (clamp z)) := by
    refine ⟨hcl, inter_subset_left, G.continuous.comp (f.1.continuous.comp continuous_clamp),
      fun z hz => ?_⟩
    have hzA := hcl.frontier_subset hz
    have hnu : ν (f (clamp z)) = 1 / 2 := by
      refine (lt_or_eq_of_le hzA.2).resolve_left fun hlt => hz.2 ?_
      have hcoord : ∀ i, z i ∈ Ioo (0 : ℝ) 1 := by
        intro i
        by_contra hi
        have hb : clamp z ∈ Cube.boundary (Fin k) := by
          refine clamp_mem_boundary (i := i) ?_
          by_contra hcon
          exact hi ⟨not_le.1 fun h => hcon (Or.inl h), not_le.1 fun h => hcon (Or.inr h)⟩
        have h1 : ν (f (clamp z)) = 1 := by
          rw [GenLoop.boundary f _ hb, ← GenLoop.boundary ℓ _ hb, hν]
          exact norm_centre_of_mem_boundary hb
        linarith
      refine interior_maximal ?_ ((isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).inter
        (isOpen_lt hh continuous_const)) ⟨fun i _ => hcoord i, hlt⟩
      rintro w ⟨hw, hw'⟩
      exact ⟨⟨fun i => (hw i trivial).1.le, fun i => (hw i trivial).2.le⟩,
        (le_of_lt hw' : ν (f (clamp w)) ≤ 1 / 2)⟩
    obtain ⟨x, hx⟩ := hsurj (f (clamp z))
    rw [← hx, hν] at hnu
    change ‖centre x‖ = 1 / 2 at hnu
    show 1 ≤ ‖G (f (clamp z))‖
    rw [← hx, hG]
    change 1 ≤ ‖(4 * min (1 / 2) (1 - ‖centre x‖)) • centre x‖
    rw [norm_smul, hnu]
    norm_num
  refine ⟨_, _, hA, ?_⟩
  -- the zoom homotopy on `T`
  obtain ⟨ZZ, hZZ⟩ := exists_lift_of_collapse ℓ hsurj hinj (P := I)
    (⟨fun p => ℓ (squash ((1 + (p.1 : ℝ)) • centre p.2)),
      ℓ.1.continuous.comp (continuous_squash.comp
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_centre.comp continuous_snd)))⟩ : C(I × (Fin k → I), T))
    fun s u u' hu hu' =>
      (apply_squash_smul_centre ℓ (by linarith [s.2.1])
        (by rw [norm_centre_of_mem_boundary hu]; linarith [s.2.1])).trans
      (apply_squash_smul_centre ℓ (by linarith [s.2.1])
        (by rw [norm_centre_of_mem_boundary hu']; linarith [s.2.1])).symm
  have hZZ' : ∀ (s : I) (u : Fin k → I),
      ZZ (s, ℓ u) = ℓ (squash ((1 + (s : ℝ)) • centre u)) := hZZ
  refine ⟨{
    toFun := fun p => ZZ (p.1, f p.2)
    continuous_toFun :=
      ZZ.continuous.comp (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_
    prop' := fun s x hx => ?_ }⟩
  · obtain ⟨u, hu⟩ := hsurj (f x)
    show ZZ (0, f x) = f x
    rw [← hu, hZZ']
    simp [squash_centre_eq]
  · obtain ⟨u, hu⟩ := hsurj (f x)
    show ZZ (1, f x) = loop ℓ hA x
    rw [loop_apply, ← hu, hZZ']
    by_cases hle : ‖centre u‖ ≤ 1 / 2
    · have hmem : (fun i => (x i : ℝ)) ∈
          Icc (0 : Fin k → ℝ) 1 ∩ {z | ν (f (clamp z)) ≤ 1 / 2} := by
        refine ⟨⟨fun i => (x i).2.1, fun i => (x i).2.2⟩, ?_⟩
        show ν (f (clamp fun i => (x i : ℝ))) ≤ 1 / 2
        rw [clamp_coe, ← hu, hν]
        exact hle
      rw [map_of_mem ℓ hmem, clamp_coe, ← hu, hG]
      have e : 4 * min (1 / 2) (1 - ‖centre u‖) = 1 + ((1 : I) : ℝ) := by
        rw [min_eq_left (by linarith)]
        norm_num
      show ℓ (squash ((1 + ((1 : I) : ℝ)) • centre u)) =
        ℓ (squash ((4 * min (1 / 2) (1 - ‖centre u‖)) • centre u))
      rw [e]
    · have hnmem : (fun i => (x i : ℝ)) ∉
          Icc (0 : Fin k → ℝ) 1 ∩ {z | ν (f (clamp z)) ≤ 1 / 2} := by
        intro hmem
        have h2 : ν (f (clamp fun i => (x i : ℝ))) ≤ 1 / 2 := hmem.2
        rw [clamp_coe, ← hu, hν] at h2
        exact hle h2
      rw [map_of_notMem ℓ hnmem]
      have h1 : ((1 : I) : ℝ) = 1 := rfl
      rw [h1]
      exact apply_squash_smul_centre ℓ (by norm_num) (by linarith [not_le.1 hle])
  · show ZZ (s, f x) = f x
    rw [GenLoop.boundary f x hx, ← GenLoop.boundary ℓ x hx, hZZ', GenLoop.boundary ℓ x hx]
    exact apply_squash_smul_centre ℓ (by linarith [s.2.1])
      (by rw [norm_centre_of_mem_boundary hx]; linarith [s.2.1])

end Collapse

end BoxLoop
