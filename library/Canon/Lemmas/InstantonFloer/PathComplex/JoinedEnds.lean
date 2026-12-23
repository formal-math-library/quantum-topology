/-
Paths of connections which are joined to an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.LateForms
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.StripGain

/-!
# Paths of connections joined to an end

A connection over a four-orbifold tends to a connection of the slice on an end.  A path of
connections over the cylinder which starts at this limit is joined to it far out on the end.  The
new connection has the end of the path as its limit, and its linearised equations split into those
of the old connection and those of the path.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isField_extend`: connections over an end
  are extended by zero.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLimits.exists_joined`: **a path is joined to an
  end.**
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open InstantonKnot (ImaginaryForm IsSplitting pathForm liftForm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {k : κ} [J.Boundaryless]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **A connection over an end** which is zero up to a positive time is extended by zero. -/
theorem exists_isField_extend {U : ℝ × (N k).Slice → FormSpace}
    (hU : (N k).bundle.cylinder.theory.IsField U) {s : ℝ} (hs : 0 < s)
    (h0 : ∀ p, ε k * p.1 ≤ s → U p = 0) : ∃ u, F.theory.IsField u ∧
      (∀ p : ℝ × (N k).Slice, 0 < ε k * p.1 → u ((W.endAt k).map p) = U p) ∧
        ∀ x ∉ (W.endAt k).map.target, u x = 0 := by
  classical
  let u (x : M) : FormSpace := if x ∈ (W.endAt k).map.target then U ((W.endAt k).map.symm x) else 0
  have h1 {x : M} (hx : x ∉ (W.endAt k).map.target) : u x = 0 := if_neg hx
  have h2 (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) : u ((W.endAt k).map p) = U p := by
    have hp' := ((W.endAt k).mem_source_map p).2 hp
    exact (if_pos ((W.endAt k).map.map_source hp')).trans
      (congrArg U ((W.endAt k).map.left_inv hp'))
  have h3 (x : M) : u x = 0 ∨ ∃ p : ℝ × (N k).Slice, 0 < ε k * p.1 ∧ (W.endAt k).map p = x := by
    by_cases hx : x ∈ (W.endAt k).map.target
    · exact .inr ⟨_, ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target hx),
        (W.endAt k).map.right_inv hx⟩
    · exact .inl (h1 hx)
  obtain ⟨C, hC⟩ := hU.2
  refine ⟨u, ⟨⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩, |C|, fun x => ?_⟩, h2,
    fun x hx => h1 hx⟩
  · by_cases hx : x ∈ (W.endAt k).map.target
    · have hp := (W.endAt k).map.map_target hx
      rw [← (W.endAt k).map.right_inv hx]
      refine ((W.endAt k).isIdentification.forms.isSmoothAt_comp_iff hp).1
        ((hU.1.1.isSmoothAt _).congr_of_eventuallyEq ?_)
      filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq
      exact h2 q (((W.endAt k).mem_source_map q).1 hq)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      rcases lt_or_ge (W.time x) s with hx' | hx'
      · filter_upwards [(isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const).mem_nhds
          hx'] with z hz
        rcases h3 z with h4 | ⟨p, hp, rfl⟩
        · exact h4
        · have h5 : W.time ((W.endAt k).map p) = ε k * p.1 :=
            W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 hp)
          exact (h2 p hp).trans (h0 p (h5 ▸ le_of_lt hz))
      · obtain ⟨j, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hs.trans_le hx')
        have hj : j ≠ k := by
          rintro rfl
          exact hx ((W.endAt j).map.map_source hp)
        filter_upwards [(W.endAt j).map.open_target.mem_nhds ((W.endAt j).map.map_source hp)]
          with z hz
        exact h1 (disjoint_left.1 (W.isEndSystem.disjoint hj) hz)
  · rcases h3 x with h4 | ⟨p, hp, rfl⟩
    · simp [h4]
    · rw [h2 p hp]
      exact hU.1.2 p i
  · rcases h3 x with h4 | ⟨p, hp, rfl⟩
    · rw [h4, norm_zero]
      exact abs_nonneg C
    · rw [h2 p hp]
      exact (hC p).trans (le_abs_self C)

/-- A path which is constant outside of a bounded interval is bounded. -/
theorem exists_norm_pathForm_le {N : SliceDatum J} {e : ℝ} (he : e * e = 1)
    {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : N.bundle.IsConnectionPath b)
    {x y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : ℝ} (h₀ : ∀ t, e * t ≤ -R → b t = x)
    (h₁ : ∀ t, R ≤ e * t → b t = y) : ∃ C, ∀ p, ‖pathForm b p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := -|R|) (b := |R|)).prod isCompact_univ).image
    hb.isConnection_pathForm.1.continuous_norm).bddAbove
  have h2 {t : ℝ} (ht : t ∈ Icc (-|R|) |R|) (y : N.Slice) : ‖pathForm b (t, y)‖ ≤ C :=
    hC (mem_image_of_mem _ ⟨ht, mem_univ y⟩)
  have h3 : e * |R| ∈ Icc (-|R|) |R| ∧ -(e * |R|) ∈ Icc (-|R|) |R| := by
    rcases mul_self_eq_one_iff.1 he with e | e <;> rw [e] <;> constructor <;>
      constructor <;> linarith [abs_nonneg R]
  have h4 : e * (e * |R|) = |R| := by rw [← mul_assoc, he, one_mul]
  have h5 {s t : ℝ} (h : b s = b t) (z : N.Slice) : ‖pathForm b (s, z)‖ = ‖pathForm b (t, z)‖ := by
    simp only [pathForm, h]
  refine ⟨C, fun ⟨t, z⟩ => ?_⟩
  rcases le_or_gt (e * t) (-|R|) with h6 | h6
  · exact (h5 ((h₀ t (by linarith [le_abs_self R])).trans
      (h₀ _ (by linarith [le_abs_self R])).symm) z).trans_le (h2 h3.2 z)
  rcases le_or_gt |R| (e * t) with h7 | h7
  · exact (h5 ((h₁ t (by linarith [le_abs_self R])).trans
      (h₁ _ (by linarith [le_abs_self R])).symm) z).trans_le (h2 h3.1 z)
  · refine h2 ?_ z
    rcases mul_self_eq_one_iff.1 he with e | e <;> rw [e] at h6 h7 <;> constructor <;> linarith

variable [T2Space M] [Finite κ] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ}
  {B B' : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : M → FormSpace}
  {b : ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : ℝ}

/-- **A path is joined to an end** of a connection.  It starts at the limit of the connection there
and goes to the new limit, and it is constant outside of a bounded interval. -/
theorem HasLimits.exists_joined (h : W.HasLimits B A) (hP : P.IsCylindrical W)
    (hl : P.metric l = 1) (hA : F.theory.IsField A) (hB : (N k).bundle.IsConnection (B k))
    (hb : (N k).bundle.IsConnectionPath b) (h₀ : ∀ t, ε k * t ≤ -R → b t = B k)
    (h₁ : ∀ t, R ≤ ε k * t → b t = B' k) (h₂ : ∀ j, j ≠ k → B' j = B j) (c : ℝ) :
    ∃ u : ℝ → M → FormSpace, (∀ᶠ t in atTop, F.theory.IsField (A + u t) ∧ W.HasLimits B' (A + u t) ∧
        (∀ p : ℝ × (N k).Slice, 0 < ε k * p.1 → u t ((W.endAt k).map p) =
          liftForm (b (p.1 + c - ε k * t) p.2 - B k p.2)) ∧
        ∀ x ∉ (W.endAt k).map.target, u t x = 0) ∧
      IsSplitting atTop (W.pieces k) (fun a => P.operator l (A + u (2 * a + 3 + ε k * c)))
        ((P.operator l A).prodMap (((N k).family Unit).operator () (pathForm b))) := by
  have hk := W.sign_mul_self k
  have hadd {A B : M → FormSpace} (hA : F.theory.IsField A) (hB : F.theory.IsField B) :
      F.theory.IsField (A + B) := by
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact ⟨hA.1.add hB.1, a + b, fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩
  -- the form over the cylinder
  let g (t s : ℝ) (y : (N k).Slice) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    b (s + c - ε k * t) y - B k y
  have hg (t : ℝ) : (N k).bundle.IsConnectionPath (g t) := by
    convert (hb.comp_add (c - ε k * t)).add (hB.path.const_smul (-1)) using 1
    funext s y
    simp [g, sub_eq_add_neg, add_assoc]
  have e (t s : ℝ) : ε k * (s + c - ε k * t) = ε k * s + ε k * c - t := by
    linear_combination -t * hk
  have hg0 {t s : ℝ} (hs : ε k * s ≤ t - R - ε k * c) : g t s = 0 := funext fun y =>
    sub_eq_zero.2 (congrFun (h₀ _ (by linarith [e t s])) y)
  have hg1 {t s : ℝ} (hs : t + R - ε k * c ≤ ε k * s) (y : (N k).Slice) :
      g t s y = B' k y - B k y :=
    congrArg (· - B k y) (congrFun (h₁ _ (by linarith [e t s])) y)
  have hU (t : ℝ) : (N k).bundle.cylinder.theory.IsField (pathForm (g t)) := by
    refine ⟨(hg t).isConnection_pathForm, exists_norm_pathForm_le hk (hg t) (x := 0)
      (y := fun y => B' k y - B k y) (R := |t| + |R| + |ε k * c|) (fun s hs => hg0 ?_)
      fun s hs => funext (hg1 ?_)⟩
    · linarith [neg_abs_le t, le_abs_self R, le_abs_self (ε k * c)]
    · linarith [le_abs_self t, le_abs_self R, neg_abs_le (ε k * c)]
  choose! u hu hu' hu0 using fun (t : ℝ) (ht : R + ε k * c + 1 ≤ t) =>
    exists_isField_extend (W := W) (hU t) one_pos fun p hp => by
      have h3 : g t p.1 p.2 = 0 := congrFun (hg0 (by linarith)) p.2
      simp only [pathForm, h3]
      exact PiLp.ext (Fin.cases rfl fun i => rfl)
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (R + ε k * c + 1)] with t ht
    refine ⟨hadd hA (hu t ht), ?_, hu' t ht, hu0 t ht⟩
    obtain ⟨A₀, R', hA₀, hn, h⟩ := h
    refine ⟨A₀ + u t, max (max R' 0) (t + R - ε k * c), hA₀.add (hu t ht).1, ⟨?_, ?_⟩,
      fun j s y hj => ?_⟩
    · simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hn.memLp_two
    · simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hn.exists_norm_le
    · rw [max_lt_iff, max_lt_iff] at hj
      rw [Pi.add_apply, h j s y hj.1.1]
      rcases eq_or_ne j k with rfl | hjk
      · rw [hu' t ht (s, y) hj.1.2]
        refine PiLp.ext (Fin.cases (add_zero 0) fun i => ?_)
        exact (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => B j y i + a i)
          (hg1 hj.2.le y)).trans (add_sub_cancel _ _)
      · rw [hu0 t ht, add_zero, h₂ j hjk]
        exact disjoint_left.1 (W.isEndSystem.disjoint hjk)
          ((W.endAt j).map.map_source (((W.endAt j).mem_source_map (s, y)).2 hj.1.2))
  · obtain ⟨A₀, R', hA₀, hn, h⟩ := h
    have h3 : ∀ᶠ r : Ioi (0 : ℝ) in atTop, max 1 (8 * |R|) ≤ r := by
      filter_upwards [eventually_ge_atTop (⟨max 1 (8 * |R|), by simp⟩ : Ioi (0 : ℝ))] with r hr
        using hr
    have h4 {r : ℝ} (hr : max 1 (8 * |R|) ≤ r) : R + ε k * c + 1 ≤ 2 * r + 3 + ε k * c := by
      linarith [le_abs_self R, (le_max_right _ _).trans hr, abs_nonneg R]
    refine isSplitting_operator_add hP (fun x => by rw [hl]; rfl) hA hA₀ hn (h k)
      ⟨hb.isConnection_pathForm, exists_norm_pathForm_le hk hb h₀ h₁⟩ ?_ ?_ ?_
    · exact h3.mono fun r hr => hu _ (h4 hr)
    · filter_upwards [h3] with r hr x hx
      by_cases h5 : x ∈ (W.endAt k).map.target
      · have h6 := ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target h5)
        have h7 := hx _ h6 ((W.endAt k).map.right_inv h5)
        have h8 := hu' _ (h4 hr) _ h6
        rw [(W.endAt k).map.right_inv h5] at h8
        have h9 := hg0 (t := 2 * r + 3 + ε k * c) (s := ((W.endAt k).map.symm x).1) (by
          linarith [le_abs_self R, (le_max_right _ _).trans hr, abs_nonneg R])
        rw [h8]
        simp only [pathForm, h9]
        exact PiLp.ext (Fin.cases rfl fun i => rfl)
      · exact hu0 _ (h4 hr) x h5
    · filter_upwards [h3] with r hr p hp
      rw [hu' _ (h4 hr) p (lt_trans (by linarith [show (0 : ℝ) < r from r.2]) hp)]
      have h5 : p.1 + c - ε k * (2 * r + 3 + ε k * c) = p.1 - ε k * (2 * r + 3) := by
        linear_combination -c * hk
      simp only [pathForm, g, h5]
      exact PiLp.ext (Fin.cases (sub_zero 0).symm fun i => rfl)

end FurtherProofs.Orbifold.QuaternionBundle.Ends
