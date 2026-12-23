/-
Positive tuples of a curve of flags from its positive triples.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.FlagCone
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.FlagTopology
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive triples give positive tuples

A continuous curve of flags all of whose cyclically ordered triples are positive sends every
cyclically ordered tuple to a positive tuple.  In the frame of two of its flags the superdiagonal
coordinates of a third one vanish at the second and are injective in the parameter, so they
increase, and this fixes the signs of the torus elements that relate the frames of the triples.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.superdiagCoord i`: the superdiagonal coordinate of a flag in
  the chart `u ↦ u E⁻`, as a ratio of two minors.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isPositiveTuple_of_triples`: triples give tuples.
-/

open Matrix FockGoncharov Topology Set
open HigherTeichmuller (borelUpper)
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- A frame of the flag `u E⁻`: the columns of `u` in the opposite order. -/
theorem coe_smul_minusFlag (u : GL (Fin m) ℝ) :
    ∃ h : GL (Fin m) ℝ, u • minusFlag m = (h : RealFlag m) ∧
      ∀ a b, (h : Matrix (Fin m) (Fin m) ℝ) a b = (u : Matrix (Fin m) (Fin m) ℝ) a b.rev := by
  refine ⟨u * revFrame, by rw [minusFlag_eq, smul_mk], fun a b => ?_⟩
  rw [Units.val_mul, mul_coe_revFrame]
  rfl

/-- Upper triangular with ones on the diagonal. -/
def IsUnitUpper (u : GL (Fin m) ℝ) : Prop :=
  (∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1) ∧
    (u : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id

/-- The identity is unitriangular. -/
theorem isUnitUpper_one : IsUnitUpper (1 : GL (Fin m) ℝ) :=
  ⟨fun i => by simp, blockTriangular_one⟩

/-- A product of unitriangular matrices is unitriangular. -/
theorem IsUnitUpper.mul {u v : GL (Fin m) ℝ} (hu : IsUnitUpper u) (hv : IsUnitUpper v) :
    IsUnitUpper (u * v) :=
  ⟨fun i => by rw [Units.val_mul, mul_apply_self_of_isUpperTriangular hu.2 hv.2, hu.1, hv.1,
    one_mul], hu.2.mul hv.2⟩

/-- The superdiagonal entries of a product of unitriangular matrices add. -/
theorem IsUnitUpper.mul_superdiag {u v : GL (Fin m) ℝ} (hu : IsUnitUpper u) (hv : IsUnitUpper v)
    {i j : Fin m} (hij : (j : ℕ) = i + 1) :
    ((u * v : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j =
      (u : Matrix (Fin m) (Fin m) ℝ) i j + (v : Matrix (Fin m) (Fin m) ℝ) i j := by
  have hne : i ≠ j := fun e => by simp [e] at hij
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add i j hne]
  · rw [hu.1, hv.1, one_mul, mul_one, add_comm]
  · intro k _ hk
    have h1 := Fin.val_ne_of_ne hk.1
    have h2 := Fin.val_ne_of_ne hk.2
    by_cases h : k < i
    · rw [hu.2 h, zero_mul]
    · rw [Fin.lt_def] at h
      rw [hv.2 (show j < k from Fin.lt_def.2 (by omega)), mul_zero]
  all_goals simp

/-! ### The superdiagonal coordinate -/

/-- The last `m - (i + 1)` rows, decreasing. -/
def coordRows (i : Fin m) (a : Fin (m - (i + 1))) : Fin m :=
  (Fin.castLE (Nat.sub_le _ _) a).rev

/-- The last `m - (i + 1)` rows with row `i + 1` replaced by row `i`. -/
def coordRows' (i : Fin m) (a : Fin (m - (i + 1))) : Fin m :=
  if (coordRows i a : ℕ) = i + 1 then i else coordRows i a

/-- The **superdiagonal coordinate** at `i` of a flag: for the flag `u E⁻` of a unitriangular `u`
it is the entry `u_(i, i + 1)`. -/
noncomputable def superdiagCoord (i : Fin m) (F : RealFlag m) : ℝ :=
  Quotient.liftOn' F
    (fun h : GL (Fin m) ℝ =>
      columnMinor (h : Matrix (Fin m) (Fin m) ℝ) (Nat.sub_le m (i + 1)) (coordRows' i) /
        columnMinor (h : Matrix (Fin m) (Fin m) ℝ) (Nat.sub_le m (i + 1)) (coordRows i))
    fun h h' hh => by
      rw [QuotientGroup.leftRel_apply] at hh
      have hk : m - (i + 1 : ℕ) ≤ m := Nat.sub_le _ _
      obtain ⟨c, hc⟩ := columnMinor_mul_borel (h : Matrix (Fin m) (Fin m) ℝ) hh hk
      have e : (h' : Matrix (Fin m) (Fin m) ℝ) =
          (h : Matrix (Fin m) (Fin m) ℝ) * (h⁻¹ * h' : GL (Fin m) ℝ) := by
        rw [← Units.val_mul, mul_inv_cancel_left]
      have hc0 : c ≠ 0 := by
        rintro rfl
        have h1 := columnMinor_mul ((h'⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
          (h' : Matrix (Fin m) (Fin m) ℝ) hk (Fin.castLE hk)
        rw [Units.inv_mul, columnMinor, submatrix_one _ (Fin.castLE_injective hk), det_one] at h1
        refine one_ne_zero (h1.trans (Finset.sum_eq_zero fun s _ => ?_))
        rw [e, hc, zero_mul, mul_zero]
      rw [e, hc, hc, mul_div_mul_left _ _ hc0]

/-- The coordinate of the flag of a frame. -/
theorem superdiagCoord_mk (i : Fin m) (h : GL (Fin m) ℝ) :
    superdiagCoord i (h : RealFlag m) =
      columnMinor (h : Matrix (Fin m) (Fin m) ℝ) (Nat.sub_le m (i + 1)) (coordRows' i) /
        columnMinor (h : Matrix (Fin m) (Fin m) ℝ) (Nat.sub_le m (i + 1)) (coordRows i) :=
  rfl

/-- The normalising minor of the frame of `u E⁻` is `1`, for upper unitriangular `u`. -/
private theorem columnMinor_coordRows {u h : GL (Fin m) ℝ} (hu : IsUnitUpper u)
    (hh : ∀ a b, (h : Matrix (Fin m) (Fin m) ℝ) a b = (u : Matrix (Fin m) (Fin m) ℝ) a b.rev)
    (i : Fin m) :
    columnMinor (h : Matrix (Fin m) (Fin m) ℝ) (Nat.sub_le m (i + 1)) (coordRows i) = 1 := by
  rw [columnMinor, det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun a _ => by simp [hh, coordRows, hu.1]
  · intro a b hab
    simp only [Matrix.submatrix_apply, hh]
    refine hu.2 ?_
    simpa [coordRows] using hab

/-- **The coordinate on the chart.** -/
theorem superdiagCoord_smul_minusFlag {u : GL (Fin m) ℝ} (hu : IsUnitUpper u) {i j : Fin m}
    (hij : (j : ℕ) = i + 1) :
    superdiagCoord i (u • minusFlag m) = (u : Matrix (Fin m) (Fin m) ℝ) i j := by
  obtain ⟨h, he, hh⟩ := coe_smul_minusFlag u
  rw [he, superdiagCoord_mk, columnMinor_coordRows hu hh, div_one, columnMinor,
    det_of_isLowerTriangular]
  · have hjm : (i : ℕ) + 1 < m := hij ▸ j.isLt
    have hk : m - (i + 1 : ℕ) - 1 < m - (i + 1) := by omega
    rw [Finset.prod_eq_single (⟨_, hk⟩ : Fin (m - (i + 1)))]
    · have hr : coordRows i ⟨_, hk⟩ = j := by
        ext; simp [coordRows, Fin.val_rev]; omega
      simp only [Matrix.submatrix_apply, hh, coordRows', hr, hij, if_true]
      exact congrArg _ hr
    · intro a _ ha
      have hne : (coordRows i a : ℕ) ≠ i + 1 := by
        have := Fin.val_ne_of_ne ha
        simp [coordRows, Fin.val_rev] at this ⊢
        omega
      simp only [Matrix.submatrix_apply, hh, coordRows', if_neg hne]
      exact hu.1 _
    · simp
  · intro a b hab
    simp only [Matrix.submatrix_apply, hh]
    refine hu.2 (show (Fin.castLE (Nat.sub_le _ _) b).rev < coordRows' i a from Fin.lt_def.2 ?_)
    have hab' : (a : ℕ) < b := hab
    have := b.isLt
    rcases eq_or_ne (coordRows i a : ℕ) (i + 1) with h' | h' <;>
      first | rw [coordRows', if_pos h'] | rw [coordRows', if_neg h']
    all_goals simp [coordRows, Fin.val_rev] at h' ⊢; omega

/-- The coordinate is continuous at the flags of the chart. -/
theorem continuousAt_superdiagCoord {u : GL (Fin m) ℝ} (hu : IsUnitUpper u) (i : Fin m) :
    ContinuousAt (superdiagCoord i) (u • minusFlag m) := by
  obtain ⟨h, he, hh⟩ := coe_smul_minusFlag u
  rw [he, ← (QuotientGroup.isOpenQuotientMap_mk).continuousAt_comp_iff]
  have hc : ∀ r : Fin (m - (i + 1)) → Fin m, Continuous fun h : GL (Fin m) ℝ =>
      columnMinor (h : Matrix (Fin m) (Fin m) ℝ) (Nat.sub_le m (i + 1)) r := fun r =>
    (Units.continuous_val.matrix_submatrix _ _).matrix_det
  exact (hc _).continuousAt.div (hc _).continuousAt
    (by rw [columnMinor_coordRows hu hh]; exact one_ne_zero)

/-! ### One triple in a given frame -/

/-- **One triple in a given frame.** If `g` puts the first two flags of a positive triple in
standard position, it puts the third one at `u E⁻` with no superdiagonal entry of `u` zero, and
`u` is totally positive if these entries are positive. -/
theorem exists_unitUpper_of_triple {F₀ F₁ F₂ : RealFlag m} (hF : IsPositiveTuple ![F₀, F₁, F₂])
    {g : GL (Fin m) ℝ} (h₀ : g • F₀ = plusFlag m) (h₁ : g • F₁ = minusFlag m) :
    ∃ u : GL (Fin m) ℝ, IsUnitUpper u ∧ g • F₂ = u • minusFlag m ∧
      (∀ i j : Fin m, (j : ℕ) = i + 1 → (u : Matrix (Fin m) (Fin m) ℝ) i j ≠ 0) ∧
      ((∀ i j : Fin m, (j : ℕ) = i + 1 → 0 < (u : Matrix (Fin m) (Fin m) ℝ) i j) →
        IsTotallyPositiveUnipotent u) := by
  obtain ⟨g', v, hv, hg'⟩ := hF
  have e0 : g' • F₀ = plusFlag m := by simpa using hg' 0
  have e1 : g' • F₁ = minusFlag m := by simpa using hg' 1
  have e2 : g' • F₂ = v 0 • minusFlag m := by simpa [List.range_succ] using hg' 2
  set t := g * g'⁻¹ with ht_def
  have key : ∀ F : RealFlag m, t • g' • F = g • F := fun F => by
    rw [ht_def, smul_smul, inv_mul_cancel_right]
  have hd : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag := isDiag_of_smul_eq_self
    (by rw [← e0, key, h₀, e0]) (by rw [← e1, key, h₁, e1])
  have hne := apply_self_ne_zero_of_isDiag hd
  have hpos : ∀ i j : Fin m, (j : ℕ) = i + 1 → 0 < (v 0 : Matrix (Fin m) (Fin m) ℝ) i j :=
    fun i j hij => IsTotallyPositiveUnipotent.apply_pos (hv 0) (Fin.le_def.2 (by omega))
  refine ⟨t * v 0 * t⁻¹, ⟨fun i => ?_, fun a b hab => ?_⟩,
    by rw [← smul_smul_minusFlag_of_isDiag hd, ← e2, key], fun i j hij => ?_, fun hp => ?_⟩
  · rw [conj_apply_of_isDiag hd, (hv 0).1, mul_one, div_self (hne i)]
  · rw [conj_apply_of_isDiag hd, (hv 0).2.1 hab, mul_zero, zero_div]
  · rw [conj_apply_of_isDiag hd]
    exact div_ne_zero (mul_ne_zero (hne i) (hpos i j hij).ne') (hne j)
  have hd1 : ∀ i j : Fin m, (j : ℕ) = i + 1 → 0 < t i i * t j j := fun i j hij => by
    have h := hp i j hij
    rw [conj_apply_of_isDiag hd, mul_comm (t i i), mul_div_assoc] at h
    rcases div_pos_iff.1 (pos_of_mul_pos_right h (hpos i j hij).le) with h' | h'
    · exact mul_pos h'.1 h'.2
    · exact mul_pos_of_neg_of_neg h'.1 h'.2
  refine isTotallyPositiveUnipotent_conj hd (fun i j => ?_) (hv 0)
  have step : ∀ n (i : Fin m), (i : ℕ) = n → 0 < t ⟨0, i.pos⟩ ⟨0, i.pos⟩ * t i i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [show (⟨0, i.pos⟩ : Fin m) = i from Fin.ext hi.symm]
      exact mul_self_pos.2 (hne i)
    | succ n ih =>
      intro i hi
      have hnm : n < m := by have := i.isLt; omega
      have := mul_pos (ih ⟨n, hnm⟩ rfl) (hd1 ⟨n, hnm⟩ i (by simp [hi]))
      nlinarith [mul_self_pos.2 (hne ⟨n, hnm⟩)]
  nlinarith [mul_pos (step _ i rfl) (step _ j rfl), mul_self_pos.2 (hne ⟨0, i.pos⟩)]

/-! ### Tuples from triples -/

/-- **Positive triples give positive tuples.** -/
theorem isPositiveTuple_of_triples {ξ : ℝ → RealFlag m} (hξ : Continuous ξ)
    (htri : ∀ a b c, a < b → b < c → c < a + Real.pi → IsPositiveTuple ![ξ a, ξ b, ξ c])
    {n : ℕ} (hn : 3 ≤ n) {θ : Fin n → ℝ} (hθ : StrictMono θ)
    (hspan : ∀ i j, θ j < θ i + Real.pi) :
    IsPositiveTuple (ξ ∘ θ) := by
  set x := θ ⟨0, by omega⟩ with hx
  set y := θ ⟨1, by omega⟩
  set z₀ := θ ⟨2, by omega⟩
  have hxy : x < y := hθ (by simp [Fin.lt_def])
  have hyz : y < z₀ := hθ (by simp [Fin.lt_def])
  obtain ⟨g, v, hv, hg⟩ := htri x y z₀ hxy hyz (hspan _ _)
  have g0 : g • ξ x = plusFlag m := by simpa using hg 0
  have g1 : g • ξ y = minusFlag m := by simpa using hg 1
  have g2 : g • ξ z₀ = v 0 • minusFlag m := by simpa [List.range_succ] using hg 2
  set S := Ico y (x + Real.pi)
  have hchart : ∀ z ∈ S, ∃ w : GL (Fin m) ℝ, IsUnitUpper w ∧ g • ξ z = w • minusFlag m := by
    rintro z ⟨hz, hz'⟩
    rcases hz.eq_or_lt with rfl | hz
    · exact ⟨1, isUnitUpper_one, by rw [one_smul, g1]⟩
    · obtain ⟨w, hw, e, -⟩ := exists_unitUpper_of_triple (htri x y z hxy hz hz') g0 g1
      exact ⟨w, hw, e⟩
  set coord : Fin m → ℝ → ℝ := fun i z => superdiagCoord i (g • ξ z) with hcoord
  have hcont : ∀ i, ContinuousOn (coord i) S := fun i z hz => by
    obtain ⟨w, hw, e⟩ := hchart z hz
    refine (ContinuousAt.comp (g := superdiagCoord i) ?_
      ((hξ.const_smul g).continuousAt)).continuousWithinAt
    show ContinuousAt (superdiagCoord i) (g • ξ z)
    rw [e]
    exact continuousAt_superdiagCoord hw i
  have hrel : ∀ z z', z ∈ S → z' ∈ S → z < z' → ∀ P : GL (Fin m) ℝ, IsUnitUpper P →
      g • ξ z = P • minusFlag m → ∃ u, IsUnitUpper u ∧ g • ξ z' = (P * u) • minusFlag m ∧
        (∀ i j : Fin m, (j : ℕ) = i + 1 →
          (u : Matrix (Fin m) (Fin m) ℝ) i j = coord i z' - coord i z ∧
            (u : Matrix (Fin m) (Fin m) ℝ) i j ≠ 0) ∧
        ((∀ i j : Fin m, (j : ℕ) = i + 1 → 0 < (u : Matrix (Fin m) (Fin m) ℝ) i j) →
          IsTotallyPositiveUnipotent u) := by
    intro z z' hz hz' hlt P hP hPz
    have hfix : P⁻¹ • plusFlag m = plusFlag m :=
      inv_smul_eq_iff.2 ((smul_plusFlag_eq_self_iff P).2 hP.2).symm
    obtain ⟨u, hu, e, hne, htp⟩ := exists_unitUpper_of_triple (g := P⁻¹ * g)
      (htri x z z' (hxy.trans_le hz.1) hlt hz'.2)
      (by rw [mul_smul, g0, hfix]) (by rw [mul_smul, hPz, inv_smul_smul])
    have e' : g • ξ z' = (P * u) • minusFlag m := by
      rw [mul_smul, ← e, mul_smul, smul_inv_smul]
    refine ⟨u, hu, e', fun i j hij => ⟨?_, hne i j hij⟩, htp⟩
    simp only [hcoord, e', hPz, superdiagCoord_smul_minusFlag hP hij,
      superdiagCoord_smul_minusFlag (hP.mul hu) hij, hP.mul_superdiag hu hij]
    ring
  have hmono : ∀ i j : Fin m, (j : ℕ) = i + 1 → StrictMonoOn (coord i) S := by
    intro i j hij a ha b hb hab
    set M := max b z₀
    have hM : M ∈ S := ⟨le_max_of_le_right hyz.le, max_lt hb.2 (hspan _ _)⟩
    have hyS : y ∈ S := ⟨le_rfl, hspan _ _⟩
    have hsub : Icc y M ⊆ S := fun w hw => ⟨hw.1, hw.2.trans_lt hM.2⟩
    have hinj : InjOn (coord i) (Icc y M) := by
      intro p hp q hq hpq
      by_contra hne
      wlog hlt : p < q generalizing p q
      · exact this hq hp hpq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
      obtain ⟨P, hP, hPp⟩ := hchart p (hsub hp)
      obtain ⟨u, -, -, hu, -⟩ := hrel p q (hsub hp) (hsub hq) hlt P hP hPp
      exact (hu i j hij).2 (by rw [(hu i j hij).1, hpq, sub_self])
    have h0 : coord i y < coord i z₀ := by
      simp only [hcoord, g1, g2, superdiagCoord_smul_minusFlag ⟨(hv 0).1, (hv 0).2.1⟩ hij]
      rw [← one_smul (GL (Fin m) ℝ) (minusFlag m),
        superdiagCoord_smul_minusFlag isUnitUpper_one hij,
        Units.val_one, Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)]
      exact IsTotallyPositiveUnipotent.apply_pos (hv 0) (Fin.le_def.2 (by omega))
    rcases ((hcont i).mono hsub).strictMonoOn_of_injOn_Icc' (hyz.le.trans (le_max_right _ _)) hinj
      with h | h
    · exact h ⟨ha.1, (hab.le.trans (le_max_left _ _))⟩ ⟨hb.1, le_max_left _ _⟩ hab
    · exact absurd (h ⟨le_rfl, hyz.le.trans (le_max_right _ _)⟩ ⟨hyz.le, le_max_right _ _⟩ hyz)
        h0.asymm
  have main : ∀ N, N + 1 < n → ∃ u : ℕ → GL (Fin m) ℝ, (∀ k, IsTotallyPositiveUnipotent (u k)) ∧
      IsUnitUpper ((List.range N).map u).prod ∧ ∀ k ≤ N, ∀ hk : k + 1 < n,
        g • ξ (θ ⟨k + 1, hk⟩) = ((List.range k).map u).prod • minusFlag m := by
    intro N
    induction N with
    | zero =>
      exact fun _ => ⟨fun _ => v 0, fun _ => hv 0, by simpa using isUnitUpper_one, fun k hk _ => by
        obtain rfl := Nat.le_zero.1 hk
        simpa using g1⟩
    | succ N ih =>
      intro hN
      obtain ⟨u, hu, hP, hval⟩ := ih (by omega)
      have hmem : ∀ k (hk : k + 1 < n), θ ⟨k + 1, hk⟩ ∈ S := fun k hk =>
        ⟨hθ.monotone (by simp [Fin.le_def]), hspan _ _⟩
      have hlt : θ ⟨N + 1, by omega⟩ < θ ⟨N + 1 + 1, hN⟩ := hθ (by simp [Fin.lt_def])
      obtain ⟨w, hw, ew, hwij, htp⟩ :=
        hrel _ _ (hmem N (by omega)) (hmem (N + 1) hN) hlt _ hP (hval N le_rfl _)
      have hwtp := htp fun i j hij => by
        rw [(hwij i j hij).1, sub_pos]
        exact hmono i j hij (hmem N (by omega)) (hmem (N + 1) hN) hlt
      have hrange : ∀ k ≤ N, (List.range k).map (Function.update u N w) = (List.range k).map u :=
        fun k hk => List.map_congr_left fun a ha => Function.update_of_ne
          (by have := List.mem_range.1 ha; omega) _ _
      have hlast : ((List.range (N + 1)).map (Function.update u N w)).prod =
          ((List.range N).map u).prod * w := by
        rw [List.range_succ, List.map_append, List.prod_append, hrange N le_rfl]
        simp
      refine ⟨Function.update u N w, fun k => ?_, hlast ▸ hP.mul hw, fun k hk hk' => ?_⟩
      · rcases eq_or_ne k N with rfl | hk
        · simpa using hwtp
        · simpa [hk] using hu k
      · rcases Nat.lt_or_ge N k with h | h
        · obtain rfl : k = N + 1 := by omega
          rw [hlast, ew]
        · rw [hrange k h, hval k h hk']
  obtain ⟨u, hu, -, hval⟩ := main (n - 2) (by omega)
  refine ⟨g, u, hu, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
  · rw [if_pos h, Function.comp_apply, show k = ⟨0, by omega⟩ from Fin.ext h]
    exact g0
  · rw [if_neg (by omega), ← hval (k - 1) (by omega) (by omega), Function.comp_apply]
    congr 3
    ext
    simp
    omega

end GarsideBaxter.HigherTeichmuller
