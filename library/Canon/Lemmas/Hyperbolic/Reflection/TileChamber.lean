/-
A fundamental domain for the group of a class of forgotten planes on its filled domain.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CapFeet
import Canon.Lemmas.Hyperbolic.Reflection.TileSimplyConnected
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport

/-!
# The chamber in a filled domain

The caps and corners of a class of forgotten planes on the positive sides of the kept planes
orthogonal to it meet every orbit of the group of the class in its filled domain.  An element
moving a point of this chamber into it is a symmetry times reflections in planes through the point,
and finitely many translates cover a neighbourhood of a point: inside a cap only finitely many
orthogonal planes come near, and near a corner all planes but those of its square are positive.

## Main definitions and results

* `Hyperbolic.RightAngledWalls.tileChamber`: the chamber.
* `Hyperbolic.RightAngledWalls.IsForgottenClass.exists_eq_mul_of_nonneg`: the identifications.
* `Hyperbolic.RightAngledWalls.IsForgottenClass.exists_sphereMap_eq`: every orbit meets it.
* `Hyperbolic.RightAngledWalls.eventually_nonneg_of_mem_corners`: near a corner.
* `Hyperbolic.RightAngledWalls.IsForgottenClass.exists_finite_cover`: finitely many translates
  around a point.
-/

open Filter Topology Set
open scoped OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- Orthogonal future null vectors have the same point. -/
private theorem eq_of_lorentz_nullLift_eq_zero {x y : OnePoint ℂ}
    (h : lorentz (nullLift x) (nullLift y) = 0) : x = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      simp [lorentz_apply] at h
      exfalso; linarith
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      simp [lorentz_apply] at h
      exfalso; linarith
    | coe w =>
      rw [lorentz_nullLift] at h
      have h' : ‖z - w‖ ^ 2 = 0 := by linarith
      rw [sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'))]

namespace RightAngledWalls

variable {ι : Type*} {P : RightAngledWalls ι} {K A : Set ι}
  {π πA : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The chamber in the filled domain of a class: its caps and corners on the positive sides of
the kept planes orthogonal to it. -/
def tileChamber (P : RightAngledWalls ι) (K A : Set ι) : Set (OnePoint ℂ) :=
  (P.caps A ∪ P.corners A) ∩ {x | ∀ k ∈ P.orthogonalPlanes K A, 0 ≤ (P.wall k).idealValue x}

/-- The chamber lies in the filled domain. -/
theorem tileChamber_subset_filledDomain : P.tileChamber K A ⊆ P.filledDomain K A πA :=
  fun x hx => mem_iUnion₂.2 ⟨1, one_mem _, x, hx.1, sphereMap_one x⟩

/-- Two tangent planes through a point sum to a negative multiple of its null vector. -/
private theorem exists_add_eq_neg_smul {i j : ι} (h : (P.wall i).inner (P.wall j) = -1)
    {w : OnePoint ℂ} (hi : (P.wall i).idealValue w = 0) (hj : (P.wall j).idealValue w = 0) :
    ∃ c > (0 : ℝ), (P.wall i).normalVector + (P.wall j).normalVector = -(c • nullLift w) := by
  set a := (P.wall i).normalVector with ha_def
  set b := (P.wall j).normalVector with hb_def
  set B := toHyperboloid P.base
  rw [Wall.inner_eq_lorentz] at h
  have hBi : 0 < lorentz a B := by
    have := P.value_base_pos i
    rw [Wall.value_eq_lorentz] at this
    linarith
  have hBj : 0 < lorentz b B := by
    have := P.value_base_pos j
    rw [Wall.value_eq_lorentz] at this
    linarith
  have hv : lorentz (-(a + b)) (-(a + b)) = 0 := by
    have ha : lorentz a a = 1 := Wall.lorentz_normalVector_self _
    have hb : lorentz b b = 1 := Wall.lorentz_normalVector_self _
    have hba : lorentz b a = -1 := (lorentz_comm b a).trans h
    simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply]
    linarith
  have hvB : lorentz (-(a + b)) B < 0 := by
    simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply]
    linarith
  have h0 : 0 < (-(a + b)) 0 := zero_lt_of_lorentz_neg hv.le
    (by rw [lorentz_toHyperboloid_self]; norm_num) (toHyperboloid_zero_pos _).le hvB
  obtain ⟨c, hc, e⟩ := exists_smul_nullLift hv h0
  rw [Wall.idealValue_eq_lorentz] at hi hj
  have hNv : lorentz (nullLift w) (-(a + b)) = 0 := by
    rw [lorentz_comm]
    simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply]
    linarith
  rw [e, map_smul, smul_eq_mul] at hNv
  have hq := eq_of_lorentz_nullLift_eq_zero ((mul_eq_zero.1 hNv).resolve_left hc.ne')
  rw [← hq] at e
  exact ⟨c, hc, neg_injective (by rw [e, neg_neg])⟩

/-- **Near a corner** every plane outside the class is nonnegative. -/
theorem eventually_nonneg_of_mem_corners {w : OnePoint ℂ} (hw : w ∈ P.corners A) :
    ∀ᶠ y in 𝓝 w, ∀ k ∉ A, 0 ≤ (P.wall k).idealValue y := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, ⟨hab, hbc, hcd, hda, hac, hbd⟩, h₁, h₂, h₃, h₄⟩ := hw
  obtain ⟨hac', hbd', -⟩ := Wall.exists_idealValue_eq_zero_of_square hab hbc hcd hda hac hbd
    (P.value_base_pos a) (P.value_base_pos b) (P.value_base_pos c) (P.value_base_pos d)
  obtain ⟨c₁, hc₁, e₁⟩ := P.exists_add_eq_neg_smul hac' h₁ h₃
  obtain ⟨c₂, hc₂, e₂⟩ := P.exists_add_eq_neg_smul hbd' h₂ h₄
  rw [Wall.idealValue_eq_lorentz] at h₁ h₂
  rw [Wall.inner_eq_lorentz] at hab
  set N := nullLift w with hN
  set B := toHyperboloid P.base with hB
  set u := (P.wall a).normalVector with hu
  set v := (P.wall b).normalVector with hv
  have hu1 : lorentz u u = 1 := Wall.lorentz_normalVector_self _
  have hv1 : lorentz v v = 1 := Wall.lorentz_normalVector_self _
  have hNN : lorentz N N = 0 := lorentz_nullLift_self w
  have huN : lorentz u N = 0 := by linarith
  have hvN : lorentz v N = 0 := by linarith
  have hBN : lorentz B N < 0 := lorentz_toHyperboloid_neg hNN (nullLift_zero_pos w)
  have hli : LinearIndependent ℝ ![u, v, B, N] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e : ∀ X, g 0 * lorentz X u + g 1 * lorentz X v + g 2 * lorentz X B +
        g 3 * lorentz X N = 0 := fun X => by simpa using congrArg (lorentz X) hg
    have e0 := e N
    have e1 := e u
    have e2 := e v
    have e3 := e B
    rw [hNN, lorentz_comm N u, lorentz_comm N v, huN, hvN, lorentz_comm N B] at e0
    simp only [mul_zero, zero_add, add_zero, mul_eq_zero, hBN.ne, or_false] at e0
    rw [e0, hu1, hab, huN] at e1
    rw [e0, hv1, lorentz_comm v u, hab, hvN] at e2
    simp only [mul_zero, mul_one, zero_mul, zero_add, add_zero] at e1 e2
    rw [e0, e1, e2] at e3
    simp only [zero_mul, zero_add, mul_eq_zero, hBN.ne, or_false] at e3
    intro i
    fin_cases i <;> assumption
  -- coordinates of a vector in `u`, `v`, `B`, `N`
  set β : (Fin 4 → ℝ) → ℝ := fun Y => lorentz N Y / lorentz B N with hβ
  set p : (Fin 4 → ℝ) → ℝ := fun Y => lorentz u Y - β Y * lorentz u B with hp
  set q : (Fin 4 → ℝ) → ℝ := fun Y => lorentz v Y - β Y * lorentz v B with hq
  set α : (Fin 4 → ℝ) → ℝ := fun Y =>
    (lorentz B Y - β Y * lorentz B B - p Y * lorentz B u - q Y * lorentz B v) / lorentz B N
    with hα
  have hexp : ∀ Y, Y = p Y • u + q Y • v + β Y • B + α Y • N := fun Y => by
    refine sub_eq_zero.1 (eq_zero_of_lorentz_eq_zero hli fun j => ?_)
    rw [lorentz_comm]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_sub, map_add, map_smul, smul_eq_mul, hu1, hv1,
        hab, huN, hvN, hNN, lorentz_comm v u, lorentz_comm N u, lorentz_comm N v,
        lorentz_comm N B, lorentz_comm u B, lorentz_comm v B, hp, hq, hβ, hα] <;>
      field_simp [hBN.ne] <;> ring
  have hc' : ∀ X : Fin 4 → ℝ, Continuous fun y => lorentz X (unitLift y) := fun X =>
    (lorentz X).continuous_of_finiteDimensional.comp continuous_unitLift
  have hαc : Continuous fun y => α (unitLift y) := by simp only [hα, hp, hq, hβ]; fun_prop
  have hpc : Continuous fun y => p (unitLift y) := by simp only [hp, hβ]; fun_prop
  have hqc : Continuous fun y => q (unitLift y) := by simp only [hq, hβ]; fun_prop
  obtain ⟨r, hr, er⟩ := unitLift_eq_smul w
  have hp0 : p (unitLift w) = 0 := by
    simp [hp, hβ, er, ← hN, hNN, huN]
  have hq0 : q (unitLift w) = 0 := by
    simp [hq, hβ, er, ← hN, hNN, hvN]
  have hα0 : α (unitLift w) = r := by
    simp [hα, hp, hq, hβ, er, ← hN, hNN, huN, hvN, hBN.ne]
  filter_upwards [(hαc.div_const (2 * c₁)).sub hpc |>.continuousAt.eventually_const_lt
      (u := 0) (by simp only [Pi.sub_apply, hp0, hα0, sub_zero]; positivity),
    (hαc.div_const (2 * c₂)).sub hqc |>.continuousAt.eventually_const_lt
      (u := 0) (by simp only [Pi.sub_apply, hq0, hα0, sub_zero]; positivity),
    hαc.continuousAt.eventually_const_lt (u := 0) (by simp only [hα0]; exact hr)]
    with y hy1 hy2 hy3 k hk
  set Y := unitLift y with hY
  obtain ⟨s, hs, es⟩ := unitLift_eq_smul y
  have hβ0 : 0 ≤ β Y := by
    refine div_nonneg_of_nonpos ?_ hBN.le
    refine lorentz_nonpos_of_future hNN.le (nullLift_zero_pos w).le ?_ ?_
    · simp [Y, es, lorentz_nullLift_self]
    · simp only [Y, es, Pi.smul_apply, smul_eq_mul]
      exact (mul_pos hs (nullLift_zero_pos y)).le
  have hle : ∀ i ∈ A, lorentz (P.wall k).normalVector (P.wall i).normalVector ≤ 0 := fun i hi => by
    rw [← Wall.inner_eq_lorentz]
    rcases P.inner_eq_zero_or_le k i (fun e => hk (e ▸ hi)) with h | h <;> linarith
  have ka : lorentz (P.wall k).normalVector u ≤ 0 := hle a ha
  have kb : lorentz (P.wall k).normalVector v ≤ 0 := hle b hb
  have kc := hle c hc
  have kd := hle d hd
  have hkB : 0 < lorentz (P.wall k).normalVector B := by
    have := P.value_base_pos k
    rw [Wall.value_eq_lorentz] at this
    linarith
  have k1 := congrArg (lorentz (P.wall k).normalVector) e₁
  have k2 := congrArg (lorentz (P.wall k).normalVector) e₂
  simp only [map_add, map_neg, map_smul, smul_eq_mul] at k1 k2
  have key : lorentz (P.wall k).normalVector Y = β Y * lorentz (P.wall k).normalVector B +
      (α Y / (2 * c₁) - p Y) * -lorentz (P.wall k).normalVector u +
      α Y / (2 * c₁) * -lorentz (P.wall k).normalVector (P.wall c).normalVector +
      (α Y / (2 * c₂) - q Y) * -lorentz (P.wall k).normalVector v +
      α Y / (2 * c₂) * -lorentz (P.wall k).normalVector (P.wall d).normalVector := by
    conv_lhs => rw [hexp Y]
    simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    linear_combination (α Y * c₂) * k1 + (α Y * c₁) * k2
  have hpos : 0 ≤ lorentz (P.wall k).normalVector Y := by
    rw [key]
    have h1 : 0 ≤ α Y / (2 * c₁) := by positivity
    have h2 : 0 ≤ α Y / (2 * c₂) := by positivity
    have h3 : 0 ≤ α Y / (2 * c₁) - p Y := le_of_lt hy1
    have h4 : 0 ≤ α Y / (2 * c₂) - q Y := le_of_lt hy2
    linarith [mul_nonneg hβ0 hkB.le, mul_nonneg h3 (neg_nonneg.2 ka),
      mul_nonneg h1 (neg_nonneg.2 kc), mul_nonneg h4 (neg_nonneg.2 kb),
      mul_nonneg h2 (neg_nonneg.2 kd)]
  rw [hY, es, map_smul, smul_eq_mul] at hpos
  rw [Wall.idealValue_eq_lorentz]
  linarith [nonneg_of_mul_nonneg_right hpos hs]

/-- Inside a cap finitely many of the other planes come near, and those positive at a point stay
positive near it. -/
theorem eventually_pos_of_mem_cap (hP : P.IsLocallyFinite) {i : ι} {x : OnePoint ℂ}
    (hx : x ∈ (P.wall i).cap) :
    {k | k ≠ i ∧ (P.wall k).idealValue x ≤ 0}.Finite ∧
      ∀ᶠ y in 𝓝 x, y ∈ (P.wall i).cap ∧
        ∀ k ≠ i, 0 < (P.wall k).idealValue x → 0 < (P.wall k).idealValue y := by
  set n := (P.wall i).normalVector
  have hneg : ∀ y ∈ (P.wall i).cap, lorentz n (unitLift y) < 0 := fun y hy => by
    obtain ⟨c, hc, e⟩ := unitLift_eq_smul y
    have h : (P.wall i).idealValue y < 0 := hy
    rw [Wall.idealValue_eq_lorentz] at h
    rw [e, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc (by linarith)
  set g : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun w => w - lorentz n w • n with hg
  have hgc : Continuous fun y => g (unitLift y) := by
    have := (lorentz n).continuous_of_finiteDimensional
    exact continuous_unitLift.sub ((this.comp continuous_unitLift).smul continuous_const)
  set X := unitLift x with hX
  obtain ⟨c, hc, ec⟩ := unitLift_eq_smul x
  have hXX : lorentz X X = 0 := by simp [hX, ec, lorentz_nullLift_self]
  have hgg : lorentz (g X) (g X) = -lorentz n X ^ 2 ∧ lorentz (g X) X = -lorentz n X ^ 2 := by
    have h1 : lorentz n n = 1 := Wall.lorentz_normalVector_self _
    simp only [hg, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hXX, h1, lorentz_comm X n]
    constructor <;> ring
  have hsq : 0 < lorentz n X ^ 2 := sq_pos_of_ne_zero (hneg x hx).ne
  have hX0 : 0 ≤ X 0 := by
    simp only [hX, ec, Pi.smul_apply, smul_eq_mul]
    exact (mul_pos hc (nullLift_zero_pos x)).le
  have hgX : lorentz (g X) (g X) < 0 := by linarith [hgg.1]
  obtain ⟨U, hU, hfin⟩ := exists_finite_nonpos (P := P) hP hgX
    (zero_lt_of_lorentz_neg hgX.le hXX.le hX0 (by linarith [hgg.2]))
  set T := {k | ∃ w ∈ U, lorentz (P.wall k).normalVector w ≤ 0}
  have hT : ∀ y ∈ (P.wall i).cap, g (unitLift y) ∈ U → ∀ k ≠ i, (P.wall k).idealValue y ≤ 0 →
      k ∈ T := fun y hy hyU k hki hk => by
    have h0 := P.inner_eq_zero_of_idealValue hy hki.symm hk
    rw [Wall.inner_eq_lorentz] at h0
    refine ⟨_, hyU, ?_⟩
    obtain ⟨d, hd, e⟩ := unitLift_eq_smul y
    rw [Wall.idealValue_eq_lorentz] at hk
    simp only [hg, map_sub, map_smul, smul_eq_mul, lorentz_comm _ n, n, h0, mul_zero, sub_zero,
      e]
    exact mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)
  refine ⟨hfin.subset fun k hk => hT x hx (mem_of_mem_nhds hU) k hk.1 hk.2, ?_⟩
  have hcont : ∀ k : ι, ∀ᶠ y in 𝓝 x,
      0 < (P.wall k).idealValue x → 0 < (P.wall k).idealValue y := fun k => by
    by_cases h : 0 < (P.wall k).idealValue x
    · have h' : 0 < lorentz (P.wall k).normalVector (unitLift x) := by
        rw [Wall.idealValue_eq_lorentz] at h
        rw [ec, map_smul, smul_eq_mul]
        exact mul_pos hc (by linarith)
      filter_upwards [((lorentz (P.wall k).normalVector).continuous_of_finiteDimensional.comp
        continuous_unitLift).continuousAt.eventually_const_lt h'] with y hy _
      obtain ⟨d, hd, e⟩ := unitLift_eq_smul y
      rw [Function.comp_apply, e, map_smul, smul_eq_mul] at hy
      rw [Wall.idealValue_eq_lorentz]
      linarith [pos_of_mul_pos_right hy hd.le]
    · exact Eventually.of_forall fun y h' => absurd h' h
  filter_upwards [(P.wall i).isOpen_cap.mem_nhds hx, hgc.continuousAt.preimage_mem_nhds hU,
    (hfin.eventually_all).2 fun k _ => hcont k] with y hy hyU hy'
  refine ⟨hy, fun k hki hpos => ?_⟩
  by_contra hle
  exact hle (hy' k (hT y hy hyU k hki (not_lt.1 hle)) hpos)

/-- Planes through one point of a cap, orthogonal to it, are orthogonal to each other. -/
theorem inner_eq_zero_of_mem_cap {i k l : ι} {x : OnePoint ℂ} (hx : x ∈ (P.wall i).cap)
    (hkl : k ≠ l) (hik : (P.wall i).inner (P.wall k) = 0) (hil : (P.wall i).inner (P.wall l) = 0)
    (hk : (P.wall k).idealValue x = 0) (hl : (P.wall l).idealValue x = 0) :
    (P.wall k).inner (P.wall l) = 0 := by
  refine (P.inner_eq_zero_or_le k l hkl).resolve_right fun h => ?_
  obtain ⟨q, c, -, hq⟩ := (P.wall i).exists_foot hx
  have := P.value_add_pos h q
  rw [hq _ hik, hq _ hil, hk, hl] at this
  simp at this

/-- Finitely many products of the reflections in orthogonal planes through a point bring every
point to their positive sides. -/
theorem exists_finite_fold {Z : Set ι} (hZ : Z.Finite)
    (horth : Z.Pairwise fun k l => (P.wall k).inner (P.wall l) = 0) {x : OnePoint ℂ}
    (hx : ∀ k ∈ Z, (P.wall k).idealValue x = 0) :
    ∃ W : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace), W.Finite ∧
      (∀ w ∈ W, w ∈ Subgroup.closure ((fun k => (P.wall k).refl) '' Z) ∧ sphereMap w x = x) ∧
      ∀ y, ∃ w ∈ W, ∀ k ∈ Z, 0 ≤ (P.wall k).idealValue (sphereMap w y) := by
  suffices h : ∀ S ⊆ Z, ∃ W : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace), W.Finite ∧
      (∀ w ∈ W, w ∈ Subgroup.closure ((fun k => (P.wall k).refl) '' Z) ∧ sphereMap w x = x) ∧
      ∀ y, ∃ w ∈ W, ∀ k ∈ S, 0 ≤ (P.wall k).idealValue (sphereMap w y) from h Z subset_rfl
  intro S hS
  induction S, hZ.subset hS using Set.Finite.induction_on with
  | empty => exact ⟨{1}, finite_singleton 1, by simp [sphereMap_one], fun y => ⟨1, rfl, by simp⟩⟩
  | @insert k S hkS _ ih =>
    obtain ⟨W, hW, hWmem, hWf⟩ := ih ((subset_insert k S).trans hS)
    have hkZ : k ∈ Z := hS (mem_insert k S)
    refine ⟨W ∪ (fun w => (P.wall k).refl * w) '' W, hW.union (hW.image _), ?_, fun y => ?_⟩
    · rintro w (hw | ⟨w, hw, rfl⟩)
      · exact hWmem w hw
      · exact ⟨mul_mem (Subgroup.subset_closure (mem_image_of_mem _ hkZ)) (hWmem w hw).1, by
          rw [sphereMap_mul, (hWmem w hw).2, Wall.sphereMap_refl_eq_self (hx k hkZ)]⟩
    obtain ⟨w, hw, hwy⟩ := hWf y
    rcases le_or_gt 0 ((P.wall k).idealValue (sphereMap w y)) with h | h
    · exact ⟨w, .inl hw, forall_mem_insert.2 ⟨h, hwy⟩⟩
    · refine ⟨_, .inr ⟨w, hw, rfl⟩, forall_mem_insert.2 ⟨?_, fun l hl => ?_⟩⟩ <;>
        rw [sphereMap_mul] <;>
        obtain ⟨c, hc, e⟩ := (P.wall k).exists_idealValue_sphereMap_refl (sphereMap w y) <;>
        rw [e]
      · rw [Wall.inner_self]
        exact mul_nonneg hc.le (by linarith)
      · rw [horth hkZ (hS (mem_insert_of_mem k hl)) fun e => hkS (e ▸ hl)]
        simpa using mul_nonneg hc.le (hwy l hl)

namespace IsForgottenClass

variable (hA : P.IsForgottenClass π K A πA)
include hA

/-- **The identifications.** An element of the group of the class moving a point of the chamber to
the positive sides is a symmetry times a product of reflections in planes through the point. -/
theorem exists_eq_mul_of_nonneg (hπ : P.IsPermutedBy π) (hK : (P.restrict K).IsPermutedBy π)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ P.tileStab K A πA) {x : OnePoint ℂ}
    (hx : x ∈ P.tileChamber K A)
    (hgx : ∀ k ∈ P.orthogonalPlanes K A, 0 ≤ (P.wall k).idealValue (sphereMap g x)) :
    ∃ a ∈ πA, ∃ w ∈ Subgroup.closure ((fun k => (P.wall k).refl) ''
        {k ∈ P.orthogonalPlanes K A | (P.wall k).idealValue x = 0}),
      g = a * w ∧ sphereMap w x = x := by
  have hperm := hA.isPermutedBy_orthogonalPlanes hπ hK
  obtain ⟨a, ha, w, hw, rfl⟩ := hperm.exists_eq_mul hg
  obtain ⟨hfix, hmem⟩ := (P.restrict _).sphereMap_eq_and_mem_closure hw
    (fun k => hx.2 k k.2) fun k => by
      obtain ⟨k', hk'⟩ := hperm a ha k
      rw [← Wall.idealValue_sphereMap_nonneg_iff hk', ← sphereMap_mul]
      exact hgx k' k'.2
  refine ⟨a, ha, w, Subgroup.closure_mono ?_ hmem, rfl, hfix⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k.1, ⟨k.2, hk⟩, rfl⟩

/-- A symmetry of the class maps the chamber into itself. -/
theorem sphereMap_mem_tileChamber (hπ : P.IsPermutedBy π) (hK : (P.restrict K).IsPermutedBy π)
    {a : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ∈ πA) {x : OnePoint ℂ}
    (hx : x ∈ P.tileChamber K A) : sphereMap a x ∈ P.tileChamber K A := by
  refine ⟨hA.sphereMap_mem_caps_union_corners hπ ha hx.1, fun k hk => ?_⟩
  obtain ⟨k', hk'⟩ := hA.isPermutedBy_orthogonalPlanes hπ hK a⁻¹ (inv_mem ha) ⟨k, hk⟩
  refine (Wall.idealValue_sphereMap_nonneg_iff hk' (sphereMap a x)).1 ?_
  rw [sphereMap_inv_apply]
  exact hx.2 k' k'.2

/-- Corners are in the chamber. -/
theorem corners_subset_tileChamber : P.corners A ⊆ P.tileChamber K A := fun _ hw =>
  ⟨.inr hw, fun k hk => (eventually_nonneg_of_mem_corners hw).self_of_nhds k
    fun h => hA.notMem k h hk.1⟩

/-- **Every orbit meets the chamber.** -/
theorem exists_sphereMap_eq (hP : P.IsLocallyFinite) {x : OnePoint ℂ}
    (hx : x ∈ P.filledDomain K A πA) :
    ∃ g ∈ P.tileStab K A πA, ∃ c ∈ P.tileChamber K A, sphereMap g c = x := by
  obtain ⟨g, hg, y, hy, rfl⟩ := mem_iUnion₂.1 hx
  rcases hy with hy | hy
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    obtain ⟨h, hh, hcap, hnn⟩ := P.exists_sphereMap_mem_cap hP (hA.notMem i hi) hyi
    refine ⟨g * h⁻¹, mul_mem hg (inv_mem ?_), sphereMap h y,
      ⟨.inl (mem_iUnion₂.2 ⟨i, hi, hcap⟩), fun k hk => hnn k hk.1⟩,
      by rw [sphereMap_mul, sphereMap_inv_apply]⟩
    refine Subgroup.mem_sup_right ?_
    rw [restrict_group] at hh ⊢
    refine Subgroup.closure_mono (image_mono ?_) hh
    rintro k ⟨hk, _, rfl, hik⟩
    exact ⟨hk, _, hi, hik⟩
  · exact ⟨g, hg, y, hA.corners_subset_tileChamber hy, rfl⟩

/-- The chamber is what the filled domain has on the positive sides. -/
theorem filledDomain_inter_eq (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π) :
    P.filledDomain K A πA ∩
        {x | ∀ k ∈ P.orthogonalPlanes K A, 0 ≤ (P.wall k).idealValue x} = P.tileChamber K A := by
  refine Subset.antisymm ?_ fun x hx => ⟨tileChamber_subset_filledDomain hx, hx.2⟩
  rintro x ⟨hx, hnn⟩
  obtain ⟨g, hg, c, hc, rfl⟩ := hA.exists_sphereMap_eq hP hx
  obtain ⟨a, ha, w, -, rfl, hfix⟩ := hA.exists_eq_mul_of_nonneg hπ hK hg hc hnn
  rw [sphereMap_mul, hfix]
  exact hA.sphereMap_mem_tileChamber hπ hK ha hc

/-- **Finitely many translates of the chamber cover a neighbourhood** of each point. -/
theorem exists_finite_cover (hP : P.IsLocallyFinite) {x : OnePoint ℂ}
    (hx : x ∈ P.filledDomain K A πA) :
    ∃ S : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace), S.Finite ∧ S ⊆ ↑(P.tileStab K A πA) ∧
      (⋃ g ∈ S, sphereMap g '' P.tileChamber K A) ∈ 𝓝 x := by
  obtain ⟨g, hg, c, hc, rfl⟩ := hA.exists_sphereMap_eq hP hx
  suffices h : ∃ S : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace), S.Finite ∧
      S ⊆ ↑(P.tileStab K A πA) ∧ (⋃ s ∈ S, sphereMap s '' P.tileChamber K A) ∈ 𝓝 c by
    obtain ⟨S, hS, hSsub, hn⟩ := h
    refine ⟨(fun s => g * s) '' S, hS.image _, image_subset_iff.2 fun s hs => mul_mem hg (hSsub hs),
      ?_⟩
    have h' : sphereMap g⁻¹ ⁻¹' (⋃ s ∈ S, sphereMap s '' P.tileChamber K A) ∈
        𝓝 (sphereMap g c) :=
      (continuous_sphereMap _).continuousAt.preimage_mem_nhds (by rwa [sphereMap_inv_apply])
    refine mem_of_superset h' fun y hy => ?_
    obtain ⟨s, hs, z, hz, e⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion₂.2 ⟨g * s, mem_image_of_mem _ hs, z, hz,
      by rw [sphereMap_mul, e, sphereMap_apply_inv]⟩
  rcases hc.1 with hcap | hcor
  · obtain ⟨i, hi, hci⟩ := mem_iUnion₂.1 hcap
    have hne : ∀ k ∈ P.orthogonalPlanes K A, k ≠ i := fun k hk e => hA.notMem i hi (e ▸ hk.1)
    obtain ⟨hfin, hev⟩ := eventually_pos_of_mem_cap hP hci
    set Z := {k ∈ P.orthogonalPlanes K A | (P.wall k).idealValue c = 0}
    have horth : ∀ k ∈ Z, (P.wall i).inner (P.wall k) = 0 := fun k hk =>
      P.inner_eq_zero_of_idealValue hci (hne k hk.1).symm hk.2.le
    obtain ⟨W, hW, hWmem, hWf⟩ := exists_finite_fold (P := P) (Z := Z)
      (hfin.subset fun k hk => ⟨hne k hk.1, hk.2.le⟩)
      (fun k hk l hl hkl => inner_eq_zero_of_mem_cap hci hkl (horth k hk) (horth l hl) hk.2 hl.2)
      fun k hk => hk.2
    refine ⟨(·⁻¹) '' W, hW.image _, image_subset_iff.2 fun w hw => ?_, ?_⟩
    · refine inv_mem (Subgroup.mem_sup_right ?_)
      rw [restrict_group]
      exact Subgroup.closure_mono (image_mono fun k hk => hk.1) (hWmem w hw).1
    have hev' : ∀ᶠ y in 𝓝 c, ∀ w ∈ W, sphereMap w y ∈ (P.wall i).cap ∧
        ∀ k ≠ i, 0 < (P.wall k).idealValue c → 0 < (P.wall k).idealValue (sphereMap w y) :=
      hW.eventually_all.2 fun w hw =>
        ((continuous_sphereMap w).tendsto' c c (hWmem w hw).2).eventually hev
    refine mem_of_superset hev' fun y hy => ?_
    obtain ⟨w, hw, hwy⟩ := hWf y
    refine mem_iUnion₂.2 ⟨w⁻¹, mem_image_of_mem _ hw, sphereMap w y,
      ⟨.inl (mem_iUnion₂.2 ⟨i, hi, (hy w hw).1⟩), fun k hk => ?_⟩, sphereMap_inv_apply w y⟩
    rcases (hc.2 k hk).eq_or_lt with h | h
    · exact hwy k ⟨hk, h.symm⟩
    · exact ((hy w hw).2 k (hne k hk) h).le
  · refine ⟨{1}, finite_singleton 1, by simp [one_mem], ?_⟩
    refine mem_of_superset (inter_mem (isOpen_caps_union_corners.mem_nhds (.inr hcor))
      (eventually_nonneg_of_mem_corners hcor)) fun y hy => ?_
    exact mem_iUnion₂.2 ⟨1, rfl, y, ⟨hy.1, fun k hk => hy.2 k fun h => hA.notMem k h hk.1⟩,
      sphereMap_one y⟩

end IsForgottenClass

end RightAngledWalls

end Hyperbolic
