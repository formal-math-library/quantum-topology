/-
Strands that move along the row.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Gluing

/-!
# Strands that move along the row

## Main statements

* `FurtherTheorems.FramedCurves.isFamily_braid`: strands whose positions in the row depend smoothly on
  the height and the time are a family of framed tangles.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k n : ℕ} {w : List Bool}

/-- The unit vector of the row. -/
def along (k : ℕ) : EuclideanSpace ℝ (Fin (k + 2)) := EuclideanSpace.single row 1

theorem linearIndependent_signFrame (s : Bool) :
    LinearIndependent ℝ (signFrame s : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) := by
  have h : LinearIndependent ℝ fun j : Fin (k + 1) =>
      (EuclideanSpace.single j.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 2))) := by
    simpa [Function.comp_def] using
      (EuclideanSpace.basisFun (Fin (k + 2)) ℝ).orthonormal.linearIndependent.comp _
        (Fin.castSucc_injective _)
  cases s
  · exact h.map' (coordReflection row).toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  · exact h

/-- A vertical line with the standard basis. -/
theorem isFramedAt_line (s : Bool) {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}
    (hy : y.1 = place 0 (y.1 height)) :
    IsFramedAt {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 = place 0 (z.1 height)}
      (fun _ => signFrame s) y := by
  let L : EuclideanSpace ℝ (Fin (k + 2)) × ℝ →L[ℝ] Fin (k + 1) → ℝ :=
    (ContinuousLinearMap.pi fun i : Fin (k + 1) => EuclideanSpace.proj i.castSucc).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)
  have hL : ∀ z i, L z i = z.1 i.castSucc := fun _ _ => rfl
  have hmem : ∀ z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ, z.1 = place 0 (z.1 height) ↔
      L z = fun i => (place 0 0 : EuclideanSpace ℝ (Fin (k + 2))) i.castSucc := fun z => by
    constructor
    · intro h
      funext i
      rw [hL, h]
      simp [place]
    · intro h
      have h' : ∀ i :
        Fin (k + 1), z.1 i.castSucc = (place 0 0 : EuclideanSpace ℝ (Fin (k + 2))) i.castSucc :=
        fun i => (hL z i).symm.trans (congrFun h i)
      refine ext_coords (by simp) ?_ fun j => ?_
      · exact (h' (Fin.last k)).trans (by simp [place])
      · exact (h' j.castSucc).trans (by simp [place])
  have hsurj : Function.Surjective L := fun α => by
    refine ⟨(WithLp.toLp 2 (Fin.snoc α 0), 0), ?_⟩
    funext i
    simp [hL]
  have hloc :
    IsLocalEquation {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 = place 0 (z.1 height)} y
      fun e => L e - fun i => (place 0 0 : EuclideanSpace ℝ (Fin (k + 2))) i.castSucc :=
    isLocalEquation_affine L _ hsurj isOpen_univ trivial (by
      ext z
      simpa using hmem z)
  refine ⟨isSubmersiveOnAt_affine L _ hsurj (by simp) isOpen_univ trivial (by
      ext z
      simpa using hmem z) _ _ ((hmem y).1 hy) (fun _ _ => trivial) fun r _ => ⟨(0, r), ?_, rfl⟩,
    continuousWithinAt_const, linearIndependent_signFrame s, fun j e he => ?_⟩
  · funext i
    simp [hL]
  · have h1 := he _ _ hloc
    have h2 :
      fderiv ℝ (fun e => L e - fun i => (place 0 0 : EuclideanSpace ℝ (Fin (k + 2))) i.castSucc) y =
        L := by
      rw [fderiv_sub_const]
      exact L.fderiv
    rw [h2] at h1
    have h3 : ∀ i : Fin (k + 1), e i.castSucc = 0 := fun i => congrFun h1 i
    induction j using Fin.lastCases with
    | last =>
      rw [signFrame_row, real_inner_smul_left, EuclideanSpace.inner_single_left, h3]
      simp
    | cast j =>
      rw [signFrame_depth, EuclideanSpace.inner_single_left, h3]
      simp

/-- The basis along a strand whose position in the row has the slope `c`. -/
def strandFrame (s : Bool) (c : ℝ) (j : Fin (k + 1)) : EuclideanSpace ℝ (Fin (k + 2)) :=
  signFrame s j - (c * (signFrame s j : EuclideanSpace ℝ (Fin (k + 2))) row) • up k

theorem strandFrame_zero (s : Bool) : (strandFrame s 0 : Fin (k + 1) → _) = signFrame s := by
  funext j
  simp [strandFrame]

variable {q : ℝ × ℝ → ℝ}

/-- A strand that moves along the row. -/
theorem isFramedAt_strand (hq : ContDiff ℝ ∞ q) (s : Bool) {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}
    (hy : y.1 = place (q (y.1 height, y.2)) (y.1 height)) :
    IsFramedAt
      {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 = place (q (z.1 height, z.2)) (z.1 height)}
      (fun z => strandFrame s (fderiv ℝ q (z.1 height, z.2) (1, 0))) y := by
  let Ψ : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun z =>
    z.1 - q (z.1 height, z.2) • along k
  have hh : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 height :=
    (EuclideanSpace.proj (𝕜 := ℝ) height).contDiff.comp contDiff_fst
  have hΨ : ContDiff ℝ ∞ Ψ :=
    contDiff_fst.sub ((hq.comp (hh.prodMk contDiff_snd)).smul contDiff_const)
  have hΨh : ∀ z, Ψ z height = z.1 height := fun z => by
    simp [Ψ, along, row, height, (Fin.castSucc_ne_last _).symm]
  have hmem : ∀ z, Ψ z = place 0 (Ψ z height) ↔ z.1 = place (q (z.1 height, z.2)) (z.1 height) := by
    intro z
    have h1 : (place 0 (Ψ z height) : EuclideanSpace ℝ (Fin (k + 2))) =
        place (q (z.1 height, z.2)) (z.1 height) - q (z.1 height, z.2) • along k := by
      rw [hΨh]
      refine ext_coords ?_ ?_ fun j => ?_
      · simp [along, row, height, (Fin.castSucc_ne_last _).symm]
      · simp [along]
      · have : (depth j : Fin (k + 2)) ≠ row := fun h =>
          (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h)
        simp [along, this]
    rw [h1]
    exact sub_left_inj
  have hd : ∀ (z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) (e : EuclideanSpace ℝ (Fin (k + 2))),
      fderiv ℝ Ψ z (e, 0) = e - (fderiv ℝ q (z.1 height, z.2) (1, 0) * e height) • along k := by
    intro z e
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 height)
        ((EuclideanSpace.proj height).comp (ContinuousLinearMap.fst ℝ _ ℝ)) z :=
      (EuclideanSpace.proj height : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).hasFDerivAt.comp z
        hasFDerivAt_fst
    have h2 := ((hq.differentiable (by simp) (z.1 height, z.2)).hasFDerivAt.comp z
      (h1.prodMk hasFDerivAt_snd))
    have h3 : fderiv ℝ Ψ z = _ := (hasFDerivAt_fst.sub (h2.smul_const (along k))).fderiv
    rw [h3]
    change e - (fderiv ℝ q (z.1 height, z.2) (e height, 0)) • along k = _
    rw [show ((e height, 0) : ℝ × ℝ) = e height • (1, 0) by simp, map_smul, smul_eq_mul, mul_comm]
  have key := (isFramedAt_line (k := k) s (y := (Ψ y, y.2)) ((hmem y).2 hy)).preimage hΨ contDiff_id
    fun e => ⟨e + (fderiv ℝ q (y.1 height, y.2) (1, 0) * e height) • along k, 0,
      fun d F _ => by rw [Prod.mk_zero_zero, map_zero], ?_⟩
  · refine key.congr isOpen_univ trivial (by
      ext z
      simpa using hmem z) fun z _ => funext fun j => ?_
    refine ext_inner_left ℝ fun e => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change _ = ⟪fderiv ℝ Ψ z (e, 0), signFrame s j⟫
    rw [hd, strandFrame, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    simp only [up, along, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one,
      one_mul]
    simp
    ring
  · rw [hd]
    simp [along, row, height, (Fin.castSucc_ne_last _).symm]

theorem place_eq (r t : ℝ) : (place r t : EuclideanSpace ℝ (Fin (k + 2))) =
    place 0 0 + r • along k + t • up k := by
  refine ext_coords ?_ ?_ fun j => ?_
  · simp [along, up, row, height, (Fin.castSucc_ne_last _).symm]
  · simp [along, up, row, height, Fin.castSucc_ne_last]
  · have : (depth j : Fin (k + 2)) ≠ row := fun h =>
      (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h)
    simp [along, up, this, height, Fin.castSucc_ne_last]

/-- Strands that move along the row. -/
def braidSet (q : Fin n → ℝ × ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :=
  {y | ∃ i, y.1 = place (q i (y.1 height, y.2)) (y.1 height)}

open Classical in
/-- The bases along strands that move along the row. -/
def braidFrame (w : List Bool) (q : Fin w.length → ℝ × ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  if h : ∃ i, y.1 = place (q i (y.1 height, y.2)) (y.1 height) then
    strandFrame (w.get h.choose) (fderiv ℝ (q h.choose) (y.1 height, y.2) (1, 0))
  else 0

section Braid

variable {q : Fin w.length → ℝ × ℝ → ℝ} (hmono : ∀ z, StrictMono fun i => q i z)
include hmono

theorem eq_of_place_eq {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} {i j : Fin w.length}
    (hi : y.1 = place (q i (y.1 height, y.2)) (y.1 height))
    (hj : y.1 = place (q j (y.1 height, y.2)) (y.1 height)) : i = j := by
  refine (hmono (y.1 height, y.2)).injective ?_
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) (hi.symm.trans hj)
  simpa using h1

theorem braidFrame_eq {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} {i : Fin w.length}
    (hi : y.1 = place (q i (y.1 height, y.2)) (y.1 height)) :
    braidFrame w q y = strandFrame (w.get i) (fderiv ℝ (q i) (y.1 height, y.2) (1, 0)) := by
  have h : ∃ i, y.1 = place (q i (y.1 height, y.2)) (y.1 height) := ⟨i, hi⟩
  rw [braidFrame, dif_pos h, eq_of_place_eq hmono h.choose_spec hi]

/-- **Moving strands** are a family of framed tangles. -/
theorem isFamily_braid (hq : ∀ i, ContDiff ℝ ∞ (q i)) (hin : ∀ i z, q i z ∈ Ioo (0 : ℝ) 1)
    (h0 : ∀ i u, ∀ t ≤ 0, q i (t, u) = q i (0, u) ∧ fderiv ℝ (q i) (t, u) (1, 0) = 0)
    (h1 : ∀ i u, ∀ t ≥ 1, q i (t, u) = q i (1, u) ∧ fderiv ℝ (q i) (t, u) (1, 0) = 0) :
    IsFamily w w (braidSet q : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)) (braidFrame w q) := by
  have hh : Continuous fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 height := by fun_prop
  have hends : ∀ {s : Set ℝ} (u t₀ : ℝ), (∀ i, ∀ t ∈ s, q i (t, u) = q i (t₀, u) ∧
      fderiv ℝ (q i) (t, u) (1, 0) = 0) →
      IsStandard {x : EuclideanSpace ℝ (Fin (k + 2)) | (x, u) ∈ braidSet q}
        (fun x => braidFrame w q (x, u)) s w := by
    intro s u t₀ hs
    refine ⟨List.ofFn fun i => (q i (t₀, u), w.get i), ?_, ?_, fun x hx => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [List.map_ofFn]
      exact List.ofFn_get w
    · rw [List.pairwise_ofFn]
      exact fun i j hij => hmono _ hij
    · rintro ⟨i, hi⟩
      refine ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, ?_⟩
      change x = place (q i (t₀, u)) (x height)
      rw [← (hs i _ hx).1]
      exact hi
    · rintro ⟨_, hp, e⟩
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      refine ⟨i, ?_⟩
      change x = place (q i (x height, u)) (x height)
      rw [(hs i _ hx).1]
      exact e
    · rintro _ hp e
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      have e' : x = place (q i (x height, u)) (x height) := by
        rw [(hs i _ hx).1]
        exact e
      have h2 := braidFrame_eq hmono (y := (x, u)) e'
      rw [show fderiv ℝ (q i) (x height, u) (1, 0) = 0 from (hs i _ hx).2, strandFrame_zero] at h2
      exact h2
  refine ⟨?_, ?_, ?_, fun u => hends u 0 fun i t ht => h0 i u t ht, fun u => hends u 1 fun i t ht =>
    h1 i u t ht⟩
  · have h2 : (braidSet q : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)) =
        ⋃ i, {y | y.1 = place (q i (y.1 height, y.2)) (y.1 height)} := by
      ext y
      simp [braidSet]
    rw [h2]
    refine isClosed_iUnion_of_finite fun i => isClosed_eq continuous_fst ?_
    simp_rw [place_eq (q i _)]
    have h3 : Continuous fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => q i (y.1 height, y.2) :=
      (hq i).continuous.comp (hh.prodMk continuous_snd)
    fun_prop
  · rintro y ⟨i, hi⟩ j
    rw [hi]
    induction j using Fin.lastCases with
    | last => simpa using hin i _
    | cast j =>
      have h2 : (place (q i (y.1 height, y.2)) (y.1 height) : EuclideanSpace ℝ (Fin (k + 2)))
        j.castSucc.castSucc = 1 / 2 := place_depth _ _ j
      rw [h2]
      norm_num
  · rintro y ⟨i, hi⟩
    let W : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :=
      {z | ∀ j : {j // j ≠ i}, z.1 row ≠ q j (z.1 height, z.2)}
    have hW : IsOpen W := by
      have h2 : W = ⋂ j : {j // j ≠ i}, {z | z.1 row ≠ q j (z.1 height, z.2)} := by
        ext z
        simp [W]
      rw [h2]
      refine isOpen_iInter_of_finite fun j => isOpen_ne_fun (by fun_prop) ?_
      exact (hq j).continuous.comp (hh.prodMk continuous_snd)
    refine (isFramedAt_strand (hq i) (w.get i) hi).congr hW (fun j hj => j.2 ?_) ?_ fun z hz =>
      braidFrame_eq hmono hz.1
    · refine eq_of_place_eq hmono (y := y) ?_ hi
      rw [← hj, hi]
      simp
    · ext z
      refine and_congr_left fun hz => ⟨fun h => ⟨i, h⟩, ?_⟩
      rintro ⟨j, hj⟩
      by_cases hij : j = i
      · exact hij ▸ hj
      · refine absurd ?_ (hz ⟨j, hij⟩)
        have := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) hj
        simpa using this

end Braid

end FurtherTheorems.FramedCurves
