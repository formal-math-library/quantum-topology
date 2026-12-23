/-
A closed two-form of compact support on an open part of `N × V` has no pairing with itself.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Displacement
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TwoForm

/-!
# Closed two-forms on an open part of `N × V`

Let `M` be a four-manifold with a frame which is an open part of a product `N × V`, where `V` is a
vector space.  A closed two-form `F` with compact support is moved off its support by a translation
of `V`, and so there is a one-form `a` with `da = -F` on the support.  Hence the integral of `F ∧ F`
is that of a divergence, which is zero.

## Main definitions

* `FurtherProofs.PropertyP.IsClosedTwoForm he F`: the form of the components `F` is closed.

## Main results

* `FurtherProofs.PropertyP.IsClosedTwoForm.exists_extDeriv_eq_neg`: the one-form `a`.
* `FurtherProofs.PropertyP.IsClosedTwoForm.integral_eq_zero`: the integral of `F ∧ F` is zero.
-/

open Set Manifold Filter Function MeasureTheory
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **A closed two-form** with values in the quaternions, given by its components in a frame. -/
structure IsClosedTwoForm (he : IsLocalFrameOn I E ∞ e univ) (F : ι → ι → M → ℍ[ℝ]) : Prop where
  contMDiff : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (F i j)
  neg : ∀ i j x, F j i x = -F i j x
  closed : ∀ i j k x,
    frameDeriv e i (F j k) x + frameDeriv e j (F k i) x + frameDeriv e k (F i j) x =
      ∑ l, (structureFunction he i j l x • F l k x + structureFunction he j k l x • F l i x +
        structureFunction he k i l x • F l j x)

omit [Fintype ι] in
/-- Two forms at a point with the same values on the fields of a frame are equal. -/
theorem eq_of_apply_frame (he : IsLocalFrameOn I E ∞ e univ) {q : ℕ} {x : M}
    {α β : TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ v : Fin q → ι, α (fun k => e (v k) x) = β fun k => e (v k) x) : α = β :=
  ContinuousAlternatingMap.toAlternatingMap_injective
    ((he.toBasisAt (mem_univ x)).ext_alternating fun v _ => by
      simp only [he.toBasisAt_coe]
      exact h v)

variable [FiniteDimensional ℝ E] [I.Boundaryless] (he : IsLocalFrameOn I E ∞ e univ)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {j : M → N × V} {K : Set M}

/-- The primitive of a closed real form near its support. -/
theorem exists_extDeriv_eq_neg_real [DecidableEq ι] (hj : ContMDiff I (J.prod 𝓘(ℝ, V)) ∞ j)
    (hinj : Injective j) (hbij : ∀ x, Bijective (mfderiv I (J.prod 𝓘(ℝ, V)) j x)) (hK : IsCompact K)
    {F : ι → ι → M → ℝ} (hs : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (F i j)) (hF : ∀ i j x, F j i x = -F i j x)
    (hd : ∀ i j k x,
      frameDeriv e i (F j k) x + frameDeriv e j (F k i) x + frameDeriv e k (F i j) x =
        ∑ l, (structureFunction he i j l x * F l k x + structureFunction he j k l x * F l i x +
          structureFunction he k i l x * F l j x))
    (h0 : ∀ i j, ∀ x ∉ K, F i j x = 0) :
    ∃ b : ι → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (b i)) ∧ ∀ x ∈ K, ∀ i j,
      frameDeriv e i (b j) x - frameDeriv e j (b i) x -
        ∑ k, structureFunction he i j k x * b k x = -F i j x := by
  have hη := isSmoothForm_ofComponents he hs
  have v1 : ∀ (v : Fin 1 → ι) x, (fun k => e (v k) x) = ![e (v 0) x] := fun v x => by
    funext k
    fin_cases k
    rfl
  have v2 : ∀ (v : Fin 2 → ι) x, (fun k => e (v k) x) = ![e (v 0) x, e (v 1) x] := fun v x => by
    funext k
    fin_cases k <;> rfl
  have v3 : ∀ (v : Fin 3 → ι) x, (fun k => e (v k) x) = ![e (v 0) x, e (v 1) x, e (v 2) x] :=
    fun v x => by
      funext k
      fin_cases k <;> rfl
  have h1 : ∀ x ∉ K, ofComponents he F x = 0 := fun x hx => eq_of_apply_frame he fun v => by
    rw [v2, ofComponents_apply he hF, h0 _ _ x hx]
    rfl
  have h2 : Manifold.extDeriv I (ofComponents he F) = 0 := funext fun x =>
    eq_of_apply_frame he fun v => by
      rw [v3, extDeriv_ofComponents_apply he hs hF, hd, sub_self]
      rfl
  obtain ⟨ζ, hζ, h⟩ := exists_extDeriv_eq_neg hj hinj hbij hK hη h2 h1
  have he' := fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  have hb := fun i => hζ.contMDiff_apply_vectorField (he' i)
  refine ⟨fun i x => ζ x ![e i x], hb, fun x hx i j => ?_⟩
  have h3 : ζ = ofFrame he fun i x => ζ x ![e i x] := funext fun y =>
    eq_of_apply_frame he fun v => by rw [v1, ofFrame_apply_frame]
  have h4 := congrArg (fun η => η ![e i x, e j x]) (h x hx)
  rw [h3] at h4
  exact (extDeriv_ofFrame_apply he hb i j x).symm.trans
    (h4.trans (congrArg Neg.neg (ofComponents_apply he hF i j x)))

/-- **The primitive of a closed form near its support**, for a form with compact support on an open
part of `N × V`. -/
theorem IsClosedTwoForm.exists_extDeriv_eq_neg {F : ι → ι → M → ℍ[ℝ]} (hF : IsClosedTwoForm he F)
    (hj : ContMDiff I (J.prod 𝓘(ℝ, V)) ∞ j) (hinj : Injective j)
    (hbij : ∀ x, Bijective (mfderiv I (J.prod 𝓘(ℝ, V)) j x)) (hK : IsCompact K)
    (h0 : ∀ i j, ∀ x ∉ K, F i j x = 0) :
    ∃ a : ι → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) ∧
      ∀ x ∈ K, ∀ i j, extDeriv he a i j x = -F i j x := by
  classical
  -- the components in an orthonormal basis of the quaternions
  set b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have hL : ∀ m i j k x, frameDeriv e k (fun y => innerSL ℝ (b m) (F i j y)) x =
      innerSL ℝ (b m) (frameDeriv e k (F i j) x) := fun m i j k x =>
    frameDeriv_clm_apply e k _ ((hF.contMDiff i j).mdifferentiableAt (by simp))
  choose β hβ h using fun m => exists_extDeriv_eq_neg_real he hj hinj hbij hK
    (F := fun i j x => innerSL ℝ (b m) (F i j x))
    (fun i j => (innerSL ℝ (b m)).contMDiff.comp (hF.contMDiff i j))
    (fun i j x => by rw [hF.neg, map_neg])
    (fun i j k x => by
      rw [hL, hL, hL, ← map_add, ← map_add, hF.closed, map_sum]
      simp only [map_add, map_smul, smul_eq_mul])
    (fun i j x hx => by rw [h0 i j x hx, map_zero])
  refine ⟨fun i x => ∑ m, β m i x • b m, fun i => ContMDiff.sum fun m _ =>
    (hβ m i).smul contMDiff_const, fun x hx i j => ?_⟩
  have hD : ∀ i j, frameDeriv e i (fun y => ∑ m, β m j y • b m) x =
      ∑ m, frameDeriv e i (β m j) x • b m := fun i j => by
    have hd : ∀ m, MDifferentiableAt I 𝓘(ℝ) (β m j) x := fun m =>
      (hβ m j).mdifferentiableAt (by simp)
    refine (frameDeriv_finsetSum e i Finset.univ (f := fun m y => β m j y • b m)
      fun m _ => (hd m).smul mdifferentiableAt_const).trans (Finset.sum_congr rfl fun m _ =>
        frameDeriv_clm_apply e i (ContinuousLinearMap.toSpanSingleton ℝ (b m)) (hd m))
  have hS : ∑ k, structureFunction he i j k x • ∑ m, β m k x • b m =
      ∑ m, (∑ k, structureFunction he i j k x * β m k x) • b m := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [extDeriv, hD, hD, hS, ← b.sum_repr' (F i j x), ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sub_smul, ← sub_smul, h m x hx i j, neg_smul]
  rfl

variable {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {F : Fin 4 → Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The product of an exact form with a closed one is a divergence. -/
theorem IsClosedTwoForm.sum_frameDeriv_wedgeField (hF : IsClosedTwoForm he F)
    {a : Fin 4 → M → ℍ[ℝ]} (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (x : M) :
    ∑ l, (frameDeriv e l (fun y => wedgeField (fun i => a i y) (fun i j => F i j y) l) x +
        frameDivergence he l x * wedgeField (fun i => a i x) (fun i j => F i j x) l) =
      -∑ i : Fin 3, (inner ℝ (extDeriv he a 0 i.succ x) (F (i + 1).succ (i + 2).succ x) +
        inner ℝ (F 0 i.succ x) (extDeriv he a (i + 1).succ (i + 2).succ x)) := by
  have hz : ∀ v : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), v⁆ = 0 := fun v => by rw [Ring.lie_def, zero_mul, mul_zero,
    sub_zero]
  have h := sum_wedgeField (fun _ => 0) (fun i => a i x) (fun k i => frameDeriv e k (a i) x)
    (fun i j => F i j x) (fun k i j => frameDeriv e k (F i j) x)
    (fun i j k => structureFunction he i j k x) (fun _ => rfl)
    (fun i j k => structureFunction_neg he i j k x) (fun i j => hF.neg i j x) ?_
    (fun i j k => by simpa only [hz, add_zero] using hF.closed i j k x)
  · refine (Finset.sum_congr rfl fun l _ => ?_).trans (h.trans ?_)
    · rw [frameDeriv_wedgeField ha hF.contMDiff]
      rfl
    · simp only [hz, add_zero, sub_zero]
      rfl
  · intro i j k
    rw [show F k j = -F j k from funext fun y => hF.neg j k y]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x))
      (mfderiv_neg (I := I) (f := F j k) (x := x))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

/-- **A closed two-form of compact support has no pairing with itself** on an open part of
`N × V`. -/
theorem IsClosedTwoForm.integral_eq_zero (hF : IsClosedTwoForm he F)
    (hj : ContMDiff I (J.prod 𝓘(ℝ, V)) ∞ j) (hinj : Injective j)
    (hbij : ∀ x, Bijective (mfderiv I (J.prod 𝓘(ℝ, V)) j x))
    (hc : ∀ i j, HasCompactSupport (F i j)) :
    ∫ x, ∑ i : Fin 3, inner ℝ (F 0 i.succ x) (F (i + 1).succ (i + 2).succ x) ∂frameVolume e =
      0 := by
  set K : Set M := ⋃ i, ⋃ j, tsupport (F i j)
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_iUnion fun j => hc i j
  have h0 : ∀ i j, ∀ x ∉ K, F i j x = 0 := fun i j x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion₂.2 ⟨i, j, h⟩)
  obtain ⟨a, ha, h⟩ := hF.exists_extDeriv_eq_neg he hj hinj hbij hK h0
  -- the pairing is the divergence of a field with compact support
  set W : Fin 4 → M → ℝ := fun l x => wedgeField (fun i => a i x) (fun i j => F i j x) l with hWdef
  have hW : ∀ l, ContMDiff I 𝓘(ℝ) 1 (W l) := fun l =>
    (contMDiff_wedgeField ha hF.contMDiff l).of_le (by simp)
  have hWc : ∀ l, HasCompactSupport (W l) := fun l => HasCompactSupport.intro hK fun x hx => by
    simp only [hWdef, h0 _ _ x hx]
    exact Fin.cases (by simp [wedgeField]) (fun l => by simp [wedgeField]) l
  have key : ∀ x, ∑ l, (frameDeriv e l (W l) x + frameDivergence he l x • W l x) =
      2 * ∑ i : Fin 3, inner ℝ (F 0 i.succ x) (F (i + 1).succ (i + 2).succ x) := fun x => by
    refine (hF.sum_frameDeriv_wedgeField he ha x).trans ?_
    by_cases hx : x ∈ K
    · simp only [h x hx, inner_neg_left, inner_neg_right, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp [h0 _ _ x hx]
  have h2 := integral_finsetSum (μ := frameVolume e) Finset.univ fun l _ =>
    integrable_frameDeriv_add_frameDivergence_smul he l (hW l) (hWc l)
  simp only [key, integral_frameDeriv_add_frameDivergence_smul he _ (hW _) (hWc _),
    Finset.sum_const_zero, integral_const_mul] at h2
  linarith

end FurtherProofs.PropertyP
