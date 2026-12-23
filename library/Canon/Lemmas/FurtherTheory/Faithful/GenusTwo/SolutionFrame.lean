/-
Homogeneous coordinates of the moduli space from ratios and a connection form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.DenseHolomorphic
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalRatio
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates

/-!
# Homogeneous coordinates from ratios and a connection form

For one complex structure let functions on the moduli space be given that are holomorphic off a set
`D` and are coordinates of the moduli space there.  Vectors of sections of the prequantum line
bundle with these functions as ratios, of which one has zeros on `D` and a connection form of type
`(1, 0)`, are homogeneous coordinates of the moduli space.

## Main definitions

* `FurtherTheory.Faithful.IsHolomorphicData`: the functions are holomorphic and the form is of type
  `(1, 0)`.
* `FurtherTheory.Faithful.IsRatioChart`: the functions are coordinates.

## Main results

* `FurtherTheory.Faithful.dense_compl_of_zeros`: zeros of holomorphic functions are nowhere dense.
* `FurtherTheory.Faithful.exists_projectiveFrame`: the homogeneous coordinates.
-/

open FlatConnection QuantumRep.SUn Disproofs Filter Function Set Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) {m : ℕ}

/-- Off `D` the functions `c` are holomorphic for the complex structure of `h`, and the form `β` is
of type `(1, 0)`. -/
structure IsHolomorphicData (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (D : Set (SpecialUnitaryModuli g n d)) (c : SpecialUnitaryModuli g n d → Fin m → ℂ)
    (β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ) : Prop where
  isHolomorphicFunctionAt : letI := Q.charted
    ∀ x : irreducibleModuli g n d, x.1 ∉ D → ∀ i, IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
      (Q.complexStructure h hh) (fun y : irreducibleModuli g n d => c y.1 i) x
  form_complexStructure : ∀ x : irreducibleModuli g n d, x.1 ∉ D → ∀ X,
    β x (Q.complexStructure h hh x X) = Complex.I * β x X

variable {Q} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {b : Fin m}
  {D : Set (SpecialUnitaryModuli g n d)} {c : SpecialUnitaryModuli g n d → Fin m → ℂ}
  {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}

/-- The complex structures of the moduli space have holomorphic functions. -/
theorem hasHolomorphicFunctionsAt_complexStructure (Q : QuantumModuli g n d)
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d) : letI := Q.charted
    HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) m :=
  HasHolomorphicCoordinates.hasHolomorphicFunctionsAt (letI := Q.charted
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates) hh m

/-- A set is nowhere dense or everything if near every class it consists of the zeros of a function
that is holomorphic off it. -/
theorem dense_compl_of_zeros [PreconnectedSpace (irreducibleModuli g n d)]
    (hirr : Dense (irreducibleModuli g n d)) (hD : Dᶜ.Nonempty)
    (hr : letI := Q.charted
      ∀ x, ∃ r : SpecialUnitaryModuli g n d → ℂ, ContinuousAt r x ∧ (∀ᶠ y in 𝓝 x, r y = 0 ↔ y ∈ D) ∧
        ∀ m : irreducibleModuli g n d, m.1 = x →
          (∀ᶠ y in 𝓝 m, ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (fun y => r y.1) y) ∧
          ∀ᶠ y in 𝓝 m, y.1 ∉ D → IsHolomorphicFunctionAt (𝓡 (moduliDim g n))
            (Q.complexStructure h hh) (fun y => r y.1) y) : Dense Dᶜ := by
  let := Q.charted
  have := Q.isManifold
  set W : Set (irreducibleModuli g n d) := interior {x | x.1 ∈ D} with hW
  have hclosed : closure W ⊆ W := fun x hx => by
    obtain ⟨r, -, hr0, hr⟩ := hr x.1
    obtain ⟨hrs, hrh⟩ := hr x rfl
    have hφ0 : ∀ᶠ y : irreducibleModuli g n d in 𝓝 x, r y.1 = 0 ↔ y.1 ∈ D :=
      continuous_subtype_val.continuousAt.eventually hr0
    have hφh : ∀ᶠ y in 𝓝 x, y ∈ {y : irreducibleModuli g n d | y.1 ∉ D} ∪ W →
        IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh)
          (fun y => r y.1) y := by
      filter_upwards [hrh, hφ0.eventually_nhds] with y h1 h2 hy
      obtain hy | hy := hy
      · exact h1 hy
      · refine (IsHolomorphicFunctionAt.const 0).congr_of_eventuallyEq ?_
        filter_upwards [h2, isOpen_interior.mem_nhds hy] with y' h4 h5
        exact h4.2 (interior_subset (s := {x : irreducibleModuli g n d | x.1 ∈ D}) h5)
    have hS : Dense ({y : irreducibleModuli g n d | y.1 ∉ D} ∪ W) := by
      refine dense_iff_inter_open.2 fun O hO ⟨y, hy⟩ => ?_
      by_cases h : O ⊆ {x | x.1 ∈ D}
      · exact ⟨y, hy, .inr (interior_maximal h hO hy)⟩
      · obtain ⟨y', hy', hD⟩ := not_subset.1 h
        exact ⟨y', hy', .inl hD⟩
    have h1 := eventually_eq_zero_of_mem_closure
      (hasHolomorphicFunctionsAt_complexStructure Q hh _) (by
      filter_upwards [hrs, hφh.eventually_nhds] with y h1 h2
      exact isHolomorphicFunctionAt_of_dense
        (hasHolomorphicFunctionsAt_complexStructure Q hh y) hS h1 h2) isOpen_interior hx <| by
        filter_upwards [hφ0] with y h1 h2
        exact h1.2 (interior_subset (s := {x : irreducibleModuli g n d | x.1 ∈ D}) h2)
    rw [hW, mem_interior_iff_mem_nhds]
    filter_upwards [hφ0, h1] with y h2 h3
    exact h2.1 h3
  obtain hW0 | hW1 := isClopen_iff.1 (⟨isClosed_of_closure_subset hclosed, isOpen_interior⟩ :
    IsClopen W)
  · refine dense_iff_inter_open.2 fun O hO hO' => ?_
    obtain ⟨y, hy, hyi⟩ := hirr.inter_open_nonempty O hO hO'
    by_contra! h0
    have h1 : (⟨y, hyi⟩ : irreducibleModuli g n d) ∈ W :=
      interior_maximal (t := Subtype.val ⁻¹' O) (fun x hx => by
        by_contra hD
        exact (h0 ▸ ⟨hx, hD⟩ : x.1 ∈ (∅ : Set _))) (hO.preimage continuous_subtype_val) hy
    rw [hW0] at h1
    exact h1
  · obtain ⟨x, hx⟩ := hD
    obtain ⟨r, hrc, hr0, -⟩ := hr x
    obtain ⟨y, hyi, hy, hyD⟩ := ((mem_closure_iff_frequently.1 (hirr x)).and_eventually
      ((hrc.eventually_ne (mt hr0.self_of_nhds.1 hx)).and hr0)).exists
    have h2 : (⟨y, hyi⟩ : irreducibleModuli g n d) ∈ W := hW1 ▸ mem_univ _
    exact absurd (hyD.2 (interior_subset (s := {x : irreducibleModuli g n d | x.1 ∈ D}) h2)) hy

/-- The solutions over the whole moduli space are holomorphic sections. -/
theorem mem_verlindeFibre_of_isSolutionAt
    (hc : IsHolomorphicData Q h hh D c β) (hD : Dense Dᶜ) {f : Q.Total → Fin m → ℂ}
    (hf : ∀ x, IsSolutionAt Q b D c β f x)
    (hs : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞ fun q : IrrTotal Q => f q.1)
    (i : Fin m) : (fun p : IrrTotal Q => f p.1 i) ∈ Q.verlindeFibre 1 h hh := by
  let := Q.charted
  have := Q.isManifold
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun p => (hf _).continuousAt p rfl
  have hsi (i : Fin m) :
      ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ fun q : IrrTotal Q => f q.1 i :=
    (contDiff_apply ℝ ℂ i).contMDiff.comp hs
  have hsec : (fun p : IrrTotal Q => f p.1 i) ∈ Q.smoothSections 1 := ⟨hsi i, fun u p q hpq => by
    have h1 := congrFun ((hf _).smul_eq u p.1 rfl) i
    rw [hpq, Pi.smul_apply, smul_eq_mul] at h1
    rw [PNat.one_coe, pow_one, mul_comm, h1]⟩
  refine ⟨hsec, fun p => ?_, fun p => f p i, (continuous_apply i).comp hcont, fun p => rfl⟩
  refine (moduliLine Q h hh 1).isHolomorphicAt_of_dense
    (hasHolomorphicFunctionsAt_complexStructure Q hh) (s := Subtype.val ⁻¹' Dᶜ)
    (hD.preimage (f := Subtype.val) isOpen_irreducibleModuli.isOpenMap_subtype_val) hsec
      (fun x hx p hp => ?_) _ p rfl
  subst hp
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have hb : f p.1 b ≠ 0 := (hf _).base_ne_zero rfl hx
  have e : (fun q : IrrTotal Q => f q.1 i) =ᶠ[𝓝 p] fun q => c (Q.projIrr q).1 i * f q.1 b := by
    filter_upwards [((hsi b).continuous.continuousAt (x := p)).eventually_ne hb] with q hq
    have h1 : Q.proj q.1 ∉ D := fun h0 => hq ((hf _).base_eq_zero q.1 rfl h0)
    exact (congrFun ((hf _).eq_smul q.1 rfl h1) i).trans (mul_comm _ _)
  refine (isHolomorphicSectionAt_congr e).2 ((isHolomorphicSectionAt_mul_iff Q.θ _
    ((hπ p).mdifferentiableAt (by simp)) (Q.surjective_mfderiv_proj p)
    (hc.isHolomorphicFunctionAt _ hx i).1 ((hsi b p).mdifferentiableAt (by simp)) hb
    fun v w hvw => ?_).2 (hc.isHolomorphicFunctionAt _ hx i))
  have h1 := (hf _).cov_eq p rfl hx
  refine (h1 w).trans ?_
  rw [show Q.dproj p w = Q.complexStructure h hh _ (Q.dproj p v) from hvw,
    hc.form_complexStructure _ hx, mul_assoc, ← h1 v]
  rfl

variable (Q) in
/-- Off `D` the functions `c` are coordinates of the moduli space: they separate the classes, are
immersive at the irreducible ones and satisfy a homogeneous equation at the reducible ones. -/
structure IsRatioChart (D : Set (SpecialUnitaryModuli g n d))
    (c : SpecialUnitaryModuli g n d → Fin m → ℂ) : Prop where
  injOn : InjOn c Dᶜ
  eq_zero : letI := Q.charted
    ∀ x : irreducibleModuli g n d, x.1 ∉ D → ∀ X, (∀ i, dComplex (𝓡 (moduliDim g n))
      (fun y : irreducibleModuli g n d => c y.1 i) x X = 0) → X = 0
  exists_polynomial : ∃ (l : ℕ) (P : MvPolynomial (Fin m) ℂ), P ≠ 0 ∧ P.IsHomogeneous l ∧
    ∀ x ∉ irreducibleModuli g n d, x ∉ D → MvPolynomial.eval (c x) P = 0

/-- Solutions over the whole moduli space whose ratios are coordinates are homogeneous
coordinates. -/
theorem exists_projectiveFrame
    (hc : IsHolomorphicData Q h hh D c β) (hc' : IsRatioChart Q D c) (hD : Dense Dᶜ)
    {f : Q.Total → Fin m → ℂ} (hf : ∀ x, IsSolutionAt Q b D c β f x)
    (hs : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞ fun q : IrrTotal Q => f q.1) :
    ∃ P : ProjectiveFrame Q h hh m, P.toFun = f := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun p => (hf _).continuousAt p rfl
  have hDf : ∀ p, f p b ≠ 0 → Q.proj p ∉ D := fun p hp h0 => hp ((hf _).base_eq_zero p rfl h0)
  refine ⟨⟨f, b, hcont, mem_verlindeFibre_of_isSolutionAt hc hD hf hs,
    fun p => (hf _).ne_zero p rfl, ((isOpenQuotientMap_proj Q).dense_preimage_iff.2 hD).mono
      fun p hp => (hf _).base_ne_zero rfl hp, fun p q a hp hq => ?_, fun p v a hp hv => ?_, ?_⟩,
    rfl⟩
  · have h1 := (hf _).eq_smul p rfl (hDf p hp)
    have ha : a ≠ 0 := fun h0 => (hf _).ne_zero q rfl (by rw [hq, h0, zero_smul])
    have hqb : f q b ≠ 0 := by
      rw [hq]
      exact mul_ne_zero ha hp
    have h2 := (hf _).eq_smul q rfl (hDf q hqb)
    refine hc'.injOn (hDf q hqb) (hDf p hp) (smul_right_injective _ hqb ?_)
    simp only [← h2]
    rw [hq, Pi.smul_apply, smul_assoc, ← h1]
  · let := Q.charted
    refine hc'.eq_zero (Q.projIrr p) (hDf _ hp) _ fun i => ?_
    have hF : ∀ i, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
        (fun q : IrrTotal Q => f q.1 i) p := fun i =>
      ((contDiff_apply ℝ ℂ i).contMDiff.comp hs).mdifferentiable (by simp) p
    have e : (fun q : IrrTotal Q => f q.1 i) =ᶠ[𝓝 p]
        fun q => f q.1 b * c (Q.projIrr q).1 i := by
      have h1 : ∀ᶠ q : IrrTotal Q in 𝓝 p, f q.1 b ≠ 0 := ContinuousAt.eventually_ne
        (((continuous_apply b).comp hcont).comp continuous_subtype_val).continuousAt hp
      filter_upwards [h1] with q hq
      exact congrFun ((hf _).eq_smul q.1 rfl (hDf _ hq)) i
    have h1 := ((hF b).hasMFDerivAt.mul (((hc.isHolomorphicFunctionAt (Q.projIrr p) (hDf _ hp)
      i).1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((Q.contMDiff_proj.mdifferentiable (by simp)) p).hasMFDerivAt)).mfderiv
    have h2 := e.mfderiv_eq (I := 𝓡 (moduliDim g n + 1)) (I' := 𝓘(ℝ, ℂ))
    have h3 := congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => A v)
      (h2.trans h1)
    change (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
        (fun q : IrrTotal Q => f q.1 i) p v) : ℂ) =
      f p.1 b * dComplex (𝓡 (moduliDim g n)) (fun y : irreducibleModuli g n d => c y.1 i)
        (Q.projIrr p) (Q.dproj p v) + c (Q.projIrr p).1 i * (id (mfderiv (𝓡 (moduliDim g n + 1))
          𝓘(ℝ, ℂ) (fun q : IrrTotal Q => f q.1 b) p v) : ℂ) at h3
    have h4 : f p.1 i = f p.1 b * c (Q.projIrr p).1 i := e.self_of_nhds
    rw [hv, hv, h4] at h3
    exact (mul_eq_zero.1 (by linear_combination -h3)).resolve_left hp
  · obtain ⟨l, P, hP, hl, hx⟩ := hc'.exists_polynomial
    refine ⟨l, P, hP, hl, fun p hp hpb => ?_⟩
    rw [(hf _).eq_smul p rfl (hDf p hpb), eval_smul_of_isHomogeneous hl,
      hx _ hp (hDf p hpb), mul_zero]

end FurtherTheory.Faithful

end
