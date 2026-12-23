/-
Integrals over the solutions of dimension zero and one as numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.CurveIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FunctionIntegrand
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveCharts

/-!
# Integrals as numbers of solutions

The solutions of dimension zero are isolated, and the integral of the constant one is their number.
The solutions of dimension one are curves.  If the number of solutions on the levels of a function
is the same for all levels in an interval, then it is an integral over these curves.

## Main results

* `FurtherProofs.InstantonKnot.Problem.count_eq_finsum`: numbers of solutions as sums over orbits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.integral_one`: the integral of
  the constant one.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.integral_smul_eq`: the integral
  of a multiple of the differential of a function.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology RealInnerProductSpace
open Set Function Filter Manifold MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The line as a Euclidean space. -/
def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

theorem lineEquiv_one : lineEquiv 1 = EuclideanSpace.single 0 1 := by
  refine PiLp.ext fun i => ?_
  obtain rfl := Subsingleton.elim i 0
  exact (OrthonormalBasis.singleton_repr ..).trans (by simp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The number of solutions as a sum over orbits.** -/
theorem Problem.count_eq_finsum {Λ Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
    {P : Problem F.theory Λ Φ} {K K' : Set (Λ × (M → FormSpace))} [P.IsInvariant K]
    {P' : Problem F.theory Λ Φ'} {τ : Λ × (M → FormSpace) → ℤ}
    {Y : Set (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K))}
    {σ : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K) → ℤ}
    (h1 : ∀ z : P.SolutionSpace K, OrbitSpace.mk z ∈ Y → (z.parameter, z.field) ∈ P'.solutions K' ∧
      P'.IsRegular (z.parameter, z.field) ∧ τ (z.parameter, z.field) = σ (.mk z))
    (h2 : ∀ z ∈ P'.solutions K', P'.IsRegular z →
      ∃ w : P.SolutionSpace K, (w.parameter, w.field) = z ∧ OrbitSpace.mk w ∈ Y) :
    P'.count K' τ = ∑ᶠ q : Y, σ q := by
  classical
  choose r hr using fun q : Y => q.1.exists_mk_eq
  have hrY (q : Y) : OrbitSpace.mk (r q) ∈ Y := (hr q).symm ▸ q.2
  let Θ (q : Y) : Quotient (P'.setoid K') := ⟦⟨_, (h1 _ (hrY q)).1⟩⟧
  have hmk {z w : P.SolutionSpace K} :
      (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk w ↔
        z.parameter = w.parameter ∧ F.IsGaugeEquivalent z.field w.field :=
    OrbitSpace.mk_eq_iff.trans Problem.SolutionSpace.exists_smul_eq_iff
  have hΘ : Injective Θ := fun q q' h =>
    Subtype.ext ((hr q).symm.trans ((hmk.2 (Quotient.exact h)).trans (hr q')))
  have hinv (z : P.SolutionSpace K) {B : M → FormSpace} (hB : F.theory.IsField B)
      (hBz : F.IsGaugeEquivalent B z.field) :
      ∃ w : P.SolutionSpace K, w.parameter = z.parameter ∧ w.field = B :=
    ⟨⟨_, Problem.IsInvariant.mem_solutions (P := P) z.2 hB (.symm hBz)⟩, rfl, rfl⟩
  have hG (q : Y) : (if P'.IsRegular (Θ q).out.1 then τ (Θ q).out.1 else 0) = σ q := by
    have h3 : (Θ q).out.1.1 = (r q).parameter ∧ F.IsGaugeEquivalent (Θ q).out.1.2 (r q).field :=
      Quotient.mk_out (s := P'.setoid K') _
    obtain ⟨w, h4, h5⟩ := hinv (r q) (Θ q).out.2.1.isField h3.2
    have h6 : OrbitSpace.mk w = q.1 := (hmk.2 ⟨h4, h5 ▸ h3.2⟩).trans (hr q)
    obtain ⟨-, h7, h8⟩ := h1 w (h6 ▸ q.2)
    rw [h4, ← h3.1, h5] at h7 h8
    exact (if_pos h7).trans (h8.trans (congrArg σ h6))
  refine Eq.trans ?_ (finsum_congr hG)
  rw [← finsum_mem_range (f := fun q : Quotient (P'.setoid K') =>
    if P'.IsRegular q.out.1 then τ q.out.1 else 0) hΘ]
  refine (finsum_mem_univ _).symm.trans
    (finsum_mem_inter_support_eq' _ _ _ fun q hq => ⟨fun _ => ?_, fun _ => mem_univ _⟩)
  obtain ⟨w, h3, h4⟩ := h2 _ q.out.2 (by_contra fun h => hq (if_neg h))
  refine ⟨⟨.mk w, h4⟩, (Quotient.sound (s := P'.setoid K') ?_).trans q.out_eq⟩
  have h5 := hmk.1 (hr ⟨.mk w, h4⟩)
  exact ⟨h5.1.trans (congrArg Prod.fst h3), congrArg Prod.snd h3 ▸ h5.2⟩

/-- **Functions on parametrised curves of solutions.**  A function whose derivative does not vanish
at the middle of the curve is injective near it. -/
private theorem Problem.IsPositiveChart.exists_injOn {P : Perturbation F}
    {K : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant K]
    {sgn : Unit × (M → FormSpace) → (Unit × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Unit × EuclideanSpace ℝ (Fin 1))) → ℤ} {r : ℝ} (hr : 0 < r)
    {γ : EuclideanSpace ℝ (Fin 1) → P.problem.SolutionSpace K}
    (hγ : IsPositiveChart sgn (ball 0 r) γ) {𝒟 : Set (M → FormSpace)} {f : (M → FormSpace) → ℝ}
    {f' : SectionForm M FormSpace 1} (hf : F.forms.IsExtDeriv 𝒟 (.ofFunction f) f')
    (hf' : F.IsBasic 𝒟 f') (h𝒟 : ∀ z : P.problem.SolutionSpace K, z.field ∈ 𝒟)
    (h0 : P.problem.value sgn (f'.onPairs Unit) ((γ 0).parameter, (γ 0).field) ≠ 0) :
    ∃ V : Set ℝ, IsOpen V ∧ 0 ∈ V ∧ lineEquiv '' V ⊆ ball 0 r ∧
      InjOn (fun t => f (γ (lineEquiv t)).field) V ∧ ∀ t ∈ V,
        HasDerivAt (fun t => f (γ (lineEquiv t)).field) (orbitDensity (coordinates 1) γ
          (lineEquiv t) * P.problem.value sgn (f'.onPairs Unit)
            ((γ (lineEquiv t)).parameter, (γ (lineEquiv t)).field)) t := by
  obtain ⟨h1, h2⟩ := hf.fderiv_ofFunction isOpen_ball hγ.isSmoothFamily fun s _ => h𝒟 _
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := lineEquiv.toContinuousLinearEquiv
  have h3 (t : ℝ) (ht : lineEquiv t ∈ ball 0 r) :
      ContDiffAt ℝ ∞ (fun t => f (γ (lineEquiv t)).field) t :=
    (h1.contDiffAt (isOpen_ball.mem_nhds ht)).comp t e.contDiff.contDiffAt
  have h4 (t : ℝ) (ht : lineEquiv t ∈ ball 0 r) : HasDerivAt (fun t => f (γ (lineEquiv t)).field)
      (orbitDensity (coordinates 1) γ (lineEquiv t) * P.problem.value sgn (f'.onPairs Unit)
        ((γ (lineEquiv t)).parameter, (γ (lineEquiv t)).field)) t := by
    refine (((h1.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t e.hasDerivAt).congr_deriv ((h2 _ ht _).trans ?_)
    rw [hγ.density_mul_value ht fun y i ξ hξ hξ0 hy => hf'.apply_eq_zero (h𝒟 _)
      (γ _).isSolution.isField.1 hξ hξ0 (congrArg Prod.snd hy)]
    refine congrArg (f' _) (funext fun i => ?_)
    obtain rfl := Subsingleton.elim i 0
    exact congrArg (variation (fun s => (γ s).field) (lineEquiv t)) lineEquiv_one
  have h5 : lineEquiv 0 = 0 := map_zero lineEquiv
  have h6 : lineEquiv 0 ∈ ball 0 r := h5 ▸ mem_ball_self hr
  obtain ⟨L, hL⟩ := hγ.velocity 0 (h5 ▸ h6)
  have h7 : orbitDensity (coordinates 1) γ 0 ≠ 0 := by
    rw [orbitDensity, hL.fderiv, abs_ne_zero]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  have h8 : HasStrictDerivAt (fun t => f (γ (lineEquiv t)).field)
      (orbitDensity (coordinates 1) γ (lineEquiv 0) * P.problem.value sgn (f'.onPairs Unit)
        ((γ (lineEquiv 0)).parameter, (γ (lineEquiv 0)).field)) 0 :=
    (h4 0 h6).deriv ▸ (h3 0 h6).hasStrictDerivAt (by simp)
  have h9 := h8.hasStrictFDerivAt_equiv (h5 ▸ mul_ne_zero h7 h0)
  let φ := h9.toOpenPartialHomeomorph
  exact ⟨φ.source ∩ lineEquiv ⁻¹' ball 0 r, φ.open_source.inter
    (isOpen_ball.preimage lineEquiv.continuous), ⟨h9.mem_toOpenPartialHomeomorph_source, h6⟩,
      image_subset_iff.2 inter_subset_right, φ.injOn.mono inter_subset_left, fun t ht => h4 t ht.2⟩

namespace QuaternionBundle.Ends

variable [SigmaCompactSpace M] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {x : ∀ k, (N k).CriticalClass}

/-- The signs of isolated solutions. -/
private theorem sgn_linearization (hW : W.IsRegularUpTo P (0 : ℕ))
    {o : (P.family Unit).Signs (W.withLimits x)} (ho : o.IsInvariant)
    {z w : P.problem.SolutionSpace (W.ofDimension P.problem x (0 : ℕ))}
    (h : (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk w) :
    P.problem.IsRegular (z.parameter, z.field) ∧
      |o.sgn (w.parameter, w.field) (P.problem.framedLinearization (w.parameter, w.field) 0)| = 1 ∧
        o.sgn (z.parameter, z.field) (P.problem.linearization (z.parameter, z.field)) =
          o.sgn (w.parameter, w.field)
            (P.problem.framedLinearization (w.parameter, w.field) 0) := by
  obtain ⟨h1, h2⟩ := Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 h)
  have h3 := (hW.isRegularTo x).isRegular ⟨z.isSolution, z.mem.1⟩ z.mem.2 le_rfl
  obtain ⟨⟨L, hL, hi⟩, h4⟩ := ho.sgn_eq (F.theory.isCondition_of_subsingleton fun _ _ => ())
    z.isSolution.isField w.isSolution.isField z.mem.1 w.mem.1 h1 h2 h3
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have h5 := (hW.isRegularPoint le_rfl w).isInvertible w.isSolution.isField
    (F.imaginaryForms.isEmbedded hC)
  have h6 : .fst ℝ _ _ ∘L P.problem.framedLinearization (w.parameter, w.field) 0 ∘L
      .inr ℝ Unit F.imaginaryForms.jets = P.problem.fieldOperator (w.parameter, w.field) := by
    rw [hL.fieldOperator_eq w.isSolution.isField, ← hL.linearization_eq]
    rfl
  have h7 {Ψ : Type} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ]
      (L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Ψ) :
      o.sgn (w.parameter, w.field) L =
        o.signOf (⟨(w.parameter, w.field), w.mem.1⟩ : T.FieldSpace _) L := dif_pos w.mem.1
  obtain ⟨h8, h9⟩ := Orientation.signOf_eq_of_subsingleton o
    (z := (⟨(w.parameter, w.field), w.mem.1⟩ : T.FieldSpace _)) h6 h5
    (L := P.problem.linearization (w.parameter, w.field)) fun x => rfl
  exact ⟨h3, (congrArg _ (h7 _)).trans h8, h4.trans ((h7 _).trans (h9.trans (h7 _).symm))⟩

/-- A real condition lowers the dimension by one. -/
private theorem IsRegularUpTo.exists_hasDimension_sub {d : ℤ} (hW : W.IsRegularUpTo P d)
    {f : (M → FormSpace) → ℝ} (hf : F.theory.IsCondition fun (_ : Unit) A => f A) (c : ℝ)
    {z : Unit × (M → FormSpace)} (hz : F.theory.IsField z.2) (h0 : P.problem.equation z = 0)
    (hx : z.2 ∈ W.withLimits x) : ∃ k, P.problem.HasDimension z (k + 1) ∧
      ((P.family Unit).problem fun _ A => f A - c).HasDimension z k := by
  have (k : κ) := (hW.isMorse k).connectedSpace
  have hN (k : κ) := (hW.isMorse k).isRegular
  obtain ⟨A₀, R, hA₀, hn, h⟩ := hx
  obtain ⟨K, hK⟩ := W.exists_norm_le hA₀ h
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  have h1 := W.hasDimension_of_memLp (P := P.family Unit) hW.isCylindrical.isAdapted hN hA₀ h
    ⟨K, hK⟩ hC hz hn (fun l => hW.isCylindrical.posDef z.1 l)
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (h0 ▸ .zero)
  have h2 := W.hasDimension_of_memLp (P := P.family Unit) hW.isCylindrical.isAdapted hN hA₀ h
    ⟨K, hK⟩ hC hz hn (fun l => hW.isCylindrical.posDef z.1 l)
    (hf.comp (f := fun p => p.2 - c) (contDiff_snd.sub contDiff_const)) (h0 ▸ .zero)
  refine ⟨_, ?_, h2⟩
  convert h1 using 1
  rw [finrank_zero_of_subsingleton (R := ℝ) (M := Unit), finrank_self]
  push_cast
  ring

/-- The solutions of dimension one on a level of a function are regular there. -/
private theorem IsRegularUpTo.sgn_level (hW : W.IsRegularUpTo P (1 : ℕ))
    {o : (P.family Unit).Signs (W.withLimits x)} {f : (M → FormSpace) → ℝ}
    {f' : SectionForm M FormSpace 1} (hf : F.IsIntegrand (W.solutions P) (.ofFunction f) f')
    (hfc : F.theory.IsCondition fun (_ : Unit) A => f A) {c : ℝ}
    (hc : ((P.family Unit).problem fun _ A => f A - c).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ))) (hz : f z.field = c) :
    (z.parameter, z.field) ∈
        ((P.family Unit).problem fun _ A => f A - c).solutions {z | z.2 ∈ W.withLimits x} ∧
      ((P.family Unit).problem fun _ A => f A - c).IsRegular (z.parameter, z.field) ∧
        P.problem.value o.sgn (f'.onPairs Unit) (z.parameter, z.field) ≠ 0 ∧
          o.sgn (z.parameter, z.field) (((P.family Unit).problem fun _ A => f A - c).linearization
            (z.parameter, z.field)) = basisSign oneCoordinate * SignType.sign
              (P.problem.value o.sgn (f'.onPairs Unit) (z.parameter, z.field)) := by
  obtain ⟨𝒟, hd, hb, hb', h𝒟⟩ := hf.exists_isExtDeriv
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have h2 : (z.parameter, z.field) ∈
      ((P.family Unit).problem fun _ A => f A - c).solutions {z | z.2 ∈ W.withLimits x} :=
    ⟨⟨z.isSolution.isField, z.isSolution.equation_eq_zero, sub_eq_zero.2 hz⟩, z.mem.1⟩
  obtain ⟨k, ⟨L₁, hL₁, -, hi₁⟩, hk⟩ := hW.exists_hasDimension_sub hfc c z.isSolution.isField
    z.isSolution.equation_eq_zero z.mem.1
  obtain ⟨L₂, hL₂, -, hi₂⟩ := z.mem.2
  obtain rfl : k = 0 := by
    rw [hL₁.eq hL₂, hi₂] at hi₁
    simpa using hi₁.symm
  obtain ⟨L, hL, hi⟩ := hc.isRegular h2 hk le_rfl
  obtain ⟨h3, h4⟩ := (hW.isRegularPoint le_rfl z).sgn_level_eq z.isSolution.isField
    (F.imaginaryForms.isEmbedded hC) hd (h𝒟 _ ⟨x, z.isSolution, z.mem.1⟩) hL hi o z.mem.1
  rw [hL.linearization_eq]
  exact ⟨h2, ⟨L, hL, hi⟩, h3, h4⟩

/-- The regular solutions on a level of a function have the dimension one. -/
private theorem IsRegularUpTo.exists_of_level {d : ℤ} (hW : W.IsRegularUpTo P d)
    {f : (M → FormSpace) → ℝ} (hf : F.theory.IsCondition fun (_ : Unit) A => f A) {c : ℝ}
    {z : Unit × (M → FormSpace)}
    (hz : z ∈ ((P.family Unit).problem fun _ A => f A - c).solutions {z | z.2 ∈ W.withLimits x})
    (hr : ((P.family Unit).problem fun _ A => f A - c).IsRegular z) :
    ∃ w : P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ)),
      (w.parameter, w.field) = z ∧ f w.field = c := by
  obtain ⟨k, h3, ⟨L₁, hL₁, -, hi₁⟩⟩ := hW.exists_hasDimension_sub hf c hz.1.isField
    hz.1.equation_eq_zero hz.2
  obtain ⟨L, hL, e, rfl⟩ := hr
  obtain rfl : k = 0 := by
    rw [← hi₁, hL₁.eq hL]
    exact LinearEquiv.index_eq_zero (e := e.toLinearEquiv)
  exact ⟨⟨z, ⟨hz.1.isField, hz.1.equation_eq_zero, rfl⟩, hz.2, h3⟩, rfl,
    sub_eq_zero.1 hz.1.condition_eq_zero⟩

/-- **The number of solutions on a level** of a function on the curves of solutions. -/
private theorem IsRegularUpTo.number_level_eq (hW : W.IsRegularUpTo P (1 : ℕ))
    {o : (P.family Unit).Signs (W.withLimits x)} {f : (M → FormSpace) → ℝ}
    {f' : SectionForm M FormSpace 1} (hf : F.IsIntegrand (W.solutions P) (.ofFunction f) f')
    (hfc : F.theory.IsCondition fun (_ : Unit) A => f A) {c : ℝ}
    (hc : ((P.family Unit).problem fun _ A => f A - c).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    {v : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ))) → ℝ}
    (hv : ∀ z, v (.mk z) = P.problem.value o.sgn (f'.onPairs Unit) (z.parameter, z.field))
    {u : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ))) → ℝ}
    (hu : ∀ z, u (.mk z) = f z.field) :
    (∀ q, u q = c → v q ≠ 0) ∧
      ((P.family Unit).problem fun _ A => f A - c).number {z | z.2 ∈ W.withLimits x} o.sgn =
        basisSign oneCoordinate * ∑ᶠ q : {q // u q = c}, (SignType.sign (v q) : ℤ) := by
  have h1 := hW.sgn_level hf hfc hc (o := o)
  simp only [← hv, ← hu] at h1
  constructor
  · intro q hq
    obtain ⟨z, rfl⟩ := q.exists_mk_eq
    exact (h1 z hq).2.2.1
  · rw [mul_finsum]
    refine Problem.count_eq_finsum (P := P.problem) (Y := {q | u q = c})
      (σ := fun q => basisSign oneCoordinate * SignType.sign (v q))
      (fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.1, (h1 z hz).2.2.2⟩) fun z hz hr => ?_
    obtain ⟨w, h2, h3⟩ := hW.exists_of_level hfc hz hr
    exact ⟨w, h2, (hu w).trans h3⟩

variable [I.Boundaryless]

/-- **The volume of isolated solutions** is their number. -/
private theorem volume_singleton (hW : W.IsRegularUpTo P (0 : ℕ)) (hP : P.IsSmoothTerm)
    (hE : finrank ℝ E = 4) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (q : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (0 : ℕ)))) :
    MeasurableSet {q} ∧ P.problem.volume (W.ofDimension P.problem x (0 : ℕ)) 0 {q} = 1 := by
  obtain ⟨z, rfl⟩ := q.exists_mk_eq
  obtain ⟨r, hr, γ, hγ0, hγ, -⟩ := hW.exists_isSmoothChart hP hE hM z
  have h1 := (hW.isVolume_volume (x := x) (k := 0) le_rfl).2 _ _ hγ.toIsOrbitChart
  have h2 : ball (0 : EuclideanSpace ℝ (Fin 0)) r = univ :=
    eq_univ_of_forall fun s => Subsingleton.elim 0 s ▸ mem_ball_self hr
  have h3 : (fun s => OrbitSpace.mk (γ s)) '' ball (0 : EuclideanSpace ℝ (Fin 0)) r =
      {(OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _)} := by
    rw [h2, image_univ, range_unique, ← hγ0]
    exact congrArg (fun s => {OrbitSpace.mk (γ s)}) (Subsingleton.elim _ _)
  rw [← h3]
  refine ⟨h1.measurableSet_image h1.measurableSet subset_rfl, ?_⟩
  rw [h1.measure_image h1.measurableSet subset_rfl, h2, Measure.restrict_univ,
    volume_euclideanSpace_eq_dirac, lintegral_dirac]
  have h4 : orbitDensity (Problem.coordinates 0) γ 0 = 1 := by
    rw [orbitDensity, ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton, abs_one]
  rw [h4, ENNReal.ofReal_one]

/-- **The integral of the constant one over isolated solutions** is their number. -/
theorem IsRegularUpTo.integral_one (hW : W.IsRegularUpTo P (0 : ℕ)) (hP : P.IsSmoothTerm)
    (hE : finrank ℝ E = 4) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {o : (P.family Unit).Signs (W.withLimits x)} (ho : o.IsInvariant) :
    W.integral o (.ofFunction fun _ => 1) =
      P.problem.number {z | z.2 ∈ W.withLimits x} o.sgn := by
  have := W.lindelofSpace_orbitSpace (P := P.problem) (K := W.ofDimension P.problem x (0 : ℕ))
    fun z hz => hz.1
  have h1 := volume_singleton (x := x) hW hP hE hM
  have : MeasurableSingletonClass (OrbitSpace F.boundedGaugeGroup
    (P.problem.SolutionSpace (W.ofDimension P.problem x (0 : ℕ)))) := ⟨fun q => (h1 q).1⟩
  let v (q : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (0 : ℕ)))) : ℤ :=
    o.sgn (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field)
      (P.problem.framedLinearization
        (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field) 0)
  have h2 : W.integral o (.ofFunction fun _ => 1) = (∫ q, (v q : ℝ) ∂P.problem.volume
      (W.ofDimension P.problem x (0 : ℕ)) 0 : ℝ) :=
    congrArg _ (integral_congr_ae (.of_forall fun q => mul_one _))
  have hv (z : P.problem.SolutionSpace (W.ofDimension P.problem x (0 : ℕ))) :=
    sgn_linearization hW ho (OrbitSpace.exists_mk_eq (OrbitSpace.mk z)).choose_spec.symm
  have h3 := Problem.count_eq_finsum (P := P.problem) (P' := P.problem) (Y := univ)
    (K := W.ofDimension P.problem x (0 : ℕ)) (K' := {z | z.2 ∈ W.withLimits x}) (σ := v)
    (τ := fun z => o.sgn z (P.problem.linearization z))
    (fun z _ => ⟨⟨z.isSolution, z.mem.1⟩, (hv z).1, (hv z).2.2⟩)
    fun z hz hr => ⟨⟨z, hz.1, hz.2, hr.hasDimension⟩, rfl, mem_univ _⟩
  rw [finsum_set_coe_eq_finsum_mem, finsum_mem_univ] at h3
  rw [h2, integral_sign_eq (fun q => (h1 q).2) fun q => (sgn_linearization hW ho rfl).2.1,
    Problem.number, h3]
  exact Complex.ofReal_intCast _

/-- The curves of solutions have parametrisations on which a given function is injective. -/
private theorem IsRegularUpTo.exists_curve (hW : W.IsRegularUpTo P (1 : ℕ)) (hP : P.IsSmoothTerm)
    (hE : finrank ℝ E = 4) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {o : (P.family Unit).Signs (W.withLimits x)} (ho : o.IsInvariant)
    {f : (M → FormSpace) → ℝ} {f' : SectionForm M FormSpace 1}
    (hf : F.IsIntegrand (W.solutions P) (.ofFunction f) f')
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ)))
    (h0 : P.problem.value o.sgn (f'.onPairs Unit) (z.parameter, z.field) ≠ 0) :
    ∃ (V : Set ℝ) (γ : ℝ → P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ)))
      (g : ℝ → ℝ), IsDensityChart (P.problem.volume (W.ofDimension P.problem x (1 : ℕ)) 1) volume V
        (fun t => OrbitSpace.mk (γ t)) g ∧ (fun t => OrbitSpace.mk (γ t)) '' V ∈
          𝓝 (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) ∧
            InjOn (fun t => f (γ t).field) V ∧ ∀ t ∈ V, HasDerivAt (fun t => f (γ t).field)
              (g t * P.problem.value o.sgn (f'.onPairs Unit) ((γ t).parameter, (γ t).field)) t := by
  obtain ⟨𝒟, hd, hb, hb', h𝒟⟩ := hf.exists_isExtDeriv
  have hz𝒟 (z : P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ))) : z.field ∈ 𝒟 :=
    (h𝒟 _ ⟨x, z.isSolution, z.mem.1⟩).mem z.isSolution.isField.1
  obtain ⟨r, hr, γ, hγ0, hγ, -⟩ := hW.exists_isPositiveChart hP hE hM o one_ne_zero z
  obtain ⟨V, hV, hV0, hVr, hinj, hder⟩ := hγ.exists_injOn hr hd hb' hz𝒟
    (by rwa [hW.value_eq (k := 1) le_rfl ho hb' (hz𝒟 z) hγ0.symm])
  have hV' : IsOpen (lineEquiv.symm ⁻¹' V) := hV.preimage lineEquiv.symm.continuous
  have h1 := hγ.toIsOrbitChart.mono hV' fun s hs => hVr ⟨_, hs, lineEquiv.apply_symm_apply s⟩
  have h2 := (hW.isVolume_volume (x := x) (k := 1) le_rfl).2 _ _ h1
  have h3 : lineEquiv ⁻¹' (lineEquiv.symm ⁻¹' V) = V := ext fun t => by simp
  refine ⟨V, γ ∘ lineEquiv, orbitDensity (Problem.coordinates 1) γ ∘ lineEquiv,
    h3 ▸ h2.comp_equiv lineEquiv.toHomeomorph.toMeasurableEquiv
      (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr, ?_, hinj, hder⟩
  refine mem_of_superset (h1.isOpenEmbedding.isOpen_range.mem_nhds
    ⟨⟨0, by simpa using hV0⟩, hγ0⟩) ?_
  rintro - ⟨s, rfl⟩
  exact ⟨_, s.2, congrArg (fun s => OrbitSpace.mk (γ s)) (lineEquiv.apply_symm_apply s.1)⟩

/-- **Integrals as numbers of solutions.**  The function `f` has each value at some points of the
curves of solutions.  If the number of these is the same for all values then the integral of a
multiple of the differential of `f` is this number times an integral over the values. -/
theorem IsRegularUpTo.integral_smul_eq (hW : W.IsRegularUpTo P (1 : ℕ)) (hP : P.IsSmoothTerm)
    (hE : finrank ℝ E = 4) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {o : (P.family Unit).Signs (W.withLimits x)} (ho : o.IsInvariant)
    {f : (M → FormSpace) → ℝ} {f' : SectionForm M FormSpace 1}
    (hf : F.IsIntegrand (W.solutions P) (.ofFunction f) f')
    (hfc : F.theory.IsCondition fun (_ : Unit) A => f A) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hi : W.IsIntegrable o ((fun A => ψ (f A)) • f')) {n : ℂ}
    (hn : ∀ c, ψ c ≠ 0 → ((P.family Unit).problem fun _ A => f A - c).IsRegularTo
      {z | z.2 ∈ W.withLimits x} 0 ∧ (((P.family Unit).problem fun _ A => f A - c).number
        {z | z.2 ∈ W.withLimits x} o.sgn : ℂ) = n) :
    W.integral o ((fun A => ψ (f A)) • f') = basisSign oneCoordinate * n * (∫ c, ψ c : ℝ) := by
  obtain ⟨𝒟, hd, hb, hb', h𝒟⟩ := hf.exists_isExtDeriv
  have hz𝒟 (z : P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ))) : z.field ∈ 𝒟 :=
    (h𝒟 _ ⟨x, z.isSolution, z.mem.1⟩).mem z.isSolution.isField.1
  let v (q : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ)))) : ℝ :=
    P.problem.value o.sgn (f'.onPairs Unit)
      (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field)
  let u (q : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x (1 : ℕ)))) : ℝ :=
    f q.exists_mk_eq.choose.field
  have hv (z) : v (.mk z) = P.problem.value o.sgn (f'.onPairs Unit) (z.parameter, z.field) :=
    hW.value_eq le_rfl ho hb' (hz𝒟 z) (OrbitSpace.exists_mk_eq _).choose_spec.symm
  have hu (z) : u (.mk z) = f z.field := by
    have h1 := (OrbitSpace.exists_mk_eq (G := F.boundedGaugeGroup) (.mk z)).choose_spec
    obtain ⟨-, h2⟩ := Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 h1)
    exact hfc.eq_of_isGaugeEquivalent () (Problem.SolutionSpace.isSolution _).isField h2
  have huc : Continuous u := by
    obtain ⟨S, -, hS⟩ := hW.exists_hasSlices
    have h1 := (hS x 1 le_rfl).continuous_condition hfc
    refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨z, rfl⟩ := q.exists_mk_eq
    rw [ContinuousAt, ← OrbitSpace.map_mk_nhds, tendsto_map'_iff, hu]
    exact (h1.tendsto z).congr fun w => (hu w).symm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ c, ψ c ≠ 0 →
      (m = n ∧ ((P.family Unit).problem fun _ A => f A - c).number {z | z.2 ∈ W.withLimits x}
        o.sgn = m) := by
    by_cases h : ∃ c, ψ c ≠ 0
    · obtain ⟨c, hc⟩ := h
      exact ⟨_, fun c' hc' => ⟨(hn c hc).2, by exact_mod_cast (hn c' hc').2.trans (hn c hc).2.symm⟩⟩
    · exact ⟨0, fun c hc => (h ⟨c, hc⟩).elim⟩
  have hs := basisSign_mul_self oneCoordinate
  have hnum {c : ℝ} (hc : ψ c ≠ 0) := hW.number_level_eq hf hfc (hn c hc).1 hv hu
  -- countably many parametrisations
  have := W.lindelofSpace_orbitSpace (P := P.problem) (K := W.ofDimension P.problem x (1 : ℕ))
    fun z hz => hz.1
  have hL : IsLindelof {q | ψ (u q) ≠ 0} := by
    obtain ⟨Z, hZ, -, h1, -⟩ := ((hψ.comp huc).isOpen_preimage _
      isOpen_compl_singleton).exists_iUnion_isClosed
    have h2 : ⋃ n, Z n = {q | ψ (u q) ≠ 0} := h1
    exact h2 ▸ isLindelof_iUnion fun n => (hZ n).isLindelof
  choose V γ g h1 h2 h3 h4 using fun q : {q | ψ (u q) ≠ 0} =>
    hW.exists_curve hP hE hM ho hf q.1.exists_mk_eq.choose ((hnum q.2).1 _ rfl)
  obtain ⟨t, ht, hcov⟩ := hL.elim_nhds_subcover' (fun q hq =>
    (fun s => OrbitSpace.mk (γ ⟨q, hq⟩ s)) '' V ⟨q, hq⟩) fun q hq =>
      (congrArg 𝓝 q.exists_mk_eq.choose_spec).ge (h2 ⟨q, hq⟩)
  have := ht.to_subtype
  have h5 : W.integral o ((fun A => ψ (f A)) • f') = (∫ q, ψ (u q) * v q ∂P.problem.volume
      (W.ofDimension P.problem x (1 : ℕ)) 1 : ℝ) := by
    refine congrArg _ (integral_congr_ae (.of_forall fun q => ?_))
    exact mul_left_comm _ _ _
  have h6 := IsDensityChart.integral_eq_mul_integral (ι := t) (f := u)
    (u' := fun i s => g i s * v (OrbitSpace.mk (γ i s)))
    (h := fun q => ψ (u q) * v q) (σ := fun q => SignType.sign (v q)) (ψ := ψ)
    (n := basisSign oneCoordinate * m) (fun i => h1 i)
    (hi.congr (.of_forall fun q => mul_left_comm _ _ _))
    (fun q hq => ?_) (fun q hq => by simp [hq]) (fun i s hs => ?_) (fun i => ?_)
    (fun i s hs => ?_) (fun i s hs => ?_) (fun q hq => ?_) (fun c hc => ?_)
  · rw [h5, h6]
    by_cases h : ∃ c, ψ c ≠ 0
    · obtain ⟨c, hc⟩ := h
      rw [← (hm c hc).1]
      push_cast
      ring
    · push Not at h
      simp [h]
  · obtain ⟨y, hy, s, hs, h7⟩ := mem_iUnion₂.1 (hcov hq)
    exact ⟨⟨y, hy⟩, s, hs, h7⟩
  · simp only [hu, hv]
    exact (h4 i s hs).hasDerivWithinAt
  · simpa only [hu] using h3 i
  · ring
  · rw [abs_mul, abs_of_nonneg ((h1 i).nonneg hs), mul_left_comm, SignType.intCast_cast,
      sign_mul_abs]
  · have h7 : v q ≠ 0 := (hnum hq).1 _ rfl
    rcases h7.lt_or_gt with h7 | h7 <;> simp [h7]
  · have h7 := (hnum hc).2
    rw [(hm c hc).2] at h7
    rw [h7, ← mul_assoc, hs, one_mul]

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
