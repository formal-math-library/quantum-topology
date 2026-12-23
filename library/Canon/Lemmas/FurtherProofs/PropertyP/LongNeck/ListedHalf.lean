/-
Regular data on a half with a given list of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ListedClass
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopAdjustment
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NearConnection
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfAdjustable
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LocalSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MorePaths

/-!
# Regular data with a given list of solutions

On a half of a twisted space without torus ends let there be an equation and one insertion, with
complete lists of the regular solutions of the smallest index at which the condition holds.  The
equation need not be in general position: where the condition does not hold, there may be solutions
of negative index, but not less than `-4`.  Then there are data in general position on the half with
the same lists and signs.

## Main definitions

* `FurtherProofs.PropertyP.Insertions.enlarge`: insertions in larger regions.
* `FurtherProofs.PropertyP.Adjustment.change`: insertions with further paths and shifts.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsLateEndTerm.sub_mem_approximable`: linearised equations
  at solutions which are near each other.
* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.exists_isRegularData_isSignedList`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

section Insertions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ι κ ν Φ : Type*}

/-- The same insertions in larger regions. -/
def Insertions.enlarge (C : Insertions e G ι κ Φ) (O : Set M) : Insertions e G ι κ Φ :=
  { C with region := fun i => C.region i ∪ O }

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The insertions `C` with further paths and shifts, with the coefficients `p`. -/
abbrev Adjustment.change {C : Insertions e G ι κ Φ} (D : Adjustment C ν)
    (p : (ι → ν → ℝ) × (ι → Φ)) : Insertions e G ι (κ ⊕ ν) Φ :=
  D.insertions (fun _ => C.weight) (fun _ => C.place) (fun _ => 1) (p, (0 : Fin 0 → ℝ))

private theorem derivForm_change_zero [Fintype κ] [Fintype ν] {C : Insertions e G ι κ Φ}
    (D : Adjustment C ν) (A a : Fin 4 → M → ℍ[ℝ]) (x : ι → M) :
    (D.change 0).derivForm q A a x = C.derivForm q A a x :=
  funext fun i => Prod.ext ((Fintype.sum_sum_type _).trans (by
    simp [Adjustment.insertions, Insertions.addPaths, Insertions.addWeights, Insertions.vary,
      transportSumDeriv, Insertions.derivForm]
    rfl)) rfl

private theorem isAdmissible_select [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {ι' : Type*} {C : Insertions e G ι κ Φ}
    {P : Perturbation (I := I) e q} (h : C.IsAdmissible P) (f : ι' → ι) :
    (C.select f).IsAdmissible P where
  isOpen_region i := h.isOpen_region (f i)
  isOpen_domain i := h.isOpen_domain (f i)
  domain_subset i := h.domain_subset (f i)
  disjoint_support i := h.disjoint_support (f i)
  isTransportWeight i := h.isTransportWeight (f i)
  point_mem i := h.point_mem (f i)
  contMDiff_place i := h.contMDiff_place (f i)

end Insertions

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The constants of the analysis on a half. -/
private theorem exists_isEmbedded (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] :
    (∃ C₁ : ℝ≥0, IsEmbedded L.toPiece.isLocalFrameOn pairTwist C₁) ∧
      DenseRange (smoothJet (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn) := by
  obtain ⟨C₁, hC₁⟩ := L.exists_isSobolevPiece_univ
  exact ⟨⟨_, L.isExhaustion.isEmbedded L.toPiece.isLocalFrameOn hC₁ pairTwist⟩,
    denseRange_smoothJet L.toPiece.isTwist
      L.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion⟩

/-- Without torus ends the neck is the only end. -/
private theorem isExhaustion_of_card_eq_zero [CompactSpace N] (L : TwistedHalf f A c)
    (h0 : L.card = 0) : IsExhaustion L.toPiece.frame L.neckTime := by
  refine L.isProductEnd.isExhaustion L.toPiece.isLocalFrameOn L.isNeckTimeFunction.contMDiff
    one_pos ((L.isCompact_le 1).of_isClosed_subset (isClosed_le
      L.isNeckTimeFunction.contMDiff.continuous continuous_const) fun y hy =>
        ⟨le_of_not_gt fun hy => ?_, hy⟩)
  obtain ⟨k, -⟩ := L.exists_toFun_eq y (one_pos.trans hy)
  exact (h0 ▸ k).elim0

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N]
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ κ' : Type*} {L : TwistedHalf f A c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {S : SliceTerm hf pairTwist} {V : Set N}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ} {Ψ : κ' → TorusColumn J N (Fin 2 → ℤˣ)}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {ht : IsTwist f pairTwist}

omit [J.Boundaryless] [T2Space N] in
/-- **The linearised equations at solutions which are near each other** differ by a compact
operator on a half without torus ends. -/
theorem IsLateEndTerm.sub_mem_approximable {b : ℝ≥0} (h : L.IsLateEndTerm S b P)
    (h0 : L.card = 0) {C₁ : ℝ≥0} (hC₁ : IsEmbedded L.toPiece.isLocalFrameOn pairTwist C₁)
    (hd : DenseRange (smoothJet (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn))
    {B B' : Fin 4 → L.toPiece → ℍ[ℝ]} (hB : IsConnection (𝓡 4) pairTwist B)
    (hB' : IsConnection (𝓡 4) pairTwist B') (hb : ∃ b, ∀ i x, ‖B i x‖ ≤ b)
    (hb' : ∃ b, ∀ i x, ‖B' i x‖ ≤ b) (hn : IsNear L.toPiece.frame B' B) {D D'}
    (hD : IsLinearization L.toPiece.isLocalFrameOn P B D)
    (hD' : IsLinearization L.toPiece.isLocalFrameOn P B' D') : D' - D ∈ approximable _ _ := by
  obtain ⟨N₀, hN₀⟩ := L.exists_structureFunction_le
  have hm : ∀ {B : Fin 4 → L.toPiece → ℍ[ℝ]}, IsConnection (𝓡 4) pairTwist B →
      (∃ b, ∀ i x, ‖B i x‖ ≤ b) → _ := fun hB hb =>
    memLp_top_deformationPotential (he := L.toPiece.isLocalFrameOn)
      (fun i => (hB i).1.continuous) hN₀ hb.choose_spec
  set s : L.toPiece → ℝ := (L.later b).neckTime
  have h1 : P.IsLocalOver fun y => max 0 (s y) := h.isEndTerm.isLocalOver
  have h2 : ∀ y, lateTime (s y - (0 : ℝ≥0)) = lateTime (max 0 (s y)) := fun y => by
    rw [NNReal.coe_zero, sub_zero]
    rcases le_total 0 (s y) with h1 | h1
    · rw [max_eq_right h1]
    · rw [max_eq_left h1, lateTime_of_nonpos h1, lateTime_of_nonpos le_rfl]
  have h3 : P.IsTermOver fun y => lateTime (s y - (0 : ℝ≥0)) :=
    ⟨⟨0, h1.mono fun y z hyz => by simp only [h2, hyz]⟩,
      fun y => .inl ⟨_, h1, fun z hz => by simp only [h2, hz]⟩⟩
  rw [hD.eq hd (isLinearization_sliceDeriv L.toPiece.isTwist hB (hm hB hb) hC₁ hd),
    hD'.eq hd (isLinearization_sliceDeriv L.toPiece.isTwist hB' (hm hB' hb') hC₁ hd)]
  exact h3.sliceDeriv_sub_mem_approximable hn L.toPiece.isTwist hB' hB (hm hB' hb') (hm hB hb) hC₁
    hd (isExhaustion_of_card_eq_zero ((L.later b).later 0) h0)
      ((L.later b).later 0).isNeckTimeFunction.smul

/-- **Enough loops**: the region of an insertion is enlarged, so that there are further paths whose
transports take all values at the solutions of bounded energy. -/
private theorem IsStartTerm.exists_enlarge [PreconnectedSpace L.toPiece] (hP : L.IsStartTerm S V P)
    (ht : IsTwist f pairTwist) (hx : S.IsQuietSystem x) (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) {l : List (Place L.toPiece)}
    [Unique (Fin l.length)] {ϑ : Type}
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} (hC : C.IsAdmissible P)
    (hCl : C.IsAt l) (hCb : ∀ i, C.base i ∈ C.region i)
    (hCr : ∀ i k, (C.path i k).RunsIn (C.region i)) (T E₀ : ℝ) :
    ∃ (O : Set L.toPiece) (T' : ℝ), T ≤ T' ∧ (C.enlarge O).IsAdmissible P ∧ (C.enlarge O).IsAt l ∧
      (∀ y ∈ O, L.neckTime y < T') ∧ ∃ (n : ℕ) (D : Adjustment (C.enlarge O) (Fin n)),
        (∀ i (g : Fin 2 → ℤˣ) y, D.cutoff i (g • y) = D.cutoff i y) ∧
        (∀ i, ∀ y ∈ C.domain i, C.place i y = 0 → ∀ᶠ z in 𝓝 y, D.cutoff i z = 1) ∧
        ∀ B ∈ solutionsAt L.toPiece.isLocalFrameOn P L.neckTime (Icc T T') E₀, ∀ i,
          ∀ y ∈ tsupport (D.cutoff i), Surjective fun v : Fin n → ℝ =>
            transportSum pairTwist (D.path i) (fun k => v k • D.weight i k) B y := by
  have hCV : ∀ i, C.region i ⊆ L.startPart V := fun i y hy => not_not.1 fun h =>
    disjoint_left.1 (hC.disjoint_support i) hy (hP.support_eq ▸ h)
  let K : Fin l.length → Set L.toPiece := fun i =>
    insert (C.base i) {y | y ∈ C.domain i ∧ C.place i y = 0}
  obtain ⟨z, hz, hzs⟩ := exists_hasStrip (L := L) hΨ (z := C.base default)
    ⟨Classical.arbitrary N, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ] at hz
  obtain ⟨O, T', hT, hO, hO'⟩ := exists_isRegionSystem hP.isEndTerm (fun t h => startCut_eq_one h)
    hx ht (isOpen_startPart hV) (fun g y hy => smul_mem_startPart hVG g hy) (K := K)
    (D := fun _ => L.startPart V) (fun i => (hCl.isCompact_zeros i).insert _)
    (fun i => insert_subset (hCV i (hCb i)) fun y hy => hCV i (hC.domain_subset i hy.1))
    (fun _ => isOpen_startPart hV) (fun _ g y hy => smul_mem_startPart hVG g hy)
    (fun i => ⟨z, hz, hzs⟩) T E₀
  have hi : ∀ i, O i = O default := fun i => congrArg O (Unique.eq_default i)
  have hOC : (C.enlarge (O default)).IsAdmissible P :=
    { hC with
      isOpen_region := fun i => (hC.isOpen_region i).union (hO.isOpen _)
      domain_subset := fun i => (hC.domain_subset i).trans subset_union_left
      disjoint_support := fun i => disjoint_union_left.2 ⟨hC.disjoint_support i, by
        rw [hP.support_eq]
        exact disjoint_compl_right_iff_subset.2 (subset_closure.trans (hO.closure_subset _))⟩
      point_mem := fun i k y _ hy s _ =>
        .inl (hCr i k y ((hC.isTransportWeight i).tsupport_subset k hy) s) }
  refine ⟨O default, T', hT, hOC, { hCl with
    smul_mem_region := fun i g y hy => hy.imp (hCl.smul_mem_region i g) (hO.smul_mem _ g)
    disjoint_region := fun h => absurd (Subsingleton.elim _ _) h }, (hO' default).1, ?_⟩
  obtain ⟨n, D, -, hDG, hD1, hDs⟩ := Insertions.exists_adjustment (C := C.enlarge (O default))
    (O := O) (L := fun i => {y | y ∈ C.domain i ∧ C.place i y = 0}) L.toPiece.isLocalFrameOn
    L.toPiece.isTwist hO.isOpen (fun i => (hO.isConnected i).isPreconnected)
    (fun i g _ => hO.smul_mem i g) (fun i => (hi i).subset.trans subset_union_right)
    (fun i => hO.subset i (mem_insert _ _)) hC.isOpen_domain (fun i g _ => hCl.smul_mem_domain i g)
    hCl.isCompact_zeros (fun i y hy => hy.1) (fun i => (subset_insert _ _).trans (hO.subset i))
    (fun B hB => hB.1) fun i => (hO' i).2
  exact ⟨n, D, hDG, fun i y hy h0 => (hD1 i).filter_mono (nhds_le_nhdsSet
    (s := {y | y ∈ C.domain i ∧ C.place i y = 0}) ⟨hy, h0⟩), hDs⟩

/-- **Regular data** from general position after a late change. -/
private theorem IsLateChange.exists_isRegularData [Finite κ'] {T : ℝ}
    {P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} (hP' : L.IsLateChange hf Ψ T P P')
    (hP : L.IsStartTerm S V P) (hSl : S.IsLoopSum ht V) (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hi : L.HasIndexFormula S x m a)
    (hT : 1 / 2 ≤ T) {l : List (Place L.toPiece)} {μ ν : Type} [Fintype μ] [Fintype ν]
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) μ ℂ} (hC : C.IsAdmissible P)
    (hCl : C.IsAt l) (hCr : ∀ i k, (C.path i k).RunsIn (C.region i))
    (hCT : ∀ i, ∀ y ∈ C.region i, L.neckTime y < T) (D : Adjustment C ν)
    (hDG : ∀ i (g : Fin 2 → ℤˣ) y, D.cutoff i (g • y) = D.cutoff i y)
    (p : (Fin l.length → ν → ℝ) × (Fin l.length → ℂ))
    (hgen : IsInGeneralPosition L.toPiece.isLocalFrameOn P' (D.change p)) :
    ∃ b₀ : ℝ≥0, ∀ b ≥ b₀, (L.later b).IsRegularData S V x m a l P' (D.change p) := by
  obtain ⟨b₀, hb₀⟩ := hP'.exists_isCountData hP hSl hΨ hV hVG hT hC hCl hCr hCT D hDG p
    (0 : Fin 0 → ℝ)
  obtain ⟨b₁, hb₁⟩ := hP'.exists_isLateEndTerm hP (one_half_pos.trans_le hT)
  obtain ⟨⟨C₁, hC₁⟩, hd⟩ := L.exists_isEmbedded
  obtain ⟨N₀, hN₀⟩ := L.exists_structureFunction_le
  have hlin : ∀ {B}, IsSolution L.toPiece.isLocalFrameOn P' B → (∃ K : ℝ, ∀ i y, ‖B i y‖ ≤ K) →
      ∀ {b k}, IsAsymptotic pairTwist hf A (L.later b).neck B (x k) →
        ∃ D, IsLinearization L.toPiece.isLocalFrameOn P' B D ∧ (D.toLinearMap.index : ℝ) =
          2 * charge L.toPiece.isLocalFrameOn B + m k - a := fun {B} hB hb {b k} hk => by
    have h1 := isLinearization_sliceDeriv (P := P') L.toPiece.isTwist hB.isConnection
      (memLp_top_deformationPotential (fun i => (hB.isConnection i).1.continuous) hN₀
        hb.choose_spec) hC₁ hd
    exact ⟨_, h1, (hi hb₁ hB hb ((isAsymptotic_later hB.isConnection b).1 hk) h1).2⟩
  refine ⟨b₀, fun b hb => ⟨hb₀ b hb,
    { isAdmissible := (hb₀ b hb).isAdmissible
      isCompact := (hb₀ b hb).isAt.isCompact_zeros
      ncard_lt := fun y => ((hb₀ b hb).isAt.ncard_le y).trans_lt (by simp)
      two_mul_card_le := fun {k B K y} hB hb hk hy => by
        obtain ⟨D', hD', h1⟩ := hlin hB hb hk
        rw [← h1]
        exact_mod_cast hgen.two_mul_card_le hB hb hD' hy }, ?_⟩⟩
  rintro k r z hr ⟨hB, hb, hk, hz, h1, h2⟩
  obtain ⟨D', hD', h3⟩ := hlin hB hb hk
  refine hgen.isRegularInsertion hB hb hD' h1 h2 ?_
  rw [hz, hr] at h3
  rw [Fintype.card_fin]
  exact_mod_cast h3

/-- The expected dimension of a solution in terms of its charge and its limit. -/
private theorem IsLateEndTerm.expectedDim_eq {b : ℝ≥0} (h : L.IsLateEndTerm S b P)
    (ht : IsTwist f pairTwist) (hS : S.IsNeckSystem V x m) (hi : L.HasIndexFormula S x m a)
    {B : Fin 4 → L.toPiece → ℍ[ℝ]} (hB : IsSolution L.toPiece.isLocalFrameOn P B)
    (hb : ∃ K, ∀ i y, ‖B i y‖ ≤ K) {k : κ} (hk : IsAsymptotic pairTwist hf A L.neck B (x k)) :
    (L.expectedDim hf x m a B : ℝ) = 2 * charge L.toPiece.isLocalFrameOn B + m k - a := by
  obtain ⟨⟨C₁, hC₁⟩, hd⟩ := L.exists_isEmbedded
  exact hi.expectedDim_eq ht hS.isQuietSystem
    (fun k k' h => congrArg m (hS.eq_of_isGaugeEquivalent h)) hC₁ hd h hB hb hk

section Listed

variable [Finite κ] (hS : S.IsNeckSystem V x m) (hi : L.HasIndexFormula S x m a)
  {l : List (Place L.toPiece)} {ϑ : Type} [Fintype ϑ]
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} (hC : C.IsAdmissible P)
  {β : Type*} {α : β → Type*} {A₀ : β → Fin 4 → L.toPiece → ℍ[ℝ]}
  (hA₀ : ∀ j, ∃ b, ∀ i y, ‖A₀ j i y‖ ≤ b) {ε : ∀ j, α j → ℤ}
  (h4 : ∀ {B k}, IsSolution L.toPiece.isLocalFrameOn P B → (∃ b, ∀ i y, ‖B i y‖ ≤ b) →
    IsAsymptotic pairTwist hf A L.neck B (x k) →
      -4 ≤ 2 * charge L.toPiece.isLocalFrameOn B + m k - a)
  (h2 : ∀ {k b z}, z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b →
    2 ≤ 2 * b + m k - a ∧
      (2 * b + m k - a = 2 → ∃ j, InClass L.toPiece.frame pairTwist (A₀ j) z.1))
  (hs : ∀ j, ∃ B y, IsSignedList L.toPiece.isLocalFrameOn P C (A₀ j) B y (ε j))

omit [Finite κ] in
include hS hi hA₀ h4 h2 hs in
/-- Listed solutions in terms of charges and limits. -/
private theorem IsLateEndTerm.isListed {b : ℝ≥0} (h : L.IsLateEndTerm S b P)
    (ht : IsTwist f pairTwist) {O : Set L.toPiece}
    (hO : (C.enlarge O).IsAdmissible P) {ν : Type*} [Fintype ν] (D : Adjustment (C.enlarge O) ν) :
    IsListed L.toPiece.isLocalFrameOn P (D.change 0) (L.expectedDim hf x m a) A₀ ε := by
  have hdim : ∀ {B}, IsSolution L.toPiece.isLocalFrameOn P B → (∃ b, ∀ i y, ‖B i y‖ ≤ b) →
      ∃ k, IsAsymptotic pairTwist hf A L.neck B (x k) ∧
        (L.expectedDim hf x m a B : ℝ) = 2 * charge L.toPiece.isLocalFrameOn B + m k - a :=
    fun hB hb => (h.exists_isAsymptotic ht hS.isQuietSystem hB).imp fun k hk =>
      ⟨hk, h.expectedDim_eq ht hS hi hB hb hk⟩
  have hval : ∀ B y, (D.change 0).value pairTwist B y = C.value pairTwist B y := fun B y =>
    Insertions.value_addPaths_of_eq_zero B y (.inr rfl)
  have key : ∀ {B y}, IsSolution L.toPiece.isLocalFrameOn P B → (∃ b, ∀ i y, ‖B i y‖ ≤ b) →
      (D.change 0).Holds pairTwist B Finset.univ y → 2 ≤ L.expectedDim hf x m a B ∧
        (L.expectedDim hf x m a B = 2 → ∃ j, InClass L.toPiece.frame pairTwist (A₀ j) B) :=
    fun {B y} hB hb hy => by
      obtain ⟨k, hk, h1⟩ := hdim hB hb
      obtain ⟨h3, h4⟩ := h2 (z := (B, y)) ⟨hB, hb, hk, rfl, fun i => (hy i (Finset.mem_univ i)).1,
        (hval B y).symm.trans (funext fun i => (hy i (Finset.mem_univ i)).2)⟩
      rw [← h1] at h3 h4
      exact ⟨mod_cast h3, fun h => h4 (mod_cast h)⟩
  obtain ⟨⟨C₁, hC₁⟩, hd⟩ := L.exists_isEmbedded
  refine ⟨fun hB hb => ?_, fun hB hb hy => (key hB hb hy).1, fun hB hb hy => (key hB hb hy).2,
    fun j => (hs j).imp fun B => Exists.imp fun y hj => hj.congr (.refl _) (hA₀ j) L.toPiece.isTwist
      hC₁ hd L.exists_structureFunction_le (D.isAdmissible (W := fun _ => (C.enlarge O).weight)
        (φ := fun _ => (C.enlarge O).place) hO _) (fun _ => rfl) (fun i => rfl)
          (fun i => subset_union_left) hval (derivForm_change_zero D)⟩
  obtain ⟨k, hk, h1⟩ := hdim hB hb
  have h3 := h4 hB hb hk
  rw [← h1] at h3
  exact_mod_cast h3

variable [Finite κ'] [PreconnectedSpace L.toPiece] (hP : L.IsStartTerm S V P) (h0 : L.card = 0)
  (hSl : S.IsLoopSum ht V) (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V)
  (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) [Unique (Fin l.length)] (hCl : C.IsAt l)
  (hCb : ∀ i, C.base i ∈ C.region i) (hCr : ∀ i k, (C.path i k).RunsIn (C.region i)) {T₀ : ℝ}
  (hCT : ∀ i, ∀ y ∈ C.region i, L.neckTime y < T₀) [Finite β] [∀ j, Finite (α j)]
  [∀ j, Nonempty (α j)]
include hS hi hC hA₀ h4 h2 hs hP h0 hSl hΨ hV hVG hCl hCb hCr hCT

/-- General position after a late change and with more paths, with the same lists. -/
private theorem IsStartTerm.exists_isListed : ∃ (O : Set L.toPiece) (T : ℝ) (n : ℕ)
    (D : Adjustment (C.enlarge O) (Fin n)) (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (p : (Fin l.length → Fin n → ℝ) × (Fin l.length → ℂ)), 1 / 2 ≤ T ∧
      L.IsLateChange hf Ψ T P P' ∧ (C.enlarge O).IsAdmissible P ∧ (C.enlarge O).IsAt l ∧
      (∀ i, ∀ y ∈ (C.enlarge O).region i, L.neckTime y < T) ∧
      (∀ i (g : Fin 2 → ℤˣ) y, D.cutoff i (g • y) = D.cutoff i y) ∧
      IsInGeneralPosition L.toPiece.isLocalFrameOn P' (D.change p) ∧
      IsListed L.toPiece.isLocalFrameOn P' (D.change p) (L.expectedDim hf x m a) A₀ ε := by
  have : Fact (IsTwist L.toPiece.frame pairTwist) := ⟨L.toPiece.isTwist⟩
  obtain ⟨⟨C₁, hC₁⟩, hd⟩ := L.exists_isEmbedded
  obtain ⟨χ, hχ⟩ := L.exists_isSlowCutoff
  obtain ⟨β', hβ⟩ := hS.exists_abs_function_le
  obtain ⟨M₀, hM₀⟩ := (finite_range m).bddBelow
  obtain ⟨E₀, hE₀⟩ := hP.exists_mem_solutionsAt (Ψ := Ψ) ht hS.isQuietSystem hβ ((6 + a - M₀) / 2)
  obtain ⟨O, T, hT, hOC, hOl, hOT, n, D, hDG, hD1, hDs⟩ := hP.exists_enlarge ht hS.isQuietSystem hΨ
    hV hVG hC hCl hCb hCr (max 1 T₀) E₀
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : (1 / 2 : ℝ) ≤ T + 1 := by linarith
  have hCT' : ∀ i, ∀ y ∈ (C.enlarge O).region i, L.neckTime y < T + 1 := fun i y hy =>
    hy.elim (fun hy => (hCT i y hy).trans_le (by linarith [(le_max_right 1 T₀).trans hT]))
      fun hy => (hOT y hy).trans (lt_add_one T)
  have hE : ∀ P' ∈ L.lateChanges hf Ψ (T + 1) P, ∀ B, IsSolution L.toPiece.isLocalFrameOn P' B →
      -E₀ ≤ charge L.toPiece.isLocalFrameOn B ∧ ∀ k,
        2 * charge L.toPiece.isLocalFrameOn B + m k - a ≤ 6 → ∀ i, ∀ y ∈ tsupport (D.cutoff i),
          Surjective fun v : Fin n → ℝ =>
            transportSum pairTwist (D.path i) (fun k => v k • D.weight i k) B y :=
    fun P' hP' B hB => (hE₀ hT1 (lt_add_one T) hP' hB).imp_right fun h k hk i y hy =>
      hDs B (solutionsAt_anti _ _ _ _ (Icc_subset_Icc_left (le_max_left _ _))
        (h (by linarith [hM₀ (mem_range_self k)]))) i y hy
  have hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y := fun y =>
    ⟨Classical.arbitrary N, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  have hadj := hP.isAdjustable (hN := L.exists_structureFunction_le) (hC₁ := hC₁) (hd := hd) hSl hS
    hΨ hL hi hT0 hOC hCT' (fun y => (hOl.ncard_le y).trans_lt (by simp)) (D := D) hD1
    (E₀ := E₀) fun P' hP' B hB => (hE P' hP' B hB).imp_right fun h k hk => h k (hk.trans (by
      rw [Fintype.card_unique]
      norm_num))
  have hadj₃ := hP.isAdjustable (hN := L.exists_structureFunction_le) (hC₁ := hC₁) (hd := hd) hSl
    hS hΨ hL hi hT0 (isAdmissible_select hOC fun _ : Fin 3 => default) (fun _ => hCT' default)
    (fun y => (ncard_le_ncard (subset_univ _)).trans_lt (by simp [ncard_univ])) (D := D.select _)
    (fun _ => hD1 default) (E₀ := E₀) fun P' hP' B hB => (hE P' hP' B hB).imp_right fun h k hk _ =>
      h k (hk.trans (by norm_num)) default
  obtain ⟨b, hb⟩ := (IsLateChange.refl (hf := hf) (Ψ := Ψ) (T := T + 1)).exists_isLateEndTerm hP
    (one_half_pos.trans_le hT0)
  obtain ⟨P', hP', p, hgen, hl⟩ := hadj.exists_isInGeneralPosition_isListed (mem_univ _)
    (P := fun _ => P) (fun _ => self_mem_lateChanges) hadj₃
    (fun P' hP' {B B'} hB hB' hb hb' hn D D' hD hD' => by
      obtain ⟨b, h⟩ := (hP' 0).1.exists_isLateEndTerm hP (one_half_pos.trans_le hT0)
      exact h.sub_mem_approximable h0 hC₁ hd hB.isConnection hB'.isConnection hb hb' hn hD hD')
    (fun P' hP' t _ => { hOC with disjoint_support := fun i => hadj.disjoint_support i t hP' })
    hA₀ hχ L.isExhaustion (hb.isListed hS hi hA₀ h4 h2 hs ht hOC D)
  exact ⟨O, T + 1, n, D, P' 0, p, hT0, (hP' 0).1, hOC, hOl, hCT', hDG, hgen, hl⟩

/-- **General position with the same lists of solutions.**  After a change of the term at a late
time and of the insertion, the data are in general position, the solutions of the smallest index are
in the same classes, and there they are listed with the same signs. -/
theorem IsStartTerm.exists_isRegularData_isSignedList :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ) (b₀ : ℝ≥0),
      (∀ b ≥ b₀, (L.later b).IsRegularData S V x m a l P' C') ∧ (∃ b, L.IsLateEndTerm S b P') ∧
      (∀ {k b z}, z ∈ insertionsToward L.toPiece.isLocalFrameOn P' hf A L.neck C' (x k) b →
        2 * b + m k - a = 2 → ∃ j, InClass L.toPiece.frame pairTwist (A₀ j) z.1) ∧
      ∀ j, ∃ B y, IsSignedList L.toPiece.isLocalFrameOn P' C' (A₀ j) B y (ε j) := by
  obtain ⟨⟨C₁, hC₁⟩, hd⟩ := L.exists_isEmbedded
  obtain ⟨O, T, n₁, D, P', p, hT, hP', hOC, hOl, hOT, hDG, hgen, hl'⟩ := hP.exists_isListed hS hi
    hC hA₀ h4 h2 hs h0 hSl hΨ hV hVG hCl hCb hCr hCT
  obtain ⟨b₀, hb₀⟩ := hP'.exists_isRegularData hP hSl hΨ hV hVG hi hT hOC hOl
    (fun i k y hy s => .inl (hCr i k y hy s)) hOT D hDG p hgen
  refine ⟨Fintype.card (ϑ ⊕ Fin n₁), fun n hn => ?_⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (hn.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨b', h'⟩ := hP'.exists_isLateEndTerm hP (one_half_pos.trans_le hT)
  refine ⟨P', (D.change p).extend g, b₀, fun b hb => (hb₀ b hb).extend g.injective, ⟨b', h'⟩,
    fun {k b z} ⟨hB, hb, hk, hc, hdom, h0⟩ h => ?_,
    fun j => (hl'.exists_isSignedList j).imp fun B =>
      Exists.imp fun y hj => hj.congr (.refl _) (hA₀ j) L.toPiece.isTwist hC₁ hd
        L.exists_structureFunction_le ((hb₀ b₀ le_rfl).isCountData.isAdmissible.extend g.injective)
          (fun _ => rfl) (fun i => rfl) (fun i => subset_rfl) (Insertions.value_extend g.injective)
            (Insertions.derivForm_extend g.injective)⟩
  have h1 := h'.expectedDim_eq ht hS hi hB hb hk
  rw [hc, h] at h1
  exact hl'.exists_inClass hB hb (fun i _ => ⟨hdom i, congrFun
    ((Insertions.value_extend g.injective z.1 z.2).symm.trans h0) i⟩) (mod_cast h1)

end Listed

end TwistedHalf

end FurtherProofs.PropertyP
