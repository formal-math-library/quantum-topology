/-
The number of solutions on unions of two halves along long necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Independence
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CountHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SeparatedFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionGeneric
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionSum

/-!
# The number of solutions on unions

Let twisted spaces be the unions of halves along long necks, and let the data on the halves be in
general position.  Then the number of solutions with insertions on a union is the sum, over the
critical points of the neck, of the products of signed numbers of solutions on the halves which tend
to these points.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionSystem`: representatives of the solutions on a
  half.
* `FurtherProofs.PropertyP.TwistedHalf.IsMatch`: gauge transformations carry two solutions on
  halves to solutions with the same limit.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsGluingFamily.exists_forall_number_eq_sum`: the sum over
  the pairs of solutions on two halves.
* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_number_eq_of_isMatch`,
  `FurtherProofs.PropertyP.TwistedHalf.exists_forall_number_eq`: the numbers for finitely many
  halves.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {ϑ : Type} [Fintype ϑ]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {l : List (Place L.toPiece)} {l' : List (Place R.toPiece)} {a₁ a₂ : ℝ}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ}

open scoped Classical in
/-- **The number of solutions on a union** along a long neck is the sum of the signs of the glued
pairs of solutions with trivial torus ends. -/
theorem IsGluingFamily.exists_forall_number_eq_sum [Finite κ] {α : Type*} [Fintype α]
    {ξ a : α → Fin 4 → L.toPiece → ℍ[ℝ]} {p : α → Fin l.length → L.toPiece}
    {η b : α → Fin 4 → R.toPiece → ℍ[ℝ]} {p' : α → Fin l'.length → R.toPiece}
    (h : L.IsGluingFamily R hf hf' x m a₁ a₂ P₁ P₂ C₁ C₂ ξ a p η b p') (hS : S.IsNeckSystem V x m)
    (hL : L.IsRegularData S V x m a₁ l P₁ C₁)
    (hR : R.IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k) a₂ l' P₂ C₂)
    (hqL : IsQuietHalf L.toPiece.isLocalFrameOn P₁ L.time L.neckTime L.endTime S x A L.neck)
    (hqR : IsQuietHalf R.toPiece.isLocalFrameOn P₂ R.time R.neckTime R.endTime (S.reverse hf')
      (fun k => -x k) (fun y => -A y) R.neck) (hi : L.HasUnionIndex R a₁ a₂)
    (ht : IsTwist f pairTwist) {k : α → κ} {w : α → N → ℍ[ℝ]}
    (hw : ∀ j, w j ∈ gaugeGroup J pairTwist)
    (ha : ∀ j, L.HasRegularLimit P₁ C₁ (gaugeTransform f (w j) (x (k j))) (ξ j) (a j) (p j))
    (hb : ∀ j, R.HasRegularLimit P₂ C₂ (-gaugeTransform f (w j) (x (k j))) (η j) (b j) (p' j))
    (hab : ∀ j, 2 * (charge L.toPiece.isLocalFrameOn (a j) +
      charge R.toPiece.isLocalFrameOn (b j)) = 2 * (l.length + l'.length : ℝ) + a₁ + a₂) :
    ∃ T₀, ∀ (X : TwistedSpace) i k T, T₀ ≤ T → L.IsUnion R X i k T → X.IsConnected →
      ∃ (σ : X → ℝ) (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
        (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length ⊕ Fin l'.length) ϑ ℂ),
        L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C ∧ ∀ n n' : List (Place X.toPiece),
          List.Forall₂ (Place.IsImage i) l n → List.Forall₂ (Place.IsImage k) l' n' →
          IsSeparated (n ++ n') → number X (n ++ n') =
            ∑ j with HasTrivialEnds L.toPiece.frame pairTwist L.time (a j) ∧
                HasTrivialEnds R.toPiece.frame pairTwist R.time (b j), insertionSign P C
              (gluedForm i k L.neckTime R.neckTime σ (T / 4) (ξ j) (a j) (η j) (b j))
              (gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j) 0) X.isTwist
                X.isComplexField := by
  obtain ⟨D, hD⟩ := exists_abs_deriv_halfCut_le
  obtain ⟨T₁, h₁⟩ := hL.isCountData.exists_union (S' := S.reverse hf')
    SliceTerm.reverse_toFun_neg SliceTerm.reverse_deriv_neg hS.inter_connectedComponent_nonempty
    hR.isCountData hD
  obtain ⟨T₂, h₂⟩ := h.exists_forall_isInGeneralPosition hS hL hR hqL hqR hi
  have hx0 : ∀ j z, 1 < L.neckTime z → energyDensity L.toPiece.isLocalFrameOn (ξ j) z = 0 :=
    fun j z hz => hS.isQuietSystem.energyDensity_eq_zero L.isProductEnd L.toPiece.isLocalFrameOn ht
      (hw j) (ha j).isRegularToward.hasEndLimit.isConnection (ha j).isConstantAt hz
  have hy0 : ∀ j z, 1 < R.neckTime z → energyDensity R.toPiece.isLocalFrameOn (η j) z = 0 :=
    fun j z hz => (hS.isQuietSystem.neg (S' := S.reverse hf')
      SliceTerm.reverse_toFun_neg).energyDensity_eq_zero R.isProductEnd R.toPiece.isLocalFrameOn
        ht.neg (k := k j) (hw j) (hb j).isRegularToward.hasEndLimit.isConnection
          (fun t ht => by
            rw [gaugeTransform_neg_frame]
            exact (hb j).isConstantAt t ht) hz
  obtain ⟨T₃, h₃⟩ := hL.isCountData.exists_forall_insertionCount_eq_sum hR.isCountData
    h.isRegularToward_left h.isRegularToward_right h.apply_neck hx0 hy0
    (w := (2 * (l.length + l'.length : ℝ) + a₁ + a₂) / 2) (fun j => by linarith [hab j])
    (fun r hr => by
      obtain ⟨T₀, h0⟩ := h.exists_forall_isClose hS hL hR hqL hqR hr
      refine ⟨max T₀ 4, fun X i k σ T P C hT hD B hB hch z hz hz0 => ?_⟩
      have hT4 := (le_max_right _ _).trans hT
      obtain ⟨j, B', v, K, h1, h2, h3, h4⟩ :=
        h0 X i k σ T P C ((le_max_left _ _).trans hT) hD B hB (by linarith) z hz hz0
      refine ⟨j, B', v, h1, h2, h3, ?_, h4.eLpNorm_le⟩
      obtain ⟨u, hu, rfl⟩ := h1
      exact h4.isNear ENNReal.coe_ne_top (hB.gaugeTransform hu X.isTwist).isConnection
        (hD.isLongNeck.isConnection_gluedForm (by linarith) (by linarith)
          (fun m z => hD.symm_eq_symm (h.apply_neck j m) (z := z))
          (ha j).isRegularToward.hasEndLimit.isConnection
          (ha j).isRegularToward.isSolution.isConnection
          (hb j).isRegularToward.hasEndLimit.isConnection
          (hb j).isRegularToward.isSolution.isConnection))
    (h.exists_forall_separated ht hS.isQuietSystem hw ha hb)
  obtain ⟨T₄, h₄⟩ := id hi
  refine ⟨max (max T₁ T₂) (max (max T₃ T₄) 4), fun X i k T hT hU hX => ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨hT₁, hT₂⟩, ⟨hT₃, hT₄⟩, hT5⟩ := hT
  obtain ⟨σ, hσ⟩ := hU.exists_isLongNeck
  obtain ⟨P, C, ⟨h5, h6, h7, h8, -⟩, ⟨h9, h10⟩, h11, h12, h13, h14, h15⟩ :=
    h₁ X i k σ T hT₁ hX hσ hU.apply_neck
  have hD : L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C :=
    ⟨hσ, hU.apply_neck, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨σ, P, C, hD, fun n n' hn hn' hnn => ?_⟩
  have hlen : (n ++ n').length = l.length + l'.length := by
    rw [List.length_append, hn.length_eq, hn'.length_eq]
  have hidx {A₀ D'} (hA₀ : IsTrivialFarOut X A₀) (hD' : IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D') :
      (D'.toLinearMap.index : ℝ) = 2 * charge X.isLocalFrameOn A₀ - a₁ - a₂ := by
    obtain ⟨r, hr⟩ := hA₀.exists_energyDensity_eq_zero
    refine h₄ X i k T hT₄ hU hX.1 Perturbation.hasCompactDomain_zero hA₀.isConnection
      hA₀.exists_norm_le hA₀.integrable_energyDensity ⟨r + 1, fun x hx i => ?_⟩ hD'
    have h1 := norm_selfDualCurvature_le X.isLocalFrameOn A₀ i x
    rw [hr x (by linarith), Real.sqrt_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  obtain ⟨N₀, hN₀⟩ := X.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  by_cases hA : ∃ A₀, IsTrivialFarOut X A₀ ∧ ∃ D', IsLinearization X.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D' ∧
        D'.toLinearMap.index = 2 * (n ++ n').length
  · obtain ⟨A₀, hA₀, D', hD', hi'⟩ := hA
    have h16 : PropertyP.IsCountData X (n ++ n') P (C.reindex (appendIndex hlen)) A₀ :=
      ⟨h12, h13, h11.reindex _, h15 n n' hn hn' hlen,
        h14.imp fun W hW => ⟨hW.1, fun i => hW.2 _⟩,
        (h₂ X i k σ T P C hT₂ hU hD hX.1 (h13.imp fun r ⟨_, h⟩ => h.le_of_mem)).reindex _, hA₀, D',
        hD', hi'⟩
    rw [← h16.insertionCount_eq hX hnn, insertionCount_reindex (appendIndex hlen) X.isTwist hK₀
      X.denseRange_smoothJet h11 X.isComplexField h12 X.isExhaustion hN₀ hA₀.exists_norm_le]
    refine h₃ X i k σ T P C hT₃ hU hD hX A₀ hA₀ ?_
    have h17 := hidx hA₀ hD'
    rw [hi', hlen] at h17
    push_cast at h17
    linarith
  · rw [number_eq_zero fun A₀ hA₀ hD' => hA ⟨A₀, hA₀, hD'⟩, eq_comm]
    refine Finset.sum_eq_zero fun j hj => (hA ?_).elim
    obtain ⟨-, hj⟩ := Finset.mem_filter.1 hj
    have hr : 0 < T / 4 := by linarith
    have hrT : 2 * (T / 4 + 1) ≤ T := by linarith
    have hjn := fun m z => hD.symm_eq_symm (h.apply_neck j m) (z := z)
    obtain ⟨t, ht⟩ := hD.exists_forall_gluedForm hL.isCountData hR.isCountData hr hrT
    obtain ⟨hGc, hGb, hGE, -⟩ :=
      ht (h.isRegularToward_left j) (h.isRegularToward_right j) (h.apply_neck j) _ rfl
    obtain ⟨A₀, hA₀, hcls, -⟩ := TwistedSpace.exists_isTrivialFarOut hGc hGb hGE
      ((hasTrivialEnds_iff hσ (by linarith) (fun z hz l => by
        have h1 := L.neckTime_eq_of_time z hz
        rw [hσ.gluedForm_left hr.le hrT hjn (by linarith), truncate_eq_left _ _ (by linarith)])
        fun z hz l => by
          have h1 := R.neckTime_eq_of_time z hz
          rw [hσ.gluedForm_right hr.le hrT hjn (by linarith),
            truncate_eq_left _ _ (by linarith)]).2 hj)
    have hch := ((hD.inClass_gluedForm_iff (h.isRegularToward_left j) (h.isRegularToward_right j)
      (hx0 j) (hy0 j) (h.apply_neck j) hr hrT hA₀ hX).1 hcls).2.2
    obtain ⟨D', hD'⟩ : ∃ D', IsLinearization X.isLocalFrameOn
        (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D' :=
      ⟨_, isLinearization_deformationOperator X.isTwist hA₀.isConnection
        (memLp_top_deformationPotential (fun i => (hA₀.isConnection i).1.continuous) hN₀
          hA₀.exists_norm_le.choose_spec)⟩
    have h17 := hidx hA₀ hD'
    rw [← hch, hab j] at h17
    have h18 : (D'.toLinearMap.index : ℝ) = ((2 * (l.length + l'.length : ℕ) : ℤ) : ℝ) := by
      rw [h17]
      push_cast
      ring
    refine ⟨A₀, hA₀, D', hD', ?_⟩
    rw [hlen]
    exact_mod_cast h18

/-- Sums over the members of a finite set with a property. -/
private theorem sum_dite_filter {α : Type*} (F : Finset α) (p : α → Prop) [DecidablePred p]
    [DecidableEq α] (s : F → ℤ) : ∑ z ∈ F with p z, (if hz : z ∈ F then s ⟨z, hz⟩ else 1) =
      ∑ z : F, if p z then s z else 0 := by
  rw [Finset.sum_filter, ← Finset.sum_coe_sort F]
  exact Finset.sum_congr rfl fun z _ => by simp

section Equivalent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {q : G → ℍ[ℝ]} {B B' : Fin 4 → M → ℍ[ℝ]}

/-- Equivalent connections have trivial ends or not. -/
theorem hasTrivialEnds_congr (h : IsGaugeEquivalent e q B B') {τ : M → ℝ}
    (hτ : Continuous τ) : HasTrivialEnds e q τ B' ↔ HasTrivialEnds e q τ B := by
  obtain ⟨v, hv, h2⟩ := h.symm
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨fun h => h2 ▸ h.gaugeTransform hτ hv, fun h => h.gaugeTransform hτ hu⟩

end Equivalent

variable (hf) in
/-- The finite sets `F k` contain, for each limit `x k` on the neck, one solution with insertions of
each class of the smallest index at which all conditions hold. -/
def IsSolutionSystem (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (x : κ → Fin 3 → N → ℍ[ℝ]) (m : κ → ℝ) (a : ℝ) {ι : Type*} [Fintype ι]
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ)
    (F : κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (ι → L.toPiece))) : Prop :=
  ∀ k b, 2 * b + m k - a = 2 * (Fintype.card ι : ℝ) →
    (∀ z ∈ F k, z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b) ∧
    ∀ z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b,
      ∃! w, w ∈ F k ∧ IsGaugeEquivalent L.toPiece.frame pairTwist z.1 w.1 ∧ z.2 = w.2

/-- Regular solutions `B` and `B'` on two halves have the limits `ξ` and `η` on the neck, which are
given by transforms of the same connection by `w` and `w'`.  The gauge transformations `u` and `v`
carry them to solutions with the same limit. -/
structure IsMatch (L : TwistedHalf f A c) (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c)
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist)
    (C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ)
    (C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι' ϑ ℂ) (w w' : N → ℍ[ℝ])
    (ξ B : Fin 4 → L.toPiece → ℍ[ℝ]) (p : ι → L.toPiece) (η B' : Fin 4 → R.toPiece → ℍ[ℝ])
    (p' : ι' → R.toPiece) (u : L.toPiece → ℍ[ℝ]) (v : R.toPiece → ℍ[ℝ]) : Prop where
  mem_gaugeGroup_left : u ∈ gaugeGroup (𝓡 4) pairTwist
  mem_gaugeGroup_right : v ∈ gaugeGroup (𝓡 4) pairTwist
  isRegularToward_left : IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime
    (gaugeTransform L.toPiece.frame u ξ) (gaugeTransform L.toPiece.frame u B) p
  isRegularToward_right : IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime
    (gaugeTransform R.toPiece.frame v η) (gaugeTransform R.toPiece.frame v B') p'
  apply_neck (n : Fin 4) (t t' : ℝ) (y : N) : 1 ≤ t → 1 ≤ t' →
    gaugeTransform L.toPiece.frame u ξ n (L.neck (t, y)) =
      gaugeTransform R.toPiece.frame v η n (R.neck (t', y))
  exists_sign : ∃ γ : N → ℤˣ, ∀ t t' y, 1 ≤ t → 1 ≤ t' →
    w y * u (L.neck (t, y)) = ((γ y : ℤ) : ℝ) • (w' y * v (R.neck (t', y)))

omit [T2Space N] in
/-- **Regular solutions with limits which are transforms of the same connection fit together.** -/
theorem IsUnion.exists_isMatch {κ' : Type*} {S' : SliceTerm hf' pairTwist}
    {x' : κ' → Fin 3 → N → ℍ[ℝ]} {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ}
    {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι' ϑ ℂ} {β : Fin 3 → N → ℍ[ℝ]} {w w' : N → ℍ[ℝ]}
    {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {p : ι → L.toPiece} {η B' : Fin 4 → R.toPiece → ℍ[ℝ]}
    {p' : ι' → R.toPiece} (h : L.IsUnion R X i k T) (hX : X.IsConnected)
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P₁ L.time L.neckTime L.endTime S x A L.neck)
    (hR : IsQuietHalf R.toPiece.isLocalFrameOn P₂ R.time R.neckTime R.endTime S' x'
      (fun y => -A y) R.neck) (hC₁ : C₁.IsAdmissible P₁) (hC₂ : C₂.IsAdmissible P₂)
    (hβ : IsConnection J pairTwist β) (hw : w ∈ gaugeGroup J pairTwist)
    (hw' : w' ∈ gaugeGroup J pairTwist)
    (hB : L.HasRegularLimit P₁ C₁ (gaugeTransform f w β) ξ B p)
    (hB' : R.HasRegularLimit P₂ C₂ (-gaugeTransform f w' β) η B' p') :
    ∃ u v, L.IsMatch R P₁ P₂ C₁ C₂ w w' ξ B p η B' p' u v := by
  obtain ⟨u, hu, v, hv, huv, w₀, -, h1, h2⟩ :=
    h.exists_hasRegularLimit hX hL hR hC₁ hC₂ hβ hw hw' hB hB' (one_mem (signFunctions N))
  refine ⟨u, v, hu, hv, h1.isRegularToward, h2.isRegularToward, fun n t t' y ht ht' => ?_, _, huv⟩
  rw [L.isProductEnd.isProductPart.apply_eq_of_isConstantAt (h1.isConstantAt t ht),
    R.isProductEnd.isProductPart.apply_eq_of_isConstantAt (h2.isConstantAt t' ht')]
  simp

open scoped Classical in
/-- **The number of solutions on unions of halves** along long necks: for every critical point on
the neck the solutions on the halves which tend to it have signs, and the number on a union is the
sum of the products of the signed numbers of the solutions with trivial torus ends, times a number
which is given by the components.  The products of the signs are the signs of glued solutions. -/
theorem exists_forall_number_eq_of_isMatch [Fintype κ] [Nonempty N] {ι₁ ι₂ : Type*} [Finite ι₁]
    [Finite ι₂]
    {L : ι₁ → TwistedHalf f A c} {R : ι₂ → TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
    [∀ i, MeasurableSpace (L i).toPiece] [∀ i, BorelSpace (L i).toPiece]
    [∀ j, MeasurableSpace (R j).toPiece] [∀ j, BorelSpace (R j).toPiece]
    {l : ∀ i, List (Place (L i).toPiece)} {l' : ∀ j, List (Place (R j).toPiece)}
    {a₁ : ι₁ → ℝ} {a₂ : ι₂ → ℝ}
    {P₁ : ∀ i, Perturbation (I := 𝓡 4) (L i).toPiece.frame pairTwist}
    {P₂ : ∀ j, Perturbation (I := 𝓡 4) (R j).toPiece.frame pairTwist}
    {C₁ : ∀ i, Insertions (L i).toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) ϑ ℂ}
    {C₂ : ∀ j, Insertions (R j).toPiece.frame (Fin 2 → ℤˣ) (Fin (l' j).length) ϑ ℂ}
    (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (hL : ∀ i, (L i).IsRegularData S V x m (a₁ i) (l i) (P₁ i) (C₁ i))
    (hR : ∀ j, (R j).IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k) (a₂ j) (l' j)
      (P₂ j) (C₂ j))
    (hL' : ∀ i, ∀ U : Set (L i).toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < (L i).endTime y)
    (hR' : ∀ j, ∀ U : Set (R j).toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < (R j).endTime y)
    (hi : ∀ i j, (L i).HasUnionIndex (R j) (a₁ i) (a₂ j))
    {F : ∀ i, κ → Finset ((Fin 4 → (L i).toPiece → ℍ[ℝ]) × (Fin (l i).length → (L i).toPiece))}
    {G : ∀ j, κ → Finset ((Fin 4 → (R j).toPiece → ℍ[ℝ]) × (Fin (l' j).length → (R j).toPiece))}
    (hF : ∀ i, (L i).IsSolutionSystem hf x m (a₁ i) (P₁ i) (C₁ i) (F i))
    (hG : ∀ j, (R j).IsSolutionSystem hf' (fun k => -x k) (fun k => -m k) (a₂ j) (P₂ j) (C₂ j)
      (G j))
    {w₁ : ∀ i k, F i k → N → ℍ[ℝ]} {ξ₁ B₁ : ∀ i k, F i k → Fin 4 → (L i).toPiece → ℍ[ℝ]}
    {w₂ : ∀ j k, G j k → N → ℍ[ℝ]} {ξ₂ B₂ : ∀ j k, G j k → Fin 4 → (R j).toPiece → ℍ[ℝ]}
    (hw₁ : ∀ i k z, w₁ i k z ∈ gaugeGroup J pairTwist)
    (hw₂ : ∀ j k z, w₂ j k z ∈ gaugeGroup J pairTwist)
    (hB₁ : ∀ i k z, IsGaugeEquivalent (L i).toPiece.frame pairTwist z.1.1 (B₁ i k z) ∧
      (L i).HasRegularLimit (P₁ i) (C₁ i) (gaugeTransform f (w₁ i k z) (x k)) (ξ₁ i k z) (B₁ i k z)
        z.1.2)
    (hB₂ : ∀ j k z, IsGaugeEquivalent (R j).toPiece.frame pairTwist z.1.1 (B₂ j k z) ∧
      (R j).HasRegularLimit (P₂ j) (C₂ j) (-gaugeTransform f (w₂ j k z) (x k)) (ξ₂ j k z) (B₂ j k z)
        z.1.2)
    {u : ∀ i j k, F i k → G j k → (L i).toPiece → ℍ[ℝ]}
    {v : ∀ i j k, F i k → G j k → (R j).toPiece → ℍ[ℝ]}
    (huv : ∀ i j k a b, (L i).IsMatch (R j) (P₁ i) (P₂ j) (C₁ i) (C₂ j) (w₁ i k a) (w₂ j k b)
      (ξ₁ i k a) (B₁ i k a) a.1.2 (ξ₂ j k b) (B₂ j k b) b.1.2 (u i j k a b) (v i j k a b)) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : ι₁ → ι₂ → TwistedSpace)
      (φ : ∀ i j, OpenPartialHomeomorph (L i).toPiece (X i j))
      (ψ : ∀ i j, OpenPartialHomeomorph (R j).toPiece (X i j)),
      (∀ i j, (L i).IsUnion (R j) (X i j) (φ i j) (ψ i j) T ∧ (X i j).IsConnected) →
      ∃ (s : ∀ i k, F i k → ℤ) (s' : ∀ j k, G j k → ℤ) (d : ι₁ → ι₂ → ℕ),
        (∀ i k z, s i k z = 1 ∨ s i k z = -1) ∧ (∀ j k z, s' j k z = 1 ∨ s' j k z = -1) ∧
        (∀ i j, d i j * Nat.card (signFunctions (L i).toPiece) *
          Nat.card (signFunctions (R j).toPiece) = 2 * Nat.card (signFunctions N)) ∧
        (∀ i j, ∃ σ P C, (L i).IsDataUnion (R j) (X i j) (φ i j) (ψ i j) σ T (P₁ i) (P₂ j) P (C₁ i)
          (C₂ j) C ∧ ∀ k a b, s i k a * s' j k b = insertionSign P C
            (gluedForm (φ i j) (ψ i j) (L i).neckTime (R j).neckTime σ (T / 4)
              (gaugeTransform (L i).toPiece.frame (u i j k a b) (ξ₁ i k a))
              (gaugeTransform (L i).toPiece.frame (u i j k a b) (B₁ i k a))
              (gaugeTransform (R j).toPiece.frame (v i j k a b) (ξ₂ j k b))
              (gaugeTransform (R j).toPiece.frame (v i j k a b) (B₂ j k b)))
            (gluedPoints (φ i j) (ψ i j) (L i).toPiece.frame (R j).toPiece.frame a.1.2 b.1.2 0)
            (X i j).isTwist (X i j).isComplexField) ∧
        ∀ i j (n n' : List (Place (X i j).toPiece)), List.Forall₂ (Place.IsImage (φ i j)) (l i) n →
          List.Forall₂ (Place.IsImage (ψ i j)) (l' j) n' → IsSeparated (n ++ n') →
          number (X i j) (n ++ n') = d i j * ∑ k,
            (∑ z : F i k with HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time z.1.1,
              s i k z) *
            ∑ z : G j k with HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1.1,
              s' j k z := by
  by_cases hne : ∀ i j, ∃ (X : TwistedSpace) (φ : OpenPartialHomeomorph (L i).toPiece X)
      (ψ : OpenPartialHomeomorph (R j).toPiece X) (T : ℝ), (L i).IsUnion (R j) X φ ψ T ∧
        X.IsConnected
  swap
  · exact ⟨0, fun T _ X φ ψ h => (hne fun i j => ⟨X i j, φ i j, ψ i j, T, h i j⟩).elim⟩
  have hqL := fun i => (hL i).isCountData.isQuietHalf ht hS.isQuietSystem (hL' i)
  have hqR := fun j => (hR j).isCountData.isQuietHalf ht.neg
    (hS.isQuietSystem.neg SliceTerm.reverse_toFun_neg) (hR' j)
  have hF' : ∀ i k, ∀ z ∈ F i k, z ∈ insertionsToward (L i).toPiece.isLocalFrameOn (P₁ i) hf A
      (L i).neck (C₁ i) (x k) ((2 * (l i).length + a₁ i - m k) / 2) := fun i k =>
    (hF i k _ (by rw [Fintype.card_fin]; ring)).1
  have hG' : ∀ j k, ∀ z ∈ G j k, z ∈ insertionsToward (R j).toPiece.isLocalFrameOn (P₂ j) hf'
      (fun y => -A y) (R j).neck (C₂ j) (-x k) ((2 * (l' j).length + a₂ j + m k) / 2) := fun j k =>
    (hG j k _ (by rw [Fintype.card_fin]; ring)).1
  choose X₀ φ₀ ψ₀ T₀ hU₀ hX₀ using hne
  choose Γ u' v' w hΓ hcard huv' hw hfam using fun i j => exists_isGluingFamily (a₁ := a₁ i)
    (a₂ := a₂ j) (m := m) (hU₀ i j) (hX₀ i j) (fun k k' => hS.eq_of_isGaugeEquivalent) (hqL i)
    (hqR j) (hL i).isCountData.isAdmissible (hR j).isCountData.isAdmissible (hF i) (hG j) (hw₁ i)
    (hw₂ j) (hB₁ i) (hB₂ j)
  choose T₁ hT₁ using fun i j => (hfam i j).exists_forall_number_eq_sum hS (hL i) (hR j) (hqL i)
    (hqR j) (hi i j) ht (fun q => (hw i j q).1) (fun q => (hw i j q).2.1) (fun q => (hw i j q).2.2)
    fun q => by
      have h1 := hF' i q.1 _ q.2.1.2
      have h2 := hG' j q.1 _ q.2.2.1.2
      obtain ⟨g, hg, h3⟩ := (hB₁ i q.1 q.2.1).1
      obtain ⟨g', hg', h4⟩ := (hB₂ j q.1 q.2.2.1).1
      rw [charge_gaugeTransform (huv' i j q).1
          (hB₁ i q.1 q.2.1).2.isRegularToward.isSolution.isConnection, ← h3,
        charge_gaugeTransform hg h1.1.isConnection, h1.2.2.2.1,
        charge_gaugeTransform (huv' i j q).2.1
          (hB₂ j q.1 q.2.2.1).2.isRegularToward.isSolution.isConnection, ← h4,
        charge_gaugeTransform hg' h2.1.isConnection, h2.2.2.2.1]
      ring
  -- the signs of the members of the family and of the given pairs
  have hall : ∀ i j k (a : F i k) (b : G j k) (g : Option (Γ i j)), (L i).IsMatch (R j) (P₁ i)
      (P₂ j) (C₁ i) (C₂ j) (w₁ i k a) (w₂ j k b) (ξ₁ i k a) (B₁ i k a) a.1.2 (ξ₂ j k b) (B₂ j k b)
      b.1.2 (g.elim (u i j k a b) fun g => u' i j ⟨k, a, b, g⟩)
      (g.elim (v i j k a b) fun g => v' i j ⟨k, a, b, g⟩) := fun i j k a b g => by
    rcases g with - | g
    · exact huv i j k a b
    · exact ⟨(huv' i j ⟨k, a, b, g⟩).1, (huv' i j ⟨k, a, b, g⟩).2.1,
        (hw i j ⟨k, a, b, g⟩).2.1.isRegularToward, (hw i j ⟨k, a, b, g⟩).2.2.isRegularToward,
        (hfam i j).apply_neck ⟨k, a, b, g⟩, _, (huv' i j ⟨k, a, b, g⟩).2.2⟩
  choose γ hγ using fun i j k a b g => (hall i j k a b g).exists_sign
  choose T₂ hT₂ using fun k => exists_forall_insertionSign_eq_mul
    (L := fun a : Σ i, F i k => L a.1) (R := fun b : Σ j, G j k => R b.1)
    (fun a => (hL a.1).isCountData) (fun b => (hR b.1).isCountData)
    (fun a => (hB₁ a.1 k a.2).2.isRegularToward) (fun b => (hB₂ b.1 k b.2).2.isRegularToward)
    (fun a => ne_zero_of_mem_gaugeGroup (hw₁ a.1 k a.2))
    (fun b => ne_zero_of_mem_gaugeGroup (hw₂ b.1 k b.2))
    (α := fun a b => Option (Γ a.1 b.1)) (γ := fun a b g => γ a.1 b.1 k a.2 b.2 g)
    (fun a b g => (hall a.1 b.1 k a.2 b.2 g).mem_gaugeGroup_left)
    (fun a b g => (hall a.1 b.1 k a.2 b.2 g).mem_gaugeGroup_right)
    (fun a b g => (hall a.1 b.1 k a.2 b.2 g).isRegularToward_left)
    (fun a b g => (hall a.1 b.1 k a.2 b.2 g).isRegularToward_right)
    (fun a b g => (hall a.1 b.1 k a.2 b.2 g).apply_neck)
    fun a b g => hγ a.1 b.1 k a.2 b.2 g
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (T₁ i j),
    eventually_all.2 fun k => eventually_ge_atTop (T₂ k)] with T hT hT' X φ ψ h
  choose σ P C hD hn using fun i j =>
    hT₁ i j (X i j) (φ i j) (ψ i j) T (hT i j) (h i j).1 (h i j).2
  choose s s' hs hs' hss using fun k => hT₂ k T (hT' k) (fun a b => X a.1 b.1)
    (fun a b => φ a.1 b.1) (fun a b => ψ a.1 b.1) (fun a b => σ a.1 b.1) (fun a b => P a.1 b.1)
    (fun a b => C a.1 b.1) (fun a b => hD a.1 b.1) (fun a b => (h a.1 b.1).1.complexField_left)
    fun a b => (h a.1 b.1).1.complexField_right
  refine ⟨fun i k z => s k ⟨i, z⟩, fun j k z => s' k ⟨j, z⟩, fun i j => (Γ i j).card,
    fun i k z => hs _ _, fun j k z => hs' _ _, hcard, fun i j => ⟨σ i j, P i j, C i j, hD i j,
      fun k a b => (hss k ⟨i, a⟩ ⟨j, b⟩ none).symm⟩, fun i j n n' h1 h2 h3 => ?_⟩
  have key : ∀ q : Σ k, F i k × G j k × Γ i j,
      (if HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time
            (gaugeTransform (L i).toPiece.frame (u' i j q) (B₁ i q.1 q.2.1)) ∧
          HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time
            (gaugeTransform (R j).toPiece.frame (v' i j q) (B₂ j q.1 q.2.2.1)) then
        insertionSign (P i j) (C i j)
          (gluedForm (φ i j) (ψ i j) (L i).neckTime (R j).neckTime (σ i j) (T / 4)
            (gaugeTransform (L i).toPiece.frame (u' i j q) (ξ₁ i q.1 q.2.1))
            (gaugeTransform (L i).toPiece.frame (u' i j q) (B₁ i q.1 q.2.1))
            (gaugeTransform (R j).toPiece.frame (v' i j q) (ξ₂ j q.1 q.2.2.1))
            (gaugeTransform (R j).toPiece.frame (v' i j q) (B₂ j q.1 q.2.2.1)))
          (gluedPoints (φ i j) (ψ i j) (L i).toPiece.frame (R j).toPiece.frame q.2.1.1.2
            q.2.2.1.1.2 0) (X i j).isTwist (X i j).isComplexField else 0) =
      (if HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time q.2.1.1.1 then
          s q.1 ⟨i, q.2.1⟩ else 0) *
        if HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time q.2.2.1.1.1 then
          s' q.1 ⟨j, q.2.2.1⟩ else 0 := fun q => by
    rw [hasTrivialEnds_congr ((hB₁ i q.1 q.2.1).1.trans ⟨_, (huv' i j q).1, rfl⟩)
        (L i).contMDiff_time.continuous,
      hasTrivialEnds_congr ((hB₂ j q.1 q.2.2.1).1.trans ⟨_, (huv' i j q).2.1, rfl⟩)
        (R j).contMDiff_time.continuous, ite_zero_mul_ite_zero]
    congr 1
    exact hss q.1 ⟨i, q.2.1⟩ ⟨j, q.2.2.1⟩ (some q.2.2.2)
  rw [hn i j n n' h1 h2 h3, Finset.sum_filter, Finset.sum_congr rfl fun q _ => key q,
    Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  dsimp only
  rw [← Fintype.card_coe, ← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_eq_card_nsmul fun g _ => rfl

open scoped Classical in
/-- **The number of solutions on unions of halves** along long necks: for every critical point on
the neck the solutions on the halves which tend to it have signs, and the number on a union is the
sum of the products of the signed numbers of the solutions with trivial torus ends, times a number
which is given by the components. -/
theorem exists_forall_number_eq [Fintype κ] [Nonempty N] {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {L : ι₁ → TwistedHalf f A c} {R : ι₂ → TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
    [∀ i, MeasurableSpace (L i).toPiece] [∀ i, BorelSpace (L i).toPiece]
    [∀ j, MeasurableSpace (R j).toPiece] [∀ j, BorelSpace (R j).toPiece]
    {l : ∀ i, List (Place (L i).toPiece)} {l' : ∀ j, List (Place (R j).toPiece)}
    {a₁ : ι₁ → ℝ} {a₂ : ι₂ → ℝ}
    {P₁ : ∀ i, Perturbation (I := 𝓡 4) (L i).toPiece.frame pairTwist}
    {P₂ : ∀ j, Perturbation (I := 𝓡 4) (R j).toPiece.frame pairTwist}
    {C₁ : ∀ i, Insertions (L i).toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) ϑ ℂ}
    {C₂ : ∀ j, Insertions (R j).toPiece.frame (Fin 2 → ℤˣ) (Fin (l' j).length) ϑ ℂ}
    (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (hL : ∀ i, (L i).IsRegularData S V x m (a₁ i) (l i) (P₁ i) (C₁ i))
    (hR : ∀ j, (R j).IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k) (a₂ j) (l' j)
      (P₂ j) (C₂ j))
    (hL' : ∀ i, ∀ U : Set (L i).toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < (L i).endTime y)
    (hR' : ∀ j, ∀ U : Set (R j).toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < (R j).endTime y)
    (hi : ∀ i j, (L i).HasUnionIndex (R j) (a₁ i) (a₂ j))
    {F : ∀ i, κ → Finset ((Fin 4 → (L i).toPiece → ℍ[ℝ]) × (Fin (l i).length → (L i).toPiece))}
    {G : ∀ j, κ → Finset ((Fin 4 → (R j).toPiece → ℍ[ℝ]) × (Fin (l' j).length → (R j).toPiece))}
    (hF : ∀ i, (L i).IsSolutionSystem hf x m (a₁ i) (P₁ i) (C₁ i) (F i))
    (hG : ∀ j, (R j).IsSolutionSystem hf' (fun k => -x k) (fun k => -m k) (a₂ j) (P₂ j) (C₂ j)
      (G j)) :
    ∃ T₀, ∀ T ≥ T₀, ∀ (X : ι₁ → ι₂ → TwistedSpace)
      (φ : ∀ i j, OpenPartialHomeomorph (L i).toPiece (X i j))
      (ψ : ∀ i j, OpenPartialHomeomorph (R j).toPiece (X i j)),
      (∀ i j, (L i).IsUnion (R j) (X i j) (φ i j) (ψ i j) T ∧ (X i j).IsConnected) →
      ∃ (s : ∀ i, κ → (Fin 4 → (L i).toPiece → ℍ[ℝ]) × (Fin (l i).length → (L i).toPiece) → ℤ)
        (s' : ∀ j, κ → (Fin 4 → (R j).toPiece → ℍ[ℝ]) × (Fin (l' j).length → (R j).toPiece) → ℤ)
        (d : ι₁ → ι₂ → ℕ), (∀ i k z, s i k z = 1 ∨ s i k z = -1) ∧
        (∀ j k z, s' j k z = 1 ∨ s' j k z = -1) ∧
        (∀ i j, d i j * Nat.card (signFunctions (L i).toPiece) *
          Nat.card (signFunctions (R j).toPiece) = 2 * Nat.card (signFunctions N)) ∧
        ∀ i j (n n' : List (Place (X i j).toPiece)), List.Forall₂ (Place.IsImage (φ i j)) (l i) n →
          List.Forall₂ (Place.IsImage (ψ i j)) (l' j) n' → IsSeparated (n ++ n') →
          number (X i j) (n ++ n') = d i j * ∑ k,
            (∑ z ∈ F i k with HasTrivialEnds (L i).toPiece.frame pairTwist (L i).time z.1,
              s i k z) *
            ∑ z ∈ G j k with HasTrivialEnds (R j).toPiece.frame pairTwist (R j).time z.1,
              s' j k z := by
  by_cases hne : ∀ i j, ∃ (X : TwistedSpace) (φ : OpenPartialHomeomorph (L i).toPiece X)
      (ψ : OpenPartialHomeomorph (R j).toPiece X) (T : ℝ), (L i).IsUnion (R j) X φ ψ T ∧
        X.IsConnected
  swap
  · exact ⟨0, fun T _ X φ ψ h => (hne fun i j => ⟨X i j, φ i j, ψ i j, T, h i j⟩).elim⟩
  have hqL := fun i => (hL i).isCountData.isQuietHalf ht hS.isQuietSystem (hL' i)
  have hqR := fun j => (hR j).isCountData.isQuietHalf ht.neg
    (hS.isQuietSystem.neg SliceTerm.reverse_toFun_neg) (hR' j)
  -- the limits of the solutions
  have hF' : ∀ i k, ∀ z ∈ F i k, z ∈ insertionsToward (L i).toPiece.isLocalFrameOn (P₁ i) hf A
      (L i).neck (C₁ i) (x k) ((2 * (l i).length + a₁ i - m k) / 2) := fun i k =>
    (hF i k _ (by rw [Fintype.card_fin]; ring)).1
  have hG' : ∀ j k, ∀ z ∈ G j k, z ∈ insertionsToward (R j).toPiece.isLocalFrameOn (P₂ j) hf'
      (fun y => -A y) (R j).neck (C₂ j) (-x k) ((2 * (l' j).length + a₂ j + m k) / 2) := fun j k =>
    (hG j k _ (by rw [Fintype.card_fin]; ring)).1
  choose w₁ hw₁ ξ₁ B₁ hB₁ using fun i k (z : F i k) => exists_hasRegularLimit (hqL i)
    (hL i).isCountData.isAdmissible (hF' i k _ z.2) ((hL i).isRegularInsertion (by ring)
      (hF' i k _ z.2))
  choose w₂ hw₂ ξ₂ B₂ hB₂ using fun j k (z : G j k) => exists_hasRegularLimit (hqR j)
    (hR j).isCountData.isAdmissible (k := k) (hG' j k _ z.2) ((hR j).isRegularInsertion (by ring)
      (hG' j k _ z.2))
  simp only [gaugeTransform_neg_frame] at hB₂
  choose X₀ φ₀ ψ₀ T₀ hU₀ hX₀ using hne
  choose u v huv using fun i j k (a : F i k) (b : G j k) => (hU₀ i j).exists_isMatch (hX₀ i j)
    (hqL i) (hqR j) (hL i).isCountData.isAdmissible (hR j).isCountData.isAdmissible
    (hS.isQuietSystem.isCritical k).1 (hw₁ i k a) (hw₂ j k b) (hB₁ i k a).2 (hB₂ j k b).2
  obtain ⟨T₁, h₁⟩ := exists_forall_number_eq_of_isMatch hS ht hL hR hL' hR' hi hF hG hw₁ hw₂ hB₁ hB₂
    huv
  refine ⟨T₁, fun T hT X φ ψ h => ?_⟩
  obtain ⟨s, s', d, hs, hs', hd, -, hn⟩ := h₁ T hT X φ ψ h
  refine ⟨fun i k z => if hz : z ∈ F i k then s i k ⟨z, hz⟩ else 1,
    fun j k z => if hz : z ∈ G j k then s' j k ⟨z, hz⟩ else 1, d, fun i k z => ?_, fun j k z => ?_,
    hd, fun i j n n' h1 h2 h3 => ?_⟩
  · dsimp only
    split_ifs
    exacts [hs _ _ _, .inl rfl]
  · dsimp only
    split_ifs
    exacts [hs' _ _ _, .inl rfl]
  rw [hn i j n n' h1 h2 h3]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [sum_dite_filter, sum_dite_filter, Finset.sum_filter, Finset.sum_filter]

end FurtherProofs.PropertyP.TwistedHalf
