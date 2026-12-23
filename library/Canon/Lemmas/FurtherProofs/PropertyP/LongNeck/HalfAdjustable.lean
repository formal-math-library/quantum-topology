/-
Small late terms on a half of a twisted space bring the equation into general position.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.StrataRegular
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfDimension
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSequence
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FiniteInsertions

/-!
# Adjustable equations on a half

The perturbations of a half which differ from the first one by small terms in strips of tori after a
given time are an adjustable class, if the index of the linearised equation is given by the charge
and by the limit on the neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.isAdjustable`: the class is adjustable.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

section Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ν : Type*} [Fintype ν]

/-- The bound of a perturbation with further terms. -/
theorem Perturbation.bound_addTerms (P : Perturbation (I := I) e q)
    (R : ν → Perturbation (I := I) e q) (w : ν → ℝ) :
    (P.addTerms R w).bound = P.bound + ∑ m, (1 + ‖w m‖₊) * (R m).bound := by
  have h : ∀ l : List ν, (l.foldr (fun m P' => w m • R m + P') P).bound =
      P.bound + (l.map fun m => (1 + ‖w m‖₊) * (R m).bound).sum := fun l => by
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.sum_cons, add_left_comm, ← ih]
      rfl
  rw [addTerms, h, Finset.sum_map_toList]

end Bound

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ κ' : Type*} [Finite κ]
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {S : SliceTerm hf pairTwist} {V : Set N} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ}
  {Ψ : κ' → TorusColumn J N (Fin 2 → ℤˣ)} {T : ℝ}
  {P P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {hN : ∃ N, ∀ x i j k, |structureFunction L.toPiece.isLocalFrameOn i j k x| ≤ N} {C₁ : ℝ≥0}
  {hC₁ : IsEmbedded L.toPiece.isLocalFrameOn pairTwist C₁}
  {hd : DenseRange (smoothJet (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn)}

section Family

variable (hP : L.IsStartTerm S V P) (hT : 0 < T) (ht : IsTwist f pairTwist)
  (hS : S.IsQuietSystem x) (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y)
  (hP' : L.IsLateChange hf Ψ T P P') {R : Finset (FiniteTerm (𝓡 4) L.toPiece.frame pairTwist)}
  (hR : ↑R ⊆ L.lateTerms hf Ψ T)
include hP hT ht hS hL hP' hR

/-- The equations with multiples of finitely many late terms are a Fredholm family. -/
private theorem isFredholmFamily_addTerms [ht' : Fact (IsTwist L.toPiece.frame pairTwist)]
    (hm : ∀ k k', IsGaugeEquivalent f pairTwist (x k) (x k') → m k = m k')
    (hi : L.HasIndexFormula S x m a) {Λ ν : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [Fintype ν] {P₁ : Λ → Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    (hP₁ : ∀ t, ∃ w, P₁ t = P'.addTerms (fun m : R => m.1.1) w)
    {Q : ν → Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {d : ν → Λ → ℝ}
    (hPQ : IsPerturbationPath P₁ Q d) {B : Fin 4 → L.toPiece → ℍ[ℝ]} (hb : ∃ K, ∀ i y, ‖B i y‖ ≤ K)
    {t₀ : Λ} (hB : IsSolution L.toPiece.isLocalFrameOn (P₁ t₀) B) :
    IsFredholmFamily hPQ hN hb ht'.out hC₁ hd (L.expectedDim hf x m a B) := by
  obtain ⟨b, -, hb'⟩ := hP'.exists_forall_isLateEndTerm hP hT (R := fun m : R => m.1)
    fun m => hR m.2
  have hlate : ∀ t, L.IsLateEndTerm S b (P₁ t) := fun t => by
    obtain ⟨w, hw⟩ := hP₁ t
    exact hw ▸ hb' w
  obtain ⟨k, hk⟩ := (hlate t₀).exists_isAsymptotic ht hS hB
  have h1 := hi.expectedDim_eq ht hS hm hC₁ hd (hlate t₀) hB hb hk
  refine IsQuietHalf.isFredholmFamily (S := S) (x := x) (R := A) (m := m) (a := -a) hPQ
    (fun t => (hlate t).isQuietHalf ht hS hL) hN hb ht'.out hC₁ hd L.hasTranslations
    (L.isExhaustion.sub_const 1).contMDiff.continuous (L.isExhaustion.sub_const 1).isCompact_le hm
    (fun t B D k hB hb hk hD => ?_) hB ((isAsymptotic_later hB.isConnection b).2 hk) (by
      rw [h1]
      ring)
  obtain ⟨h2, h3⟩ := hi (hlate t) hB hb ((isAsymptotic_later hB.isConnection b).1 hk) hD
  exact ⟨h2, h3.trans (by ring)⟩

/-- Sequences of solutions with insertions have limits. -/
private theorem exists_limit_addTerms {β : ℝ}
    (hβ : ∀ B, IsConnection J pairTwist B → |S.function B| ≤ β) (hSm : S.IsSteep x m)
    (hm : ∀ k k', IsGaugeEquivalent f pairTwist (x k) (x k') → m k = m k')
    (hi : L.HasIndexFormula S x m a) (hC₁ : IsEmbedded L.toPiece.isLocalFrameOn pairTwist C₁)
    (hd : DenseRange (smoothJet (twistForm pairTwist) imaginaryForms L.toPiece.isLocalFrameOn))
    {ι μ Λ : Type*} [Finite ι] [Fintype μ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι μ ℂ} {F : ι → μ → Set L.toPiece}
    {W : Λ → ι → μ → L.toPiece → ℝ} {φ : Λ → ι → L.toPiece → ℂ} (hC : C.IsFamily 2 F W φ)
    (hCG : ∀ y, {i | ∃ g : Fin 2 → ℤˣ, g • y ∈ C.region i}.ncard < Nat.card (Fin 2 → ℤˣ))
    {K : ι → Set L.toPiece} (hK : ∀ i, IsCompact (K i)) (hKC : ∀ i, K i ⊆ C.region i)
    {w : ℕ → R → ℝ} {p : ℕ → Λ} {p₀ : Λ} {B : ℕ → Fin 4 → L.toPiece → ℍ[ℝ]} {n₀ : ℤ} {I : Finset ι}
    {y : ℕ → ι → L.toPiece} (hw : Tendsto w atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 p₀))
    (hB : ∀ n, IsSolution L.toPiece.isLocalFrameOn (P'.addTerms (fun m : R => m.1.1) (w n)) (B n))
    (hb : ∀ n, ∃ b, ∀ i x, ‖B n i x‖ ≤ b) (hn₀ : ∀ n, L.expectedDim hf x m a (B n) ≤ n₀)
    (hy : ∀ n, ∀ i ∈ I, y n i ∈ K i ∧
      (C.vary (W (p n)) (φ (p n))).value pairTwist (B n) (y n) i = 0) :
    ∃ (ψ : ℕ → ℕ) (y' : ι → L.toPiece) (B' : Fin 4 → L.toPiece → ℍ[ℝ]), StrictMono ψ ∧
      (∀ i ∈ I, Tendsto (fun n => y (ψ n) i) atTop (𝓝 (y' i))) ∧
      IsSolution L.toPiece.isLocalFrameOn P' B' ∧ (∃ b, ∀ i x, ‖B' i x‖ ≤ b) ∧
      (((∀ i ∈ I, (C.vary (W p₀) (φ p₀)).value pairTwist B' y' i = 0) ∧
        ∃ g : ℕ → L.toPiece → ℍ[ℝ], ∀ n, g n ∈ gaugeGroup (𝓡 4) pairTwist ∧ ∃ L',
          IsClose L.toPiece.frame L' (gaugeTransform L.toPiece.frame (g n) (B (ψ n))) B'
            (2⁻¹ ^ n)) ∨
      ∃ I' ⊆ I, (∀ i ∈ I', (C.vary (W p₀) (φ p₀)).value pairTwist B' y' i = 0) ∧
        L.expectedDim hf x m a B' + 2 * I.card < n₀ + 2 * I'.card) := by
  have ht' := L.toPiece.isTwist
  obtain ⟨b, hRb, hb'⟩ := hP'.exists_forall_isLateEndTerm hP hT (R := fun m : R => m.1)
    fun m => hR m.2
  set P₀ := P'.addTerms (fun m : R => m.1.1) 0
  have hP₀ : P₀.toFun = P'.toFun := funext fun B => by simp [P₀, Perturbation.addTerms_toFun]
  have hH := (hb' 0).isQuietHalf ht hS hL
  set l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- the limits on the end
  obtain ⟨k₁, hk₁⟩ := l.eventually_exists_iff.1 (.of_forall fun n =>
    (hb' (w n)).exists_isAsymptotic ht hS (hB n))
  have hch : ∀ᶠ n in (l : Filter ℕ), charge L.toPiece.isLocalFrameOn (B n) ≤ (n₀ + a - m k₁) / 2 :=
    hk₁.mono fun n hn => by
      have h1 := hi.expectedDim_eq ht hS hm hC₁ hd (hb' (w n)) (hB n) (hb n) hn
      have h2 : (L.expectedDim hf x m a (B n) : ℝ) ≤ n₀ := Int.cast_le.2 (hn₀ n)
      linarith
  -- the equations approach the given one
  have hPQ : IsPerturbationPath (fun w : R → ℝ => P'.addTerms (fun m : R => m.1.1) w)
      (fun m : R => m.1.1) fun m w => w m :=
    ⟨fun t t' B _ => by
      simp only [Perturbation.addTerms_toFun, sub_smul, Finset.sum_sub_distrib]
      abel, fun m => contDiff_apply ℝ ℝ m, fun m => m.1.2⟩
  have hfar : ∀ n i z, 0 < (L.later b).endTime z →
      P₀.toFun (B n) i z = (P'.addTerms (fun m : R => m.1.1) (w n)).toFun (B n) i z :=
    fun n i z hz => hPQ.toFun_eq_of_lt (hB n).isConnection hRb (w n) 0 hz i
  set Λ₀ : ℝ≥0 := P'.bound + ∑ m : R, (1 + 1) * m.1.1.bound
  have hΛ₀ : ∀ᶠ n in (l : Filter ℕ), (P'.addTerms (fun m : R => m.1.1) (w n)).bound ≤ Λ₀ := by
    filter_upwards [hl ((hw.eventually (Metric.closedBall_mem_nhds 0 one_pos)))] with n hn
    rw [Perturbation.bound_addTerms]
    have h1 : ∀ m, ‖w n m‖₊ ≤ 1 := fun m =>
      (norm_le_pi_norm (w n) m).trans (mem_closedBall_zero_iff.1 hn)
    exact add_le_add le_rfl (Finset.sum_le_sum fun m _ =>
      mul_le_mul' (add_le_add le_rfl (h1 m)) le_rfl)
  obtain ⟨E₁, hE₁⟩ := hH.exists_forall_energy_le hβ Λ₀ 0 ((n₀ + a - m k₁) / 2)
  have happ : ∀ ε, 0 ≤ ε → IsApproximateSolution L.toPiece.isLocalFrameOn P₀ (L.later b).endTime ε
      (l : Filter ℕ) B := fun ε hε => by
    refine isApproximateSolution_of_isSolution hB (C := E₁.toNNReal) ?_ (Λ := Λ₀) ?_
      (fun p _ => hPQ.tendsto_eLpNorm_sub (fun n => (hB n).isConnection) (hw.mono_left hl) p)
      (R := 0) (.of_forall fun n z hz i => hfar n i z hz) hε
    · filter_upwards [hΛ₀, hch] with n hn hn'
      rw [← ofReal_integral_eq_lintegral_ofReal (hB n).integrable
        (.of_forall (energyDensity_nonneg _ _))]
      exact ENNReal.ofReal_le_ofReal (hE₁ _ (hb' (w n)).isEndTerm hn (fun B _ i z hz =>
        (P'.addTerms _ _).eq_zero i fun h => ((hb' (w n)).support_subset h).not_gt hz) _ (hB n) hn')
    · filter_upwards [hΛ₀] with n hn i z
      exact (Finset.single_le_sum (f := fun i => ‖(P'.addTerms _ (w n)).toFun (B n) i z‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
          (((P'.addTerms _ (w n)).sum_norm_le (hB n).isConnection z).trans hn)
  obtain ⟨ψ, y', B', k, hψ, -, h1, h2, h3, h4, h5⟩ := hH.exists_isClose_or_add_lt hSm hC hK
    (T := C.region) (fun i j z hz hzF s hs => hC.point_mem i j (hKC i hz) hzF s hs) hCG hl happ
    (t₀ := 0) (.of_forall fun n z hz i => by
      rw [hfar n i z hz]
      exact (hB n).selfDualCurvature_add i z) (fun n => (hB n).integrable)
    (hk₁.mono fun n hn => (isAsymptotic_later (hB n).isConnection b).2 hn) hch (hp.mono_left hl)
    (fun n i hi => (hy n i hi).1) fun n i hi => (hy n i hi).2
  refine ⟨ψ, y', B', hψ, h1, h2.congr (congrFun hP₀ B').symm, h3, h5.imp id ?_⟩
  rintro ⟨I', hI', h6, h7⟩
  refine ⟨I', hI', h6, ?_⟩
  have h8 := hi.expectedDim_eq ht hS hm hC₁ hd (hb' 0) h2 h3
    ((isAsymptotic_later h2.isConnection b).1 h4)
  have h9 : ((L.expectedDim hf x m a B' + 2 * I.card : ℤ) : ℝ) < (n₀ + 2 * I'.card : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h9

end Family

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] [Nonempty N] in
/-- The late terms vanish before the time `T`. -/
theorem support_subset_of_mem_lateTerms {R : FiniteTerm (𝓡 4) L.toPiece.frame pairTwist}
    (hR : R ∈ L.lateTerms hf Ψ T) : R.1.support ⊆ {y | T ≤ L.neckTime y} := fun y hy => by
  obtain ⟨k, a, b, ha, hR⟩ := mem_iUnion.1 hR
  obtain ⟨p, hp, hpJ, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column (hR.support_subset hy)
  exact (ha.trans hpJ.1).trans_eq (neckTime_strip k hp).symm

/-- **Small late terms** on a half are an adjustable class, if they come after the regions of the
insertions and if the further paths have independent transports at the solutions of small charge. -/
theorem IsStartTerm.isAdjustable [Countable κ'] [Fact (IsTwist L.toPiece.frame pairTwist)]
    {ht : IsTwist f pairTwist} (hP : L.IsStartTerm S V P) (hSl : S.IsLoopSum ht V)
    (hS : S.IsNeckSystem V x m) (hΨ : IsColumnSystem V Ψ)
    (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) (hi : L.HasIndexFormula S x m a)
    (hT : 1 / 2 ≤ T) {ι μ ν : Type*} [Fintype ι] [Fintype μ] [Fintype ν]
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι μ ℂ} (hC : C.IsAdmissible P)
    (hCT : ∀ i, ∀ y ∈ C.region i, L.neckTime y < T)
    (hCG : ∀ y, {i | ∃ g : Fin 2 → ℤˣ, g • y ∈ C.region i}.ncard < Nat.card (Fin 2 → ℤˣ))
    {D : Adjustment C ν}
    (hD : ∀ i, ∀ y ∈ C.domain i, C.place i y = 0 → ∀ᶠ z in 𝓝 y, D.cutoff i z = 1) {E₀ : ℝ}
    (hE : ∀ P' ∈ L.lateChanges hf Ψ T P, ∀ B, IsSolution L.toPiece.isLocalFrameOn P' B →
      -E₀ ≤ charge L.toPiece.isLocalFrameOn B ∧
        ∀ k, 2 * charge L.toPiece.isLocalFrameOn B + m k - a ≤ 2 * (Fintype.card ι : ℝ) →
          ∀ i, ∀ y ∈ tsupport (D.cutoff i), Surjective fun v : ν → ℝ =>
            transportSum pairTwist (D.path i) (fun k => v k • D.weight i k) B y) :
    IsAdjustable hN hC₁ hd D (fun i k => tsupport (C.weight i k)) (fun _ : Fin 0 → ℝ => C.weight)
      (fun _ => C.place) (fun _ => 1) univ (L.lateTerms hf Ψ T) (L.expectedDim hf x m a)
        {P' | ∀ t, P' t ∈ L.lateChanges hf Ψ T P} := by
  have hT0 : 0 < T := one_half_pos.trans_le hT
  have hq := hS.isQuietSystem
  have hm : ∀ k k', IsGaugeEquivalent f pairTwist (x k) (x k') → m k = m k' := fun k k' h =>
    congrArg m (hS.eq_of_isGaugeEquivalent h)
  have key : ∀ {B}, B ∈ boundedSolutions L.toPiece.isLocalFrameOn
      {P' : (Fin 0 → ℝ) → _ | ∀ t, P' t ∈ L.lateChanges hf Ψ T P} univ →
        ∃ P' ∈ L.lateChanges hf Ψ T P, ∃ b k, L.IsLateEndTerm S b P' ∧
          IsSolution L.toPiece.isLocalFrameOn P' B ∧ (L.expectedDim hf x m a B : ℝ) =
            2 * charge L.toPiece.isLocalFrameOn B + m k - a := by
    rintro B ⟨hb, P', hP', t, -, hB⟩
    obtain ⟨b, hb'⟩ := (hP' t).1.exists_isLateEndTerm hP hT0
    obtain ⟨k, hk⟩ := hb'.exists_isAsymptotic ht hq hB
    exact ⟨P' t, hP' t, b, k, hb', hB, hi.expectedDim_eq ht hq hm hC₁ hd hb' hB hb hk⟩
  exact
  { contDiff := contDiff_const
    isCompact := isCompact_univ
    isFamily := hC.isFamily 2
    domain_subset := hC.domain_subset
    cutoff_eq_one := fun i _ _ hy h0 => hD i _ hy h0
    disjoint_term := fun i hR => disjoint_left.2 fun y hy hyR =>
      (hCT i y hy).not_ge (support_subset_of_mem_lateTerms hR hyR)
    disjoint_support := fun i t hP' => disjoint_left.2 fun y hy hyP =>
      ((hP' t).1.support_subset hyP).elim (disjoint_left.1 (hC.disjoint_support i) hy)
        (hCT i y hy).not_ge
    termFamily_mem := fun {P' R} hP' hR =>
      (eventually_addTerms_mem_lateChanges (hP' 0) (R := fun m : R => m.1) fun m => hR m.2).mono
        fun w hw t => by
          show (P' t).addTerms _ ((1 : ℝ) • w) ∈ L.lateChanges hf Ψ T P
          rwa [one_smul, Subsingleton.elim t 0]
    exists_isFredholmFamily := fun {P'} hP' => by
      have hPQ : IsPerturbationPath P' (fun k : Fin 0 => k.elim0) fun k => k.elim0 :=
        ⟨fun t t' B _ => by simp [Subsingleton.elim t' t], fun k => k.elim0, fun k => k.elim0⟩
      exact ⟨0, _, _, hPQ, fun k => k.elim0, fun hb t _ hB R hR =>
        isFredholmFamily_addTerms hP hT0 ht hq hL (hP' 0).1 hR hm hi (fun z => ⟨z.1, by
          show (P' z.2).addTerms _ ((1 : ℝ) • z.1) = _
          rw [one_smul, Subsingleton.elim z.2 0]⟩) _ hb (t₀ := (0, t))
            (hB.congr (by simp [termFamily, Perturbation.addTerms_toFun]))⟩
    dim_eq := fun hB hB' hBB' => by
      obtain ⟨P₁, -, b₁, -, h1, hB₁, -⟩ := key hB
      obtain ⟨P₂, -, b₂, -, h2, hB₂, -⟩ := key hB'
      exact expectedDim_eq_of_inClass ht hq hm h1 h2 hB₁ hB₂ hBB'
    even_dim := fun h => (not_nontrivial _ h).elim
    exists_le_dim := fun {P'} hP' => by
      obtain ⟨M₀, hM₀⟩ := (finite_range m).bddBelow
      refine ⟨⌊-(2 * E₀) + M₀ - a⌋, fun B hB => ?_⟩
      obtain ⟨P₁, h1, b, k, -, hB₁, h2⟩ := key ⟨hB.1, P', hP', by
        obtain ⟨_, rfl, h⟩ := hB.2
        exact h⟩
      have h3 := Int.floor_le (-(2 * E₀) + M₀ - a)
      have h4 : ((⌊-(2 * E₀) + M₀ - a⌋ : ℤ) : ℝ) ≤ L.expectedDim hf x m a B := by
        linarith [(hE P₁ h1 B hB₁).1, hM₀ (mem_range_self k)]
      exact_mod_cast h4
    isInGeneralPosition := fun _ _ h => absurd h one_ne_zero
    eq_zero_of_terms := fun {P' t B D v} hB hP' _ hb hD hv hR => by
      obtain ⟨b, hb'⟩ := (hP' t).1.exists_isLateEndTerm hP hT0
      obtain ⟨C₂, hgap⟩ := (hb'.isQuietHalf ht hq hL).exists_hasGap hB
      exact (hP' t).1.eq_zero_of_terms hSl hP hΨ hT hL hC₁ hd hB hb hgap hD hv hR
    surjective_transportSum := fun {B i y} hB hdim hy => by
      obtain ⟨P₁, h1, b, k, -, hB₁, h2⟩ := key hB
      refine (hE P₁ h1 B hB₁).2 k ?_ i y hy
      rw [← h2]
      exact_mod_cast hdim
    exists_limit := fun {P' R w p p₀ t B n₀ I y} hP' hR hw hp _ hB hb hn hy => by
      obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
      have ht0 : t = fun _ => 0 := Subsingleton.elim _ _
      subst ht0
      obtain ⟨ψ, y', B', hψ, h1, h2, h3, h4⟩ := exists_limit_addTerms hP hT0 ht hq hL (hP' 0).1 hR
        hβ hS.isSteep hm hi hC₁ hd (D.isFamily (hC.isFamily 2) contDiff_const) hCG
        (fun i => D.hasCompactSupport_cutoff i)
        (fun i => (D.tsupport_cutoff_subset i).trans (hC.domain_subset i)) hw
        (hp.prodMk_nhds (tendsto_const_nhds (x := (0 : Fin 0 → ℝ)))) (fun n => by
          have h1 := hB n
          rwa [termFamily, one_smul] at h1) hb hn hy
      exact ⟨ψ, 0, y', B', hψ, mem_univ _, tendsto_const_nhds, h1, h2, h3, h4⟩ }

end TwistedHalf

end FurtherProofs.PropertyP
