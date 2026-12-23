/-
Solutions with insertions on manifolds with long necks are near glued ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.BothHalves
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedCount
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluingFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.JoinedForms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReversedTime
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionEnergy

/-!
# Solutions near glued ones

Let as many conditions hold at the solutions on a twisted space with a neck as their index allows.
If the neck is long, then each of them is near a connection which is glued from solutions on both
halves.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsGluingFamily.exists_forall_isClose`: the distance.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}

namespace TwistedHalf

section Half

variable {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

/-- The limit may be changed by a gauge transformation. -/
theorem ConvergesTo.of_isGaugeEquivalent {ν : Type*} {l : Filter ν} {X : ν → TwistedSpace}
    {i : ∀ n, OpenPartialHomeomorph L.toPiece (X n)} {T : ν → ℝ} {B : ∀ n, Fin 4 → X n → ℍ[ℝ]}
    {a b : Fin 4 → L.toPiece → ℍ[ℝ]} (h : L.ConvergesTo l i T B a)
    (hab : IsGaugeEquivalent L.toPiece.frame pairTwist a b) : L.ConvergesTo l i T B b := by
  obtain ⟨u, hu, rfl⟩ := hab
  obtain ⟨A, hA, hAB, h⟩ := h
  refine ⟨A, hA, hAB, fun ε hε => (h ε hε).imp fun K hK => ⟨hK.1, ?_⟩⟩
  filter_upwards [hK.2] with n ⟨g, hg, hn⟩
  refine ⟨g * u, (gaugeGroup (𝓡 4) pairTwist).mul_mem hg hu, ?_⟩
  rw [gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hu.1.mdifferentiable (by simp))
    fun x => norm_ne_zero_iff.1 (by simp [hg.2.1 x])]
  exact hn.gaugeTransform hu.2.1

/-- A solution, replaced by its limit far out, is near the solution. -/
theorem eventually_isSmallOn_truncate {ι ϑ : Type*} [Fintype ι] [Fintype ϑ]
    {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {ξ a : Fin 4 → L.toPiece → ℍ[ℝ]}
    {p : ι → L.toPiece} (h : IsRegularToward L.toPiece.isLocalFrameOn P C L.neckTime ξ a p)
    (hP : P.IsLocalOver fun y => max 0 (L.neckTime y)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ (s : Set L.toPiece) (F : L.toPiece → FormSpace), MeasurableSet s →
      (∀ y ∈ s, F y = toForm (truncate L.neckTime r ξ a) y - toForm a y) →
        IsSmallOn L.toPiece.frame s F ε := by
  have ha := h.isSolution.isConnection
  filter_upwards [h.hasEndLimit.eventually_eLpNorm_le L.toPiece.isTwist L.isNeckTimeFunction hP ha
    h.isSolution.selfDualCurvature_add hε, eventually_gt_atTop 0] with r ⟨h2, h4, _⟩ hr s F hs hF
  obtain ⟨K, hK⟩ := (h.hasEndLimit.isNear_truncate L.isNeckTimeFunction ha hr).exists_norm_le
  have h1 : ∀ y ∈ s, F y = toForm (truncate L.neckTime r ξ a - a) y := fun y hy => by
    rw [hF y hy]
    rfl
  refine ⟨⟨K, fun y hy => (congrArg _ (h1 y hy)).trans_le (hK y)⟩, fun q hq => ?_⟩
  rw [eLpNorm_congr_ae ((ae_restrict_iff' hs).2 (ae_of_all _ h1))]
  refine (eLpNorm_restrict_le _ _ _ _).trans ?_
  rcases hq with rfl | rfl
  · exact h2
  · exact h4

end Half

variable {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {ϑ : Type} [Fintype ϑ]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {l : List (Place L.toPiece)} {l' : List (Place R.toPiece)} {a₁ a₂ : ℝ}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ}

/-- **Solutions on twisted spaces with long necks**, at which as many conditions hold as the index
allows, are near glued connections. -/
theorem IsGluingFamily.exists_forall_isClose [Finite κ] {α : Type*} [Finite α]
    {ξ a : α → Fin 4 → L.toPiece → ℍ[ℝ]} {p : α → Fin l.length → L.toPiece}
    {η b : α → Fin 4 → R.toPiece → ℍ[ℝ]} {p' : α → Fin l'.length → R.toPiece}
    (h : L.IsGluingFamily R hf hf' x m a₁ a₂ P₁ P₂ C₁ C₂ ξ a p η b p') (hS : S.IsNeckSystem V x m)
    (hL : L.IsRegularData S V x m a₁ l P₁ C₁)
    (hR : R.IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k) a₂ l' P₂ C₂)
    (hqL : IsQuietHalf L.toPiece.isLocalFrameOn P₁ L.time L.neckTime L.endTime S x A L.neck)
    (hqR : IsQuietHalf R.toPiece.isLocalFrameOn P₂ R.time R.neckTime R.endTime (S.reverse hf')
      (fun k => -x k) (fun y => -A y) R.neck) {r : ℝ≥0} (hr : 0 < r) :
    ∃ T₀, ∀ (X : TwistedSpace) i k σ T P
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length ⊕ Fin l'.length) ϑ ℂ), T₀ ≤ T →
      L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C → ∀ B, IsSolution X.isLocalFrameOn P B →
        2 * charge X.isLocalFrameOn B = 2 * (l.length + l'.length : ℝ) + a₁ + a₂ →
        ∀ y, (∀ j, y j ∈ C.domain j) → C.value pairTwist B y = 0 →
          ∃ j B' v K, IsGaugeEquivalent X.frame pairTwist B B' ∧
            y = gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j) v ∧ ‖v‖ ≤ r ∧
            IsClose X.frame K B'
              (gluedForm i k L.neckTime R.neckTime σ (T / 4) (ξ j) (a j) (η j) (b j)) r := by
  by_contra! hno
  obtain ⟨r₁, hr₁⟩ := hL.isCountData.exists_region_subset
  obtain ⟨r₂, hr₂⟩ := hR.isCountData.exists_region_subset
  choose X i k σ T P C hTn hU B hB hch y hy hv hne using fun n : ℕ =>
    hno (n + max 4 (max r₁ r₂))
  set ν : Ultrafilter ℕ := hyperfilter ℕ
  have hT4 : ∀ n, 4 ≤ T n := fun n => by
    linarith [hTn n, le_max_left 4 (max r₁ r₂), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hTr : ∀ n, max r₁ r₂ ≤ 2 * T n - 1 := fun n => by
    linarith [hTn n, hT4 n, le_max_right 4 (max r₁ r₂), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hT : Tendsto T ν atTop := (tendsto_atTop_mono hTn (tendsto_atTop_add_const_right _ _
    tendsto_natCast_atTop_atTop)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
  obtain ⟨K, hK⟩ := exists_energy_le hqL hqR hβ ((2 * (l.length + l'.length : ℝ) + a₁ + a₂) / 2)
  -- the points on the halves
  choose p₁ hp₁ hpy₁ using fun n j =>
    (((hU n).isImage_left.domain_eq j).subset (hy n (.inl j)) : y n (.inl j) ∈ i n '' C₁.domain j)
  choose p₂ hp₂ hpy₂ using fun n j =>
    (((hU n).isImage_right.domain_eq j).subset (hy n (.inr j)) : y n (.inr j) ∈ k n '' C₂.domain j)
  have h₁ : ∀ n, C₁.value pairTwist (fun j => carry (i n) L.neckTime (T n) (B n j)) (p₁ n) = 0 :=
    fun n => funext fun j => by
      rw [← (hU n).isImage_left.value_eq hL.isGenericHalf.isAdmissible.isTransportWeight
        (fun a k z hz s => hL.isCountData.runsIn a k z hz s) (fun z hz _ => (carry_eq
          ((hr₁ j hz).trans ((le_max_left _ _).trans (hTr n)))).symm)
        (hL.isGenericHalf.isAdmissible.domain_subset j (hp₁ n j)) (hpy₁ n j).symm, hv n]
      rfl
  have h₂ : ∀ n, C₂.value pairTwist (fun j => carry (k n) R.neckTime (T n) (B n j)) (p₂ n) = 0 :=
    fun n => funext fun j => by
      rw [← (hU n).isImage_right.value_eq hR.isGenericHalf.isAdmissible.isTransportWeight
        (fun a k z hz s => hR.isCountData.runsIn a k z hz s) (fun z hz _ => (carry_eq
          ((hr₂ j hz).trans ((le_max_right _ _).trans (hTr n)))).symm)
        (hR.isGenericHalf.isAdmissible.domain_subset j (hp₂ n j)) (hpy₂ n j).symm, hv n]
      rfl
  -- the limits
  obtain ⟨κ₀, b₁, b₂, hb₁, hb₂, z₁, hz₁, z₂, hz₂, hc₁, hlim₁, hc₂, hlim₂⟩ :=
    exists_convergesTo hqL hqR hT (fun n => (hU n).isLongNeck) (fun n => (hU n).apply_neck)
      (fun n => (hU n).isCarriedBy_left) (fun n => (hU n).isCarriedBy_right) hB
      (fun n => hK _ _ _ _ _ (by linarith [hT4 n]) (hU n).isLongNeck _ (hU n).isCarriedBy_left
        (hU n).isCarriedBy_right _ (hB n) (by linarith [hch n])) hS.isSteep
      (hS.isSteep.neg SliceTerm.reverse_toFun_neg) hL.isGenericHalf hR.isGenericHalf
      (fun n => by simpa using (hch n).le) hp₁ hp₂ h₁ h₂
  obtain ⟨A₁, A₂, w₁, w₂, hA₁, hA₂, hw₁, hw₂, hl₁, hl₂, hγ⟩ := h.exists_gauge hb₁ hb₂ hz₁ hz₂
  obtain ⟨D₁, hD₁, hDB₁, hcl₁⟩ := hc₁.of_isGaugeEquivalent hA₁
  obtain ⟨D₂, hD₂, hDB₂, hcl₂⟩ := hc₂.of_isGaugeEquivalent hA₂
  have hA₁' : IsConnection (𝓡 4) pairTwist A₁ := by
    obtain ⟨g, hg, rfl⟩ := hA₁
    exact hz₁.1.isConnection.gaugeTransform L.toPiece.isTwist L.toPiece.isLocalFrameOn hg
  have hA₂' : IsConnection (𝓡 4) pairTwist A₂ := by
    obtain ⟨g, hg, rfl⟩ := hA₂
    exact hz₂.1.isConnection.gaugeTransform R.toPiece.isTwist R.toPiece.isLocalFrameOn hg
  obtain ⟨γ, hγN, hcl⟩ := exists_isClose_of_halves hf hqL.isTwist_slice hT
    (fun n => (hU n).isLongNeck) (fun n => (hU n).apply_neck)
    (hS.isQuietSystem.isCritical κ₀).1 (fun φ h1 h2 h3 =>
      hS.isQuietSystem.eq_zero κ₀ φ ⟨h1, .of_compactSpace φ, h2, h3⟩)
    hw₁ hw₂ hA₁' hA₂' hl₁ hl₂ (fun n => (hB n).isConnection) hD₁ hD₂ hDB₁ hDB₂ hcl₁ hcl₂
  obtain ⟨j, u, hu, v, hv, huv, haj, hbj, hpj, hpj'⟩ := hγ γ hγN
  obtain ⟨δ, hδ, hclose⟩ := hcl u hu v hv huv r (by exact_mod_cast hr)
  -- a member of the sequence
  have hT' : Tendsto (fun n => T n / 4) ν atTop := hT.atTop_div_const (by norm_num)
  have hball : Metric.closedBall (0 : ℍ[ℝ]) r ∈ 𝓝 0 :=
    Metric.closedBall_mem_nhds _ (by exact_mod_cast hr)
  obtain ⟨n, hn, hLn, hRn, hp₁n, hp₂n⟩ := (hclose.and ((hT'.eventually
    (eventually_isSmallOn_truncate (h.isRegularToward_left j) hL.isCountData.isEndTerm.isLocalOver
      hδ)).and ((hT'.eventually (eventually_isSmallOn_truncate (h.isRegularToward_right j)
        hR.isCountData.isEndTerm.isLocalOver hδ)).and
    ((eventually_all.2 fun j => ((continuous_apply j).continuousAt.tendsto.comp hlim₁).eventually
      (eventually_exists_frameShift_eq L.toPiece.isLocalFrameOn _ hball)).and
    (eventually_all.2 fun j => ((continuous_apply j).continuousAt.tendsto.comp hlim₂).eventually
      (eventually_exists_frameShift_eq R.toPiece.isLocalFrameOn _ hball)))))).exists
  choose ζ₁ hζ₁ hζp₁ using hp₁n
  choose ζ₂ hζ₂ hζp₂ using hp₂n
  have hN := (hU n).isLongNeck
  have h3 : 0 ≤ T n / 4 := by linarith [hT4 n]
  have h4 : 2 * (T n / 4 + 1) ≤ T n := by linarith [hT4 n]
  have hξη : ∀ m z, |σ n z| + 1 ≤ T n → ξ j m ((i n).symm z) = η j m ((k n).symm z) :=
    fun m z hz => (hU n).symm_eq_symm (h.apply_neck j m) hz
  have hLj := h.isRegularToward_left j
  have hRj := h.isRegularToward_right j
  obtain ⟨g, hg, hgD⟩ := hn _ (hN.isConnection_gluedForm h3 h4 hξη hLj.hasEndLimit.isConnection
    hLj.isSolution.isConnection hRj.hasEndLimit.isConnection hRj.isSolution.isConnection)
    (hLn _ _ (measurableSet_lt L.continuous_neckTime.measurable measurable_const) fun y hy => by
      rw [← haj]
      exact congrArg (· - _) (congrArg (WithLp.toLp 2) (funext fun m => hN.gluedForm_left h3 h4 hξη
        (lt_trans hy (by linarith [hT4 n])) m)))
    (hRn _ _ (measurableSet_lt R.continuous_neckTime.measurable measurable_const) fun y hy => by
      rw [← hbj]
      exact congrArg (· - _) (congrArg (WithLp.toLp 2) (funext fun m => hN.gluedForm_right h3 h4 hξη
        (lt_trans hy (by linarith [hT4 n])) m)))
  refine hne n j _ (Sum.elim ζ₁ ζ₂) _ ⟨g, hg, rfl⟩ (funext <| Sum.rec (fun m => ?_) fun m => ?_)
    ((pi_norm_le_iff_of_nonneg r.2).2 <| Sum.rec (fun m => mem_closedBall_zero_iff.1 (hζ₁ m))
      fun m => mem_closedBall_zero_iff.1 (hζ₂ m)) hgD
  · rw [← hpy₁, gluedPoints, Sum.elim_inl, Sum.elim_inl, hpj, hζp₁]
    rfl
  · rw [← hpy₂, gluedPoints, Sum.elim_inr, Sum.elim_inr, hpj', hζp₂]
    rfl

end TwistedHalf

end FurtherProofs.PropertyP
