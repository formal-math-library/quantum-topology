/-
Transport of orientations along segments of paths of singular connections.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Paths
import Canon.Lemmas.FurtherNotions.JoinedSigns.JoinedTransport
import Canon.Lemmas.FurtherNotions.JoinedSigns.PathOrientations
import Canon.Lemmas.FurtherProofs.SingularSigns.PairLineForms

/-!
# Transport along segments

The linearised operators of the paths of singular connections with given limits are operators over
the cylinder over an orbifold with given limits.  Signs of such operators do not jump, so transport
along the segment between two paths compares the signs of framings.

## Main definitions

* `FurtherProofs.Orbifold.WeightedSpaces.HasLateSign`: the sign of framings at late times.
* `SingularInstanton.AuxData.IsPathOver`: a path of singular connections and the path over the
  orbifold, with its limits.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.isTransportSign_iff_of_isLine`: transport along operators
  with given limits.
* `SingularInstanton.AuxData.IsReadOver.isLine_linearizedOperator`: **the linearised operator of a
  path.**
* `SingularInstanton.AuxData.IsReadOver.isTransportSign_segment_iff`: **transport along the
  segment** between two paths.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter UniformSpace SingularInstanton MeasureTheory
open Metric (sphere)
open FloerAnalysis.Orientation (Realisation)

noncomputable section

set_option maxSynthPendingDepth 3

/-- Multiples of functions that converge uniformly to a bounded one. -/
private theorem tendstoUniformly_smul {Z X W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {l : Filter Z} {r : Z → ℝ} {r₀ : ℝ} {w : Z → X → W} {w₀ : X → W} (hr : Tendsto r l (𝓝 r₀))
    (hw : TendstoUniformly w w₀ l) {K : ℝ} (hK : ∀ x, ‖w₀ x‖ ≤ K) :
    TendstoUniformly (fun z => r z • w z) (r₀ • w₀) l := by
  rw [Metric.tendstoUniformly_iff] at hw ⊢
  intro ε hε
  have h1 : Tendsto (fun z => |r₀ - r z| * |K|) l (𝓝 0) := by
    simpa using ((hr.const_sub r₀).abs).mul_const |K|
  filter_upwards [h1.eventually_lt_const (half_pos hε),
    hr.abs.eventually_lt_const (lt_add_one |r₀|), hw (ε / 2 / (|r₀| + 1)) (by positivity)]
    with z h2 h3 h4 x
  have h5 : r₀ • w₀ x - r z • w z x = (r₀ - r z) • w₀ x + r z • (w₀ x - w z x) := by module
  have h6 : |r z| * ‖w₀ x - w z x‖ < ε / 2 := by
    refine (mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)).trans_lt ?_
    have h7 := h4 x
    rwa [dist_eq_norm, lt_div_iff₀' (by positivity)] at h7
  rw [dist_eq_norm, Pi.smul_apply, Pi.smul_apply, h5]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h8 := mul_le_mul_of_nonneg_left ((hK x).trans (le_abs_self K)) (abs_nonneg (r₀ - r z))
  linarith

namespace FurtherProofs.Orbifold

open InstantonKnot (carriedClass)

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram}

section Lines

variable {c₀ c₁ : N.ZeroTerm}

/-- The operators of a continuous family of paths of terms. -/
private theorem continuous_pairLine {c : ℝ → ℝ →ᵇ N.ZeroTerm} (hc : Continuous c) (ε : ℝ) :
    Continuous fun r => N.pairLine (N.weightedPath (c r) ε) := by
  have h1 : Continuous N.pairLine := by
    delta SliceDatum.pairLine
    exact continuous_lineOperator (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) N.bundle.imaginaryPairs _
  exact h1.comp (hc.sub continuous_const)

/-- The operators along paths of terms with given limits. -/
theorem pairLine_mem {c : ℝ →ᵇ N.ZeroTerm} (h₀ : Tendsto c atBot (𝓝 c₀))
    (h₁ : Tendsto c atTop (𝓝 c₁)) (ε : ℝ) : N.pairLine (N.weightedPath c ε) ∈
      carriedClass N.bundle.toPairJets (toPairs N.frame) (N.weightedLines c₀ c₁ ε) := by
  rw [SliceDatum.pairLine_eq]
  exact InstantonKnot.comp_comp_mem_carriedClass ⟨_, (SliceDatum.tendsto_weightedPath h₀ h₁ ε).1,
    (SliceDatum.tendsto_weightedPath h₀ h₁ ε).2, rfl⟩

end Lines

namespace WeightedSpaces

variable {𝒮 : WeightedSpaces N V G} {c₀ c₁ : N.ZeroTerm} {σ : N.WeightSigns} {s s' τ : ℤ}

variable (𝒮) in
/-- For each small weight and then all late times `T` the framings `b T` of the operators with the
terms `c T` have the sign `s`. -/
def HasLateSign (c : ℝ → ℝ →ᵇ N.ZeroTerm) (σ : N.WeightSigns) (b : ℝ → Border PairPath PairPath)
    (s : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop, (𝒮.realisation ε).HasSign
    (N.pairLine (c T - .const ℝ (ε • .id ℝ _)))
      ((σ ε).carried N.bundle.toPairJets (toPairs N.frame)) (classBorder (b T)) s

/-- The sign of one framing. -/
theorem HasSign.hasLateSign {c : ℝ →ᵇ N.ZeroTerm} {b : Border PairPath PairPath}
    (h : 𝒮.HasSign c σ b s) : 𝒮.HasLateSign (fun _ => c) σ (fun _ => b) s :=
  h.mono fun _ h1 => .of_forall fun _ => h1

/-- **Transport along operators with given limits** compares the signs of framings. -/
theorem isTransportSign_iff_of_isLine (hσ : N.AreSmallSigns c₀ c₁ σ)
    {D : ℝ → ℝ → PairPath → PairPath} {c : ℝ → ℝ → ℝ →ᵇ N.ZeroTerm}
    (hD : ∀ T r, 𝒮.IsLine (D T r) (c T r)) (hc : ∀ T, Continuous (c T))
    (h₀ : ∀ T r, Tendsto (c T r) atBot (𝓝 c₀)) (h₁ : ∀ T r, Tendsto (c T r) atTop (𝓝 c₁))
    {b b' : ℝ → Border PairPath PairPath}
    (hb : ∀ T i, (fun u => (b T).Q u i) ∈ (cylinderData V G).testForms)
    (hb' : ∀ T i, (fun u => (b' T).Q u i) ∈ (cylinderData V G).testForms)
    (hs : 𝒮.HasLateSign (fun T => c T 0) σ b s) (hs' : 𝒮.HasLateSign (fun T => c T 1) σ b' s') :
    (cylinderData V G).IsTransportSign D b b' τ ↔ τ = s * s' := by
  refine SobolevData.isTransportSign_iff_of_eventually_eventually (U₀ := fun ε => 𝒮.unknowns ε) ?_
  obtain ⟨ε₀, hε₀, _, h2⟩ := hσ.exists_orientsMoving
  have h𝒟 := h2.carried (a := N.bundle.toPairJets) (b := toPairs N.frame)
  filter_upwards [Ioc_mem_nhdsGT hε₀, hs, hs'] with ε hε e e'
  filter_upwards [e, e'] with T u u'
  refine ⟨fun r _ => (hD T r).domain_eq ε, fun s => ?_⟩
  rw [← 𝒮.coe_values]
  exact Realisation.transportSign_iff_of_hasSign (R := 𝒮.realisation ε)
    (fun r _ => (hD T r).realises ε) (continuous_pairLine (hc T) ε).continuousOn
    (h𝒟.isOperatorClass ⟨ε, hε⟩) (h𝒟.orients ⟨ε, hε⟩) (fun r _ => pairLine_mem (h₀ T r) (h₁ T r) ε)
    u u' (fun i => ⟨_, hb T i, rfl⟩) fun i => ⟨_, hb' T i, rfl⟩

end WeightedSpaces

end FurtherProofs.Orbifold

namespace SingularInstanton.AuxData

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- The singular connections `B t` for the auxiliary data `a` are the path `b` over the orbifold,
which has limits at both ends. -/
structure IsPathOver (a : AuxData Γ M) (N : SliceDatum (𝓡 3)) (R : Gram) (r : N.Slice → ℍ[ℝ])
    (B : ℝ → Form) (b : EReal → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop where
  mem (t : ℝ) : B t ∈ configurationSpace Γ.complement a.metric M
  isEndedPath : N.bundle.IsEndedPath b
  toForm_eq (t : ℝ) : toForm Γ.complement R r N.bundle (B t - M) = b t

variable {a : AuxData Γ M} {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)} {R : Gram}
  {r : N.Slice → ℍ[ℝ]} {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric}
  {B C : ℝ → Form} {b c : EReal → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The segment between two paths, also at infinite times. -/
private theorem tendstoUniformly_segment (hb : N.bundle.IsEndedPath b) (hc : N.bundle.IsEndedPath c)
    (z : ℝ × EReal) : TendstoUniformly (fun z : ℝ × EReal => b z.2 + z.1 • (c z.2 - b z.2))
      (b z.2 + z.1 • (c z.2 - b z.2)) (𝓝 z) := by
  have h1 : TendstoUniformly (fun z : ℝ × EReal => b z.2) (b z.2) (𝓝 z) := fun u hu =>
    (continuous_snd.tendsto z).eventually (hb.tendstoUniformly z.2 u hu)
  have h2 : TendstoUniformly (fun z : ℝ × EReal => c z.2) (c z.2) (𝓝 z) := fun u hu =>
    (continuous_snd.tendsto z).eventually (hc.tendstoUniformly z.2 u hu)
  obtain ⟨K, hK⟩ := (isCompact_range
    ((hc.isConnection z.2).sub (hb.isConnection z.2)).1.continuous_norm).bddAbove
  exact h1.add (tendstoUniformly_smul (continuous_fst.tendsto z) (h2.sub h1) fun x => hK ⟨x, rfl⟩)

namespace IsReadOver

variable [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] (h : a.IsReadOver J N R r v 𝒮)
include h

/-- The linearised operator of a smooth path of connections. -/
private theorem isLine (hB : ∀ t, B t ∈ configurationSpace Γ.complement a.metric M)
    (hc : N.bundle.IsConnectionPath fun t => toForm Γ.complement R r N.bundle (B t - M))
    {K : ℝ →ᵇ N.ZeroTerm} (hK : ∀ t, K t = N.term.limitTerm (hc.isConnection t)) :
    𝒮.IsLine (linearizedOperator Γ.complement a.metric a.perturbation B) K := by
  have h1 := h.isReadBy.isLine_transitionOperator h.isSphere h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun q hq => (h.isSphere.eq_inter_sphere.le hq).2) J) h.toFun_eq hB hc
      (continuous_const (y := 0)) (c := K) fun t => by simp [hK t]
  have e : transitionOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) B
      (fun _ => 0) = linearizedOperator Γ.complement a.metric a.perturbation B := by
    funext u t
    simp [transitionOperator, linearizedOperator]
  rwa [e] at h1

/-- **The linearised operator** of connections which are a path over the orbifold. -/
theorem isLine_linearizedOperator (hB : a.IsPathOver N R r B b) :
    𝒮.IsLine (linearizedOperator Γ.complement a.metric a.perturbation B)
      (finiteTimes (N.term.pathTerm hB.isEndedPath)) := by
  have hc : N.bundle.IsConnectionPath fun t => toForm Γ.complement R r N.bundle (B t - M) := by
    simp only [hB.toForm_eq]
    exact hB.isEndedPath.isConnectionPath
  exact h.isLine hB.mem hc fun t => N.term.limitTerm_congr _ _ (hB.toForm_eq t).symm

/-- The connections on the segment between two connections. -/
private theorem segment {A A' : Form} (hA : A ∈ configurationSpace Γ.complement a.metric M)
    (hA' : A' ∈ configurationSpace Γ.complement a.metric M) (s : ℝ) :
    (1 - s) • A + s • A' ∈ configurationSpace Γ.complement a.metric M ∧
      toForm Γ.complement R r N.bundle ((1 - s) • A + s • A' - M) =
        toForm Γ.complement R r N.bundle (A - M) + s • (toForm Γ.complement R r N.bundle (A' - M) -
          toForm Γ.complement R r N.bundle (A - M)) := by
  have e : (1 - s) • A + s • A' = endPath A' A (fun _ => s) 0 := by
    simp only [endPath]
    module
  rw [e]
  exact ⟨h.isSphere.endPath_mem hA' hA _ _, h.isSphere.toForm_endPath hA' hA _ _⟩

/-- **The segment** between two paths. -/
theorem isPathOver_segment (hB : a.IsPathOver N R r B b) (hC : a.IsPathOver N R r C c) (s : ℝ) :
    a.IsPathOver N R r (fun t => (1 - s) • B t + s • C t) fun p => b p + s • (c p - b p) := by
  have h1 (p : EReal) := (hB.isEndedPath.isConnection p).add
    (((hC.isEndedPath.isConnection p).sub (hB.isEndedPath.isConnection p)).const_smul s)
  refine ⟨fun t => (h.segment (hB.mem t) (hC.mem t) s).1, ⟨⟨?_, fun t => (h1 t).2⟩, h1,
    fun p u hu => ((Continuous.prodMk_right s).tendsto p).eventually
      (tendstoUniformly_segment hB.isEndedPath hC.isEndedPath (s, p) u hu)⟩, fun t => ?_⟩
  · exact hB.isEndedPath.isConnectionPath.isSmooth.add
      ((hC.isEndedPath.isConnectionPath.isSmooth.sub
        hB.isEndedPath.isConnectionPath.isSmooth).const_smul s)
  · rw [(h.segment (hB.mem t) (hC.mem t) s).2, hB.toForm_eq, hC.toForm_eq]

/-- The terms along the segments between two paths. -/
private theorem exists_segmentTerms (hB : a.IsPathOver N R r B b) (hC : a.IsPathOver N R r C c) :
    ∃ K : ℝ → C(EReal, N.ZeroTerm), Continuous K ∧ (∀ s, 𝒮.IsLine
      (linearizedOperator Γ.complement a.metric a.perturbation fun t => (1 - s) • B t + s • C t)
        (finiteTimes (K s))) ∧ K 0 = N.term.pathTerm hB.isEndedPath ∧
        K 1 = N.term.pathTerm hC.isEndedPath ∧ ∀ {p : EReal}
        {Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hZ : N.bundle.IsConnection Z),
          b p = Z → c p = Z → ∀ s, K s p = N.term.limitTerm hZ := by
  have h1 (s : ℝ) := h.isPathOver_segment hB hC s
  let K : C(ℝ × EReal, N.ZeroTerm) :=
    ⟨fun z => N.term.limitTerm ((h1 z.1).isEndedPath.isConnection z.2),
      N.term.continuous_limitTerm _ (tendstoUniformly_segment hB.isEndedPath hC.isEndedPath)⟩
  refine ⟨K.curry, K.curry.continuous, fun s => h.isLine_linearizedOperator (h1 s),
    ContinuousMap.ext fun p => N.term.limitTerm_congr _ _ (by simp),
    ContinuousMap.ext fun p => N.term.limitTerm_congr _ _ (by simp),
    fun {p Z} hZ e e' s => N.term.limitTerm_congr _ _ (by simp [e, e'])⟩

/-- **Transport along the segment** between two paths with the same limits compares the signs of
framings. -/
theorem isTransportSign_segment_iff {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hX : N.bundle.IsConnection X) (hY : N.bundle.IsConnection Y) {σ : N.WeightSigns}
    (hσ : N.AreSmallSigns (N.term.limitTerm hX) (N.term.limitTerm hY) σ) {B C : ℝ → ℝ → Form}
    {b c : ℝ → EReal → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ T, a.IsPathOver N R r (B T) (b T)) (hC : ∀ T, a.IsPathOver N R r (C T) (c T))
    (h₀ : ∀ T, b T ⊥ = X ∧ c T ⊥ = X) (h₁ : ∀ T, b T ⊤ = Y ∧ c T ⊤ = Y)
    {f g : ℝ → Border PairPath PairPath} {s s' τ : ℤ}
    (hf : ∀ T i, (fun u => (f T).Q u i) ∈ (cylinderData Γ.complement a.metric).testForms)
    (hg : ∀ T i, (fun u => (g T).Q u i) ∈ (cylinderData Γ.complement a.metric).testForms)
    (hs : 𝒮.HasLateSign (fun T => finiteTimes (N.term.pathTerm (hB T).isEndedPath)) σ f s)
    (hs' : 𝒮.HasLateSign (fun T => finiteTimes (N.term.pathTerm (hC T).isEndedPath)) σ g s') :
    (cylinderData Γ.complement a.metric).IsTransportSign
      (fun T ρ => linearizedOperator Γ.complement a.metric a.perturbation fun t =>
        (1 - ρ) • B T t + ρ • C T t) f g τ ↔ τ = s * s' := by
  choose K hK hD h0 h1 hl using fun T => h.exists_segmentTerms (hB T) (hC T)
  simp only [← h0, ← h1] at hs hs'
  exact WeightedSpaces.isTransportSign_iff_of_isLine (c := fun T ρ => finiteTimes (K T ρ)) hσ hD
    (fun T => continuous_finiteTimes.comp (hK T))
    (fun T ρ => hl T hX (h₀ T).1 (h₀ T).2 ρ ▸ tendsto_finiteTimes_atBot (K T ρ))
    (fun T ρ => hl T hY (h₁ T).1 (h₁ T).2 ρ ▸ tendsto_finiteTimes_atTop (K T ρ)) hf hg hs hs'

end IsReadOver

end SingularInstanton.AuxData
