/-
Products of orientations of paths of singular connections.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Signs

/-!
# Products of orientations of paths

A path from `α` to `β` and one from `β` to `γ` are moved apart and joined to a path from `α` to `γ`.
The sign of the joined framings is the product of the two signs.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.hasLateSign_append`: the sign of framings which are moved
  apart.
* `SingularInstanton.AuxData.IsReadOver.isPathOver_joined`: **the joined path.**
* `SingularInstanton.AuxData.IsReadOver.isProduct_iff`: **the product of orientations of paths.**
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set Filter SingularInstanton
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (cylinderSymbol diagonal pairSymbol)

namespace WeightedSpaces

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram} {v : N.UnitForm}
  {𝒮 : WeightedSpaces N V G} {K : C(EReal × EReal, N.ZeroTerm)} {ι : Type*} {x : ι → N.ZeroTerm}
  {ε₀ : ℝ} {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns} {i j k : ι} {b f : Border PairPath PairPath}
  {sb sf : ℤ}

private theorem pairLine_eq (K : C(EReal × EReal, N.ZeroTerm)) (z : N.ZeroTerm) (p q : EReal) :
    N.pairLine (diagonal K p q - .const ℝ z) =
      diagonalOperator (Ψ := N.frame.cylinderEnd (-1) (by norm_num)) (F := N.bundle.imaginaryPairs)
        (cylinderSymbol pairSymbol) (K - .const _ z) p q := by
  unfold SliceDatum.pairLine diagonalOperator MetricBundle.lineOperator
  rfl

/-- **The sign of framings which are moved apart** is the product of their signs. -/
theorem hasLateSign_append (hς : SliceDatum.AreLimitSigns v x ε₀ ς) (hi : K (⊥, ⊥) = x i)
    (hj : K (⊤, ⊥) = x j) (hk : K (⊤, ⊤) = x k) (hb : (cylinderData V G).IsTestBorder b)
    (hf : (cylinderData V G).IsTestBorder f)
    (hb' : 𝒮.HasSign (diagonal K ⊤ 0) (ς (.inl k) (.inl j)) b sb)
    (hf' : 𝒮.HasSign (diagonal K 0 ⊥) (ς (.inl j) (.inl i)) f sf) :
    𝒮.HasLateSign (fun T => diagonal K T (-T : ℝ)) (ς (.inl k) (.inl i))
      (fun T => (b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
      (b.productSign f * (sb * sf)) := by
  filter_upwards [Ioc_mem_nhdsGT hς.pos, hb', hf'] with ε hε hb' hf'
  simp only [classBorder_append, classBorder_transport hb, classBorder_transport hf]
  rw [pairLine_eq] at hb' hf'
  have h1 {b : Border PairPath PairPath} (hb : (cylinderData V G).IsTestBorder b) :
      IsCompactBorder (𝒮.unknowns ε) (𝒮.values ε) (cylinderData V G).forms 𝒮.path
        (classBorder b) := by simpa using 𝒮.isCompactBorder_biUnion hb {ε}
  have h0 := SliceDatum.areLineSigns_of_multiplies (by norm_num) (hς.isInvertible hε)
    (σ := fun s t => ς s t ε) (fun s t => (hς.orientsMoving s t).elim fun _ h => h.orients ⟨ε, hε⟩)
    (hς.multiplies hε)
  have h2 := AreLineSigns.eventually_hasSign_append
    (Ψ := N.frame.cylinderEnd (-1) (by norm_num)) (F := N.bundle.imaginaryPairs) h0 rfl
    (𝒮.areWeightedPaths ε) (x := .inl j) (x' := .inl i) (y := .inl k)
    (congrArg (· - _) hj.symm) (congrArg (· - _) hi.symm) (congrArg (· - _) hk.symm)
    (h1 hb) (h1 hf) hb' hf'
  filter_upwards [(tendsto_id.const_mul_atTop two_pos).eventually h2] with T h3
  have h4 := h3 T
  have e1 : T - 2 * T = -T := by ring
  have e2 : 2 * T - T = T := by ring
  simp only [id, e1, e2] at h4
  rw [pairLine_eq]
  exact h4

end WeightedSpaces

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {a : EReal → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- A path with limits which is moved in time. -/
theorem QuaternionBundle.IsEndedPath.comp_add (ha : F.IsEndedPath a) (c : ℝ) :
    F.IsEndedPath fun p => a (p + c) where
  isConnectionPath := ha.isConnectionPath.comp_add c
  isConnection p := ha.isConnection (p + c)
  tendstoUniformly p u hu := ((EReal.continuousAt_add (p := (p, c)) (.inr (EReal.coe_ne_bot c))
    (.inr (EReal.coe_ne_top c))).comp (f := fun p : EReal => (p, (c : EReal)))
      (continuous_id.prodMk continuous_const).continuousAt).eventually
        (ha.tendstoUniformly (p + c) u hu)

end Paths

end FurtherProofs.Orbifold

namespace SingularInstanton.AuxData

open FurtherProofs.Orbifold
open FurtherProofs.InstantonKnot (diagonal)

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)} {R : Gram}
  {r : N.Slice → ℍ[ℝ]} {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric}
  {α β γ : Form} {A B : ℝ → Form} {b c : EReal → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- A path of singular connections which is moved in time. -/
theorem IsPathOver.comp_add (hA : a.IsPathOver N R r A b) (T : ℝ) :
    a.IsPathOver N R r (fun t => A (t + T)) fun p => b (p + T) :=
  ⟨fun t => hA.mem (t + T), hA.isEndedPath.comp_add T, fun t => hA.toForm_eq (t + T)⟩

/-- Framings which are moved in time. -/
private theorem isTestBorder_transport {f : Border PairPath PairPath}
    (hf : (cylinderData Γ.complement a.metric).IsTestBorder f) (T : ℝ) :
    (cylinderData Γ.complement a.metric).IsTestBorder (f.transport (shift T) (shift (-T))) :=
  eventually_pure.1 (hf.eventually_transport (l := pure ()) (τ := fun _ => T) (fun _ => rfl)
    fun _ => .of_forall fun _ _ _ => rfl)

namespace IsReadOver

variable [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] (h : a.IsReadOver J N R r v 𝒮)
include h

/-- A constant path. -/
theorem isPathOver_const (hβ : β ∈ configurationSpace Γ.complement a.metric M) :
    a.IsPathOver N R r (fun _ => β) fun _ => toForm Γ.complement R r N.bundle (β - M) where
  mem _ := hβ
  isEndedPath := ⟨(h.isSphere.isConnection_toForm hβ).path, fun _ =>
    h.isSphere.isConnection_toForm hβ, fun _ _ hu => .of_forall fun _ _ => refl_mem_uniformity hu⟩
  toForm_eq _ := rfl

/-- **The joined path** follows a path to `β` and then one from `β`. -/
theorem isPathOver_joined (hA : a.IsPathOver N R r A b) (hB : a.IsPathOver N R r B c)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M) (T : ℝ) :
    a.IsPathOver N R r (fun t => A (t + T) + B (t - T) - β) fun p =>
      b (p + T) + c (p + (-T : ℝ)) - toForm Γ.complement R r N.bundle (β - M) := by
  have h1 := h.isPathOver_segment (h.isPathOver_const hβ)
    (h.isPathOver_segment (hA.comp_add T) (hB.comp_add (-T)) (1 / 2)) 2
  have e1 : (fun t => (1 - 2 : ℝ) • β + (2 : ℝ) • ((1 - 1 / 2 : ℝ) • A (t + T) +
      (1 / 2 : ℝ) • B (t + -T))) = fun t => A (t + T) + B (t - T) - β := by
    funext t
    rw [sub_eq_add_neg t]
    module
  rw [e1] at h1
  convert h1 using 2
  module

/-- The terms along the joined paths. -/
private theorem exists_joinedTerms (hA : a.IsPathOver N R r A b) (hB : a.IsPathOver N R r B c)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M)
    (hb : b ⊤ = toForm Γ.complement R r N.bundle (β - M))
    (hc : c ⊥ = toForm Γ.complement R r N.bundle (β - M)) : ∃ K : C(EReal × EReal, N.ZeroTerm),
      K (⊥, ⊥) = N.term.limitTerm (hA.isEndedPath.isConnection ⊥) ∧
      K (⊤, ⊥) = N.term.limitTerm (h.isSphere.isConnection_toForm hβ) ∧
      K (⊤, ⊤) = N.term.limitTerm (hB.isEndedPath.isConnection ⊤) ∧
      diagonal K ⊤ 0 = finiteTimes (N.term.pathTerm hB.isEndedPath) ∧
      diagonal K 0 ⊥ = finiteTimes (N.term.pathTerm hA.isEndedPath) ∧ ∀ T : ℝ,
        diagonal K T (-T : ℝ) =
          finiteTimes (N.term.pathTerm (h.isPathOver_joined hA hB hβ T).isEndedPath) := by
  have h0 := h.isSphere.isConnection_toForm hβ
  have hb' (z : EReal × EReal) : TendstoUniformly (fun z : EReal × EReal => b z.1) (b z.1) (𝓝 z) :=
    fun u hu => (continuous_fst.tendsto z).eventually (hA.isEndedPath.tendstoUniformly z.1 u hu)
  have hc' (z : EReal × EReal) : TendstoUniformly (fun z : EReal × EReal => c z.2) (c z.2) (𝓝 z) :=
    fun u hu => (continuous_snd.tendsto z).eventually (hB.isEndedPath.tendstoUniformly z.2 u hu)
  have h1 (z : EReal × EReal) : TendstoUniformly (fun _ : EReal × EReal =>
      toForm Γ.complement R r N.bundle (β - M)) (toForm Γ.complement R r N.bundle (β - M)) (𝓝 z) :=
    fun u hu => .of_forall fun _ _ => refl_mem_uniformity hu
  refine ⟨⟨fun z => N.term.limitTerm (((hA.isEndedPath.isConnection z.1).add
    (hB.isEndedPath.isConnection z.2)).sub h0),
      N.term.continuous_limitTerm _ fun z => ((hb' z).add (hc' z)).sub (h1 z)⟩,
    N.term.limitTerm_congr _ _ ?_, N.term.limitTerm_congr _ _ ?_, N.term.limitTerm_congr _ _ ?_,
    BoundedContinuousFunction.ext fun t => N.term.limitTerm_congr _ _ ?_,
    BoundedContinuousFunction.ext fun t => N.term.limitTerm_congr _ _ ?_, fun T => rfl⟩
  all_goals simp [hb, hc]

variable (hα : α ∈ configurationSpace Γ.complement a.metric M)
  (hβ : β ∈ configurationSpace Γ.complement a.metric M)
  (hγ : γ ∈ configurationSpace Γ.complement a.metric M) {ι : Type*} {x : ι → N.ZeroTerm} {ε₀ : ℝ}
  {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns} {i j k : ι}

include hα hβ hγ

/-- The sign of joined framings. -/
private theorem hasLateSign_joined (hς : SliceDatum.AreLimitSigns v x ε₀ ς)
    (hi : N.term.limitTerm (h.isSphere.isConnection_toForm hα) = x i)
    (hj : N.term.limitTerm (h.isSphere.isConnection_toForm hβ) = x j)
    (hk : N.term.limitTerm (h.isSphere.isConnection_toForm hγ) = x k) (A : a.paths α β)
    (B : a.paths β γ) {f g : Border PairPath PairPath} {s s' : ℤ}
    (hf : (cylinderData Γ.complement a.metric).IsTestBorder f)
    (hg : (cylinderData Γ.complement a.metric).IsTestBorder g)
    (hs : 𝒮.HasSign (h.pathTerm hβ hγ B) (ς (.inl k) (.inl j)) f s)
    (hs' : 𝒮.HasSign (h.pathTerm hα hβ A) (ς (.inl j) (.inl i)) g s') :
    𝒮.HasLateSign (fun T => finiteTimes (N.term.pathTerm
      (h.isPathOver_joined (h.isPathOver hα hβ A) (h.isPathOver hβ hγ B) hβ T).isEndedPath))
      (ς (.inl k) (.inl i))
      (fun T => (f.transport (shift T) (shift (-T))).append (g.transport (shift (-T)) (shift T)))
      (f.productSign g * (s * s')) := by
  obtain ⟨K, k₁, k₂, k₃, k₄, k₅, k₆⟩ := h.exists_joinedTerms (h.isPathOver hα hβ A)
    (h.isPathOver hβ hγ B) hβ rfl rfl
  simp only [← k₆]
  rw [pathTerm, ← k₄] at hs
  rw [pathTerm, ← k₅] at hs'
  exact WeightedSpaces.hasLateSign_append hς (k₁.trans hi) (k₂.trans hj) (k₃.trans hk) hf hg hs hs'

/-- **The product of orientations of paths** has the product of their signs. -/
theorem isProduct_iff (hς : SliceDatum.AreLimitSigns v x ε₀ ς)
    (hi : N.term.limitTerm (h.isSphere.isConnection_toForm hα) = x i)
    (hj : N.term.limitTerm (h.isSphere.isConnection_toForm hβ) = x j)
    (hk : N.term.limitTerm (h.isSphere.isConnection_toForm hγ) = x k)
    {κ₁ : a.PathOrientation α β} {κ₂ : a.PathOrientation β γ} {κ : a.PathOrientation α γ}
    {s₁ s₂ s σ : ℤ} (hs₁ : IsUnit s₁) (hs₂ : IsUnit s₂) (hs : IsUnit s)
    (h₁ : ∀ A, κ₁.orientation A = (cylinderData Γ.complement a.metric).signClass
      (linearizedOperator Γ.complement a.metric a.perturbation A)
        (𝒮.HasSign (h.pathTerm hα hβ A) (ς (.inl j) (.inl i))) s₁)
    (h₂ : ∀ A, κ₂.orientation A = (cylinderData Γ.complement a.metric).signClass
      (linearizedOperator Γ.complement a.metric a.perturbation A)
        (𝒮.HasSign (h.pathTerm hβ hγ A) (ς (.inl k) (.inl j))) s₂)
    (h₃ : ∀ A, κ.orientation A = (cylinderData Γ.complement a.metric).signClass
      (linearizedOperator Γ.complement a.metric a.perturbation A)
        (𝒮.HasSign (h.pathTerm hα hγ A) (ς (.inl k) (.inl i))) s) :
    κ₂.IsProduct κ₁ κ σ ↔ σ = s₂ * s₁ * s := by
  have hσ₁ := hς.areSmallSigns (.inl i) (.inl j)
  have hσ₂ := hς.areSmallSigns (.inl j) (.inl k)
  have hσ := hς.areSmallSigns (.inl i) (.inl k)
  simp only [Sum.elim_inl, ← hi, ← hj, ← hk] at hσ₁ hσ₂ hσ
  have key (A B C) (b₁) (hb₁ : b₁ ∈ κ₁.orientation A) (b₂) (hb₂ : b₂ ∈ κ₂.orientation B) (b)
      (hb : b ∈ κ.orientation C) : (cylinderData Γ.complement a.metric).IsTransportSign
      (fun T r => linearizedOperator Γ.complement a.metric a.perturbation fun t =>
        (1 - r) • (A.1 (t + T) + B.1 (t - T) - β) + r • C.1 t)
      (fun T => (b₂.transport (shift T) (shift (-T))).append
        (b₁.transport (shift (-T)) (shift T)))
      (fun _ => b) (b₂.productSign b₁ * σ) ↔ σ = s₂ * s₁ * s := by
    rw [h₁] at hb₁
    rw [h₂] at hb₂
    rw [h₃] at hb
    have h0 : b₂.productSign b₁ * σ = b₂.productSign b₁ * (s₂ * s₁) * s ↔ σ = s₂ * s₁ * s := by
      rw [mul_assoc (b₂.productSign b₁)]
      exact mul_right_inj' (pow_ne_zero _ (by norm_num))
    refine (h.isTransportSign_segment_iff (h.isSphere.isConnection_toForm hα)
      (h.isSphere.isConnection_toForm hγ) hσ
      (fun T => h.isPathOver_joined (h.isPathOver hα hβ A) (h.isPathOver hβ hγ B) hβ T)
      (fun _ => h.isPathOver hα hγ C) (fun T => ?_) (fun T => ?_)
      (fun T => SobolevData.append_mem_testForms (isTestBorder_transport hb₂.1.1 T).2 ?_)
      (fun _ => hb.1.1.2) (h.hasLateSign_joined hα hβ hγ hς hi hj hk A B hb₂.1.1 hb₁.1.1 hb₂.2
        hb₁.2) hb.2.hasLateSign).trans h0
    · simp [extendedPath]
    · simp [extendedPath]
    · have h1 := isTestBorder_transport hb₁.1.1 (-T)
      rw [neg_neg] at h1
      exact h1.2
  refine ⟨fun h4 => ?_, fun e A B C b₁ m₁ b₂ m₂ b m => (key A B C b₁ m₁ b₂ m₂ b m).2 e⟩
  let A : a.paths α β := ⟨_, a.endPath_mem_paths hα hβ⟩
  let B : a.paths β γ := ⟨_, a.endPath_mem_paths hβ hγ⟩
  let C : a.paths α γ := ⟨_, a.endPath_mem_paths hα hγ⟩
  obtain ⟨b₁, m₁⟩ := (h.areSigns hα hβ hσ₁ A).exists_isFraming hs₁
  obtain ⟨b₂, m₂⟩ := (h.areSigns hβ hγ hσ₂ B).exists_isFraming hs₂
  obtain ⟨b, m⟩ := (h.areSigns hα hγ hσ C).exists_isFraming hs
  replace m₁ : b₁ ∈ κ₁.orientation A := h₁ A ▸ m₁
  replace m₂ : b₂ ∈ κ₂.orientation B := h₂ B ▸ m₂
  replace m : b ∈ κ.orientation C := h₃ C ▸ m
  exact (key A B C b₁ m₁ b₂ m₂ b m).1 (h4 A B C b₁ m₁ b₂ m₂ b m)

end IsReadOver

end SingularInstanton.AuxData
