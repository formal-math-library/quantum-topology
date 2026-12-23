/-
The sign of a constant path of singular connections over the cylinder.
-/
import Canon.Lemmas.InstantonFloer.EmptyComplement
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations
import Canon.Lemmas.FurtherNotions.InstantonSigns.SphereDatum
import Canon.Lemmas.FurtherNotions.SingularFamilies.ConstantPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallShifts
import Canon.Lemmas.FurtherProofs.SingularForms.UnitField
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.Spaces
import Canon.Lemmas.FurtherProofs.SingularSigns.TransitionLines
import Canon.Lemmas.FurtherProofs.SingularSigns.TransportedSigns

/-!
# The sign of a constant path

Over the product cobordism of a link with an arc in the three-sphere a singular connection of the
three-sphere is a constant path.  For small weights its linearised operator is a bijection.  So it
has the orientation of the border without unknowns and equations.  With it the constant path carries
each orientation of the connection to itself.

## Main results

* `SingularInstanton.IsTame.isFraming_cobordismOperator`: the framing without unknowns and
  equations.
* `SingularInstanton.IsTame.hasTransportSign_product_iff`: **the product formula**.
* `SingularInstanton.IsTame.hasTransportSign_const_iff`: **the sign of a constant path**.
-/

open scoped Manifold Quaternion BoundedContinuousFunction RealInnerProductSpace Topology
open Set Filter SingularInstanton
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (diagonal switchTime complexSigns)

set_option maxSynthPendingDepth 3

/-- The switch is continuous. -/
private theorem continuous_switchTime : Continuous switchTime := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  induction p using EReal.rec with
  | bot =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_nhds (EReal.bot_lt_coe (-1))] with p hp
    induction p using EReal.rec with
    | bot => rfl
    | coe t => exact (Real.smoothTransition.one_of_one_le (by
        have := EReal.coe_lt_coe_iff.1 hp
        linarith)).symm
    | top => exact absurd hp (by simp)
  | coe t =>
    rw [ContinuousAt, EReal.nhds_coe, tendsto_map'_iff]
    exact (Real.smoothTransition.continuous.comp continuous_neg).tendsto t
  | top =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_nhds (EReal.coe_lt_top 0)] with p hp
    induction p using EReal.rec with
    | bot => exact absurd hp (by simp)
    | coe t => exact (Real.smoothTransition.zero_of_nonpos (by
        have := EReal.coe_lt_coe_iff.1 hp
        linarith)).symm
    | top => rfl

section Borders

variable {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {R : Realisation U0 T0 Q0 W E} {D : U → T} {L : W →L[ℝ] E} {e : Border U T}

/-- A border without unknowns and equations is a framing of an isomorphism. -/
private theorem isFraming_of_isInvertible (hD : R.Realises D L) (hL : L.IsInvertible)
    (he : e.m = 0 ∧ e.n = 0) : e.IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, ψ, Q, M⟩ := e
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := he
  have hS : R.IsExtension L ⟨0, 0, ψ, Q, M⟩ (L.prodMap (.id ℝ (Fin 0 → ℝ))) :=
    ⟨fun j => j.elim0, fun x y => by simp, fun u y => Subsingleton.elim _ _⟩
  exact hS.isFraming (hL.prodMap ⟨.refl ℝ _, rfl⟩) hD fun i => i.elim0

end Borders

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ β : Form} {f : Form → ℝ}
  {w : Fin 3 → ℍ[ℝ] → ℝ} {r : N.Slice → ℍ[ℝ]} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G}
  {κ : N.ZeroTerm} {D : PairPath → PairPath} {e k : Border PairPath PairPath}

/-- Multiples of the identity are complex linear. -/
private theorem line_sub_comp
    (h : N.line (.const ℝ κ) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ κ)) (ε : ℝ) :
    N.line (.const ℝ (κ - ε • .id ℝ _)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (κ - ε • .id ℝ _)) := by
  rw [SliceDatum.UnitForm.line_comp_jetStructure_iff] at h ⊢
  rw [← h]
  ext x
  simp

/-- Operators whose two limits are a complex linear one are almost complex linear. -/
private theorem isAlmostComplex_of_mem_lines
    (h : N.line (.const ℝ κ) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ κ))
    (hi : (N.line (.const ℝ κ)).IsInvertible) :
    ∀ K ∈ N.lines (-1) κ κ, PropertyP.IsAlmostComplex v.jetStructure v.lpStructure K := by
  let b : SliceDatum.ComplexTerm v := ⟨κ, hi, h⟩
  exact fun K hK => SliceDatum.isAlmostComplex_of_mem_lines (by norm_num : (-1 : ℝ) * -1 = 1)
    (β := b) (β' := b) hK

/-- The complex orientation gives signs for small weights. -/
private theorem areSmallSigns_complexSigns (hκ : ∀ x y, ⟪κ x, y⟫ = ⟪x, κ y⟫)
    (h : N.line (.const ℝ κ) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ κ)) :
    N.AreSmallSigns κ κ fun _ => complexSigns v.jetStructure v.lpStructure := by
  obtain ⟨σ, hσ⟩ := SliceDatum.exists_areSmallSigns hκ hκ
  obtain ⟨ε₁, hε₁, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hσ.eventually_isInvertible
  obtain ⟨ε₂, hε₂, h2⟩ := hσ.exists_orientsMoving
  obtain ⟨D, hD⟩ := exists_orientsMoving_mono
    (𝒟 := fun ε => N.lines (-1) (κ - ε • .id ℝ _) (κ - ε • .id ℝ _))
    (Ioc_subset_Ioc_right (min_le_right ε₁ ε₂)) h2
  exact ⟨hσ.eventually_isInvertible, min ε₁ ε₂, lt_min hε₁ hε₂, D,
    hD.toIsMoving.orientsMoving_complexSigns v.jetStructure_comp_self
      (ContinuousLinearMap.ext v.valueTerm_valueTerm) fun ε K hK =>
        isAlmostComplex_of_mem_lines (line_sub_comp h ε)
          (h1 ⟨ε.2.1, ε.2.2.trans (min_le_left _ _)⟩).1 K hK⟩

/-- A border without unknowns and equations is a framing of a constant operator. -/
theorem WeightedSpaces.IsLine.isFraming_of_level_zero (hD : 𝒮.IsLine D (.const ℝ κ))
    (he : e.m = 0 ∧ e.n = 0) : (cylinderData V G).IsFraming D e := by
  refine ⟨⟨fun j => absurd j.2 (by omega), fun i => absurd i.2 (by omega)⟩, ?_⟩
  filter_upwards [SliceDatum.eventually_isInvertible_line_sub_smul κ] with ε hi
  rw [hD.domain_eq, ← 𝒮.coe_values]
  exact isFraming_of_isInvertible (hD.realises ε) (SliceDatum.isInvertible_pairLine hi) he

/-- It is a complex framing, for any complex structures. -/
theorem WeightedSpaces.IsLine.isComplexFraming_of_level_zero (hD : 𝒮.IsLine D (.const ℝ κ))
    (he : e.m = 0 ∧ e.n = 0) (J J' : PairPath → PairPath) :
    (cylinderData V G).IsComplexFraming D J J' e :=
  have h := hD.isFraming_of_level_zero he
  ⟨h.1, h.2.mono fun _ h => ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0,
    Border.eq_of_level_zero he ⟨rfl, rfl⟩, fun _ _ i => i.elim0, h⟩⟩

/-- Complex framings of a constant operator have the sign one. -/
private theorem hasRelSign_of_isComplexFraming (h𝒮 : 𝒮.IsReadBy R r)
    (h : IsSphere V G A₀ R N.bundle r) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    (hκ : ∀ x y, ⟪κ x, y⟫ = ⟪x, κ y⟫)
    (hc : N.line (.const ℝ κ) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ κ))
    (hD : 𝒮.IsLine D (.const ℝ κ)) (he : e.m = 0 ∧ e.n = 0)
    (hk : (cylinderData V G).IsComplexFraming D (fun u t => complexStructure G w (u t))
      (fun u t => complexStructure G w (u t)) k) : (cylinderData V G).HasRelSign D e k 1 := by
  have hσ := areSmallSigns_complexSigns hκ hc
  have h0 : Tendsto (BoundedContinuousFunction.const ℝ κ) atBot (𝓝 κ) := tendsto_const_nhds
  have h1 : Tendsto (BoundedContinuousFunction.const ℝ κ) atTop (𝓝 κ) := tendsto_const_nhds
  have he' := hD.isComplexFraming_of_level_zero he (fun u t => complexStructure G w (u t))
    fun u t => complexStructure G w (u t)
  have h2 {b} (hb : (cylinderData V G).IsComplexFraming D (fun u t => complexStructure G w (u t))
      (fun u t => complexStructure G w (u t)) b) :=
    hD.hasSign_of_isComplexFraming h𝒮 h hv hc hσ h0 h1
      (.of_forall fun ε p q S _ _ => (one_mul _).symm) hb
  exact hD.hasRelSign hσ h0 h1 he'.1 hk.1 (h2 he') (h2 hk)

/-- The terms which are switched from the complex linear part to the whole term. -/
private def switchedTerm (v : N.UnitForm) (κ : N.ZeroTerm) : C(EReal, N.ZeroTerm) where
  toFun p := (1 - switchTime p) • κ + switchTime p • v.complexPart κ
  continuous_toFun := by
    have := continuous_switchTime
    fun_prop

private theorem switchedTerm_top (κ : N.ZeroTerm) : switchedTerm v κ ⊤ = κ := by
  change (1 - (0 : ℝ)) • κ + (0 : ℝ) • v.complexPart κ = κ
  simp

private theorem switchedTerm_bot (κ : N.ZeroTerm) : switchedTerm v κ ⊥ = v.complexPart κ := by
  change (1 - (1 : ℝ)) • κ + (1 : ℝ) • v.complexPart κ = v.complexPart κ
  simp

private theorem diagonal_bot (κ : N.ZeroTerm) :
    diagonal ((switchedTerm v κ).comp ⟨Prod.fst, continuous_fst⟩) ⊥ 0 =
      .const ℝ (v.complexPart κ) :=
  BoundedContinuousFunction.ext fun t =>
    (congrArg (switchedTerm v κ) (EReal.add_bot (t : EReal))).trans (switchedTerm_bot κ)

private theorem diagonal_top (κ : N.ZeroTerm) :
    diagonal ((switchedTerm v κ).comp ⟨Prod.fst, continuous_fst⟩) ⊤ 0 = .const ℝ κ :=
  BoundedContinuousFunction.ext fun t =>
    (congrArg (switchedTerm v κ) (EReal.coe_add_top t)).trans (switchedTerm_top κ)

/-- The operators over the orbifold are linear on the sections. -/
private theorem isLinear {c : ℝ →ᵇ N.ZeroTerm} (hD : 𝒮.IsLine D c) :
    (cylinderData V G).IsLinear D :=
  .of_forall fun ε => ⟨⟨_, (hD.domain_eq ε).symm, (hD.realises ε).isLinearMap⟩, _, 𝒮.coe_values ε⟩

/-- The transported sign for operators which are switched at another time. -/
private theorem isTransportSign_switched_iff (h𝒮 : 𝒮.IsReadBy R r)
    (h : IsSphere V G A₀ R N.bundle r) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    (hκ : ∀ x y, ⟪κ x, y⟫ = ⟪x, κ y⟫) {D : EReal → PairPath → PairPath}
    (hD : ∀ p, 𝒮.IsLine (D p)
      (diagonal ((switchedTerm v κ).comp ⟨Prod.fst, continuous_fst⟩) p 0))
    {b o o' : Border PairPath PairPath} {ρ s : ℤ} (he : e.m = 0 ∧ e.n = 0)
    (hb : (cylinderData V G).IsFraming (D ⊤) b)
    (hk : (cylinderData V G).IsComplexFraming (D ⊥) (fun u t => complexStructure G w (u t))
      (fun u t => complexStructure G w (u t)) k)
    (ho : (cylinderData V G).IsFraming (D 0) o) (ho' : (cylinderData V G).IsFraming (D 0) o')
    (hρ : (cylinderData V G).HasRelSign (D ⊤) e b ρ)
    (hs : (cylinderData V G).HasRelSign (D 0) o o' s) :
    IsUnit (b.productSign o * (ρ * s)) ∧ ∀ σ,
      (cylinderData V G).IsTransportSign (fun T r => D (T * (1 - 2 * r) : ℝ))
        (fun T => b.append (o.transport (shift (-T)) (shift T)))
        (fun T => k.append (o'.transport (shift T) (shift (-T)))) σ ↔
          σ = b.productSign o * (ρ * s) := by
  have hκ' := v.inner_complexPart hκ
  have h₀ : ∀ x y, ⟪switchedTerm v κ ⊥ x, y⟫ = ⟪x, switchedTerm v κ ⊥ y⟫ := by
    rw [switchedTerm_bot]
    exact hκ'
  have h₁ : ∀ x y, ⟪switchedTerm v κ ⊤ x, y⟫ = ⟪x, switchedTerm v κ ⊤ y⟫ := by
    rw [switchedTerm_top]
    exact hκ
  have h1 := hasRelSign_of_isComplexFraming h𝒮 h hv hκ'
    (v.line_comp_jetStructure_iff.2 (v.product_comp_complexPart κ)) (diagonal_bot κ ▸ hD ⊥) he hk
  have h2 : (cylinderData V G).IsFraming (D ⊥) k :=
    ⟨hk.1, hk.2.mono fun _ ⟨_, _, _, _, _, _, _, h⟩ => h⟩
  have h3 : Even k.m ∧ Even k.n := by
    obtain ⟨_, m, n, _, _, _, h, -⟩ := hk.2.exists
    exact ⟨(congrArg Border.m h : k.m = m * 2) ▸ even_two.mul_left m,
      (congrArg Border.n h : k.n = n * 2) ▸ even_two.mul_left n⟩
  have h4 := (isUnit_neg_one (α := ℤ)).pow (b.m * (o.m + o.n))
  refine ⟨h4.mul ((hρ.isUnit (isLinear (hD ⊤))
    (WeightedSpaces.IsLine.isFraming_of_level_zero (diagonal_top κ ▸ hD ⊤) he) hb).mul
      (hs.isUnit (isLinear (hD 0)) ho ho')), fun σ => ?_⟩
  rw [WeightedSpaces.isTransportSign_switch_iff h₀ h₁ hD he hb h2 ho ho' hρ h1 hs h3.1 h3.2,
    mul_one]
  rfl

section Path

variable [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] (h𝒮 : 𝒮.IsReadBy R r)
  (h : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term)
  (hw : ∀ a, SmoothOn (w a) V) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
  (hβ : β ∈ configurationSpace V G A₀)

include h𝒮 hf hw hv in
/-- The operators of a constant path which are switched at another time. -/
private theorem isLine_switched (p : EReal) :
    𝒮.IsLine (transitionOperator V G f w (fun _ => β) fun t => switchTime (t + p))
      (diagonal ((switchedTerm v (N.term.limitTerm (h.isConnection_toForm hβ))).comp
        ⟨Prod.fst, continuous_fst⟩) p 0) := by
  let θ : C(EReal, ℝ) := ⟨_, continuous_switchTime⟩
  exact h𝒮.isLine_transitionOperator h hf hw hv (fun _ => hβ) (h.isConnection_toForm hβ).path
    (diagonal (θ.comp ⟨Prod.fst, continuous_fst⟩) p 0).continuous fun _ => rfl

private theorem switchTime_add : (fun t : ℝ => switchTime (t + ⊤)) = (fun _ => 0) ∧
    (fun t : ℝ => switchTime (t + ⊥)) = fun _ => 1 :=
  ⟨funext fun t => congrArg switchTime (EReal.coe_add_top t),
    funext fun t => congrArg switchTime (EReal.add_bot (t : EReal))⟩

include h𝒮 h hf hw hv hβ

/-- The linearised operator of a constant path is invertible for small weights. -/
private theorem isFraming_transitionOperator (he : e.m = 0 ∧ e.n = 0) :
    let D := transitionOperator V G f w (fun _ => β) fun _ => 0
    (cylinderData V G).IsFraming D e ∧ (cylinderData V G).HasRelSign D e e 1 := by
  have hD := isLine_switched h𝒮 h hf hw hv hβ ⊤
  rw [diagonal_top, switchTime_add.1] at hD
  have h1 := hD.isFraming_of_level_zero he
  exact ⟨h1, SobolevData.hasRelSign_self (isLinear hD) h1⟩

/-- Its complex linear part has complex framings. -/
private theorem exists_isComplexFraming_transitionOperator : ∃ k,
    (cylinderData V G).IsComplexFraming (transitionOperator V G f w (fun _ => β) fun _ => 1)
      (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) k := by
  have hD := isLine_switched h𝒮 h hf hw hv hβ ⊥
  have hc := v.line_comp_jetStructure_iff.2
    (v.product_comp_complexPart (N.term.limitTerm (h.isConnection_toForm hβ)))
  rw [diagonal_bot, switchTime_add.2] at hD
  exact hD.exists_isComplexFraming h𝒮 h hw hv hc (areSmallSigns_complexSigns
    (v.inner_complexPart (N.term.inner_limitTerm _)) hc) tendsto_const_nhds tendsto_const_nhds

/-- The transported sign for a constant path. -/
private theorem isTransportSign_transitionOperator_iff {b o o' : Border PairPath PairPath} {ρ s : ℤ}
    (he : e.m = 0 ∧ e.n = 0)
    (hb : (cylinderData V G).IsFraming (transitionOperator V G f w (fun _ => β) fun _ => 0) b)
    (hk : (cylinderData V G).IsComplexFraming (transitionOperator V G f w (fun _ => β) fun _ => 1)
      (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) k)
    (ho : (cylinderData V G).IsFraming (endOperator V G f w β) o)
    (ho' : (cylinderData V G).IsFraming (endOperator V G f w β) o')
    (hρ : (cylinderData V G).HasRelSign (transitionOperator V G f w (fun _ => β) fun _ => 0) e b ρ)
    (hs : (cylinderData V G).HasRelSign (endOperator V G f w β) o o' s) :
    IsUnit (b.productSign o * (ρ * s)) ∧ ∀ σ, (cylinderData V G).IsTransportSign
      (fun T r => transitionOperator V G f w (fun _ => β) (gluingCutoff T r))
      (fun T => b.append (o.transport (shift (-T)) (shift T)))
      (fun T => k.append (o'.transport (shift T) (shift (-T)))) σ ↔
        σ = b.productSign o * (ρ * s) := by
  let θ (p : EReal) (t : ℝ) := switchTime (t + p)
  have e₀ : θ 0 = fun t => Real.smoothTransition (-t) :=
    funext fun t => congrArg switchTime (add_zero (t : EReal))
  have hT (T r : ℝ) : θ (T * (1 - 2 * r) : ℝ) = gluingCutoff T r := funext fun t => by
    have h1 : (t : EReal) + (T * (1 - 2 * r) : ℝ) = ((t + T - 2 * r * T : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      exact congrArg _ (by ring)
    exact congrArg switchTime h1
  rw [← switchTime_add.1] at hb hρ
  rw [← switchTime_add.2] at hk
  rw [endOperator, ← e₀] at ho ho' hs
  simp only [← hT]
  exact isTransportSign_switched_iff h𝒮 h hv (N.term.inner_limitTerm _)
    (isLine_switched h𝒮 h hf hw hv hβ) he hb hk ho ho' hρ hs

end Path

end FurtherProofs.Orbifold

namespace SingularInstanton

open FarTopology.InstantonClosed.Cylinder MeasureTheory FurtherProofs.Orbifold

section Complex

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {b : Border U T}
  {D : U → T} {J J' : U → U} {K K' : T → T} {U₀ : Set U} {T₀ : Set T} {Q₀ : Set (U → ℝ)}

/-- Complex framings depend on the complex structures on the unknowns and on the values. -/
private theorem isComplexFraming_congr (hb : b.IsComplexFraming D J K U₀ T₀ Q₀)
    (hJ : ∀ u ∈ U₀, J u = J' u) (hK : ∀ w ∈ T₀, K w = K' w) :
    b.IsComplexFraming D J' K' U₀ T₀ Q₀ := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hf⟩ := hb
  have h1 (d : Fin k) : ψ d ∈ T₀ := by
    have h2 := hf.1 (finProdFinEquiv (d, 0))
    simpa [Border.ofComplex, Border.ψ, divNat_finProdFinEquiv] using! h2
  refine ⟨k, l, ψ, Q, M, ?_, fun u hu i => hJ u hu ▸ hQ u hu i, hf⟩
  refine congrArg (fun φ => (⟨k * 2, l * 2, φ, _, _⟩ : Border U T)) (funext fun j => ?_)
  split_ifs
  exacts [rfl, hK _ (h1 _)]

end Complex

/-- Operators that agree on the smooth sections with compact support transport framings alike. -/
private theorem isTransportSign_iff {S S' : SobolevData} (h : S.IsEquivalent S')
    {D D' : ℝ → ℝ → PairPath → PairPath} (hD : ∀ T r, ∀ u ∈ S.testSections, D T r u = D' T r u)
    (h0 : ∀ T r, ∀ u ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 →
      valueAt (D T r u) p = 0) (b b' : ℝ → Border PairPath PairPath) (s : ℤ) :
    S.IsTransportSign D b b' s ↔ S'.IsTransportSign D' b b' s := by
  simp only [SobolevData.IsTransportSign, fun T r => h.extend_eq (hD T r) (h0 T r),
    fun T r => h.domain_eq (hD T r) (h0 T r), h.values_eq, h.forms_eq]

variable {V : Set ℍ[ℝ]} {G : Gram} {w : Fin 3 → ℍ[ℝ] → ℝ} {J M : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}

/-- The complex structures of a vector field and of an almost complex structure on sections. -/
private theorem mapClass_applyMatrix (hJ : ∀ u : Pair, restrict V (applyMatrix
      (fun x => -(J x).transpose) u) = restrict V (complexStructure G w u))
    (hM : ∀ x ∈ V, M x = -(J x).transpose) {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ} {u : SectionClass}
    (hu : u ∈ (cylinderData V G).squareIntegrable N ε) :
    mapClass (fun u t => applyMatrix M (u t)) u =
      mapClass (fun u t => complexStructure G w (u t)) u := by
  refine toClass_congr ?_
  filter_upwards [hu.1] with p hp
  by_cases hx : toQuaternion p.2 ∈ V
  · have h1 := hJ (ofClass u p.1)
    refine Prod.ext ?_ (funext fun a => ?_)
    · have h2 := congrFun (congrArg Prod.fst h1) (toQuaternion p.2)
      simpa [restrict, hx, applyMatrix, valueAt, hM _ hx] using h2
    · have h2 := congrFun (congrFun (congrArg Prod.snd h1) a) (toQuaternion p.2)
      simpa [restrict, hx, applyMatrix, valueAt, hM _ hx] using h2
  · have h1 : valueAt (ofClass u) p = 0 := (valueAt_ofClass u p).trans (hp.2.2 hx)
    have h2 : (ofClass u p.1).1 (toQuaternion p.2) = 0 := congrArg Prod.fst h1
    have h3 (a) : (ofClass u p.1).2 a (toQuaternion p.2) = 0 := congrFun (congrArg Prod.snd h1) a
    refine Prod.ext ?_ (funext fun a => ?_) <;>
      simp [valueAt, applyMatrix, complexStructure, starTwo, h2, h3]

/-- Complex framings over the cylinder with a product metric, for an almost complex structure which
is that of a vector field. -/
private theorem isComplexFraming_iff (hG : ∀ x ∈ V, (G x).PosDef) (hJ : ∀ u : Pair, restrict V
      (applyMatrix (fun x => -(J x).transpose) u) = restrict V (complexStructure G w u))
    {D D' : PairPath → PairPath} (hD : ∀ u ∈ (cylinderData V G).testSections, D u = D' u)
    (h0 : ∀ u p, toQuaternion p.2 ∉ V → valueAt (D u) p = 0) (k : Border PairPath PairPath) :
    (cobordismSpaces (fun _ => V) fun _ x => productGram (G x)).IsComplexFraming D
        (oneFormStructure fun _ => J) (valueStructure (fun _ x => productGram (G x)) fun _ => J) k ↔
      (cylinderData V G).IsComplexFraming D' (fun u t => complexStructure G w (u t))
        (fun u t => complexStructure G w (u t)) k := by
  have h := EndFraming.isEquivalent_cobordismSpaces hG (G := fun x => productGram (G x))
    fun _ _ => rfl
  have h1 {u : SectionClass} {ε : ℝ} (hu : u ∈ (cylinderData V G).domain D' ε) :
      mapClass (oneFormStructure fun _ => J) u =
        mapClass (fun u t => complexStructure G w (u t)) u :=
    hu.elim fun _ hu => mapClass_applyMatrix hJ (fun _ _ => rfl) hu.1
  have h2 {u : SectionClass} {ε : ℝ} (hu : u ∈ (cylinderData V G).values ε) :
      mapClass (valueStructure (fun _ x => productGram (G x)) fun _ => J) u =
        mapClass (fun u t => complexStructure G w (u t)) u :=
    mapClass_applyMatrix hJ (fun x hx => by
      rw [(EndFraming.inv_det_symbol_productGram (hG x hx).det_pos.ne'.isUnit).2.2, one_mul,
        inv_one, mul_one]) hu
  simp only [SobolevData.IsComplexFraming, SobolevData.IsTestBorder, h.testSections_eq,
    h.testForms_eq, h.extend_eq hD fun u _ => h0 u, h.domain_eq hD fun u _ => h0 u, h.values_eq,
    h.forms_eq]
  exact and_congr_right fun _ => eventually_congr (.of_forall fun ε =>
    ⟨fun h => isComplexFraming_congr h (fun _ => h1) fun _ => h2,
      fun h => isComplexFraming_congr h (fun _ hu => (h1 hu).symm) fun _ hu => (h2 hu).symm⟩)

variable {A₀ β : Form} {f : Form → ℝ} {e : Border PairPath PairPath}

/-- **A constant path** has the framing without unknowns and equations: for small weights its
linearised operator is a bijection. -/
theorem IsTame.isFraming_cobordismOperator (hf : IsTame V G A₀ f)
    (hβ : β ∈ configurationSpace V G A₀) (he : e.m = 0 ∧ e.n = 0) :
    let S := cobordismSpaces (fun _ => V) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ B => starTwo G (variation V f B)) fun _ => (0, β)
    S.IsFraming D e ∧ S.HasRelSign D e e 1 := by
  intro S D
  have hE := hf.isEquivalent_cobordismSpaces
  have hD : ∀ φ ∈ S.testSections, D φ = transitionOperator V G f 0 (fun _ => β) (fun _ => 0) φ :=
    fun _ => hf.cobordismOperator_eq hβ
  have h0 : ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0 :=
    fun _ _ _ => EndFraming.valueAt_cobordismOperator
  rw [hE.isFraming_iff hD h0, hE.hasRelSign_iff hD h0]
  obtain ⟨n, Γ, rfl, hG, hA⟩ := hf.1
  obtain ⟨X⟩ := nonempty_tangentField Γ.link
  obtain ⟨N, R, r, v, -, _, h, hT, -, hv⟩ := hf.exists_sliceDatum hG hA X
  obtain ⟨𝒮, h𝒮⟩ := h.exists_weightedSpaces
  have h1 := isFraming_transitionOperator h𝒮 h hT (h.isReading.smoothOn_unitField
    (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) X) hv hβ he
  have hw : transitionOperator Γ.complement G f 0 (fun _ => β) (fun _ => 0) =
      transitionOperator Γ.complement G f (unitField G X.toFun) (fun _ => β) fun _ => 0 := by
    funext u t
    simp [transitionOperator]
  rwa [hw]

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {b o o' : Border PairPath PairPath} {ρ s σ : ℤ} (hf : IsTame Γ.complement G A₀ f)
  (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
  (hβ : β ∈ configurationSpace Γ.complement G A₀) (X : TangentField Γ.link)
  (hJ : ∀ u : Pair, restrict Γ.complement (applyMatrix (fun x => -(J x).transpose) u) =
    restrict Γ.complement (complexStructure G (unitField G X.toFun) u))
  (hJ2 : ∀ x ∈ Γ.complement, J x * J x = -1)
  (ho : (cylinderData Γ.complement G).IsFraming
    (endOperator Γ.complement G f (unitField G X.toFun) β) o)
  (ho' : (cylinderData Γ.complement G).IsFraming
    (endOperator Γ.complement G f (unitField G X.toFun) β) o')
  (hs : (cylinderData Γ.complement G).HasRelSign
    (endOperator Γ.complement G f (unitField G X.toFun) β) o o' s)

include hf hG hA hβ hJ hJ2 ho ho' hs

/-- **The product formula for a constant path** over the product cobordism, with the perturbation of
the ends.  A framing of its linearised operator followed by one of its incoming end goes to a
framing of its outgoing end with the product of their signs. -/
theorem IsTame.hasTransportSign_product_iff (he : e.m = 0 ∧ e.n = 0) :
    let S := cobordismSpaces (fun _ => Γ.complement) fun _ x => productGram (G x)
    let P : ℝ → Form → Form := fun _ B => starTwo G (variation Γ.complement f B)
    let D := cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x)) P
      fun _ => (0, β)
    S.IsFraming D b → S.HasRelSign D e b ρ →
      (HasTransportSign (fun _ => Γ.complement) (fun _ x => productGram (G x)) P (fun _ => J)
        (fun T => b.append (o.transport (shift (-T)) (shift T))) o' (fun _ => (0, β)) σ ↔
          σ = b.productSign o * (ρ * s)) := by
  intro S P D hb hρ
  obtain ⟨N, R, r, v, -, _, h, hT, -, hv⟩ := hf.exists_sliceDatum hG hA X
  obtain ⟨𝒮, h𝒮⟩ := h.exists_weightedSpaces
  have hw := h.isReading.smoothOn_unitField (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) X
  have hp : ∀ x ∈ Γ.complement, (G x).PosDef :=
    fun _ => GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG
  have hE := hf.isEquivalent_cobordismSpaces
  have hD (s : ℝ → ℝ) : ∀ u ∈ S.testSections, deformedOperator (fun _ => Γ.complement)
      (fun _ x => productGram (G x)) P (fun _ => J) (fun _ => (0, β)) s u =
        transitionOperator Γ.complement G f (unitField G X.toFun) (fun _ => β) s u := fun u hu =>
    EndFraming.deformedOperator_eq Γ.isOpen_complement_cylinder (fun x hx => hx.1)
      (fun x hx => (hp x hx).1) (G := fun x => productGram (G x)) (fun _ _ => rfl) hp hJ hJ2
        (fun u hu t x hx a => ⟨hf.differentiableAt_variation hβ hu t hx a,
          hf.differentiableAt_variation hβ (h.complexStructure_mem_testSections hw hu) t hx a⟩) s hu
  have h0 (s : ℝ → ℝ) : ∀ u ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 →
      valueAt (deformedOperator (fun _ => Γ.complement) (fun _ x => productGram (G x)) P
        (fun _ => J) (fun _ => (0, β)) s u) p = 0 :=
    fun _ _ _ => EndFraming.valueAt_deformedOperator
  have e₀ : D = deformedOperator (fun _ => Γ.complement) (fun _ x => productGram (G x)) P
      (fun _ => J) (fun _ => (0, β)) fun _ => 0 := by
    funext u t
    simp [deformedOperator, D]
  rw [e₀, hE.isFraming_iff (hD _) (h0 _)] at hb
  rw [e₀, hE.hasRelSign_iff (hD _) (h0 _)] at hρ
  have ht (b b' : ℝ → Border PairPath PairPath) := isTransportSign_iff hE
    (fun T r => hD (gluingCutoff T r)) (fun T r => h0 (gluingCutoff T r)) b b' σ
  have hk (k : Border PairPath PairPath) := isComplexFraming_iff hp hJ (hD fun _ => 1)
    (fun _ _ => EndFraming.valueAt_deformedOperator (W := fun _ => Γ.complement)) k
  have key {k} (hk') := isTransportSign_transitionOperator_iff h𝒮 h hT hw hv hβ he hb
    ((hk k).1 hk') ho ho' hρ hs
  obtain ⟨k, hk'⟩ := exists_isComplexFraming_transitionOperator h𝒮 h hT hw hv hβ
  rw [← hk] at hk'
  refine ⟨fun ⟨_, ⟨_, h1⟩, h2⟩ => ((key h1).2 σ).1 ((ht _ _).1 (h2 _ h1)), ?_⟩
  rintro rfl
  exact ⟨Int.isUnit_iff.1 (key hk').1, ⟨k, hk'⟩, fun k h1 => (ht _ _).2 (((key h1).2 _).2 rfl)⟩

/-- **The sign of a constant path** is `1`: with the orientation of the border without unknowns and
equations it carries each orientation of a connection to itself. -/
theorem IsTame.hasTransportSign_const_iff (hb : b.m = 0 ∧ b.n = 0) :
    HasTransportSign (fun _ => Γ.complement) (fun _ x => productGram (G x))
      (fun _ B => starTwo G (variation Γ.complement f B)) (fun _ => J)
      (fun T => b.append (o.transport (shift (-T)) (shift T))) o' (fun _ => (0, β)) σ ↔ σ = s := by
  obtain ⟨h1, h2⟩ := hf.isFraming_cobordismOperator hβ hb
  refine (hf.hasTransportSign_product_iff hG hA hβ X hJ hJ2 ho ho' hs hb h1 h2).trans ?_
  simp [Border.productSign, hb.1]

end SingularInstanton
