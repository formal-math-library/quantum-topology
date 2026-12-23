/-
Transported signs along a connection over the cylinder which corresponds to a constant path.
-/
import Canon.Lemmas.InstantonFloer.EmptyComplement
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.FurtherNotions.MovingGauge.Covariance
import Canon.Lemmas.FurtherNotions.MovingGauge.Signs

/-!
# Transport along a moved constant path

Let a move of the sections carry the operators of a constant path, deformed to their complex linear
parts, to those of a connection over the cylinder.  Then it carries the transported signs of the
connection to signs of transport along the operators of the constant path.

## Main results

* `FurtherNotions.MovingGauge.exists_transportSign`: **transported signs**.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction ContDiff
open Filter Set SingularInstanton FurtherProofs.Orbifold FurtherNotions.InstantonSigns

noncomputable section

namespace FurtherNotions.MovingGauge

set_option maxSynthPendingDepth 3

variable {V : Set ℍ[ℝ]} {G : Gram} {P : ℝ → Form → Form} {J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ}
  {A : PairPath} {β A₀ : Form} {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ}

section Level

variable {N : SliceDatum (𝓡 3)} {R : Gram} {r : N.Slice → ℍ[ℝ]} {v : N.UnitForm}
  {𝒮 : WeightedSpaces N V G} (h : IsRead V G A₀ f w N R r v) (h𝒮 : 𝒮.IsReadBy R r)
  (hβ : β ∈ configurationSpace V G A₀) {e : Border PairPath PairPath} (he : e.m = 0 ∧ e.n = 0)

include h h𝒮 hβ he

/-- The complex linear part of the operator of a constant path is framed by the border without
unknowns and equations. -/
private theorem eventually_isFraming : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (classBorder e).IsFraming
    ((cylinderData V G).extend (transitionOperator V G f w (fun _ => β) fun _ => 1) ε)
    ((cylinderData V G).domain (transitionOperator V G f w (fun _ => β) fun _ => 1) ε)
    ((cylinderData V G).values ε) (cylinderData V G).forms := by
  have := h.compactSpace
  set κ := N.term.limitTerm (h.isSphere.isConnection_toForm hβ)
  have hκ := v.inner_complexPart
    (N.term.inner_limitTerm (h.isSphere.isConnection_toForm hβ))
  have hD : 𝒮.IsLine (transitionOperator V G f w (fun _ => β) fun _ => 1)
      (.const ℝ (v.complexPart κ)) :=
    h𝒮.isLine_transitionOperator h.isSphere h.isTermOf h.smoothOn_field h.toFun_eq
      (fun _ => hβ) (h.isSphere.isConnection_toForm hβ).path continuous_const fun t => by
        simp [κ]
  obtain ⟨τ, hτ⟩ := SliceDatum.exists_areSmallSigns hκ hκ
  filter_upwards [hτ.eventually_isInvertible] with ε hi
  rw [hD.domain_eq, ← 𝒮.coe_values]
  have hL := SliceDatum.isInvertible_pairLine hi.1
  have he' : (classBorder e).m = 0 ∧ (classBorder e).n = 0 := he
  generalize classBorder e = b at he' ⊢
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := he'
  have hS : (𝒮.realisation ε).IsExtension (N.pairLine (.const ℝ (v.complexPart κ - ε • .id ℝ _)))
      ⟨0, 0, ψ, Q, M⟩ ((N.pairLine (.const ℝ (v.complexPart κ - ε • .id ℝ _))).prodMap
        (.id ℝ (Fin 0 → ℝ))) :=
    ⟨fun j => j.elim0, fun x y => by simp, fun u y => Subsingleton.elim _ _⟩
  exact hS.isFraming (hL.prodMap ⟨.refl ℝ _, rfl⟩) (hD.realises ε) fun i => i.elim0

end Level

/-- **Transported signs** of a connection over the cylinder, for a product metric, are signs of
transport along the operators of a constant path to which a move carries it. -/
theorem exists_transportSign {N : SliceDatum (𝓡 3)} {R : Gram} {r : N.Slice → ℍ[ℝ]}
    {v : N.UnitForm} {𝒮 : WeightedSpaces N V G} (h : IsRead V G A₀ f w N R r v)
    (h𝒮 : 𝒮.IsReadBy R r) (hβ : β ∈ configurationSpace V G A₀) (hG : ∀ x ∈ V, (G x).PosDef)
    {m : Move (cylinderData V G)} (hm : ∀ s, m.Intertwines
      (transitionOperator V G f w (fun _ => β) s)
        (deformedOperator (fun _ => V) (fun _ x => productGram (G x)) P (fun _ => J) A s))
    {e : Border PairPath PairPath} (he : e.m = 0 ∧ e.n = 0) {b₁ : ℝ → Border PairPath PairPath}
    {b₀ : Border PairPath PairPath} {σ : ℤ}
    (hσ : HasTransportSign (fun _ => V) (fun _ x => productGram (G x)) P (fun _ => J)
      (fun T => e.append (b₁ T)) b₀ A σ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (fun r =>
      (cylinderData V G).extend (transitionOperator V G f w (fun _ => β) (gluingCutoff T r)) ε)
        (𝒮.unknowns ε : Set SectionClass) (𝒮.values ε) (cylinderData V G).forms
          (m.symm.push (classBorder (b₁ T)))
          (m.symm.push (classBorder (b₀.transport (shift T) (shift (-T))))) σ := by
  have := h.compactSpace
  have hE := EndFraming.isEquivalent_cobordismSpaces hG (G := fun x => productGram (G x))
    fun _ _ => rfl
  have h0 (s : ℝ → ℝ) : ∀ u ∈ (cobordismSpaces (fun _ => V) fun _ x =>
      productGram (G x)).testSections, ∀ p, toQuaternion p.2 ∉ (cobordismSpaces (fun _ => V)
        fun _ x => productGram (G x)).slice p.1 → valueAt (deformedOperator (fun _ => V)
          (fun _ x => productGram (G x)) P (fun _ => J) A s u) p = 0 :=
    fun _ _ _ => EndFraming.valueAt_deformedOperator
  have hx (s : ℝ → ℝ) := hE.extend_eq (fun _ _ => rfl) (h0 s)
  have hd (s : ℝ → ℝ) := hE.domain_eq (fun _ _ => rfl) (h0 s)
  have h1 : (cobordismSpaces (fun _ => V) fun _ x => productGram (G x)).IsComplexFraming
      (deformedOperator (fun _ => V) (fun _ x => productGram (G x)) P (fun _ => J) A fun _ => 1)
      (oneFormStructure fun _ => J) (valueStructure (fun _ x => productGram (G x)) fun _ => J)
      e := by
    refine ⟨⟨fun j => absurd j.2 (by omega), fun i => absurd i.2 (by omega)⟩, ?_⟩
    filter_upwards [eventually_isFraming h h𝒮 hβ he] with ε hε
    refine ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, Border.eq_of_level_zero he ⟨rfl, rfl⟩,
      fun _ _ i => i.elim0, ?_⟩
    have h2 := ((hm _).isFraming_push_iff (classBorder e)).2 hε
    rw [Border.eq_of_level_zero (b := m.push (classBorder e)) (c := classBorder e) he he] at h2
    rwa [hx, hd, hE.values_eq, hE.forms_eq]
  filter_upwards [hσ.2.2 e h1] with ε ⟨T₀, hT₀⟩
  refine ⟨T₀, fun T hT => ?_⟩
  have h3 := hT₀ T hT
  simp only [hx, hd, hE.values_eq, hE.forms_eq, Border.append_of_level_zero_left he] at h3
  have h4 (r : ℝ) : gluingCutoff T r = fun t => endTransition (t - (2 * r * T - T)) :=
    funext fun t => congrArg endTransition (by ring)
  have h5 : ⋂ r ∈ Icc (0 : ℝ) 1, (cylinderData V G).domain (transitionOperator V G f w (fun _ => β)
      (gluingCutoff T r)) ε = 𝒮.unknowns ε := by
    simp only [h4, (isLine_later h h𝒮 hβ _).domain_eq]
    exact biInter_const (nonempty_Icc.2 zero_le_one) _
  rw [𝒮.coe_values, ← h5]
  exact m.symm.transportSign_push (fun r => (hm (gluingCutoff T r)).symm) h3

end FurtherNotions.MovingGauge
