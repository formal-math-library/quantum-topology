/-
The orientations of the paths between two singular connections, and of the ends of a cobordism, are
those of determinant lines.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Signs
import Canon.Lemmas.InstantonFloer.SobolevSections.DeterminantRays
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherProofs.SingularForms.SobolevDomain

/-!
# Orientations of paths and determinant lines

An element of `Λ(α, β)` consists of framings of the linearised operators of the paths from `α` to
`β`.  For each path and each small weight it is an orientation of the determinant line of the
linearised operator between weighted Sobolev spaces.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.hasUniformSigns`: the relative signs of framings
  do not depend on the small weight.
* `SingularInstanton.AuxData.existsUnique_pathOrientation_equiv_ray`: **orientations of paths** are
  orientations of the determinant line.
* `SingularInstanton.AuxData.existsUnique_endOrientations_equiv_ray`: so are **orientations of the
  ends**, for the operator that is complex linear at `-∞`.
-/

open scoped Manifold Quaternion BoundedContinuousFunction Topology TensorProduct
open Set SingularInstanton Filter Module
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (carriedClass)

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram} {𝒮 : WeightedSpaces N V G}
  {D : PairPath → PairPath} {c : ℝ →ᵇ N.ZeroTerm} {c₀ c₁ : N.ZeroTerm} {σ : N.WeightSigns}

/-- **The relative signs of framings** do not depend on the small weight. -/
theorem WeightedSpaces.IsLine.hasUniformSigns (hD : 𝒮.IsLine D c) (hσ : N.AreSmallSigns c₀ c₁ σ)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁)) :
    (cylinderData V G).HasUniformSigns D := by
  obtain ⟨ε₁, hε₁, hi⟩ := exists_forall_mem_Ioc hσ.eventually_isInvertible
  obtain ⟨ε₂, hε₂, h2⟩ := hσ.exists_orientsMoving
  obtain ⟨D', h2⟩ := exists_orientsMoving_mono (𝒟 := N.weightedLines c₀ c₁)
    (Ioc_subset_Ioc_right (min_le_right ε₁ ε₂)) h2
  have hi (ε : ℝ) (hε : ε ∈ Ioc 0 (min ε₁ ε₂)) := hi ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have h3 := h2.carried (a := N.bundle.toPairJets) (b := toPairs N.frame)
  refine SobolevData.hasUniformSigns_of_signs (lt_min hε₁ hε₂) (R := fun ε b s =>
    (𝒮.realisation ε).HasSign (N.pairLine (N.weightedPath c ε))
      ((σ ε).carried N.bundle.toPairJets (toPairs N.frame)) (classBorder b) s)
    (fun {b ε} hb hε hf => ?_) fun {b b' s s' ε} hb hb' hε hs hs' => ?_
  · rw [hD.domain_eq, ← 𝒮.coe_values] at hf
    have h4 (ε') (hε' : ε' ∈ Ioc 0 (min ε₁ ε₂)) :=
      hD.isFraming_of_isFraming h₀ h₁ ordConnected_Ioc hi hb hε hε' hf
    obtain ⟨s, -, hs⟩ := exists_hasSign_of_isFraming (hD.realises ε) (h3.isOperatorClass ⟨ε, hε⟩)
      (h3.orients ⟨ε, hε⟩) (pairLine_mem h₀ h₁ ε) hf
    refine ⟨s, fun ε' hε' => ⟨hD.hasSign_of_hasSign h₀ h₁ ordConnected_Ioc ⟨_, h2⟩ hb h4 hε hε' hs,
      ?_⟩⟩
    rw [hD.domain_eq, ← 𝒮.coe_values]
    exact h4 ε' hε'
  · rw [hD.domain_eq, ← 𝒮.coe_values]
    exact hs.relSign_eq hs' (hD.realises ε) (h3.orients ⟨ε, hε⟩) (pairLine_mem h₀ h₁ ε)
      (𝒮.isCompactBorder hb).form_mem (𝒮.isCompactBorder hb').form_mem

end FurtherProofs.Orbifold

namespace SingularInstanton.AuxData

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {α β : Form}

namespace IsReadOver

variable {J : TangentField Γ.link} {N : SliceDatum (𝓡 3)}
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {R : Gram} {r : N.Slice → ℍ[ℝ]}
  {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric}
  (h : a.IsReadOver J N R r v 𝒮) (hα : α ∈ configurationSpace Γ.complement a.metric M)
  (hβ : β ∈ configurationSpace Γ.complement a.metric M)
include h hα hβ

/-- **The domain** of the linearised operator of a path is the Sobolev space `exp(-ε t) L²₁`. -/
theorem domain_linearizedOperator (A : a.paths α β) (ε : ℝ) :
    (cylinderData Γ.complement a.metric).domain
        (linearizedOperator Γ.complement a.metric a.perturbation A) ε =
      (cylinderData Γ.complement a.metric).sobolevSpace (fun _ x => productGram (a.metric x))
        (fun _ => (0, M)) ε := by
  have h1 := (h.isSphere.isElliptic_transitionOperator h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun q hq => (h.isSphere.eq_inter_sphere.le hq).2) J) h.toFun_eq A.2.2.1
      (h.isPathOver hα hβ A).isEndedPath.isConnectionPath (a := h.pathTerm hα hβ A)
      (fun _ => rfl) (continuous_const (y := 0)) (fun _ => ⟨le_rfl, zero_le_one⟩) ε).1
  have e : transitionOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) A
      (fun _ => 0) = linearizedOperator Γ.complement a.metric a.perturbation A := by
    funext u t
    simp [transitionOperator, linearizedOperator]
  rw [e] at h1
  exact h1.domain_eq a.isQuadratic_cylinderData a.isQuadratic_cylinderData
    (isOpenPart_cylinderData Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter)

/-- An element of `Λ(α, β)` is determined by one of its framings. -/
theorem eq_of_mem_orientation {σ : N.WeightSigns} (hσ : N.AreSmallSigns
    (N.term.limitTerm (h.isSphere.isConnection_toForm hα))
      (N.term.limitTerm (h.isSphere.isConnection_toForm hβ)) σ) {κ κ' : a.PathOrientation α β}
    {A : a.paths α β} {b : Border PairPath PairPath} (hb : b ∈ κ.orientation A)
    (hb' : b ∈ κ'.orientation A) : κ = κ' := by
  obtain ⟨s, -, hs⟩ := h.exists_orientation_eq hα hβ hσ κ
  obtain ⟨s', -, hs'⟩ := h.exists_orientation_eq hα hβ hσ κ'
  obtain ⟨h1, h2⟩ := hs A ▸ hb
  obtain rfl := (h.areSigns hα hβ hσ A).unique h1 h2 (hs' A ▸ hb').2
  have h3 : κ.orientation = κ'.orientation := funext fun B => (hs B).trans (hs' B).symm
  cases κ
  cases κ'
  congr

end IsReadOver

/-- Tame auxiliary data are read over an orbifold. -/
private theorem exists_isReadOver (ha : IsTame Γ.complement a.metric M a.perturbation)
    (J : TangentField Γ.link) :
    ∃ (N : SliceDatum (𝓡 3)) (R : Gram) (r : N.Slice → ℍ[ℝ]) (v : N.UnitForm)
      (𝒮 : WeightedSpaces N Γ.complement a.metric)
      (_ : CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)), a.IsReadOver J N R r v 𝒮 := by
  obtain ⟨N, R, r, v, -, _, h, hf, -, hv⟩ :=
    ha.exists_sliceDatum a.isAdmissible.2.2.1 a.isSingularModel J
  obtain ⟨𝒮, h𝒮⟩ := h.exists_weightedSpaces
  exact ⟨N, R, r, v, 𝒮, ‹_›, h, hf, hv, h𝒮⟩

/-- **The elements of `Λ(α, β)` are the orientations of the determinant line**
`det (ker L) ⊗ (det (coker L))^*`, where `L : exp(-ε t) L²₁ → exp(-ε t) L²` is the linearised
operator of a path `A` from `α` to `β`, for a small weight `ε`.  There is only one such bijection
for which a framing in `κ` gives `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` when its equations are on the
kernel the coordinates for the basis `k` and its vectors represent the basis `c` of the cokernel. -/
theorem existsUnique_pathOrientation_equiv_ray
    (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hα : α ∈ configurationSpace Γ.complement a.metric M)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M) (A : a.paths α β) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (E F : Submodule ℝ SectionClass) (L : E →ₗ[ℝ] F),
      (E : Set SectionClass) = (cylinderData Γ.complement a.metric).sobolevSpace
        (fun _ x => productGram (a.metric x)) (fun _ => (0, M)) ε ∧
      (F : Set SectionClass) = (cylinderData Γ.complement a.metric).values ε ∧
      (∀ u, (L u : SectionClass) = (cylinderData Γ.complement a.metric).extend
        (linearizedOperator Γ.complement a.metric a.perturbation A) ε u) ∧
      ∃! e : a.PathOrientation α β ≃
          Ray ℝ (detLine ℝ L.ker ⊗[ℝ] Dual ℝ (detLine ℝ (F ⧸ L.range))),
        ∀ κ (k : Basis (Fin (finrank ℝ L.ker)) ℝ L.ker)
          (c : Basis (Fin (finrank ℝ (F ⧸ L.range))) ℝ (F ⧸ L.range)) ψ Q N,
          (⟨_, _, ψ, Q, N⟩ : Border PairPath PairPath) ∈ κ.orientation A →
          (∀ i, Q (ofClass (k i : E)) = Pi.single i 1) →
          (∀ j, ∃ h, Submodule.Quotient.mk ⟨toClass (ψ j), h⟩ = c j) →
          ∀ (x : detLine ℝ L.ker) (φ : Dual ℝ (detLine ℝ (F ⧸ L.range))),
            x = exteriorPower.ιMulti ℝ _ k → φ (exteriorPower.ιMulti ℝ _ c) = 1 →
              ∃ h, e κ = rayOfNeZero ℝ (x ⊗ₜ φ) h := by
  have h := exists_isReadOver ha (Classical.choice (nonempty_tangentField Γ.link))
  obtain ⟨N, R, r, v, 𝒮, _, h⟩ := h
  have h0 := SliceDatum.exists_areSmallSigns
    (N.term.inner_limitTerm (h.isSphere.isConnection_toForm hα))
    (N.term.inner_limitTerm (h.isSphere.isConnection_toForm hβ))
  obtain ⟨σ, hσ⟩ := h0
  have hD := h.areSigns hα hβ hσ A
  have h1 := (h.isLine_linearizedOperator (h.isPathOver hα hβ A)).hasUniformSigns hσ
    (h.tendsto_pathTerm hα hβ A).1 (h.tendsto_pathTerm hα hβ A).2
  have h2 {κ : a.PathOrientation α β} {b b' : Border PairPath PairPath}
      (hb : b ∈ κ.orientation A) := hD.hasSigns.mem_iff (b' := b') (κ.orientation_mem A) hb
  have h3 := h1.existsUnique_orientation_equiv hD.isLinear
    ((hD.exists_isFraming isUnit_one).imp fun _ hb => hb.1) (h.card_pathOrientation hα hβ hσ)
    (B := fun κ => κ.orientation A) (fun κ b hb => ((h2 hb).1 hb).1) (fun {κ κ' b b'} hb hb' =>
      ⟨fun h3 => h.eq_of_mem_orientation hα hβ hσ ((h2 hb).2 ⟨((h2 hb').1 hb').1, h3⟩) hb',
        fun e => ((h2 hb).1 (e ▸ hb')).2⟩) fun b hb => h.exists_mem_orientation hα hβ hσ hb
  simpa only [h.domain_linearizedOperator hα hβ A] using h3

/-- **The elements of `Λ̄(β)` are the orientations of the determinant line**
`det (ker L) ⊗ (det (coker L))^*`, where `L : exp(-ε t) L²₁ → exp(-ε t) L²` is the operator over the
cylinder that belongs to `β`, for a small weight `ε`.  There is only one such bijection for which a
framing in `o` gives `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` when its equations are on the kernel the
coordinates for the basis `k` and its vectors represent the basis `c` of the cokernel. -/
theorem existsUnique_endOrientations_equiv_ray
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M)
    (h : β ∈ criticalSet Γ.complement a.metric M a.perturbation ∨
      ∀ i, Set.EqOn (β i) (a.basepoint i) Γ.complement) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (E F : Submodule ℝ SectionClass) (L : E →ₗ[ℝ] F),
      (E : Set SectionClass) = (cylinderData Γ.complement a.metric).sobolevSpace
        (fun _ x => productGram (a.metric x)) (fun _ => (0, M)) ε ∧
      (F : Set SectionClass) = (cylinderData Γ.complement a.metric).values ε ∧
      (∀ u, (L u : SectionClass) = (cylinderData Γ.complement a.metric).extend (endOperator
        Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β) ε u) ∧
      ∃! e : endOrientations a J β ≃
          Ray ℝ (detLine ℝ L.ker ⊗[ℝ] Dual ℝ (detLine ℝ (F ⧸ L.range))),
        ∀ o (k : Basis (Fin (finrank ℝ L.ker)) ℝ L.ker)
          (c : Basis (Fin (finrank ℝ (F ⧸ L.range))) ℝ (F ⧸ L.range)) ψ Q N,
          (⟨_, _, ψ, Q, N⟩ : Border PairPath PairPath) ∈ o.1 →
          (∀ i, Q (ofClass (k i : E)) = Pi.single i 1) →
          (∀ j, ∃ h, Submodule.Quotient.mk ⟨toClass (ψ j), h⟩ = c j) →
          ∀ (x : detLine ℝ L.ker) (φ : Dual ℝ (detLine ℝ (F ⧸ L.range))),
            x = exteriorPower.ιMulti ℝ _ k → φ (exteriorPower.ιMulti ℝ _ c) = 1 →
              ∃ h, e o = rayOfNeZero ℝ (x ⊗ₜ φ) h := by
  have e : endOrientations a J β = (cylinderData Γ.complement a.metric).orientations (endOperator
      Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) β) :=
    Set.sep_eq_self_iff_mem_true.2 fun _ _ => h
  have h := exists_isReadOver ha J
  obtain ⟨N, R, r, v, 𝒮, _, h⟩ := h
  have hi := N.term.inner_limitTerm (h.isSphere.isConnection_toForm hβ)
  have h0 := SliceDatum.exists_areSmallSigns (v.inner_complexPart hi) hi
  obtain ⟨σ, hσ⟩ := h0
  have h1 := h.isReadBy.isLine_endOperator h.isSphere h.isTermOf
    (h.isSphere.isReading.smoothOn_unitField
      (fun q hq => (h.isSphere.eq_inter_sphere.le hq).2) J) h.toFun_eq hβ
      (h.isSphere.isConnection_toForm hβ) rfl
  have hl := SliceDatum.tendsto_switch v (N.term.limitTerm (h.isSphere.isConnection_toForm hβ))
  have h2 := (h1.hasUniformSigns hσ hl.1 hl.2).existsUnique_classes_equiv_ray
    (h1.areSigns hσ hl.1 hl.2).hasSigns (h1.exists_isFraming hσ hl.1 hl.2) e
  have h3 (ε : ℝ) := domain_transitionOperator ha J (.inr ⟨β, hβ, rfl⟩)
    (Real.smoothTransition.continuous.comp continuous_neg)
    (fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) ε
  refine h2.mono fun ε => ?_
  rintro ⟨E, F, L, hE, he⟩
  exact ⟨E, F, L, hE.trans (h3 ε), he⟩

end SingularInstanton.AuxData
