/-
Regular data on a cobordism of links with arcs, over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.GenericBordism
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrderZero
import Canon.Lemmas.FurtherProofs.SingularCobordism.Ends
import Canon.Lemmas.FurtherProofs.SingularCobordism.Instantons
import Canon.Lemmas.FurtherProofs.SingularCobordism.WeightedTerms
import Canon.Lemmas.FurtherProofs.SingularCube.Vertices
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismLinearised
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismOperator

/-!
# Regular data on a cobordism

Data on a cobordism of links with an arc are regular if the linearised equations are onto at all
solutions, between spaces of sections over the complement of surface and sheet.  It is enough that
the linearised equations over the orbifold of the cobordism are onto.

## Main result

* `SingularInstanton.CobordismData.isTransverse_of_ends`: regular data.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton MeasureTheory
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm)

set_option maxSynthPendingDepth 3

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T}

omit [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] in
/-- The time over a cobordism is smooth. -/
private theorem isSmoothFunction_time {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
    {r : X → ℝ × ℍ[ℝ]} (h : IsCobordism V G A₀ R F r) : IsSmoothFunction I fun x => (r x).1 :=
  contDiff_fst.contMDiff.comp h.isReading.contMDiff

omit [I.Boundaryless] in
/-- **Operators onto the square integrable values** over a cobordism. -/
theorem BordismSpaces.IsOperator.surjOn {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {r : X → ℝ × ℍ[ℝ]}
    {𝒮 : BordismSpaces F V G R r} {hr : T.IsExponent fun x => (r x).1} {D : PairPath → PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (h : 𝒮.IsOperator hr D L)
    (hL : Function.Surjective L) : SurjOn ((cobordismSpaces V G).extend D 0)
      ((cobordismSpaces V G).domain D 0) ((cobordismSpaces V G).values 0) := by
  intro f hf
  have h1 := h.realises 0
  rw [QuaternionBundle.withWeight_zero hr] at h1
  rw [← 𝒮.coe_values] at hf
  obtain ⟨J, hJ⟩ := hL ((𝒮.realisation 0).tgt ⟨f, hf⟩)
  obtain ⟨u, rfl⟩ := 𝒮.surjective_emb 0 J
  rw [h.domain_eq]
  exact ⟨u, u.2, congrArg Subtype.val ((𝒮.realisation 0).tgt_injective
    ((h1.comm u).symm.trans hJ))⟩

/-- **The linearised equations are onto** at a solution with non-degenerate limits if no form is
orthogonal to their range. -/
theorem QuaternionBundle.Ends.surjective_operator [T2Space X] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ς : κ → ℝ} {P : Perturbation F} {A : X → FormSpace} (W : F.Ends N ς)
    (hN : ∀ k, (N k).term.IsRegular) (hP : (P.family Unit).IsAdapted W) (hA : F.theory.IsField A)
    (hs : F.IsSolution P.toFun A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    (h : P.IsOntoWith ∅ A) : Function.Surjective ((P.family Unit).operator () A) := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  obtain ⟨L, hL, h1⟩ := (P.family Unit).exists_operator_eq () hA hC
  have h2 := (W.isFredholm_of_isSolution hN hP hs hA.2 hx hC).surjective_coprod
    (L := (0 : Unit →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)) fun p hp _ =>
      h hA.1 hA.2 hC p hp fun R hR => hR.elim
  intro y
  obtain ⟨⟨_, K⟩, hK⟩ := h2 y
  refine ⟨K, (h1 K).trans ((congrArg Prod.fst
    (Perturbation.linearization_apply hL hA.1 hA.2 hC ((), K))).trans ?_)⟩
  simpa using hK

end Operators

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

private local instance
    (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    MeasurableSpace (ConeManifold D) := borel _

private local instance
    (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    BorelSpace (ConeManifold D) := ⟨rfl⟩

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {ζ₁ ζ₀ : SimpleFunction}
  {T₁ : MetricFrame (𝓡 3) (ConeSphere ζ₁) 3} {T₀ : MetricFrame (𝓡 3) (ConeSphere ζ₀) 3}
  {F₁ : QuaternionBundle T₁} {F₀ : QuaternionBundle T₀} {R₁ R₀ : Gram} {R : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

/-- **Regular data of a cobordism**: the official data are regular if the solutions over the bordism
of orbifolds are. -/
theorem _root_.SingularInstanton.CobordismData.isTransverse_of_ends (c : CobordismData S a₁ a₀)
    (hs₁ : c.secondary₁ = 0) (hs₀ : c.secondary₀ = 0) (hD : IsStructureOf D S c.metric)
    (hF : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ F₁ fun x => x.1)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ F₀ fun x => x.1)
    {N₁ : SliceTerm F₁} {N₀ : SliceTerm F₀}
    (hN₁ : ∀ B ∈ configurationSpace Γ₁.complement a₁.metric M₁,
      N₁.function (toForm Γ₁.complement R₁ (fun x => x.1) F₁ (B - M₁)) = a₁.perturbation B)
    (hN₀ : ∀ B ∈ configurationSpace Γ₀.complement a₀.metric M₀,
      N₀.function (toForm Γ₀.complement R₀ (fun x => x.1) F₀ (B - M₀)) = a₀.perturbation B)
    (Z : F.Cobordism (fun _ : Fin 1 => sliceDatum N₁) fun _ : Fin 1 => sliceDatum N₀)
    (hZ₁ : ∀ p : ℝ × ConeSphere ζ₁, p.1 < 0 →
      (Z.endAt (.inl 0)).map p = (p.1, (toConeSphere ζ₁).symm p.2))
    (hZ₀ : ∀ p : ℝ × ConeSphere ζ₀, 0 < p.1 →
      (Z.endAt (.inr 0)).map p = (1 + p.1, (toConeSphere ζ₀).symm p.2))
    (hZ : Z.IsTransverse endCutoff) : c.IsTransverse := by
  have e (ζ : SimpleFunction) (y : ConeSphere ζ) : toQuaternion ((toConeSphere ζ).symm y) = y.1 :=
    congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply y)
  have hk₁ := hF.isReadAt (W := Z) (k := .inl 0) h₁ (c := 0) (fun p hp => by
    have hp' : 0 < -1 * p.1 := hp
    rw [hZ₁ p (by linarith), e, add_zero]) fun t ht => by
      have ht' : 0 < -1 * t := ht
      exact c.complement_of_nonpos (by linarith)
  have hk₀ := hF.isReadAt (W := Z) (k := .inr 0) h₀ (c := 1) (fun p hp => by
    have hp' : 0 < 1 * p.1 := hp
    rw [hZ₀ p (by linarith), e, add_comm]) fun t ht => by
      have ht' : 0 < 1 * t := ht
      exact c.complement_of_one_le (by linarith)
  have hf₁ := h₁.isTermOf hN₁
  have hf₀ := h₀.isTermOf hN₀
  have hφ : ContDiff ℝ ∞ endCutoff :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h0 (t : ℝ) (ht : t < 1 / 2) : endCutoff t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 (t : ℝ) (ht : 1 < t) : endCutoff t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨P, hP, -⟩ := Z.exists_hasTerms hφ (by norm_num) h0 h1
    fun k => (Sum.elim (fun _ : Fin 1 => sliceDatum N₁) (fun _ : Fin 1 => sliceDatum N₀) k).term
  have hP' : IsPathTermOf F c.complement R c.model (fun q : ConeManifold D =>
      (q.1, toQuaternion q.2)) c.perturbation P.toFun := by
    rw [CobordismData.perturbation, hs₁, hs₀]
    exact hF.isPathTermOf_of_hasTerms h₁ h₀ hk₁ hk₀
      (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
      (fun t ht x hx => (c.model_ends.2 t (le_of_lt ht) x hx).2) hf₁ hf₀ hP
  intro β₁ hβ₁ β₀ hβ₀ A hA
  obtain ⟨a, ha, hAa, hs, X₁, X₀, -, -, hx⟩ :=
    hA.exists_isSolution hD hF h₁ h₀ hk₁ hk₀ hf₁ hf₀ hβ₁ hβ₀
  have hx := Z.near_subset _ hx
  have hs := hs _ hP' (P.isSmooth ha.1)
  have h2 := Z.surjective_operator (fun k => by
    rcases k with k | k
    · exact h₁.isRegular hf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
    · exact h₀.isRegular hf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1) (hP.isAdapted h1) ha hs hx
      (hZ P hP a ha hs ⟨_, hx⟩)
  obtain ⟨C, hC⟩ := Z.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  have hr : Z.IsClock (fun q : ConeManifold D => q.1) (Sum.elim (fun _ => 0) fun _ => 1) := by
    refine ⟨isSmoothFunction_time hF, fun k p hp => ?_⟩
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
    · exact congrArg Prod.fst (hk₁.map_eq p hp)
    · exact congrArg Prod.fst (hk₀.map_eq p hp)
  have h3 {b b' : ConeManifold D → FormSpace} (hb : F.IsConnection b) (hb' : F.IsConnection b')
      {x : ConeManifold D} (h3 : ∀ y : ConeManifold D, y.1 = x.1 → b y = b' y) :
      P.toFun b x = P.toFun b' x := by
    rcases le_or_gt (Z.time x) 0 with hx | hx
    · rw [hP.toFun_eq_zero hb hx, hP.toFun_eq_zero hb' hx]
    · obtain ⟨k, p, hp, rfl⟩ := Z.isEndSystem.exists_map_eq hx
      have hp := ((Z.endAt k).mem_source_map p).1 hp
      refine (hP.isWeightedTerm k b hb p.1 hp p.2).trans
        (Eq.trans ?_ (hP.isWeightedTerm k b' hb' p.1 hp p.2).symm)
      rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
      · rw [hk₁.slice_congr hp h3]
      · rw [hk₀.slice_congr hp h3]
  rw [← P.family_term ()] at hP' h3
  obtain ⟨B, hB, e⟩ := Family.exists_operator_eq_diracOperator (τ := fun q : ConeManifold D => q.1)
    hC (P := P.family Unit) rfl (fun b b' hb hb' x => h3 hb hb') ha
  have h4 := hF.isReadAs_operator hC (Q := P.family Unit) rfl hP' ha hAa
  rw [e] at h4 h2
  obtain ⟨𝒮⟩ := hF.nonempty_bordismSpaces
  exact (𝒮.isOperator hF hr hB h4).surjOn h2

end FurtherProofs.Orbifold
