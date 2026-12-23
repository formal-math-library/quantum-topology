/-
The isolated solutions over a cobordism of links, counted with coherent signs over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.RegularSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionNumbers
import Canon.Lemmas.FurtherProofs.SingularSigns.SolvedSigns

/-!
# Coherent signs of isolated solutions

The framings of the critical points of two links with an arc have signs which belong to orientations
over the cylinders.  For regular data of a cobordism the isolated solutions then have signs, if
solutions of small dimension have limits without bubbles.  Their numbers are those of the solutions
over the orbifold, which are counted with coherent signs.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_time_pos_of_isClopen`: the ends of a
  connected orbifold.
* `SingularInstanton.CobordismData.exists_hasFieldSigns_of_isCoherent`: **the numbers**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton Module
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (lineSign)

set_option maxSynthPendingDepth 3

/-- **The ends of a connected orbifold** meet its only closed and open part. -/
theorem QuaternionBundle.Ends.exists_time_pos_of_isClopen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    [ConnectedSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
    {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} (W : F.Ends N ε) (k : κ) [Nonempty (N k).Slice]
    {U : Set M} (hU : IsClopen U) (hU' : U.Nonempty) : ∃ y ∈ U, 0 < W.time y := by
  obtain ⟨y⟩ := ‹Nonempty (N k).Slice›
  have h1 : 0 < ε k * ε k := by rw [W.sign_mul_self]; exact one_pos
  exact ⟨(W.endAt k).map (ε k, y), hU.eq_univ hU' ▸ mem_univ _,
    h1.trans_eq (W.time_map k (p := (ε k, y)) h1).symm⟩

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

private local instance : MeasurableSpace (ConeManifold D) := borel _

private local instance : BorelSpace (ConeManifold D) := ⟨rfl⟩

variable {N₁ N₀ : SliceDatum (𝓡 3)} [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {R : Gram4}
  {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {S₁ : SliceTerm N₁.bundle}
  {S₀ : SliceTerm N₀.bundle} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {j : AlmostComplexStructure Z J₁ J₀} {cls₁ : Form → N₁.CriticalClass}
  {cls₀ : Form → N₀.CriticalClass} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ} {o₁ : N₁.Signs}
  {o₀ : N₀.Signs} {d₁ : N₁.CriticalClass → ZMod 2} {d₀ : N₀.CriticalClass → ZMod 2}
  {Q : Family F Unit} {o : ∀ x, Q.Signs (QuaternionBundle.Ends.withLimits W x)}

/-- **The isolated solutions** over a cobordism have signs which belong to coherent signs over its
orbifold, if solutions of small dimension have limits without bubbles. -/
theorem _root_.SingularInstanton.CobordismData.exists_hasFieldSigns_of_isCoherent
    {J' : Gram4} (hJ : j.IsOrthogonalPart c J') (hc : c.IsTransverse)
    (hD : IsStructureOf D Z c.metric)
    (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₁.complement R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₀.complement R₀ r₀ 1)
    (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term)
    (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term)
    (hS₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁)
    (hS₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀)
    (hN₁ : N₁.IsMorse) (hN₀ : N₀.IsMorse)
    (hcls₁ : ∀ β ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
      ∀ X : {B // N₁.term.IsCritical B}, X.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β - M₁) →
        cls₁ β = ⟦X⟧)
    (hcls₀ : ∀ β ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation,
      ∀ X : {B // N₀.term.IsCritical B}, X.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β - M₀) →
        cls₀ β = ⟦X⟧)
    (hd₁ : N₁.cylinder.HasParity (N₁.family Unit) fun x => d₁ (x (.inl 0)) + d₁ (x (.inr 0)))
    (hd₀ : N₀.cylinder.HasParity (N₀.family Unit) fun x => d₀ (x (.inl 0)) + d₀ (x (.inr 0)))
    {D₁ : N₁.NormalSigns} (hτ₁ : N₁.IsNormal D₁.unitForm o₁ D₁.signs) {D₀ : N₀.NormalSigns}
    (hτ₀ : N₀.IsNormal D₀.unitForm o₀ D₀.signs)
    (hσ₁ : IsFramedBy N₁ Γ₁.complement a₁.metric R₁ M₁ r₁ a₁.perturbation
      (unitField a₁.metric J₁.toFun) D₁ σ₁)
    (hσ₀ : IsFramedBy N₀ Γ₀.complement a₀.metric R₀ M₀ r₀ a₀.perturbation
      (unitField a₀.metric J₀.toFun) D₀ σ₀)
    (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W)
    (hQP : IsPathTermOf F c.complement R c.model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ()))
    (hQt : ∀ ⦃A A' : ConeManifold D → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    (hL : Q.HasInnerLimits W univ 4)
    (ho : QuaternionBundle.Ends.IsCoherent W (fun _ => 0) (fun | .inl _ => d₁ | .inr _ => d₀)
      (fun | .inl _ => o₁ | .inr _ => o₀) Q o) :
    ∃ (e : ℤˣ) (ε : Set PairPath → ℤ), HasFieldSigns W R₁ R₀ R r₁ r₀ c Q j cls₁ cls₀
      (fun β b => (-lineSign) ^ (d₁ (cls₁ β)).val * σ₁ β b)
      (fun β b => (-lineSign) ^ (d₀ (cls₀ β)).val * σ₀ β b) ε fun s t =>
        e * (Q.problem fun _ _ => ()).number {z | z.2 ∈ W.between (fun _ => s) fun _ => t}
          (o (fun | .inl _ => s | .inr _ => t)).sgn := by
  obtain ⟨hv₁, ε₁, ς₁, 𝒮₁, hς₁, h𝒮₁, hσ₁⟩ := hσ₁
  obtain ⟨hv₀, ε₀, ς₀, 𝒮₀, hς₀, h𝒮₀, hσ₀⟩ := hσ₀
  obtain ⟨w, hw, hwv, -⟩ := hD.exists_twoForm h (fun t x hx => hx.2.1)
    hJ.toIsOrbifoldComplex hJ.isometry
    zero_le_one hk₁ hk₀ (fun t ht x hx => c.metric_of_nonpos ht.le hx)
    (fun t ht x hx => c.metric_of_one_le ht.le hx) hv₁ hv₀
    (fun t ht x hx u => hJ.ends₁ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
    (fun t ht x hx u => hJ.ends₀ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
  obtain ⟨e, he⟩ := ho.exists_hasTransportSign_iff_sgn (w := w) (J := J') hQW hQ
    (h.isClock hk₁ hk₀) h h₁ h₀ hk₁ hk₀ hN₁.isRegular hN₀.isRegular hw hwv hτ₁ hτ₀ hς₁ hς₀ h𝒮₁ h𝒮₀
    hσ₁ hσ₀ hQP hQt
  obtain ⟨l, hl⟩ : IsUnit (-lineSign) := by
    rw [IsUnit.neg_iff, Int.isUnit_iff]
    exact InstantonKnot.lineSign_eq_one_or
  have h1 (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass)
      (k : ℤ) : (Q.problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x ∧ z.1 ∈ closure univ} k := by
    simp only [closure_univ, mem_univ, and_true]
    exact c.isRegularTo hc hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hS₁ hS₀ hQ hQW hQP hQt x k
  have h2 : Q.IsRegularOver W (fun _ _ => ()) univ 0 :=
    ⟨hQW, F.theory.isCondition_of_subsingleton _, isOpen_univ,
      isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _), (h1 · 0), (h1 · (-1)),
      fun x z _ => by simp⟩
  have : Nonempty (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) (.inl 0)).Slice :=
    inferInstanceAs (Nonempty N₁.Slice)
  have h3 (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass) :=
    h2.isCounted_of_hasInnerLimits le_rfl (fun k => by rcases k with k | k; exacts [hN₁, hN₀])
      (by rwa [closure_univ])
      (fun _ => QuaternionBundle.Ends.exists_time_pos_of_isClopen W (.inl 0))
      (finrank_zero_of_subsingleton.trans_lt (by norm_num))
      (QuaternionBundle.Ends.IsCoherent.isInvariant ho x)
  simp only [mem_univ, and_true] at h3
  have h4 := CobordismData.exists_hasFieldSigns_number h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW hQP hQt hD
    hcls₁ hcls₀ hS₁ hS₀ (j := j) (l := l) hd₁ hd₀ (σ₁ := σ₁) (σ₀ := σ₀) (o := o) h3 (e := e)
    fun hβ₁ hβ₀ hX₁ hX₀ ha haf hAa hr hb₁ hb₀ =>
      hJ.hasTransportSign_iff.trans (he hβ₁ hβ₀ hX₁ hX₀ ha haf hAa hr hb₁ hb₀)
  simp only [Units.val_pow_eq_pow_val, hl] at h4
  exact h4

end FurtherProofs.Orbifold
