/-
The isolated solutions over a cobordism of links, counted with the signs of its two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.UnitSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SolutionDegrees
import Canon.Lemmas.FurtherProofs.SingularCobordism.OpenComponents
import Canon.Lemmas.FurtherProofs.SingularSigns.LinearisedSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.RegularSolutions

/-!
# Signs of isolated solutions from a two-form

The almost complex structure of a cobordism of links is a two-form over its orbifold.  For regular
data of a cobordism without closed components the isolated solutions have signs, and their numbers
are those of the solutions over the orbifold for the orientations which belong to this two-form.

## Main result

* `SingularInstanton.CobordismData.exists_hasFieldSigns_of_isOrientedBy`: **the numbers**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton Module
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (lineSign)

set_option maxSynthPendingDepth 3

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
  {D₁ : N₁.NormalSigns} {D₀ : N₀.NormalSigns} {w : F.TwoForm}

/-- **The isolated solutions** over a cobordism without closed components have the signs of the
orientations over its orbifold which belong to the two-form of its almost complex structure. -/
theorem _root_.SingularInstanton.CobordismData.exists_hasFieldSigns_of_isOrientedBy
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
    (hW : QuaternionBundle.Ends.MeetStrata W) (hN₁ : N₁.IsMorse) (hN₀ : N₀.IsMorse)
    (hcls₁ : ∀ β ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
      ∀ X : {B // N₁.term.IsCritical B}, X.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β - M₁) →
        cls₁ β = ⟦X⟧)
    (hcls₀ : ∀ β ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation,
      ∀ X : {B // N₀.term.IsCritical B}, X.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β - M₀) →
        cls₀ β = ⟦X⟧)
    (hd₁ : ∀ X, D₁.degree (.inl X) = d₁ ⟦X⟧) (hd₀ : ∀ X, D₀.degree (.inl X) = d₀ ⟦X⟧)
    (hσ₁ : IsFramedBy N₁ Γ₁.complement a₁.metric R₁ M₁ r₁ a₁.perturbation
      (unitField a₁.metric J₁.toFun) D₁ σ₁)
    (hσ₀ : IsFramedBy N₀ Γ₀.complement a₀.metric R₀ M₀ r₀ a₀.perturbation
      (unitField a₀.metric J₀.toFun) D₀ σ₀)
    (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W)
    (hQP : IsPathTermOf F c.complement R c.model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ()))
    (hQt : ∀ ⦃A A' : ConeManifold D → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    (hw : w.IsOf c.complement c.metric R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) J')
    (hwv : QuaternionBundle.Ends.IsAtEnds W
      (fun | .inl _ => D₁.unitForm | .inr _ => D₀.unitForm) w)
    (ho : QuaternionBundle.Ends.IsCoherent W (fun _ => 0) (fun | .inl _ => d₁ | .inr _ => d₀)
      (fun | .inl _ => o₁ | .inr _ => o₀) Q o)
    (how : QuaternionBundle.Ends.IsOrientedBy W (LongNeck.bothSigns (fun _ => D₁) fun _ => D₀)
      (fun _ => 0) w o) :
    ∃ ε, HasFieldSigns W R₁ R₀ R r₁ r₀ c Q j cls₁ cls₀
      (fun β b => (-lineSign) ^ (d₁ (cls₁ β)).val * σ₁ β b)
      (fun β b => (-lineSign) ^ (d₀ (cls₀ β)).val * σ₀ β b) ε fun s t =>
        (Q.problem fun _ _ => ()).number {z | z.2 ∈ W.between (fun _ => s) fun _ => t}
          (o (fun | .inl _ => s | .inr _ => t)).sgn := by
  obtain ⟨-, ε₁, ς₁, 𝒮₁, hς₁, h𝒮₁, hσ₁⟩ := hσ₁
  obtain ⟨-, ε₀, ς₀, 𝒮₀, hς₀, h𝒮₀, hσ₀⟩ := hσ₀
  let x (s : N₁.CriticalClass) (t : N₀.CriticalClass) :
      ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass :=
    fun | .inl _ => s | .inr _ => t
  have hx (s : N₁.CriticalClass) (t : N₀.CriticalClass) :
      W.between (fun _ => s) (fun _ => t) = QuaternionBundle.Ends.withLimits W (x s t) :=
    congrArg (QuaternionBundle.Ends.withLimits W) (funext fun k => by rcases k with k | k <;> rfl)
  have hl : (-lineSign) * (-lineSign) = 1 := by
    rcases InstantonKnot.lineSign_eq_one_or with h | h <;> simp [h]
  have h1 (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass)
      (k : ℤ) : (Q.problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x ∧ z.1 ∈ closure univ} k := by
    simp only [closure_univ, mem_univ, and_true]
    exact c.isRegularTo hc hD h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hS₁ hS₀ hQ hQW hQP hQt x k
  have h2 : Q.IsRegularOver W (fun _ _ => ()) univ 0 :=
    ⟨hQW, F.theory.isCondition_of_subsingleton _, isOpen_univ,
      isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _), (h1 · 0), (h1 · (-1)),
      fun x z _ => by simp⟩
  have h3 (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass) :=
    h2.isCounted le_rfl (fun k => by rcases k with k | k; exacts [hN₁, hN₀])
      ConeManifold.isLocallyDouble.hasIndexStep
      (fun U hU hU' => hW.exists_time_pos_of_isClopenOnStrata ConeManifold.isLocallyDouble hU hU')
      (finrank_zero_of_subsingleton.trans_lt (by norm_num))
      (QuaternionBundle.Ends.IsCoherent.isInvariant ho x)
  simp only [mem_univ, and_true] at h3
  refine CobordismData.exists_hasFieldSigns h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW hQP hQt hD
    hcls₁ hcls₀ hS₁ hS₀ (σ := fun s t z => (o (x s t)).sgn z ((Q.problem fun _ _ =>
      ()).linearization z)) (fun s t => by rw [hx]; exact h3 _) (fun s t z hz hr => ?_)
    fun {β₁ β₀ A a b₁ b₀ τ X₁ X₀} hβ₁ hβ₀ hX₁ hX₀ hA ha hz hr hb₁ hb₀ => ?_
  · exact Int.isUnit_iff_abs_eq.2 (Family.Signs.abs_sgn_eq_one _ (hx s t ▸ hz.2) hz.1.isField hr)
  · beta_reduce
    rw [hJ.hasTransportSign_iff, how.hasTransportSign_iff_sgn hQW hQ (h.isClock hk₁ hk₀) h h₁ h₀ hk₁
      hk₀ hN₁.isRegular hN₀.isRegular hw hwv hς₁ hς₀ h𝒮₁ h𝒮₀ hσ₁ hσ₀ hQP hQt hβ₁ hβ₀ hX₁ hX₀ ha
      hz.1.isField hA hr hb₁ hb₀, hcls₁ β₁ hβ₁ X₁ hX₁, hcls₀ β₀ hβ₀ X₀ hX₀]
    have h4 : d₁ ⟦X₁⟧ + d₀ ⟦X₀⟧ = 0 := by
      have h5 := how.sum_degree_eq hQW hz.1.isField ha hr
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, finrank_zero_of_subsingleton,
        Nat.cast_zero] at h5
      rw [← hd₁, ← hd₀]
      exact h5
    have h5 : (-lineSign) ^ (d₁ ⟦X₁⟧).val * (-lineSign) ^ (d₀ ⟦X₀⟧).val = 1 := by
      rw [eq_neg_of_add_eq_zero_right h4, ZMod.neg_eq_self_mod_two, ← mul_pow, hl, one_pow]
    have h6 {p q : ℤ} (m n r : ℤ) (h : p * q = 1) : m * n * r = p * m * (q * n) * r := by
      linear_combination -m * n * r * h
    exact iff_of_eq (congrArg _ (h6 _ _ _ h5))

end FurtherProofs.Orbifold
