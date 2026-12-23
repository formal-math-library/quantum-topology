/-
The signs of isolated solutions over a cobordism of links, from coherent signs over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.UnitSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Multiple
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionOrbits

/-!
# Numbers of isolated solutions over a cobordism

The official signs of the isolated solutions over a cobordism of links with an arc may be changed by
the degrees of the critical points at both ends.  Their sum is then the number of regular solutions
over the orbifold, counted with coherent signs, up to one common sign.

## Main results

* `SingularInstanton.CobordismData.exists_hasFieldSigns_number`: **the numbers**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton MeasureTheory Module
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm readPath)

set_option maxSynthPendingDepth 3

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
  [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {R : Gram4}
  {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {S₁ : SliceTerm N₁.bundle}
  {S₀ : SliceTerm N₀.bundle}

variable (h : IsCobordism c.complement c.metric c.model R F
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
  {Q : Family F Unit} (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W)
  (hQP : IsPathTermOf F c.complement R c.model
    (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ()))
  (hQt : ∀ ⦃A A' : ConeManifold D → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
    (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x)
  (hD : IsStructureOf D Z c.metric) {cls₁ : Form → N₁.CriticalClass}
  {cls₀ : Form → N₀.CriticalClass}
  (hcls₁ : ∀ β ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation,
    ∀ X : {B // N₁.term.IsCritical B}, X.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β - M₁) →
      cls₁ β = ⟦X⟧)
  (hcls₀ : ∀ β ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation,
    ∀ X : {B // N₀.term.IsCritical B}, X.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β - M₀) →
      cls₀ β = ⟦X⟧)
  (hS₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁)
  (hS₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀)

variable {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {j : AlmostComplexStructure Z J₁ J₀}
  {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}
  {o : ∀ x, Q.Signs (QuaternionBundle.Ends.withLimits W x)}

include h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW hQP hQt hD hcls₁ hcls₀ hS₁ hS₀ in
/-- **The signs of isolated solutions** over a cobordism, from coherent signs over the orbifold. -/
theorem _root_.SingularInstanton.CobordismData.exists_hasFieldSigns_number {l : ℤˣ}
    {d₁ : N₁.CriticalClass → ZMod 2} {d₀ : N₀.CriticalClass → ZMod 2}
    (hd₁ : N₁.cylinder.HasParity (N₁.family Unit) fun x => d₁ (x (.inl 0)) + d₁ (x (.inr 0)))
    (hd₀ : N₀.cylinder.HasParity (N₀.family Unit) fun x => d₀ (x (.inl 0)) + d₀ (x (.inr 0)))
    (ho : ∀ x, (Q.problem fun _ _ => ()).IsCounted {z | z.2 ∈ QuaternionBundle.Ends.withLimits W x}
      fun z => (o x).sgn z ((Q.problem fun _ _ => ()).linearization z)) {e : ℤˣ}
    (hT : ∀ {β₁ β₀ A a b₁ b₀ τ} {X₁ : {B // N₁.term.IsCritical B}}
      {X₀ : {B // N₀.term.IsCritical B}},
      β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation →
      β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation →
      X₁.1 = toForm Γ₁.complement R₁ r₁ N₁.bundle (β₁ - M₁) →
      X₀.1 = toForm Γ₀.complement R₀ r₀ N₀.bundle (β₀ - M₀) →
      a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀) →
      F.theory.IsField a →
      (∀ q : ConeManifold D, toQuaternion q.2 ∈ c.complement q.1 →
        a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (A - c.model) q) →
      (Q.problem fun _ _ => ()).IsRegular ((), a) →
      (cylinderData Γ₁.complement a₁.metric).IsFraming (endOperator Γ₁.complement a₁.metric
        a₁.perturbation (unitField a₁.metric J₁.toFun) β₁) b₁ →
      (cylinderData Γ₀.complement a₀.metric).IsFraming (endOperator Γ₀.complement a₀.metric
        a₀.perturbation (unitField a₀.metric J₀.toFun) β₀) b₀ →
      (HasTransportSign c.complement c.metric c.perturbation (j.orthogonal c.metric)
        (fun T => b₁.transport (shift (-T)) (shift T)) b₀ A τ ↔
          τ = σ₁ β₁ b₁ * σ₀ β₀ b₀ * (e * (o (fun | .inl _ => ⟦X₁⟧ | .inr _ => ⟦X₀⟧)).sgn ((), a)
            ((Q.problem fun _ _ => ()).linearization ((), a))))) :
    ∃ (e' : ℤˣ) (ε : Set PairPath → ℤ), HasFieldSigns W R₁ R₀ R r₁ r₀ c Q j cls₁ cls₀
      (fun β b => (l ^ (d₁ (cls₁ β)).val : ℤˣ) * σ₁ β b)
      (fun β b => (l ^ (d₀ (cls₀ β)).val : ℤˣ) * σ₀ β b) ε fun s t =>
        e' * (Q.problem fun _ _ => ()).number {z | z.2 ∈ W.between (fun _ => s) fun _ => t}
          (o (fun | .inl _ => s | .inr _ => t)).sgn := by
  have hN (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N₁) (fun _ => N₀) k : SliceDatum (𝓡 3)).term.IsRegular := by
    rcases k with k | k
    · exact h₁.isRegular hf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
    · exact h₀.isRegular hf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1
  obtain ⟨p, hp⟩ := QuaternionBundle.Ends.exists_hasParity_sum W hQW hN
    (d := fun | .inl _ => d₁ | .inr _ => d₀) fun k => by
      rcases k with k | k
      exacts [hd₁, hd₀]
  let x (s : N₁.CriticalClass) (t : N₀.CriticalClass) :
      ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass :=
    fun | .inl _ => s | .inr _ => t
  have hx (s : N₁.CriticalClass) (t : N₀.CriticalClass) :
      W.between (fun _ => s) (fun _ => t) = QuaternionBundle.Ends.withLimits W (x s t) :=
    congrArg (QuaternionBundle.Ends.withLimits W) (funext fun k => by rcases k with k | k <;> rfl)
  let u (s : N₁.CriticalClass) (t : N₀.CriticalClass) : ℤˣ :=
    e * (l ^ (d₁ s).val * l ^ (d₀ t).val)
  have hl (k : ℕ) : ((l ^ k : ℤˣ) : ℤ) * (l ^ k : ℤˣ) = 1 := Int.isUnit_mul_self (l ^ k).isUnit
  have h6 (m n r : ℤ) {p q : ℤ} (hp : p * p = 1) (hq : q * q = 1) :
      m * n * (e * r) = p * m * (q * n) * (e * (p * q) * r) := by
    linear_combination -m * n * e * r * (hp + p * p * hq)
  have h1 (s : N₁.CriticalClass) (t : N₀.CriticalClass) (z : Unit × (ConeManifold D → FormSpace)) :
      (u s t • o (x s t)).sgn z ((Q.problem fun _ _ => ()).linearization z) =
        u s t * (o (x s t)).sgn z ((Q.problem fun _ _ => ()).linearization z) :=
    Problem.Signs.smul_sgn _ _ _ _
  have h2 := CobordismData.exists_hasFieldSigns h h₁ h₀ hk₁ hk₀ hf₁ hf₀ hQ hQW hQP hQt hD
    hcls₁ hcls₀ hS₁ hS₀ (j := j) (σ₁ := fun β b => (l ^ (d₁ (cls₁ β)).val : ℤˣ) * σ₁ β b)
    (σ₀ := fun β b => (l ^ (d₀ (cls₀ β)).val : ℤˣ) * σ₀ β b)
    (σ := fun s t z => (u s t • o (x s t)).sgn z ((Q.problem fun _ _ => ()).linearization z))
    (fun s t => by
      rw [hx]
      exact ⟨fun z hz w hw h3 h4 hr => (((ho (x s t)).1 z hz w hw h3 h4 hr).imp_right fun e => by
        simp only [h1]; exact congrArg _ e), (ho (x s t)).2⟩)
    (fun s t z hz hr => by
      simp only [h1]
      refine (u s t).isUnit.mul (Int.isUnit_iff_abs_eq.2 ?_)
      exact Family.Signs.abs_sgn_eq_one _ (hx s t ▸ hz.2) hz.1.isField hr)
    fun {β₁ β₀ A a b₁ b₀ τ X₁ X₀} hβ₁ hβ₀ hX₁ hX₀ hA ha hz hr hb₁ hb₀ => by
      rw [hT hβ₁ hβ₀ hX₁ hX₀ ha hz.1.isField hA hr hb₁ hb₀]
      have e₁ := hcls₁ β₁ hβ₁ X₁ hX₁
      have e₀ := hcls₀ β₀ hβ₀ X₀ hX₀
      have h5 := (congrArg₂ (fun s t => (u s t • o (x s t)).sgn ((), a)
        ((Q.problem fun _ _ => ()).linearization ((), a))) e₁ e₀).trans (h1 _ _ _)
      refine iff_of_eq (congrArg _ (Eq.trans ?_ (congrArg _ h5).symm))
      beta_reduce
      rw [e₁, e₀]
      exact h6 _ _ _ (hl _) (hl _)
  obtain ⟨ε, hε⟩ := h2
  refine ⟨e * l ^ p.val, ε, ?_⟩
  convert hε using 3 with s t
  refine Eq.trans ?_ (Problem.number_smul (o (x s t)) (u s t) _).symm
  by_cases h3 : (Q.problem fun _ _ => ()).number {z | z.2 ∈ W.between (fun _ => s) fun _ => t}
    (o (x s t)).sgn = 0
  · exact (congrArg _ h3).trans ((mul_zero _).trans ((congrArg _ h3).trans (mul_zero _)).symm)
  · have h4 := hp.eq_of_number_ne_zero (x := x s t) (fun z hz => (hx s t).le hz) h3
    rw [finrank_zero_of_subsingleton, add_zero, Nat.cast_zero] at h4
    have h5 : l ^ (d₁ s).val * l ^ (d₀ t).val = l ^ p.val := by
      have h5 : p + (d₁ s + d₀ t) = 0 := (congrArg (p + ·) ((Fintype.sum_sum_type _).trans
        (congrArg₂ (· + ·) (Fin.sum_univ_one _) (Fin.sum_univ_one _)))).symm.trans h4
      obtain rfl | rfl := Int.units_eq_one_or l
      · simp
      · exact (by decide : ∀ a b p : ZMod 2, p + (a + b) = 0 →
          (-1 : ℤˣ) ^ a.val * (-1) ^ b.val = (-1) ^ p.val) _ _ _ h5
    exact congrArg (fun v : ℤˣ => (e * v : ℤˣ) * (_ : ℤ)) h5.symm

end FurtherProofs.Orbifold
