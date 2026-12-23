/-
The official signs of regular solutions over a cobordism of links.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionSigns

/-!
# Signs of regular solutions over a cobordism

The official sign of an isolated solution over a cobordism of links with an arc is that of its
linearised equation, which is invertible, for coherent orientations over the orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.exists_hasTransportSign_iff_sgn`: **the
  sign of a regular solution**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm Orientation OrientsMoving bordered corner
  corner_bordered corner_apply readPath)

set_option maxSynthPendingDepth 3

/-- The sign of an operator without further unknowns and equations. -/
private theorem sign_eq_of_corner_eq {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {Z : Type*} [TopologicalSpace Z] {D : Z → A →L[ℝ] B}
    (o : Orientation D) (z : Z) {p q p' q' : ℕ} (hp : p = 0) (hq : q = 0) (hp' : p' = 0)
    (hq' : q' = 0) {S : A × (Fin p → ℝ) →L[ℝ] B × (Fin q → ℝ)}
    {S' : A × (Fin p' → ℝ) →L[ℝ] B × (Fin q' → ℝ)} (h : corner S = corner S') :
    o.sign z S = o.sign z S' := by
  subst hp hq hp' hq'
  refine congrArg _ (ContinuousLinearMap.ext fun x => Prod.ext ?_ (Subsingleton.elim _ _))
  obtain ⟨x, v⟩ := x
  obtain rfl : v = 0 := Subsingleton.elim _ _
  exact DFunLike.congr_fun h x

/-- An operator without further unknowns and equations is invertible with its corner. -/
theorem isInvertible_of_corner {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {S : A × (Fin 0 → ℝ) →L[ℝ] B × (Fin 0 → ℝ)}
    (h : (corner S).IsInvertible) : S.IsInvertible := by
  have h1 : S = (ContinuousLinearEquiv.prodUnique ℝ B (Fin 0 → ℝ)).symm.toContinuousLinearMap ∘L
      corner S ∘L (ContinuousLinearEquiv.prodUnique ℝ A (Fin 0 → ℝ)).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun ⟨x, v⟩ => Prod.ext ?_ (Subsingleton.elim _ _)
    obtain rfl : v = 0 := Subsingleton.elim _ _
    rfl
  rw [h1, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]
  exact h

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]}
  {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {f₁ f₀ : Form → ℝ} {u₁ u₀ : Fin 3 → ℍ[ℝ] → ℝ} {c : Fin 1 ⊕ Fin 1 → ℝ} {v₁ : N₁.UnitForm}
  {v₀ : N₀.UnitForm} {o₁ : N₁.Signs} {o₀ : N₀.Signs} {τ₁ : SliceDatum.LabelSigns v₁}
  {τ₀ : SliceDatum.LabelSigns v₀} {ε₁ ε₀ : ℝ} {ς₁ ς₀} {𝒮₁ : WeightedSpaces N₁ V₁ G₁}
  {𝒮₀ : WeightedSpaces N₀ V₀ G₀} {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ} {w : F.TwoForm}
  {J : Gram4} {P : Family F Unit}
  {d : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass → ZMod 2}
  {o : ∀ x, P.Signs (QuaternionBundle.Ends.withLimits W x)}

/-- **The official sign of a regular solution** over a cobordism is that of its linearised equation
for coherent orientations over the orbifold. -/
theorem QuaternionBundle.Ends.IsCoherent.exists_hasTransportSign_iff_sgn
    (ho : QuaternionBundle.Ends.IsCoherent W (fun _ => 0) d (fun | .inl _ => o₁ | .inr _ => o₀) P o)
    (hP : P.IsCylindrical W) (hl : P.metric () = 1)
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c) (h : IsCobordism V G A₀ R F r)
    (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁) (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
    (hN₁ : N₁.term.IsRegular) (hN₀ : N₀.term.IsRegular)
    (hw : w.IsOf V G R r J)
    (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (hτ₁ : SliceDatum.IsNormal v₁ o₁ τ₁) (hτ₀ : SliceDatum.IsNormal v₀ o₀ τ₀)
    (hς₁ : SliceDatum.AreContinuedSigns τ₁ ε₁ ς₁) (hς₀ : SliceDatum.AreContinuedSigns τ₀ ε₀ ς₀)
    (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀)
    (hσ₁ : 𝒮₁.AreFramingSigns R₁ M₁ r₁ f₁ u₁ v₁ ς₁ σ₁)
    (hσ₀ : 𝒮₀.AreFramingSigns R₀ M₀ r₀ f₀ u₀ v₀ ς₀ σ₀) {Q : ℝ → Form → Form}
    (hQ : IsPathTermOf F V R A₀ r Q (P.term ()))
    (hPt : ∀ ⦃A A' : X → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → A y = A' y) → P.term () A x = P.term () A' x) :
    ∃ e : ℤˣ, ∀ {β₁ β₀ : Form} {X₁ : {B // N₁.term.IsCritical B}}
      {X₀ : {B // N₀.term.IsCritical B}} {A : PairPath} {a : X → FormSpace},
      β₁ ∈ criticalSet V₁ G₁ M₁ f₁ → β₀ ∈ criticalSet V₀ G₀ M₀ f₀ →
      X₁.1 = toForm V₁ R₁ r₁ N₁.bundle (β₁ - M₁) → X₀.1 = toForm V₀ R₀ r₀ N₀.bundle (β₀ - M₀) →
      a ∈ QuaternionBundle.Ends.near W (fun | .inl _ => X₁ | .inr _ => X₀) →
      F.theory.IsField a → (∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) →
      (P.problem fun _ _ => ()).IsRegular ((), a) →
      ∀ {b₁ b₀ : Border PairPath PairPath} {τ : ℤ},
        (cylinderData V₁ G₁).IsFraming (endOperator V₁ G₁ f₁ u₁ β₁) b₁ →
        (cylinderData V₀ G₀).IsFraming (endOperator V₀ G₀ f₀ u₀ β₀) b₀ →
        (HasTransportSign V G Q J (fun T => b₁.transport (shift (-T)) (shift T)) b₀ A τ ↔
          τ = σ₁ β₁ b₁ * σ₀ β₀ b₀ * (e * (o (fun | .inl _ => ⟦X₁⟧ | .inr _ => ⟦X₀⟧)).sgn ((), a)
            ((P.problem fun _ _ => ()).linearization ((), a)))) := by
  obtain ⟨e, he⟩ := ho.exists_hasTransportSign_iff hP (l := ()) (fun x => by rw [hl]; rfl) hr h h₁
    h₀ hk₁ hk₀ hN₁ hN₀ hw hwv hτ₁ hτ₀ hς₁ hς₀ h𝒮₁ h𝒮₀ hσ₁ hσ₀
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded W
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  refine ⟨e, fun {β₁ β₀ X₁ X₀ A a} hβ₁ hβ₀ hX₁ hX₀ ha haf hAa hra {b₁ b₀ τ} hb₁ hb₀ => ?_⟩
  have h1 := h.isReadAs_operator hC hl hQ haf hAa
  have h2 : F.IsDiracOver (fun x => (r x).1) (P.operator () a) :=
    Family.exists_operator_eq_diracOperator hC hl hPt haf
  let b : Border PairPath PairPath := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hb : b.m = 0 ∧ b.n = 0 := ⟨rfl, rfl⟩
  have h3 := (Family.isRegular_iff haf hC).1 hra
  obtain ⟨S, hS⟩ := FloerAnalysis.Orientation.Realisation.exists_isExtension (R := 𝒮.realisation 0)
    (b := classBorder b) (fun j => j.elim0) (fun i => i.elim0) (P.operator () a)
  have h4 := he hβ₁ hβ₀ hX₁ hX₀ ha h1 h2 𝒮 (b := b) ⟨fun j => j.elim0, fun i => i.elim0⟩ hS
    (isInvertible_of_corner (hS.corner_eq.symm ▸ h3)) hb₁ hb₀ (τ := τ)
  simp only [Border.append_of_level_zero_left hb, Border.productSign_of_level_zero hb, one_mul]
    at h4
  rw [h4]
  refine iff_of_eq (congrArg (fun s : ℤ => τ = σ₁ β₁ b₁ * σ₀ β₀ b₀ * (e * s)) ?_)
  obtain ⟨L, hL, -⟩ := hra
  have h5 {x x' : ∀ k, (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) k).CriticalClass}
      (hx : x = x') (ha : a ∈ QuaternionBundle.Ends.withLimits W x) :
      (o x).sign ⟨((), a), ha⟩ S = (o x').sgn ((), a) L := by
    subst hx
    have h6 : (o x).sgn ((), a) L = (o x).signOf ⟨((), a), ha⟩ L := dif_pos ha
    exact (sign_eq_of_corner_eq (o x) _ rfl rfl Module.finrank_zero_of_subsingleton
      Module.finrank_zero_of_subsingleton (hS.corner_eq.trans ((hL.fieldOperator_eq haf).trans
        (corner_bordered L).symm))).trans h6.symm
  rw [hL.linearization_eq]
  exact h5 (funext fun k => by rcases k with k | k <;> rfl)
    (QuaternionBundle.Ends.near_subset W _ ha)

end Transport

end FurtherProofs.Orbifold
