/-
Connections on the trivial bundle over a domain from smooth forms, for the group of all matrices.
-/
import Canon.Gauge.DomainConnection
import Canon.Lemmas.Gauge.VectorSpace

/-!
# Connections on a domain from smooth forms

Every one-form with matrix values that is smooth on a set with unique derivatives is the form of a
connection `d + A` there, for the monoid of all matrices.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Published3.Gauge

open _root_.Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The connection `d + a` on `s`, for a one-form `a` that is smooth on `s`. -/
def connectionOn (hs : UniqueDiffOn ℝ s) (a : E → E →L[ℝ] 𝔸) (ha : ContDiffOn ℝ ∞ a s) :
    DomainConnection (⊤ : Submonoid 𝔸) s where
  form := s.indicator a
  uniqueDiffOn := hs
  smoothOn := ha.congr fun _ hx => indicator_of_mem hx a
  mem_lieAlgebra _ _ _ := mem_lieAlgebra_top _
  form_eq_zero _ hx := indicator_of_notMem hx a

/-- On `s` the form of the connection `d + a` is `a`. -/
theorem connectionOn_form (hs : UniqueDiffOn ℝ s) (a : E → E →L[ℝ] 𝔸) (ha : ContDiffOn ℝ ∞ a s)
    {x : E} (hx : x ∈ s) : (connectionOn hs a ha).form x = a x :=
  indicator_of_mem hx a

/-- The curvature of the connection `d + a` in terms of `a`. -/
theorem connectionOn_curvature (hs : UniqueDiffOn ℝ s) (a : E → E →L[ℝ] 𝔸)
    (ha : ContDiffOn ℝ ∞ a s) {x : E} (hx : x ∈ s) (u v : E) :
    (connectionOn hs a ha).curvature x u v =
      fderivWithin ℝ a s x u v - fderivWithin ℝ a s x v u + (a x u * a x v - a x v * a x u) := by
  have hd : fderivWithin ℝ (connectionOn hs a ha).form s x = fderivWithin ℝ a s x :=
    fderivWithin_congr (fun y hy => connectionOn_form hs a ha hy) (connectionOn_form hs a ha hx)
  simp only [DomainConnection.curvature, DomainConnection.partialDeriv, hd,
    connectionOn_form hs a ha hx]

/-- The one-form with the components `a μ` on a coordinate space. -/
def formOfComponents {ι : Type*} [Fintype ι] (a : ι → (ι → ℝ) → 𝔸) (x : ι → ℝ) :
    (ι → ℝ) →L[ℝ] 𝔸 :=
  ∑ μ, (ContinuousLinearMap.proj μ).smulRight (a μ x)

/-- The value of the one-form with the components `a μ`. -/
theorem formOfComponents_apply {ι : Type*} [Fintype ι] (a : ι → (ι → ℝ) → 𝔸) (x v : ι → ℝ) :
    formOfComponents a x v = ∑ μ, v μ • a μ x := by
  simp [formOfComponents]

/-- The value on a coordinate vector of the one-form with the components `a μ`. -/
theorem formOfComponents_single {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → (ι → ℝ) → 𝔸)
    (x : ι → ℝ) (μ : ι) : formOfComponents a x (Pi.single μ 1) = a μ x := by
  rw [formOfComponents_apply, Finset.sum_eq_single μ]
  · simp
  · intro ν _ h
    simp [h]
  · simp

/-- The one-form with smooth components is smooth. -/
theorem contDiffOn_formOfComponents {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)}
    {a : ι → (ι → ℝ) → 𝔸} (ha : ∀ μ, ContDiffOn ℝ ∞ (a μ) s) :
    ContDiffOn ℝ ∞ (formOfComponents a) s := by
  unfold formOfComponents
  exact ContDiffOn.sum fun μ _ => (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) 𝔸
    (ContinuousLinearMap.proj μ)).contDiff.comp_contDiffOn (ha μ)

/-- The connection with constant components `a μ` on a coordinate space. -/
def constantConnection {ι : Type*} [Fintype ι] (a : ι → 𝔸) :
    DomainConnection (⊤ : Submonoid 𝔸) (univ : Set (ι → ℝ)) :=
  connectionOn uniqueDiffOn_univ (formOfComponents fun μ _ => a μ)
    (contDiffOn_formOfComponents fun _ => contDiffOn_const)

/-- The form of a connection with constant components. -/
theorem constantConnection_form {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → 𝔸) (x : ι → ℝ)
    (μ : ι) : (constantConnection a).form x (Pi.single μ 1) = a μ :=
  (congrArg (fun L : (ι → ℝ) →L[ℝ] 𝔸 => L (Pi.single μ 1))
    (connectionOn_form uniqueDiffOn_univ _ _ (mem_univ x))).trans
      (formOfComponents_single _ x μ)

/-- The curvature of a connection with constant components. -/
theorem constantConnection_curvature {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → 𝔸)
    (x : ι → ℝ) (μ ν : ι) :
    (constantConnection a).curvature x (Pi.single μ 1) (Pi.single ν 1) =
      a μ * a ν - a ν * a μ := by
  have h : fderivWithin ℝ (formOfComponents fun μ (_ : ι → ℝ) => a μ) univ x = 0 :=
    fderivWithin_const_apply (formOfComponents (fun μ (_ : ι → ℝ) => a μ) x)
  refine (connectionOn_curvature uniqueDiffOn_univ _ _ (mem_univ x) _ _).trans ?_
  rw [h, formOfComponents_single, formOfComponents_single]
  simp

end Published3.Gauge

end
