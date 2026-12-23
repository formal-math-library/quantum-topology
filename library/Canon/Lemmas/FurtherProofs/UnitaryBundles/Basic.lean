/-
Flat bundles of a compact group on a curve covered by the upper half-plane.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lie.Complexification
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Flat bundles

A curve in two charts is the quotient of the upper half-plane by a group if the functions on its
charts are the invariant functions with poles at the points over the complement.  A torsor on it under
the complexification of a compact group is the flat bundle of a representation of the group if it has a
point over every point of the half-plane that varies holomorphically, with poles in the same sense, and
changes by the representation.

## Main definitions

* `UnitaryBundles.HasPoles`: functions with poles of bounded order.
* `UnitaryBundles.IsChart`, `UnitaryBundles.Cover`: the half-plane over a chart and over a curve.
* `UnitaryBundles.Cover.IsPointed`: the first chart is the complement of one point.
* `UnitaryBundles.IsFlatFrame`, `UnitaryBundles.IsFlatAt`: flat bundles.
* `UnitaryBundles.smoothAt`: the functions of representations that are smooth at one of them.
-/

noncomputable section

open Filter Topology TensorProduct UpperHalfPlane
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped ContDiff MatrixGroups

namespace UnitaryBundles

/-- The function `u` is holomorphic off `D` and has poles of order at most `n` at the points
of `D`. -/
def HasPoles {D : Set ℍ} (n : ℕ) (u : {z // z ∉ D} → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, (∀ z, u z = f z.1) ∧ (∀ z : ℍ, z ∉ D → AnalyticAt ℂ f z) ∧
    ∀ z ∈ D, MeromorphicAt f z ∧ ((-n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z

variable {Γ : Type} [Group Γ]

/-- `D` consists of finitely many orbits of the group, and the values `v` off `D` make `A` the ring of
the invariant functions that are holomorphic off `D` and meromorphic at the points of `D`. -/
structure IsChart (j : Γ →* SL(2, ℝ)) (D : Set ℍ) {A : Type} [CommRing A] [Algebra ℂ A]
    (v : {z // z ∉ D} → A →ₐ[ℂ] ℂ) : Prop where
  exists_finite : ∃ S : Set ℍ, S.Finite ∧ S.Nonempty ∧ ∀ z, z ∈ D ↔ ∃ γ, j γ • z ∈ S
  apply_smul : ∀ γ (z z' : {z // z ∉ D}), j γ • z.1 = z' → v z' = v z
  exists_hasPoles : ∀ a, ∃ n, HasPoles n fun z => v z a
  existsUnique : ∀ n u, HasPoles n u →
    (∀ γ (z z' : {z // z ∉ D}), j γ • z.1 = z' → u z' = u z) → ∃! a, ∀ z, v z a = u z

/-- The two-chart curve `C` is the quotient of the upper half-plane by the group: the points off `D₀`
lie over the first chart, those off `D₁` over the second. -/
structure Cover (j : Γ →* SL(2, ℝ)) (C : TwoChartCurve ℂ) where
  /-- The points that do not lie over the first chart. -/
  D₀ : Set ℍ
  /-- The points that do not lie over the second chart. -/
  D₁ : Set ℍ
  /-- The values of the functions on the first chart. -/
  v₀ : {z // z ∉ D₀} → C.A₀ →ₐ[ℂ] ℂ
  /-- The values of the functions on the second chart. -/
  v₁ : {z // z ∉ D₁} → C.A₁ →ₐ[ℂ] ℂ
  /-- The values of the functions on the overlap. -/
  v : {z // z ∉ D₀ ∪ D₁} → C.A →ₐ[ℂ] ℂ
  isChart₀ : IsChart j D₀ v₀
  isChart₁ : IsChart j D₁ v₁
  isChart : IsChart j (D₀ ∪ D₁) v
  disjoint : Disjoint D₀ D₁
  apply_i₀ : ∀ z a, v z (C.i₀ a) = v₀ ⟨z, fun h => z.2 (.inl h)⟩ a
  apply_i₁ : ∀ z a, v z (C.i₁ a) = v₁ ⟨z, fun h => z.2 (.inr h)⟩ a

/-- The first chart is the complement of the orbit of `i`, where its coordinate has a pole of
order `d`. -/
structure Cover.IsPointed {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ} (U : Cover j C) (d : ℕ) :
    Prop where
  mem_iff : ∀ z, z ∈ U.D₀ ↔ ∃ γ, j γ • I = z
  pos : 0 < d
  exists_order : ∃ f : ℂ → ℂ, (∀ z, U.v₀ z C.t = f z.1) ∧
    meromorphicOrderAt f Complex.I = (-d : ℤ)

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K]

/-- The point `p g` of a torsor for a point `p` and an element `g` of the group. -/
def translatePoint {B : Type} [CommRing B] [Algebra ℂ B] {P : AffineTorsor ℂ A B} (p : P →ₐ[ℂ] ℂ)
    (g : WithConv (A →ₐ[ℂ] ℂ)) : P →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.lift p g.ofConv fun _ _ => Commute.all _ _).comp
    P.isAlgebraCoaction.algHom

/-- The points `σ z` of the torsor `P` over the points `v z` of its base are meromorphic in `z`, with
poles in `D`, and change by the representation `ρ`. -/
structure IsFlatFrame (j : Γ →* SL(2, ℝ)) (ι : K →* WithConv (A →ₐ[ℂ] ℂ)) (ρ : Γ →* K) {D : Set ℍ}
    {B : Type} [CommRing B] [Algebra ℂ B] (v : {z // z ∉ D} → B →ₐ[ℂ] ℂ) (P : AffineTorsor ℂ A B)
    (σ : {z // z ∉ D} → P →ₐ[ℂ] ℂ) : Prop where
  apply_algebraMap : ∀ z b, σ z (algebraMap B P b) = v z b
  exists_hasPoles : ∀ x, ∃ n, HasPoles n fun z => σ z x
  apply_smul : ∀ γ (z z' : {z // z ∉ D}), j γ • z.1 = z' → translatePoint (σ z') (ι (ρ γ)) = σ z

variable {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {R : Type} [CommRing R] [Algebra ℂ R]

/-- The member at the parameter `χ` of the family `T` of torsors is the flat bundle of `ρ`. -/
def Cover.IsFlatAt (U : Cover j C) (ι : K →* WithConv (A →ₐ[ℂ] ℂ)) (ρ : Γ →* K)
    (T : TwoChartTorsor A C R) (χ : R →ₐ[ℂ] ℂ) : Prop :=
  ∃ σ₀ σ₁ σ,
    IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift χ (U.v₀ z) fun _ _ => .all _ _) T.P₀ σ₀ ∧
    IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift χ (U.v₁ z) fun _ _ => .all _ _) T.P₁ σ₁ ∧
    IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift χ (U.v z) fun _ _ => .all _ _) T.P σ ∧
    (∀ z x, σ z (T.ι₀.toAlgHom x) = σ₀ ⟨z, fun h => z.2 (.inl h)⟩ x) ∧
    ∀ z x, σ z (T.ι₁.toAlgHom x) = σ₁ ⟨z, fun h => z.2 (.inr h)⟩ x

/-- Near `x₀` the function `f` is a smooth function of the coordinates `c`. -/
def IsSmoothIn {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : X → V) (x₀ : X)
    (f : X → ℂ) : Prop :=
  ∃ F : V → ℂ, ContDiffAt ℝ ∞ F (c x₀) ∧ ∀ᶠ x in comap c (𝓝 (c x₀)), f x = F (c x)

section

variable {X V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {c : X → V} {x₀ : X} {f f' : X → ℂ}

/-- Other coordinates may be used if the old ones are smooth in them. -/
theorem IsSmoothIn.of_comp {r : V → W} (hr : ContDiff ℝ ∞ r) (h : IsSmoothIn (r ∘ c) x₀ f) :
    IsSmoothIn c x₀ f := by
  obtain ⟨F, hF, e⟩ := h
  exact ⟨F ∘ r, ContDiffAt.comp (c x₀) hF hr.contDiffAt, e.filter_mono <|
    ((hr.continuous.tendsto (c x₀)).comp tendsto_comap).le_comap⟩

/-- Constants are smooth. -/
theorem isSmoothIn_const (a : ℂ) : IsSmoothIn c x₀ fun _ => a :=
  ⟨fun _ => a, contDiffAt_const, Eventually.of_forall fun _ => rfl⟩

/-- Products of smooth functions are smooth. -/
theorem IsSmoothIn.mul (h : IsSmoothIn c x₀ f) (h' : IsSmoothIn c x₀ f') :
    IsSmoothIn c x₀ (f * f') := by
  obtain ⟨F, hF, e⟩ := h
  obtain ⟨F', hF', e'⟩ := h'
  exact ⟨F * F', hF.mul hF', (e.and e').mono fun x h => congrArg₂ (· * ·) h.1 h.2⟩

/-- Sums of smooth functions are smooth. -/
theorem IsSmoothIn.add (h : IsSmoothIn c x₀ f) (h' : IsSmoothIn c x₀ f') :
    IsSmoothIn c x₀ (f + f') := by
  obtain ⟨F, hF, e⟩ := h
  obtain ⟨F', hF', e'⟩ := h'
  exact ⟨F + F', hF.add hF', (e.and e').mono fun x h => congrArg₂ (· + ·) h.1 h.2⟩

end

variable (ι : K →* WithConv (A →ₐ[ℂ] ℂ))

/-- The values of functions on the group at the elements given by a representation. -/
def coefficients (s : Finset (Γ × A)) (ρ : Γ →* K) (x : s) : ℂ :=
  (ι (ρ x.1.1)).ofConv x.1.2

omit [Group Γ] [CommRing A] [HopfAlgebra ℂ A] in
/-- The coefficients in a smaller set. -/
theorem contDiff_restrict {s s' : Finset (Γ × A)} (h : s ⊆ s') :
    ContDiff ℝ ∞ fun (v : s' → ℂ) (x : s) => v ⟨x, h x.2⟩ :=
  contDiff_pi.2 fun _ => contDiff_apply _ _ _

/-- The functions of a representation that are smooth at `ρ₀`: near `ρ₀` they are smooth functions of
finitely many coefficients. -/
def smoothAt (ρ₀ : Γ →* K) : Subalgebra ℂ ((Γ →* K) → ℂ) where
  carrier := {f | ∃ s, IsSmoothIn (coefficients ι s) ρ₀ f}
  algebraMap_mem' a := ⟨∅, isSmoothIn_const a⟩
  mul_mem' := by
    classical
    rintro f f' ⟨s, hf⟩ ⟨s', hf'⟩
    exact ⟨s ∪ s', .mul (.of_comp (contDiff_restrict Finset.subset_union_left) hf)
      (.of_comp (contDiff_restrict Finset.subset_union_right) hf')⟩
  add_mem' := by
    classical
    rintro f f' ⟨s, hf⟩ ⟨s', hf'⟩
    exact ⟨s ∪ s', .add (.of_comp (contDiff_restrict Finset.subset_union_left) hf)
      (.of_comp (contDiff_restrict Finset.subset_union_right) hf')⟩

/-- The value at a representation. -/
def evalAt (ρ₀ ρ : Γ →* K) : smoothAt ι ρ₀ →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) ρ).comp (smoothAt ι ρ₀).val

end UnitaryBundles
