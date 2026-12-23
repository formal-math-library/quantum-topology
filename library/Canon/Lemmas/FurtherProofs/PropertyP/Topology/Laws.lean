/-
What is asked of a property of maps of closed three-manifolds to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Basic

/-!
# Laws for the visible fibres

A property of three maps `a`, `b`, `E` of closed three-manifolds to the circle, which is to mean
that the fibre of `E` over `1` is visible in instanton homology twisted by `a` and `b`, obeys three
laws: it depends only on `E` next to the fibre; it holds where `E` has no critical point; and it
passes from the double of the complement of the fibre to the manifold.

## Main definitions

* `FurtherProofs.PropertyP.HasDegree`
* `FurtherProofs.PropertyP.IsOddFibre`
* `FurtherProofs.PropertyP.IsCrossing`, `FurtherProofs.PropertyP.IsCollar`
* `FurtherProofs.PropertyP.IsFibreProperty`, `FurtherProofs.PropertyP.IsVisibility`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

section Curves

variable {X : Type*} [TopologicalSpace X]

/-- The map `f` to the circle has degree `n` along the closed curve `c`. -/
def HasDegree (f : X → ℂ) (c : ℝ → X) (n : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, θ (t + 1) = θ t + n) ∧
    ∀ t, f (c t) = exp (2 * Real.pi * θ t * I)

/-- A closed curve in the set `S`. -/
structure IsClosedCurve (S : Set X) (c : ℝ → X) : Prop where
  continuous : Continuous c
  periodic : Periodic c 1
  mem : ∀ t, c t ∈ S

/-- There are `m` closed curves in `S` and as many maps of `S` to the circle dual to them. -/
def HasDualCurves (S : Set X) (m : ℕ) : Prop :=
  ∃ (u : Fin m → X → ℂ) (c : Fin m → ℝ → X),
    (∀ i, ContinuousOn (u i) S ∧ (∀ x ∈ S, ‖u i x‖ = 1) ∧ IsClosedCurve S (c i)) ∧
      ∀ i j, HasDegree (u i) (c j) (if i = j then 1 else 0)

end Curves

section Fibre

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The maps `a`, `b`, `E` to the circle together have odd degree, and the fibre of `E` over `1` is
regular, connected and of genus at least two. -/
structure IsOddFibre (a b E : N → ℂ) : Prop where
  contMDiff_left : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ a
  contMDiff_right : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E
  norm_left : ∀ x, ‖a x‖ = 1
  norm_right : ∀ x, ‖b x‖ = 1
  norm_eq_one : ∀ x, ‖E x‖ = 1
  mfderiv_ne_zero : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0
  isConnected : IsConnected {x | E x = 1}
  hasDualCurves : HasDualCurves {x | E x = 1} 3
  surjective_mfderiv : ∀ x, E x = 1 → a x = -1 → b x = -1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => ((a y).im, (b y).im, (E y).im)) x)
  odd_ncard : Odd {x | E x = 1 ∧ a x = -1 ∧ b x = -1}.ncard

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The map `g` of a surface to the circle is `1` off a band around one closed curve, which does not
separate the surface and on which `b` has degree one. -/
structure IsCrossing (g b : S → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g
  norm_eq_one : ∀ s, ‖g s‖ = 1
  mfderiv_ne_zero : ∀ s, g s ≠ 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s ≠ 0
  isConnected : IsConnected {s | g s = 1}
  exists_curve : ∃ c, IsClosedCurve {s | g s = -1} c ∧ InjOn c (Ico 0 1) ∧
    range c = {s | g s = -1} ∧ HasDegree b c 1
  exists_degree_one : ∃ c, IsClosedCurve univ c ∧ HasDegree g c 1
  exists_handle : ∃ (w : S → ℂ) (c : ℝ → S), Continuous w ∧ (∀ s, ‖w s‖ = 1) ∧
    (∀ s, w s ≠ 1 → g s = 1) ∧ IsClosedCurve {s | g s = 1} c ∧ HasDegree w c 1

/-- A collar of the fibre of `E` over `1` by a surface. -/
structure IsCollar (E : N → ℂ) (J : S × ℝ → N) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  contMDiff : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J
  injOn : InjOn J (univ ×ˢ Ioo (-ρ) ρ)
  isLocalDiffeomorphAt : ∀ s, ∀ t ∈ Ioo (-ρ) ρ,
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J (s, t)
  apply_eq : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, E (J (s, t)) = exp (t * I)
  exists_eq : ∀ x, |arg (E x)| < ρ → ∃ s, J (s, arg (E x)) = x

end Fibre

/-- The laws for a property `V` of three maps of a closed oriented three-manifold to the circle that
only depends on the third next to its fibre over `1`, and holds where the third has no critical
point. -/
structure IsFibreProperty (V : ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop) : Prop where
  congr : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (_ : Manifold.Orientation (𝓡 3) N) {a b E E' : N → ℂ}, IsOddFibre a b E → IsOddFibre a b E' →
    (∀ x, E' x = 1 → E x = 1) → (∀ x, E x = 1 → E' =ᶠ[𝓝 x] E) → V N a b E' → V N a b E
  of_mfderiv_ne_zero : ∀ {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] (_ : Manifold.Orientation (𝓡 3) N) {a b E : N → ℂ}, IsOddFibre a b E →
    (∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) → V N a b E

/-- Besides, the property passes from the double of the complement of the fibre to the manifold: the
double carries a map `G` that next to both seams is a crossing map times a large odd power of the
angle. -/
structure IsVisibility (V : ∀ (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop) : Prop
    extends IsFibreProperty V where
  of_double : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (_ : Manifold.Orientation (𝓡 3) N) {a b E : N → ℂ}, IsOddFibre a b E →
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ},
    IsCollar E J ρ → ∀ {g g' : S → ℂ}, IsCrossing g (fun s => b (J (s, 0))) →
    IsCrossing g' (fun s => b (J (s, 0))) → ∀ {r : ℝ} (H : IsFold 3 E r), Real.pi - ρ < r →
    ∃ K, ∀ k ≥ K, ∀ G : H.Double → ℂ, IsOddFibre (a ∘ H.proj) (b ∘ H.proj) G →
      (∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * k + 1)) →
      (∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = g' s * H.angle y ^ (2 * k + 1)) →
      V H.Double (a ∘ H.proj) (b ∘ H.proj) G → V N a b E

end FurtherProofs.PropertyP
