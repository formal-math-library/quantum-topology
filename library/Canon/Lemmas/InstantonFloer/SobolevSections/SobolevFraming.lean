/-
Framings of elliptic operators between weighted Sobolev spaces.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Elliptic

/-!
# Framings over the weighted Sobolev spaces

The closure of an elliptic operator of first order has the domain `exp(-ε t) L²₁`.  So the framings
of the operator, their relative signs and their transport are those of the operator from
`exp(-ε t) L²₁` to `exp(-ε t) L²`, for all small weights `ε`.

## Main results

* `SingularInstanton.SobolevData.isFraming_iff_sobolevSpace`,
  `SingularInstanton.SobolevData.isComplexFraming_iff_sobolevSpace`: framings.
* `SingularInstanton.SobolevData.hasRelSign_iff_sobolevSpace`: relative signs.
* `SingularInstanton.SobolevData.isTransportSign_iff_sobolevSpace`: transport.
-/

open scoped Topology
open Filter

namespace SingularInstanton.SobolevData

variable {S : SobolevData} {G : Gram4} {A : PairPath} (hS : S.IsRiemannian G)
include hS

private theorem domain_eq {ε : ℝ} {D : PairPath → PairPath} (h : S.IsElliptic G A ε D) :
    S.domain D ε = S.sobolevSpace G A ε :=
  h.domain_eq hS.isQuadratic_norm hS.isQuadratic_valueNorm hS.isOpenPart

/-- **Transport** along elliptic operators is that on the weighted Sobolev spaces. -/
theorem isTransportSign_iff_sobolevSpace {D : ℝ → ℝ → PairPath → PairPath}
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      S.IsElliptic G A ε (D T r)) {b b' : ℝ → Border PairPath PairPath} {s : ℤ} :
    S.IsTransportSign D b b' s ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop,
      TransportSign (fun r => S.extend (D T r) ε) (S.sobolevSpace G A ε) (S.values ε) S.forms
        (classBorder (b T)) (classBorder (b' T)) s := by
  refine eventually_congr (hD.mono fun ε h => (eventually_atTop.symm).trans
    (eventually_congr (h.mono fun T h => ?_)))
  rw [Set.iInter₂_congr fun r hr => domain_eq hS (h r hr),
    Set.biInter_const (Set.nonempty_Icc.2 zero_le_one)]

variable {D : PairPath → PairPath} (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), S.IsElliptic G A ε D)
  {b b' : Border PairPath PairPath}
include hD

/-- A **framing** of an elliptic operator is one on the weighted Sobolev spaces. -/
theorem isFraming_iff_sobolevSpace : S.IsFraming D b ↔ S.IsTestBorder b ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (classBorder b).IsFraming (S.extend D ε) (S.sobolevSpace G A ε)
      (S.values ε) S.forms :=
  and_congr_right fun _ => eventually_congr (hD.mono fun _ h => by rw [domain_eq hS h])

/-- A **complex framing** of an elliptic operator is one on the weighted Sobolev spaces. -/
theorem isComplexFraming_iff_sobolevSpace {J JT : PairPath → PairPath} :
    S.IsComplexFraming D J JT b ↔ S.IsTestBorder b ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (classBorder b).IsComplexFraming (S.extend D ε) (mapClass J) (mapClass JT)
        (S.sobolevSpace G A ε) (S.values ε) S.forms :=
  and_congr_right fun _ => eventually_congr (hD.mono fun _ h => by rw [domain_eq hS h])

/-- The **relative sign** of two borders over an elliptic operator is that on the weighted Sobolev
spaces. -/
theorem hasRelSign_iff_sobolevSpace {s : ℤ} : S.HasRelSign D b b' s ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    relSign (S.extend D ε) (S.sobolevSpace G A ε) (S.values ε) S.forms (classBorder b)
      (classBorder b') = s :=
  eventually_congr (hD.mono fun _ h => by rw [domain_eq hS h])

end SingularInstanton.SobolevData
