/-
The sign of transport of framings over the cylinder on the 3-sphere, by the orientations of the
determinant lines.
-/
import Canon.InstantonFloer.CobordismMap
import Canon.Lemmas.Supplements.DeterminantLine.Transport

/-!
# Transport over the cylinder and determinant lines

Framings of the closures of operators over the cylinder on the 3-sphere orient the determinant lines
`det (ker D) ⊗ (det (coker D))^*`.  The sign of their transport along a family of operators compares
the orientation that the first framing gives, carried along the family, with the one that the second
framing gives.

## Main results

* `SingularInstanton.SobolevData.isTransportSign_iff_exists_ray`: the sign of transport.
* `SingularInstanton.hasProductSign_iff_exists_ray`: products of framings.
* `SingularInstanton.CobordismData.mem_complexOrientation_iff_exists_ray`: the orientation of a
  linearised operator that an almost complex structure gives.
-/

open scoped Topology
open Set Filter Module Supplements.DeterminantLine

noncomputable section

namespace SingularInstanton

/-- **The sign of transport by orientations of determinant lines.**  Along the operators `D T r`,
`0 ≤ r ≤ 1`, the framings `b T` and `b' T` differ by the sign `σ` if and only if, for all small
weights and then all large `T`, there are orientations `ν r` of the lines
`det (ker D) ⊗ (det (coker D))^*` of the closures of these operators, which depend continuously on
`r`, such that `b T` induces `ν 0` and `b' T` induces `σ` times `ν 1`. -/
theorem SobolevData.isTransportSign_iff_exists_ray {S : SobolevData}
    {D : ℝ → ℝ → PairPath → PairPath} {b b' : ℝ → Border PairPath PairPath} (σ : ℤˣ) :
    S.IsTransportSign D b b' σ ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop,
      ∃ (L : ℝ → SectionClass → SectionClass) (E F : Submodule ℝ SectionClass)
        (hL : ∀ r ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : E => L r u)
        (ν : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), Ray ℝ (Line (hL r hr) F)),
        (∀ r, L r = S.extend (D T r) ε) ∧
          (E : Set SectionClass) = ⋂ r ∈ Icc (0 : ℝ) 1, S.domain (D T r) ε ∧
          (F : Set SectionClass) = S.values ε ∧
          (classBorder (b T)).IsFraming (L 0) E F S.forms ∧
          (classBorder (b' T)).IsFraming (L 1) E F S.forms ∧
          IsContinuousOrientation S.forms ν ∧ IsInducedBy (classBorder (b T)) (ν 0 (by simp)) ∧
            IsInducedBy (classBorder (b' T)) (σ • ν 1 (by simp)) := by
  refine eventually_congr (.of_forall fun ε => eventually_atTop.symm.trans
    (eventually_congr (.of_forall fun T => (transportSign_iff_exists_submodule σ).trans ⟨?_, ?_⟩)))
  · rintro ⟨h₀, h₁, E, F, hL, ν, hE, hF, h⟩
    exact ⟨_, E, F, hL, ν, fun _ => rfl, hE, hF, hE ▸ hF ▸ h₀, hE ▸ hF ▸ h₁, h⟩
  · rintro ⟨L, E, F, hL, ν, h, hE, hF, h₀, h₁, h'⟩
    obtain rfl : L = fun r => S.extend (D T r) ε := funext h
    exact ⟨hE ▸ hF ▸ h₀, hE ▸ hF ▸ h₁, E, F, hL, ν, hE, hF, h'⟩

open scoped Quaternion in
/-- **Products of framings by orientations of determinant lines.**  The operators `D^s_A` join `D_A`
to the complex linear operator `D¹_A` of an orthogonal structure `J`.  The orientations of framings
`b`, `b₁` and `b₀` have the product `b b₁ = b₀` if and only if `D¹_A` has complex framings and, for
each of them, `f`, for all small weights and then all large `T`, there are orientations `ν r` of the
lines `det (ker D) ⊗ (det (coker D))^*` of the operators `D^{s_r}_A`, `0 ≤ r ≤ 1`, which depend
continuously on `r`, such that `b` followed by `b₁` at the time `-T` induces `ν 0`, and `f` followed
by `b₀` at the time `T` induces `ν 1`, up to the sign of the product of `b` and `b₁`.  Here `X` are
the Sobolev spaces, and `D s` is the operator `D^s_A`. -/
theorem hasProductSign_iff_exists_ray {W : ℝ → Set ℍ[ℝ]} {G J : Gram4} {P : ℝ → Form → Form}
    {A : PairPath} {b₁ b₀ b : Border PairPath PairPath} {X : SobolevData}
    (hX : X = cobordismSpaces W G) {D : (ℝ → ℝ) → PairPath → PairPath}
    (hD : D = deformedOperator W G P J A) :
    HasProductSign W G P J A {b} {b₁} {b₀} 1 ↔
      (∃ f, X.IsComplexFraming (D fun _ => 1) (oneFormStructure J) (valueStructure G J) f) ∧
      ∀ f, X.IsComplexFraming (D fun _ => 1) (oneFormStructure J) (valueStructure G J) f →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop,
          ∃ (L : ℝ → SectionClass → SectionClass) (E F : Submodule ℝ SectionClass)
            (hL : ∀ r ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : E => L r u)
            (ν : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), Ray ℝ (Line (hL r hr) F)),
            (∀ r, L r = X.extend (D (gluingCutoff T r)) ε) ∧
              (E : Set SectionClass) = ⋂ r ∈ Icc (0 : ℝ) 1, X.domain (D (gluingCutoff T r)) ε ∧
              (F : Set SectionClass) = X.values ε ∧
              (classBorder (b.append (b₁.transport (shift (-T)) (shift T)))).IsFraming
                (L 0) E F X.forms ∧
              (classBorder (f.append (b₀.transport (shift T) (shift (-T))))).IsFraming
                (L 1) E F X.forms ∧
              IsContinuousOrientation X.forms ν ∧
              IsInducedBy (classBorder (b.append (b₁.transport (shift (-T)) (shift T))))
                (ν 0 (by simp)) ∧
              IsInducedBy (classBorder (f.append (b₀.transport (shift T) (shift (-T)))))
                ((-1 : ℤˣ) ^ (b.m * (b₁.m + b₁.n)) • ν 1 (by simp)) := by
  subst hX hD
  refine Iff.trans (b := HasTransportSign W G P J
    (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A
    ((-1 : ℤˣ) ^ (b.m * (b₁.m + b₁.n)) : ℤˣ)) ?_
    ((and_iff_right (Int.isUnit_iff.1 (Units.isUnit _))).trans (and_congr_right fun _ =>
      forall₂_congr fun f _ => SobolevData.isTransportSign_iff_exists_ray _))
  have e : (((-1 : ℤˣ) ^ (b.m * (b₁.m + b₁.n)) : ℤˣ) : ℤ) = b.productSign b₁ * 1 := by
    simp [Border.productSign]
  rw [e]
  refine ⟨fun h => h b rfl b₁ rfl b₀ rfl, ?_⟩
  rintro h _ rfl _ rfl _ rfl
  exact h

open scoped Quaternion in
/-- **The orientation that an almost complex structure gives, by orientations of determinant
lines.**  The operators `D^s_A` join `D_A` to the complex linear operator `D¹_A`.  A framing `b` of
`D_A` gives the orientation of the almost complex structure if and only if `D¹_A` has complex
framings and, for each of them, `f`, for all small weights and then all large `T`, there are
orientations `ν r` of the lines `det (ker D) ⊗ (det (coker D))^*` of the operators `D^{s_r}_A`,
`0 ≤ r ≤ 1`, which depend continuously on `r`, such that `b` followed by `b₁` at the time `-T`
induces `ν 0`, and `f` followed by `b₀` at the time `T` induces `ν 1`, up to the sign of the product
of `b` and `b₁`.  Here `X` are the Sobolev spaces of the cobordism, `J` is the orthogonal structure
that `j` gives, and `D s` is the operator `D^s_A`. -/
theorem CobordismData.mem_complexOrientation_iff_exists_ray {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
    {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
    {J₀ : TangentField Γ₀.link} {S : Set (ℝ × ℍ[ℝ])} (c : CobordismData S a₁ a₀)
    (j : AlmostComplexStructure S J₁ J₀) {A : PairPath} {b₁ b₀ b : Border PairPath PairPath}
    {X : SobolevData} (hX : X = cobordismSpaces c.complement c.metric) {J : Gram4}
    (hJ : J = j.orthogonal c.metric) {D : (ℝ → ℝ) → PairPath → PairPath}
    (hD : D = deformedOperator c.complement c.metric c.perturbation J A) :
    b ∈ c.complexOrientation j A b₁ b₀ ↔
      X.IsFraming (cobordismOperator c.complement c.metric c.perturbation A) b ∧
      (∃ f, X.IsComplexFraming (D fun _ => 1) (oneFormStructure J) (valueStructure c.metric J) f) ∧
      ∀ f, X.IsComplexFraming (D fun _ => 1) (oneFormStructure J) (valueStructure c.metric J) f →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop,
          ∃ (L : ℝ → SectionClass → SectionClass) (E F : Submodule ℝ SectionClass)
            (hL : ∀ r ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : E => L r u)
            (ν : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), Ray ℝ (Line (hL r hr) F)),
            (∀ r, L r = X.extend (D (gluingCutoff T r)) ε) ∧
              (E : Set SectionClass) = ⋂ r ∈ Icc (0 : ℝ) 1, X.domain (D (gluingCutoff T r)) ε ∧
              (F : Set SectionClass) = X.values ε ∧
              (classBorder (b.append (b₁.transport (shift (-T)) (shift T)))).IsFraming
                (L 0) E F X.forms ∧
              (classBorder (f.append (b₀.transport (shift T) (shift (-T))))).IsFraming
                (L 1) E F X.forms ∧
              IsContinuousOrientation X.forms ν ∧
              IsInducedBy (classBorder (b.append (b₁.transport (shift (-T)) (shift T))))
                (ν 0 (by simp)) ∧
              IsInducedBy (classBorder (f.append (b₀.transport (shift T) (shift (-T)))))
                ((-1 : ℤˣ) ^ (b.m * (b₁.m + b₁.n)) • ν 1 (by simp)) := by
  subst hX hJ
  exact and_congr_right fun _ => hasProductSign_iff_exists_ray rfl hD

end SingularInstanton
