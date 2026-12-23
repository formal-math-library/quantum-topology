/-
The I-orientations over a family of cobordisms of links, by the orientations of determinant lines.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.InstantonFloer.SobolevSections.TransportRays

/-!
# Orientations over a family of cobordisms and determinant lines

At a parameter of a family of cobordisms of links an almost complex structure orients the
determinant line of the linearised operator of the connection `A_θ` between the base points of the
two ends.  The framings of this operator that give the orientation are compared with complex
framings by continuous orientations of the determinant lines between.

## Main results

* `SingularInstanton.TranslationFamily.mem_complexOrientation_iff_exists_ray`: the orientation that
  an almost complex structure gives at a parameter.
-/

open scoped Topology Quaternion
open Set Filter Module Supplements.DeterminantLine

noncomputable section

namespace SingularInstanton.TranslationFamily

variable {N n₁ n₀ : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G J : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
  {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {τ : Fin N → ℝ}

/-- **The orientation that an almost complex structure gives over a family, by orientations of
determinant lines.**  Let `J τ` orient the cobordism at the parameter `τ`, and let `A` be the
connection `A_θ` there.  The operators `D^s_A` join `D_A` to the complex linear operator `D¹_A`.  A
framing `b` of `D_A` gives the orientation of `J τ` if and only if `D¹_A` has complex framings and,
for each of them, `f`, for all small weights and then all large `T`, there are orientations `ν r` of
the lines `det (ker D) ⊗ (det (coker D))^*` of the operators `D^{s_r}_A`, `0 ≤ r ≤ 1`, which depend
continuously on `r`, such that `b` followed by `b₁` at the time `-T` induces `ν 0`, and `f` followed
by `b₀` at the time `T` induces `ν 1`, up to the sign of the product of `b` and `b₁`.  Here `X` are
the Sobolev spaces of the cobordism, `K` is the orthogonal structure that `J τ` gives, and `D s` is
the operator `D^s_A`. -/
theorem mem_complexOrientation_iff_exists_ray {P' : ℝ → Form → Form} {S : Set (ℝ × ℍ[ℝ])}
    (hS : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S (lower I hI τ) (upper I hI τ) a₁ a₀)
    (hJ : IsOrientation (J τ) S (lower I hI τ) (upper I hI τ) J₁ J₀)
    {b₁ b₀ b : Border PairPath PairPath} {A : PairPath} (hA : A = baseConnection I hI A₀ a₁ a₀ τ)
    {X : SobolevData} (hX : X = cobordismSpaces (W τ) (G τ)) {K : Gram4}
    (hK : K = orthogonalStructure (J τ) (G τ) (lower I hI τ) (upper I hI τ) J₁.toFun J₀.toFun)
    {D : (ℝ → ℝ) → PairPath → PairPath} (hD : D = deformedOperator (W τ) (G τ) (P τ) K A) :
    b ∈ complexOrientation I hI W G P A₀ J a₁ J₁ a₀ J₀ b₁ b₀ τ ↔
      X.IsFraming (cobordismOperator (W τ) (G τ) (P τ) A) b ∧
      (∃ f, X.IsComplexFraming (D fun _ => 1) (oneFormStructure K) (valueStructure (G τ) K) f) ∧
      ∀ f, X.IsComplexFraming (D fun _ => 1) (oneFormStructure K) (valueStructure (G τ) K) f →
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
  subst hA hK hX
  exact (and_iff_right ⟨S, P', hS, hJ⟩).trans
    (and_congr_right fun _ => hasProductSign_iff_exists_ray rfl hD)

end SingularInstanton.TranslationFamily
