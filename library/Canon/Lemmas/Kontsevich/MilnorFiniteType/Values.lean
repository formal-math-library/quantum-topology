/-
The coefficients of the values on loops of representations of resolved string links.
-/
import Canon.Lemmas.FundamentalGroup.CocycleOfLoops
import Canon.Lemmas.Kontsevich.MilnorFiniteType.Graph
import Canon.Lemmas.Kontsevich.MilnorFiniteType.SeriesDegree
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Values on loops of the resolutions of a singular string link

For a singular string link `K`, let spaces `X z ε` be given, for a parameter `z` and a vertex
`ε` of the cube of its double points, that eventually contain every compact part of the space
around `K`, and on each a cocycle with values in power series with constant term `1`. The theorem
of this file says that then the coefficient of a word of length `d` in the value on a fixed loop
is eventually a function of `ε` of degree below `d`, provided that this holds on the meridians
and that the cocycles trivial on the meridians and unchanged through the double points are
trivial. The proof is by induction on `d`: modulo lower degree the coefficient is a cocycle with
values in an abelian group.

## Main definitions and results

* `TangleB.SingularStringLink.ResolvedValues`: the data.
* `TangleB.SingularStringLink.ResolvedValues.coeff_mem`: the degree bound.
-/

open Set Filter GradedCompletion FreeAlgebra CubeFunction
open scoped Topology

noncomputable section

namespace TangleB

namespace SingularStringLink

variable {m k : ℕ} {p : Fin m → ℝ}

/-- Spaces that eventually contain each compact part of the space around a singular string link,
with cocycles valued in the series with constant term `1`, for a parameter and each vertex of
the cube of double points. -/
structure ResolvedValues (K : SingularStringLink p k) (Z : Type) where
  /-- The filter of the parameter. -/
  filter : Filter Z
  /-- The space of a parameter and a vertex. -/
  space : Z → (Fin k → Bool) → Set (ℝ × ℝ × ℝ)
  /-- The cocycle of a parameter and a vertex. -/
  value : Z → (Fin k → Bool) → ∀ a b : ℝ × ℝ × ℝ, Path a b →
    (GradedCompletion (gradedPart ℂ (Fin m)))ˣ
  isCocycleOn : ∀ z ε, VanKampen.IsCocycleOn (space z ε) (value z ε)
  constant_eq_one : ∀ z ε (a : ℝ × ℝ × ℝ) (q : Path a a), (∀ t, q t ∈ space z ε) →
    wordCoeffL ℂ 1 (value z ε a a q : GradedCompletion (gradedPart ℂ (Fin m))) = 1
  eventually_subset : ∀ C : Set (ℝ × ℝ × ℝ), IsCompact C → C ⊆ K.space →
    ∀ᶠ z in filter, ∀ ε, C ⊆ space z ε

namespace ResolvedValues

variable {K : SingularStringLink p k} {Z : Type} (S : K.ResolvedValues Z) {o : ℝ × ℝ × ℝ}

/-- The family of the values of the cocycles on a loop. -/
def loopValue (q : Path o o) : Z → (Fin k → Bool) → GradedCompletion (gradedPart ℂ (Fin m)) :=
  fun z ε => (S.value z ε o o q : GradedCompletion (gradedPart ℂ (Fin m)))

/-- The loops `ea` and `eb` are conjugate, in the space of every vertex, by the loop `hp` or
`hm` chosen by the coordinate `j` of the vertex. -/
def Conjugate (j : Fin k) (ea eb hp hm : Path o o) : Prop :=
  ∀ᶠ z in S.filter, ∀ ε, S.value z ε _ _ ea * (if ε j then S.value z ε _ _ hp else
      S.value z ε _ _ hm) =
    (if ε j then S.value z ε _ _ hp else S.value z ε _ _ hm) * S.value z ε _ _ eb

/-- A path inside the space around the graph lies eventually in every space. -/
theorem eventually_mem {a b : ℝ × ℝ × ℝ} (q : Path a b) (hq : ∀ t, q t ∈ K.space) :
    ∀ᶠ z in S.filter, ∀ ε t, q t ∈ S.space z ε := by
  filter_upwards [S.eventually_subset (range q) (isCompact_range q.continuous)
    (range_subset_iff.2 hq)] with z hz ε t
  exact hz ε (mem_range_self t)

/-- The constant term of the values on a loop is eventually `1`. -/
theorem eventually_constant (q : Path o o) (hq : ∀ t, q t ∈ K.space) :
    ∀ᶠ z in S.filter, ∀ ε, wordCoeffL ℂ 1 (S.loopValue q z ε) = 1 := by
  filter_upwards [S.eventually_mem q hq] with z hz ε
  exact S.constant_eq_one z ε o q (hz ε)

/-- The values on a concatenation of loops are eventually the products. -/
theorem eventually_trans (q r : Path o o) (hq : ∀ t, q t ∈ K.space) (hr : ∀ t, r t ∈ K.space) :
    ∀ᶠ z in S.filter, ∀ ε, S.loopValue (q.trans r) z ε = (S.loopValue q * S.loopValue r) z ε := by
  filter_upwards [S.eventually_mem q hq, S.eventually_mem r hr] with z h1 h2 ε
  simp only [loopValue, Pi.mul_apply]
  rw [(S.isCocycleOn z ε).1 q r (h1 ε) (h2 ε), Units.val_mul]

/-- Homotopic loops have eventually the same values. -/
theorem eventually_eq_of_homotopic (q r : Path o o) (hq : ∀ t, q t ∈ K.space)
    (hr : ∀ t, r t ∈ K.space) (h : (q.subtypeMk hq).Homotopic (r.subtypeMk hr)) :
    ∀ᶠ z in S.filter, ∀ ε, S.loopValue q z ε = S.loopValue r z ε := by
  obtain ⟨F⟩ := h
  have hc : Continuous fun x => (F x : ℝ × ℝ × ℝ) := continuous_subtype_val.comp F.continuous
  filter_upwards [S.eventually_subset (range fun x => (F x : ℝ × ℝ × ℝ)) (isCompact_range hc)
    (range_subset_iff.2 fun x => (F x).2)] with z hz ε
  have hmem : ∀ x, (F x : ℝ × ℝ × ℝ) ∈ S.space z ε := fun x => hz ε (mem_range_self x)
  have hq' : ∀ t, q t ∈ S.space z ε := fun t => by simpa using hmem (0, t)
  have hr' : ∀ t, r t ∈ S.space z ε := fun t => by simpa using hmem (1, t)
  simp only [loopValue]
  rw [(S.isCocycleOn z ε).2 q r hq' hr' ⟨{
    toFun := fun x => ⟨(F x : ℝ × ℝ × ℝ), hmem x⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := fun s t ht => Subtype.ext (by
      rcases ht with rfl | rfl <;> simp) }⟩]

/-- **Degrees of the coefficients.** If the coefficients of the values on the loops `μ i` are
eventually constant, and every cocycle on the space around the graph with values in a commutative
group that is trivial on the `μ i` and takes the same value on conjugate loops is trivial on
loops, then the coefficient of a word of length `d` in the values on a loop is eventually a
function of degree at most `d - 1` of the vertex. -/
theorem coeff_mem (ho : o ∈ K.space) (μ : Fin m → Path o o) (hμ : ∀ i t, μ i t ∈ K.space)
    (hμc : ∀ i w, coeff w (S.loopValue (μ i)) ∈ evDegreeLE S.filter k ℂ 0)
    (hgen : ∀ (A : Type) [CommGroup A] (Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → A),
      VanKampen.IsCocycleOn K.space Φ → (∀ i, Φ _ _ (μ i) = 1) →
      (∀ j (ea eb hp hm : Path o o), (∀ t, ea t ∈ K.space) → (∀ t, eb t ∈ K.space) →
        (∀ t, hp t ∈ K.space) → (∀ t, hm t ∈ K.space) → S.Conjugate j ea eb hp hm →
        Φ _ _ ea = Φ _ _ eb) →
      ∀ q : Path o o, (∀ t, q t ∈ K.space) → Φ _ _ q = 1)
    (q : Path o o) (hq : ∀ t, q t ∈ K.space) (w : FreeMonoid (Fin m)) :
    coeff w (S.loopValue q) ∈ evDegreeLE S.filter k ℂ (w.length - 1) := by
  induction hd : w.length using Nat.strong_induction_on generalizing q w with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · obtain rfl : w = 1 := FreeMonoid.length_eq_zero.1 hd
      refine evDegreeLE_congr ?_ (evDegreeLE_of_mem (const_mem_degreeLE (1 : ℂ) 0))
      filter_upwards [S.eventually_constant q hq] with z hz
      funext ε
      exact (hz ε).symm
    have hlow : ∀ r : Path o o, (∀ t, r t ∈ K.space) →
        DegreeBelow S.filter d 0 (S.loopValue r) := fun r hr v _ hv => by
      rw [add_zero]
      exact ih v.length hv r hr v rfl
    set N := evDegreeLE S.filter k ℂ (d - 1) with hN
    let Φ₀ : Path o o → Multiplicative ((Z → (Fin k → Bool) → ℂ) ⧸ N) := fun r =>
      Multiplicative.ofAdd (Submodule.Quotient.mk (coeff w (S.loopValue r)))
    obtain ⟨Φ, hΦ, hΦq⟩ := VanKampen.exists_isCocycleOn_of_loops (X := K.space) ho
      (fun x hx => K.joinedIn_space ho hx) Φ₀
      (fun r s hr hs => by
        simp only [Φ₀, ← ofAdd_add]
        congr 1
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        refine evDegreeLE_congr ?_ (coeff_mul_sub_add_mem (S.eventually_constant r hr)
          (S.eventually_constant s hs) (hlow r hr) (hlow s hs) hd hd0)
        filter_upwards [S.eventually_trans r s hr hs] with z hz
        funext ε
        simp only [coeff, Pi.sub_apply, Pi.add_apply, hz ε])
      (fun r s hr hs h => by
        simp only [Φ₀]
        congr 1
        rw [Submodule.Quotient.eq]
        refine evDegreeLE_congr ?_ (zero_mem N)
        filter_upwards [S.eventually_eq_of_homotopic r s hr hs h] with z hz
        funext ε
        simp [coeff, hz ε])
    have h1 : Φ _ _ q = 1 := by
      refine hgen _ Φ hΦ (fun i => ?_) (fun j ea eb hp hm h1 h2 h3 h4 hc => ?_) q hq
      · rw [hΦq _ (hμ i)]
        simp only [Φ₀, ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
        exact evDegreeLE_mono (Nat.zero_le _) (hμc i w)
      · rw [hΦq _ h1, hΦq _ h2]
        simp only [Φ₀]
        congr 1
        rw [Submodule.Quotient.eq]
        refine coeff_sub_mem_of_mul_eq_mul
          (h := fun z ε => if ε j then S.loopValue hp z ε else S.loopValue hm z ε)
          ?_ (S.eventually_constant eb h2) (S.eventually_constant ea h1) ?_ (hlow eb h2)
          (hlow ea h1) ((hlow hp h3).ite j (hlow hm h4)) hd hd0
        · filter_upwards [hc] with z hz ε
          have := congrArg (Units.val) (hz ε)
          simp only [Units.val_mul] at this
          simp only [loopValue]
          split_ifs with hε <;> simpa [hε] using this
        · filter_upwards [S.eventually_constant hp h3, S.eventually_constant hm h4] with z z1 z2 ε
          split_ifs <;> [exact z1 ε; exact z2 ε]
    rw [hΦq q hq] at h1
    simp only [Φ₀, ofAdd_eq_one, Submodule.Quotient.mk_eq_zero] at h1
    exact h1

end ResolvedValues

end SingularStringLink

end TangleB
