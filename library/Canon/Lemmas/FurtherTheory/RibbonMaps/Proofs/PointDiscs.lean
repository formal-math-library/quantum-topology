/-
Discs weighted by their multiplicity at a point, and the first derivative of the square.
-/
import Canon.Lemmas.FurtherTheory.RibbonMaps.DerivedCorners
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.WeightDiscs

/-!
# Discs weighted by points

A point off the circles gives each disc a weight modulo two, its multiplicity at the point.  The
discs of index one with this weight are a chain map.  For the two points beside each crossing of a
loop with the first family the sum of these maps is the action of the loop on the Floer complex
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 4.2.5).

## Main definitions

* `FurtherTheory.RibbonMaps.valueModTwo`: the value of a predicate modulo two.
* `FurtherTheory.RibbonMaps.pointDiscs`, `FurtherTheory.RibbonMaps.loopDiscs`: the discs of each
  multiplicity, weighted by one point and by finitely many.

## Main results

* `FurtherTheory.RibbonMaps.convolve_loopDiscs`: the chain map.
* `FurtherTheory.RibbonMaps.loopDiscs_eq_zero`: points that pair off in regions have no weight.
* `FurtherTheory.RibbonMaps.pointDiscs_add_eq`: two points with a potential.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RibbonMaps

/-- The integer that holds a predicate, modulo two. -/
def valueModTwo (M : ℤ → Prop) : ZMod 2 :=
  ((Classical.epsilon M : ℤ) : ZMod 2)

/-- A known value. -/
theorem valueModTwo_eq {M : ℤ → Prop} {n : ℤ} (hM : ∃! n, M n) (hn : M n) :
    valueModTwo M = (n : ZMod 2) := by
  rw [valueModTwo, hM.unique (Classical.epsilon_spec ⟨n, hn⟩) hn]

/-- **The values add up.** -/
theorem valueModTwo_add {M M' M'' : ℤ → Prop} (hM : ∃! n, M n) (hM' : ∃! n, M' n)
    (hM'' : ∃! n, M'' n) (h : ∀ m n, M m → M' n → M'' (m + n)) :
    valueModTwo M'' = valueModTwo M + valueModTwo M' := by
  obtain ⟨a, ha⟩ := hM.exists
  obtain ⟨b, hb⟩ := hM'.exists
  rw [valueModTwo_eq hM ha, valueModTwo_eq hM' hb, valueModTwo_eq hM'' (h _ _ ha hb), Int.cast_add]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The discs of index one of multiplicity `n` at `z`, weighted by their multiplicity at `p`. -/
def pointDiscs (α β : Fin d → Circle → S) (z p : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : Gen α β) (n : ℤ) : ZMod 2 :=
  weightDiscs α β z J (fun _ _ φ => valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) p φ))
    x y n

/-- The discs of index one of multiplicity `n` at `z`, weighted by the sum of their multiplicities
at finitely many points. -/
def loopDiscs {ι : Type*} [Fintype ι] (α β : Fin d → Circle → S) (z : S) (P : ι → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : Gen α β) (n : ℤ) : ZMod 2 :=
  ∑ i, pointDiscs α β z (P i) J x y n

/-- Discs that are not negative at `z` have no weight in negative multiplicities. -/
theorem loopDiscs_of_neg {ι : Type*} [Fintype ι] {α β : Fin d → Circle → S} {z : S} {P : ι → S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : Gen α β} (h : ∀ (t : Disc α β J x y) (n : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) z t.1.1 n → 0 ≤ n) {n : ℤ} (hn : n < 0) :
    loopDiscs α β z P J x y n = 0 := by
  have : IsEmpty (DiscLevels.LevelDisc α β z J x y n) := ⟨fun t => hn.not_ge (h t.1 n t.2)⟩
  exact Finset.sum_eq_zero fun i _ => finsum_of_isEmpty _

/-- **Points that pair off in regions have no weight.** -/
theorem loopDiscs_eq_zero {ι : Type*} [Fintype ι] {α β : Fin d → Circle → S} {z : S} {P : ι → S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hα : ∀ k, IsClosed (range (α k))) (hβ : ∀ k, IsClosed (range (β k))) {σ : ι → ι}
    (hσ : Function.Involutive σ) (hne : ∀ i, σ i ≠ i)
    (hP : ∀ i, P (σ i) ∈ connectedComponentIn (offCurves (range ∘ α) (range ∘ β)) (P i))
    (x y : Gen α β) (n : ℤ) : loopDiscs α β z P J x y n = 0 := by
  have heq : ∀ i, pointDiscs α β z (P (σ i)) J x y n = pointDiscs α β z (P i) J x y n := fun i => by
    refine finsum_congr fun t => congrArg valueModTwo (funext fun r => propext ?_)
    have hi : P i ∈ offCurves (range ∘ α) (range ∘ β) :=
      connectedComponentIn_nonempty_iff.1 ⟨_, hP i⟩
    obtain ⟨f, hf⟩ := exists_isDomain t.1.1.1
    rw [hf _ (connectedComponentIn_subset _ _ (hP i)), hf _ hi,
      hf.eq_of_mem_connectedComponentIn hα hβ hi (hP i)]
  exact Finset.sum_involution (fun i _ => σ i) (fun i _ => by rw [heq, CharTwo.add_self_eq_zero])
    (fun i _ _ => hne i) (fun i _ => Finset.mem_univ _) fun i _ => hσ i

variable {α β : Fin d → Circle → S} {z p : S} {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {G : Set (Gen α β)} [Finite G] (h : DiscLevels.Inputs α β z J G) (hα : IsCurveFamily α)
  (hβ : IsCurveFamily β) (hαβ : Crosses α β)

include h hα hβ hαβ

omit [Finite G] in
/-- **The potential of two points.**  Where the difference of the multiplicities at two points is
one of a function at the ends, the discs weighted by the two points are a commutator with the
counts. -/
theorem pointDiscs_add_eq {q : S} (hp : p ∈ offCurves (range ∘ α) (range ∘ β))
    (hq : q ∈ offCurves (range ∘ α) (range ∘ β)) {f : Gen α β → ℤ}
    (hf : ∀ (x y : Gen α β) (φ : Cls α β x y) (a b : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) p φ a →
      IsClassMultiplicity (range ∘ α) (range ∘ β) q φ b → a - b = f y - f x) (x y : G) (n : ℤ) :
    pointDiscs α β z p J x y n + pointDiscs α β z q J x y n =
      ((f x : ℤ) + f y : ZMod 2) * DiscLevels.count α β z J x y n := by
  have := h.finite _ x.2 _ y.2 n
  rw [← weightDiscs_one h hα hβ hαβ, pointDiscs, pointDiscs, weightDiscs, weightDiscs, weightDiscs,
    FloerTheory.SignedRectangles.levelCount, FloerTheory.SignedRectangles.levelCount,
    FloerTheory.SignedRectangles.levelCount, ← finsum_add_distrib (toFinite _) (toFinite _),
    mul_finsum' _ _ (toFinite _)]
  refine finsum_congr fun t => ?_
  obtain ⟨a, ha, hau⟩ := existsUnique_mult t.1.1.1 hp
  obtain ⟨b, hb, hbu⟩ := existsUnique_mult t.1.1.1 hq
  rw [valueModTwo_eq ⟨a, ha, hau⟩ ha, valueModTwo_eq ⟨b, hb, hbu⟩ hb, mul_one,
    sub_eq_iff_eq_add.1 (hf _ _ t.1.1.1 a b ha hb)]
  push_cast
  linear_combination (b - f x : ZMod 2) * CharTwo.two_eq_zero (R := ZMod 2)

/-- **The discs weighted by a point are a chain map.** -/
theorem convolve_pointDiscs (hp : p ∈ offCurves (range ∘ α) (range ∘ β)) (x v : G) (n : ℤ) :
    convolve (fun a b : G => pointDiscs α β z p J a b)
        (fun a b : G => DiscLevels.count α β z J a b) x v n +
      convolve (fun a b : G => DiscLevels.count α β z J a b)
        (fun a b : G => pointDiscs α β z p J a b) x v n = 0 := by
  let w := fun (a b : Gen α β) (φ : Cls α β a b) =>
    valueModTwo (IsClassMultiplicity (range ∘ α) (range ∘ β) p φ)
  have hu := fun {a b : Gen α β} (φ : Cls α β a b) => existsUnique_mult φ hp
  have key := sum_convolve_weightDiscs h hα hβ hαβ x v n ![w, fun _ _ _ => 1] ![fun _ _ _ => 1, w]
    (w x v) 1 (fun χ hχ => by simpa using valueModTwo_eq (hu χ) (hχ p hp)) fun y φ ψ => by
      simpa [w] using valueModTwo_add (hu φ) (hu ψ) (hu (juxtapose φ ψ)) fun m n hm hn =>
        isClassMultiplicity_juxtapose hp x.1.2 y.1.2 v.1.2 hm hn
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  rwa [show (fun a b : G => weightDiscs α β z J (fun _ _ _ => 1) a b) =
    fun a b : G => DiscLevels.count α β z J a b from
      funext fun a => funext fun b => funext (weightDiscs_one h hα hβ hαβ a b)] at key

/-- **The discs weighted by finitely many points are a chain map.** -/
theorem convolve_loopDiscs {ι : Type*} [Fintype ι] {P : ι → S}
    (hP : ∀ i, P i ∈ offCurves (range ∘ α) (range ∘ β)) (x v : G) (n : ℤ) :
    convolve (fun a b : G => loopDiscs α β z P J a b)
        (fun a b : G => DiscLevels.count α β z J a b) x v n +
      convolve (fun a b : G => DiscLevels.count α β z J a b)
        (fun a b : G => loopDiscs α β z P J a b) x v n = 0 := by
  refine (congrArg₂ (· + ·) (convolve_sum_left (fun i (a b : G) => pointDiscs α β z (P i) J a b) _
    x v n) (convolve_sum_right _ (fun i (a b : G) => pointDiscs α β z (P i) J a b) x v n)).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => convolve_pointDiscs h hα hβ hαβ (hP i) x v n

end FurtherTheory.RibbonMaps

end
