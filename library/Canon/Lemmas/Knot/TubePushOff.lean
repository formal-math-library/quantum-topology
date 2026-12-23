/-
The pair formed by a component of a link and the parallel push-off of a component.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy

/-!
# A component of a link and the push-off of a component

A tube `T` of a link `L` in a 3-manifold carries, beside each component `t ↦ T j (t, 0)`, the
curves `t ↦ T j (t, z)`, among them the parallel `t ↦ T j (t, 1)`.  The link formed by the `i`-th
component and the parallel of the `j`-th component is, for `i = j`, the pair
`Knot.Tube.corePair` whose linking number is the framing of the tube; for `i ≠ j` it is isotopic
to the link formed by the two components themselves.  Hence, when the framings of a link of the
3-sphere are read in a tube, all entries of the linking matrix are linking numbers of a
component with the parallel push-off of a component.

## Main definitions and results

* `Knot.Tube.pushPair T i j z`: the link with two components formed by the `i`-th component of
  `L` and the curve `t ↦ T j (t, z)`.
* `Knot.Tube.parallelPair T i j`: the link with two components formed by the `i`-th component of
  `L` and the parallel of the `j`-th component.  For `i = j` it is `Knot.Tube.corePair`
  (`Knot.Tube.parallelPair_self`).
* `Knot.Tube.exists_parallelPair_isotopic_sublink`: for `i ≠ j` it is isotopic to the sublink
  of `L` formed by the components `i` and `j`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The link with two components formed by the `i`-th component of a link and the curve
`t ↦ T j (t, z)` of a tube `T` beside its `j`-th component: the component labelled `0` is
`t ↦ T i (t, 0)` and the component labelled `1` is `t ↦ T j (t, z)`.  The two curves are
disjoint as soon as `i ≠ j` or `z ≠ 0`. -/
def pushPair (T : Tube L) (i j : Fin n) (z : ℂ) (h : i ≠ j ∨ z ≠ 0) : Link (𝓡 3) M 2 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun a t := T (![i, j] a) (t, ![0, z] a)
  contMDiff' _ := contMDiff_comp_curve (T.contMDiff _) contDiff_id contDiff_const
  periodic' _ t := T.periodic _ t _
  mfderiv_ne_zero' a t :=
    mfderiv_comp_ne_zero (T.contMDiff _) (hasDerivAt_id t) (hasDerivAt_const t (![0, z] a))
      (Or.inl one_ne_zero) (T.mfderiv_injective _ _)
  injective' a b _ _ hab := by
    obtain ⟨h1, h2, h3⟩ := T.injective hab
    refine ⟨?_, h3⟩
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      rcases h with h | h
      · exact h h1
      · exact h h2.symm
    · exfalso
      rcases h with h | h
      · exact h h1.symm
      · exact h h2
    · rfl

/-- The component labelled `0` of the pair is the `i`-th component of the link. -/
@[simp] theorem pushPair_zero (T : Tube L) (i j : Fin n) (z : ℂ) (h : i ≠ j ∨ z ≠ 0) (t : ℝ) :
    T.pushPair i j z h 0 t = L i t := by
  show T i (t, 0) = L i t
  rw [T.core]

/-- The component labelled `1` of the pair is the curve `t ↦ T j (t, z)` of the tube. -/
@[simp] theorem pushPair_one (T : Tube L) (i j : Fin n) (z : ℂ) (h : i ≠ j ∨ z ≠ 0) (t : ℝ) :
    T.pushPair i j z h 1 t = T j (t, z) := rfl

/-- The link with two components formed by the `i`-th component of a link and the parallel of
its `j`-th component with respect to a tube `T`: the component labelled `0` is `t ↦ T i (t, 0)`,
the `i`-th component of the link, and the component labelled `1` is `t ↦ T j (t, 1)`, the
parallel push-off of the `j`-th component. -/
def parallelPair (T : Tube L) (i j : Fin n) : Link (𝓡 3) M 2 :=
  T.pushPair i j 1 (Or.inr one_ne_zero)

/-- The component labelled `0` of the parallel pair is the `i`-th component of the link. -/
@[simp] theorem parallelPair_zero (T : Tube L) (i j : Fin n) (t : ℝ) :
    T.parallelPair i j 0 t = L i t :=
  T.pushPair_zero i j 1 _ t

/-- The component labelled `1` of the parallel pair is the parallel push-off `t ↦ T j (t, 1)` of the
`j`-th component. -/
@[simp] theorem parallelPair_one (T : Tube L) (i j : Fin n) (t : ℝ) :
    T.parallelPair i j 1 t = T j (t, 1) := rfl

/-- The pair of a component and its own parallel is `Knot.Tube.corePair`. -/
theorem parallelPair_self (T : Tube L) (i : Fin n) : T.parallelPair i i = T.corePair i := by
  refine Link.ext fun a t => ?_
  fin_cases a
  · rw [Fin.zero_eta, parallelPair_zero, corePair_zero]
  · rw [Fin.mk_one, parallelPair_one, corePair_one]
    rfl

/-- **Push-offs of other components do not matter.**  For two different components `i` and `j`
of a link with a tube `T`, the link formed by the `i`-th component and the parallel of the
`j`-th component is isotopic to the link formed by the two components themselves, the sublink
picked out by the injection `e` of `{0, 1}` with values `i` and `j`. -/
theorem exists_parallelPair_isotopic_sublink (T : Tube L) {i j : Fin n} (h : i ≠ j) :
    ∃ e : Fin 2 ↪ Fin n, e 0 = i ∧ e 1 = j ∧ (T.parallelPair i j).IsotopicB (L.sublink e) := by
  have he : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨⟨![i, j], he⟩, rfl, rfl, ?_⟩
  have hF : Link.IsSmoothFamily fun u : ℝ => T.pushPair i j (u : ℂ) (Or.inl h) := by
    intro a
    have h₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ => ![(0 : ℂ), ((x.1 : ℝ) : ℂ)] a := by
      fin_cases a
      · exact contDiff_const
      · exact Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact (T.contMDiff _).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 h₂))
  have h10 := Link.isotopic_of_isSmoothFamily hF 1 0
  have h1 : T.pushPair i j ((1 : ℝ) : ℂ) (Or.inl h) = T.parallelPair i j := by
    refine Link.ext fun a t => ?_
    show T (![i, j] a) (t, ![0, ((1 : ℝ) : ℂ)] a) = T (![i, j] a) (t, ![0, 1] a)
    rw [Complex.ofReal_one]
  have h0 : T.pushPair i j ((0 : ℝ) : ℂ) (Or.inl h) = L.sublink ⟨![i, j], he⟩ := by
    refine Link.ext fun a t => ?_
    show T (![i, j] a) (t, ![0, ((0 : ℝ) : ℂ)] a) = L (![i, j] a) t
    rw [← T.core]
    fin_cases a <;> simp
  rwa [h1, h0] at h10

end Tube

end Knot
