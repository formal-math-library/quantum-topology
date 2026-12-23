/-
The right-handed trefoil separates odd from even Khovanov homology over the rationals.
-/
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Khovanov.Homology
import Canon.Khovanov.Odd.Homology
import Canon.Lemmas.Khovanov.Odd.ModTwoComparison
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Mathlib.Data.Fin.VecNotation

/-!
# The trefoil in the bidegree `(3, 7)`

The last chain group of the right-handed trefoil in quantum degree `7` is spanned by the three
circles of the last state.  In the even theory three generators map to the sums of two circles,
which span over `ℚ`; in the odd theory they map to multiples of differences, whose coefficients
sum to zero, whatever the arrows and signs.
-/

namespace KhovanovOdd

open Module Diagram Diagram.Example OddKhovanov KhovanovB

/-- The states of height two of the trefoil with all circles labelled `1`, and those of height
three with one circle labelled `x`: twice each of the latter is an integral combination of the
differentials of the former. -/
theorem exists_trefoil_combination :
    ∀ y : EnhancedState (trefoilCode false), y.height = 3 → y.qDegree = 4 →
      ∃ C ∈ ([![1, -1, -1], ![1, 1, 1], ![-1, -1, 1]] : List (Fin 3 → ℤ)),
        ∀ z : EnhancedState (trefoilCode false), ∑ r : Fin 3,
          C r * incidence (trefoilCode false)
            ⟨Function.update (fun _ => true) r false, fun _ => false⟩ z =
            if z = y then 2 else 0 := by
  decide +kernel

/-- The even Khovanov homology of the right-handed trefoil vanishes over `ℚ` at `(3, 7)`. -/
theorem subsingleton_homology_trefoil_three_seven :
    Subsingleton (KhovanovB.homology ℚ (trefoilCode false) (trefoilCodeOrientation false) 3 7) := by
  classical
  have hn : (Finset.univ.filter fun c : (trefoilCode false).Crossing =>
      (trefoilCode false).sign (trefoilCodeOrientation false) c = -1).card = 0 := by decide
  have hp : (Finset.univ.filter fun c : (trefoilCode false).Crossing =>
      (trefoilCode false).sign (trefoilCodeOrientation false) c = 1).card = 3 := by decide
  have key : Subsingleton (KhovanovB.bracketHomology ℚ (trefoilCode false) 3 4) := by
    refine Submodule.subsingleton_subquotient (Cyc := LinearMap.ker
      (KhovanovB.differential ℚ (trefoilCode false)) ⊓ bracketPiece ℚ (trefoilCode false) 3 4)
      (Bd := (bracketPiece ℚ (trefoilCode false) (3 - 1) 4).map
        (KhovanovB.differential ℚ (trefoilCode false))) ?_
    rintro f ⟨-, hf⟩
    rw [← Finset.univ_sum_single f]
    refine Submodule.sum_mem _ fun y _ => ?_
    by_cases hy : f y = 0
    · rw [hy, Pi.single_zero]
      exact Submodule.zero_mem _
    · obtain ⟨hh, hq⟩ := hf y hy
      obtain ⟨C, -, hC⟩ := exists_trefoil_combination y hh hq
      refine ⟨∑ r : Fin 3, ((C r : ℚ) * (f y / 2)) • Pi.single
        (⟨Function.update (fun _ => true) r false, fun _ => false⟩ :
          EnhancedState (trefoilCode false)) (1 : ℚ), Submodule.sum_mem _ fun r _ =>
            Submodule.smul_mem _ _ fun x hx => ?_, ?_⟩
      · obtain rfl : x = ⟨Function.update (fun _ => true) r false, fun _ => false⟩ := by
          by_contra h
          exact hx (Pi.single_eq_of_ne h _)
        revert r
        decide +kernel
      · funext z
        rw [KhovanovB.differential_apply]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        have h : ∀ r : Fin 3, (∑ x : EnhancedState (trefoilCode false), (C r : ℚ) * (f y / 2) *
            (Pi.single (⟨Function.update (fun _ => true) r false, fun _ => false⟩ :
              EnhancedState (trefoilCode false)) (1 : ℚ) :
                EnhancedState (trefoilCode false) → ℚ) x *
              ((incidence (trefoilCode false) x z : ℤ) : ℚ)) = (f y / 2) * ((C r *
            incidence (trefoilCode false)
              ⟨Function.update (fun _ => true) r false, fun _ => false⟩ z :
              ℤ) : ℚ) := by
          intro r
          rw [Finset.sum_eq_single
            (⟨Function.update (fun _ => true) r false, fun _ => false⟩ :
              EnhancedState (trefoilCode false))]
          · rw [Pi.single_eq_same]
            push_cast
            ring
          · intro x _ hx
            rw [Pi.single_eq_of_ne hx, mul_zero, zero_mul]
          · exact fun h => absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun r _ => h r, ← Finset.mul_sum, ← Int.cast_sum, hC z,
          Pi.single_apply]
        split_ifs <;> simp
  unfold KhovanovB.homology
  rw [hn, hp]
  exact key

/-- The sum of the coordinates of degree one at the state with all crossings smoothed by `1`. -/
noncomputable def topCircleSum (R : Type*) [CommRing R] (D : PD) :
    (∀ s, CircleExterior R D s) →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ : D.Circle (fun _ => true) => (1 : R)) ∘ₗ
    ExteriorAlgebra.ιInv ∘ₗ LinearMap.proj (fun _ => true)

/-- An edge map sends a chain of degree zero to a multiple of a difference of two circles, or to
a chain of degree zero, whose sum of coordinates of degree one is zero. -/
theorem topCircleSum_edgeHom_eq_zero {R : Type*} [CommRing R] {D : PD} (a : Arrows D)
    (e : OddKhovanov.Edge D) (r : R) (f : (∀ s, CircleExterior R D s))
    (hf : f e.source = algebraMap R _ r) : topCircleSum R D (edgeHom R a e f) = 0 := by
  classical
  have hone : ∀ t : D.State, ExteriorAlgebra.ιInv (algebraMap R (CircleExterior R D t) r) = 0 := by
    intro t
    simp [ExteriorAlgebra.ιInv, ExteriorAlgebra.toTrivSqZeroExt,
      TrivSqZeroExt.algebraMap_eq_inl]
  show Finsupp.linearCombination R (fun _ : D.Circle (fun _ => true) => (1 : R))
    (ExteriorAlgebra.ιInv (Pi.single (M := CircleExterior R D) e.target
      (edgeMap R a e (f e.source)) (fun _ => true))) = 0
  by_cases ht : (fun _ => true : D.State) = e.target
  · have hin : ∀ (u : D.State) (x : CircleExterior R D u) (t : D.State) (h : t = u),
        (∀ v : D.Circle u →₀ R, v = ExteriorAlgebra.ιInv x →
          Finsupp.linearCombination R (fun _ => (1 : R)) v = 0) →
        Finsupp.linearCombination R (fun _ : D.Circle t => (1 : R))
          (ExteriorAlgebra.ιInv (Pi.single (M := CircleExterior R D) u x t)) = 0 := by
      intro u x t h hx
      subst h
      rw [Pi.single_eq_same]
      exact hx _ rfl
    refine hin _ _ _ ht fun v hv => ?_
    subst hv
    rw [hf]
    unfold edgeMap
    split_ifs
    · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.commutes,
        LinearMap.mulLeft_apply, ← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul,
        splitDifference, circleGen, circleGen, ← map_sub, ExteriorAlgebra.ι_leftInverse, map_sub,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, sub_self, smul_zero]
    · rw [AlgHom.toLinearMap_apply, AlgHom.commutes, hone, map_zero]
  · rw [Pi.single_eq_of_ne ht, map_zero, map_zero]

/-- The odd Khovanov homology of the right-handed trefoil does not vanish over `ℚ` at `(3, 7)`,
for any arrows and any signs. -/
theorem nontrivial_homology_trefoil_three_seven (a : Arrows (trefoilCode false))
    (ε : OddKhovanov.Edge (trefoilCode false) → ℤˣ) :
    Nontrivial (OddKhovanov.homology ℚ (trefoilCode false) (trefoilCodeOrientation false)
      a ε 3 7) := by
  classical
  have hn : (Finset.univ.filter fun c : (trefoilCode false).Crossing =>
      (trefoilCode false).sign (trefoilCodeOrientation false) c = -1).card = 0 := by decide
  have hp : (Finset.univ.filter fun c : (trefoilCode false).Crossing =>
      (trefoilCode false).sign (trefoilCodeOrientation false) c = 1).card = 3 := by decide
  -- the chains of bidegree `(2, 7)` are of degree zero
  have hdeg : ∀ (s : (trefoilCode false).State) (k : ℕ),
      ((Finset.univ.filter fun c => s c = true).card : ℤ) - 0 = 3 - 1 →
      (Fintype.card ((trefoilCode false).Circle s) : ℤ) - 2 * k +
        (Finset.univ.filter fun c => s c = true).card + 3 - 2 * 0 = 7 → k = 0 := by
    intro s k h1 h2
    have hs : (Finset.univ.filter fun c => s c = true).card = 2 →
        Fintype.card ((trefoilCode false).Circle s) = 2 := by
      clear h1 h2
      revert s
      decide +kernel
    have := hs (by omega)
    omega
  have hzero : ∀ f ∈ chainPiece ℚ (trefoilCode false) (trefoilCodeOrientation false) (3 - 1) 7,
      topCircleSum ℚ (trefoilCode false) (OddKhovanov.differential ℚ a ε f) = 0 := by
    intro f hf
    simp only [OddKhovanov.differential, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hmem : f e.source ∈ (1 : Submodule ℚ (CircleExterior ℚ (trefoilCode false) e.source)) := by
      refine SetLike.le_def.1 (iSup₂_le fun k hk => ?_) (hf e.source (Set.mem_univ _))
      rw [hn, hp] at hk
      obtain rfl := hdeg e.source k hk.1 hk.2
      exact (pow_zero _).le
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 hmem
    rw [topCircleSum_edgeHom_eq_zero a e r f hr.symm, smul_zero]
  -- one circle of the last state is a cycle with sum one
  let d₀ : (trefoilCode false).Dart := (⟨0, by decide⟩, 0)
  let top : (trefoilCode false).State := fun _ => true
  let g : (∀ s, CircleExterior ℚ (trefoilCode false) s) :=
    LinearMap.single ℚ (CircleExterior ℚ (trefoilCode false)) top
    (circleGen ℚ (trefoilCode false) top d₀)
  have hg1 : topCircleSum ℚ (trefoilCode false) g = 1 := by
    show Finsupp.linearCombination ℚ (fun _ : (trefoilCode false).Circle top => (1 : ℚ))
      (ExteriorAlgebra.ιInv (Pi.single (M := CircleExterior ℚ (trefoilCode false)) top
        (ExteriorAlgebra.ι ℚ
          (Finsupp.single ((trefoilCode false).dartCircle top d₀) (1 : ℚ))) top)) = 1
    rw [Pi.single_eq_same, ExteriorAlgebra.ι_leftInverse, Finsupp.linearCombination_single,
      smul_eq_mul, mul_one]
  have hgd : OddKhovanov.differential ℚ a ε g = 0 := by
    simp only [OddKhovanov.differential, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hne : e.source ≠ top := fun h => Bool.false_ne_true (e.2.symm.trans (congrFun h _))
    show _ • LinearMap.single ℚ (CircleExterior ℚ (trefoilCode false)) e.target
      (edgeMap ℚ a e (g e.source)) = 0
    rw [show g e.source = 0 from Pi.single_eq_of_ne hne _, map_zero, map_zero, smul_zero]
  have hgp : g ∈ chainPiece ℚ (trefoilCode false) (trefoilCodeOrientation false) 3 7 := by
    refine single_mem_chainPiece (k := 1) _ ?_ ?_ ?_
    · unfold ExteriorAlgebra.exteriorPower
      rw [pow_one]
      exact ⟨_, rfl⟩
    · rw [hn]
      decide +kernel
    · rw [hn, hp]
      decide +kernel
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  have hmk : Submodule.Quotient.mk (p := ((chainPiece ℚ (trefoilCode false)
      (trefoilCodeOrientation false)
      (3 - 1) 7).map (OddKhovanov.differential ℚ a ε)).comap (LinearMap.ker
        (OddKhovanov.differential ℚ a ε) ⊓ chainPiece ℚ (trefoilCode false)
          (trefoilCodeOrientation false)
          3 7).subtype) ⟨g, hgd, hgp⟩ = 0 :=
    hsub.elim _ _
  obtain ⟨f, hf, hfg⟩ := (Submodule.Quotient.mk_eq_zero _).1 hmk
  have h1 := hzero f hf
  rw [show OddKhovanov.differential ℚ a ε f = g from hfg, hg1] at h1
  exact one_ne_zero h1

/-- The code with the under strands through the even darts is a diagram of the right-handed
trefoil: it is the mirror image of the code of the left-handed one, with the same directions. -/
theorem isDiagramOf_trefoilCode_false :
    (trefoilCode false).IsDiagramOf (trefoilCodeOrientation false) Knot.leftTrefoil.mirror := by
  have h := PD.isDiagramOf_trefoilCode_leftTrefoil.mirror
  revert h
  have hm : (trefoilCode true).mirror = trefoilCode false := by
    unfold PD.mirror trefoilCode
    congr 1
    funext d
    simp [PD.overOfOdd]
  suffices ∀ Q : PD, Q = trefoilCode false → ∀ o : Q.Orientation,
      (∀ d, o.out d = decide (d.2 = 2 ∨ d.2 = 3)) → Q.IsDiagramOf o Knot.leftTrefoil.mirror →
        (trefoilCode false).IsDiagramOf (trefoilCodeOrientation false) Knot.leftTrefoil.mirror from
    this _ hm _ fun _ => rfl
  rintro Q rfl ⟨out, h1, h2, l⟩ ho h
  obtain rfl : out = (trefoilCodeOrientation false).out := funext ho
  rwa [show (trefoilCodeOrientation false) = ⟨_, h1, h2, l⟩ from by
    unfold trefoilCodeOrientation
    congr 1
    funext i
    exact i.elim0]

end KhovanovOdd
