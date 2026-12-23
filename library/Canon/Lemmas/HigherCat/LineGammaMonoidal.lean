import Canon.Lemmas.HigherCat.HoCatLine
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.MonoidNerve

/-!
# The Γ-object of the lines is a symmetric monoidal Segal space

The simplicial set `lineTuples m` of `m`-tuples of simplices of the nerve of the even and odd
lines is the nerve of the category of `m`-tuples of lines. It is strict Segal: a simplex is a
tuple of degrees with an additive labelling of the edges of the standard simplex by signs, and
such a labelling is determined by its values on the consecutive pairs, which are arbitrary. So
every value of the `Γ`-object `lineGamma` is a Segal space, and since its Segal maps are
bijections in every level, `lineGamma` is a symmetric monoidal Segal space.

## Main results

* `HigherCat.signCocycles.ext_steps`: an additive labelling is determined by its values on the
  consecutive pairs.
* `HigherCat.lineTuples.isStrictSegal`: the simplicial set of tuples is strict Segal.
* `HigherCat.isSymmetricMonoidal_lineGamma`: the `Γ`-object of the lines is a symmetric
  monoidal Segal space.
-/

namespace HigherCat

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-- An additive labelling is determined by its values on the consecutive pairs. -/
theorem signCocycles.ext_steps {l : ℕ} {d d' : signCocycles l}
    (h : ∀ i : Fin l, d.1 i.castSucc i.succ = d'.1 i.castSucc i.succ) : d = d' := by
  have h0 : ∀ a : Fin (l + 1), d.1 0 a = d'.1 0 a := by
    intro a
    induction a using Fin.induction with
    | zero => rw [signCocycles.apply_self, signCocycles.apply_self]
    | succ i ih => rw [← d.2 0 i.castSucc i.succ, ← d'.2 0 i.castSucc i.succ, ih, h i]
  have key : ∀ x y z : ZMod 2, x + y = z → y = x + z := by decide
  refine Subtype.ext (funext fun a => funext fun b => ?_)
  rw [key _ _ _ (d.2 0 a b), key _ _ _ (d'.2 0 a b), h0 a, h0 b]

/-- The simplicial set of `m`-tuples of simplices of the nerve of the lines is strict Segal: a
simplex is determined by the degrees of its first vertex and the signs of its consecutive
edges, and every path of edges is the spine of a simplex. -/
instance lineTuples.isStrictSegal (m : ℕ) : (lineTuples m).IsStrictSegal where
  segal n := by
    constructor
    · intro x x' h
      funext j
      refine Prod.ext ?_ (signCocycles.ext_steps fun i => ?_)
      · exact congrArg (fun p : (lineTuples m).Path n =>
          ((show Fin m → ZMod 2 × signCocycles 0 from p.vertex 0) j).1) h
      · exact congrArg (fun p : (lineTuples m).Path n =>
          lineEdgeSign ((show Fin m → ZMod 2 × signCocycles 1 from p.arrow i) j)) h
    · intro p
      let v : Fin (n + 1) → Fin m → ZMod 2 × signCocycles 0 := fun a => p.vertex a
      let e : Fin n → Fin m → ZMod 2 × signCocycles 1 := fun i => p.arrow i
      have hsrc : ∀ (i : Fin n) (j : Fin m), (e i j).1 = (v i.castSucc j).1 := fun i j =>
        congrArg (fun w : Fin m → ZMod 2 × signCocycles 0 => (w j).1) (p.arrow_src i)
      have htgt : ∀ (i : Fin n) (j : Fin m), (e i j).1 = (v i.succ j).1 := fun i j =>
        congrArg (fun w : Fin m → ZMod 2 × signCocycles 0 => (w j).1) (p.arrow_tgt i)
      have hdeg : ∀ (a : Fin (n + 1)) (j : Fin m), (v a j).1 = (v 0 j).1 := by
        intro a j
        induction a using Fin.induction with
        | zero => rfl
        | succ i ih => exact ((htgt i j).symm.trans (hsrc i j)).trans ih
      let x : Fin m → ZMod 2 × signCocycles n := fun j =>
        ((v 0 j).1, signCoboundary (Fin.partialSum fun i => lineEdgeSign (e i j)))
      refine ⟨x, SSet.Path.ext (funext fun a => ?_) (funext fun i => ?_)⟩
      · exact lineTuples_vertex_ext fun j => (hdeg a j).symm
      · have hi : ∀ j, (show Fin m → ZMod 2 × signCocycles 1 from
            ((lineTuples m).spine n x).arrow i) j = e i j := fun j => by
          refine Prod.ext ((hsrc i j).trans (hdeg i.castSucc j)).symm
            (signCocycles.ext_steps fun i' => ?_)
          obtain rfl : i' = 0 := Subsingleton.elim _ _
          have key : ∀ y z : ZMod 2, y + (y + z) = z := by decide
          change Fin.partialSum (fun i => lineEdgeSign (e i j)) i.castSucc +
            Fin.partialSum (fun i => lineEdgeSign (e i j)) i.succ = lineEdgeSign (e i j)
          rw [Fin.partialSum_succ]
          exact key _ _
        exact funext hi

/-- Every value of the Γ-object of the lines is a 1-fold Segal space. -/
theorem isNFoldSegal_lineGamma_obj (m : ℕ) : IsNFoldSegal (lineGamma.obj m) :=
  (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff _).2
    ⟨fun _ => discrete_kanComplex _,
      (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal (lineTuples m)).2 inferInstance⟩

/-- The Γ-object of the even and odd lines is a symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_lineGamma : IsSymmetricMonoidal lineGamma :=
  ⟨isNFoldSegal_lineGamma_obj, fun m k => isWeakEquivalence_pi_lift_gammaMonoid _ m k⟩

end HigherCat
