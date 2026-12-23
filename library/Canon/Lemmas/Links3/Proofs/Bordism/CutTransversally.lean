import Canon.Lemmas.Bordism.Torus.ProductPullback
import Canon.Published3.Submanifold.Submersive

/-!
# Submanifolds cut transversally by two functions

The proofs on cells of bordisms cut a submanifold by a pair of functions over intervals.  They ask
that the functions be transversal over the intervals, at the points that the pair of functions
sends into the open box spanned by all the intervals.  This is the official condition for the part
of the submanifold over the box.

## Main results

* `transversal_iff`: the condition of the proofs in terms of the official one.
* `transversal_iff_of_inBox`: the two agree if the whole submanifold lies over the box.
-/

open Bundle HigherBord Published3.Submanifold

namespace Published3.Links.CutTransversally

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n a b : ℕ} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (I : Cuts a b)

/-- The points over the open box spanned by the intervals form an open set. -/
theorem isOpen_inBox (hf : Differentiable ℝ f) : IsOpen {v | I.InBox (f v)} := by
  simp only [Cuts.InBox, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const ((continuous_apply i).comp hf.continuous)).inter
      (isOpen_lt ((continuous_apply i).comp hf.continuous) continuous_const)

/-- The part of the submanifold over the open box spanned by the intervals. -/
def overBox (hf : Differentiable ℝ f) : {M : Set V // IsSubmanifold n M} :=
  ⟨N.carrier ∩ {v | I.InBox (f v)},
    StructuredSubset.isSubmanifold_inter_open N.isSubmanifold (isOpen_inBox I hf)⟩

/-- **Transversality over the intervals** in the sense of the proofs is the official condition for
the part of the submanifold over the open box spanned by the intervals. -/
theorem transversal_iff (hf : Differentiable ℝ f) :
    N.Transversal f I ↔ IsCutTransversally (overBox N I hf) f fun i => (I.left i, I.right i) := by
  have hO := isOpen_inBox I hf
  have hT {v : V} (hv : I.InBox (f v)) :
      tangentSpace (overBox N I hf).1 v = tangentSpace N.carrier v :=
    tangentSpace_inter_of_isOpen hO hv
  have hd (i : Fin (1 + 1)) (v : V) : HasFDerivAt (fun y (m : Set.Ici i) => f y m)
      (ContinuousLinearMap.pi fun m : Set.Ici i =>
        (ContinuousLinearMap.proj (m : Fin (1 + 1))).comp (fderiv ℝ f v)) v :=
    hasFDerivAt_pi.2 fun m => hasFDerivAt_pi'.1 (hf v).hasFDerivAt m
  constructor
  · rintro h i j ⟨v, hv⟩ hl hr
    refine ⟨(hd i v).differentiableAt, fun w => ?_⟩
    obtain ⟨u, hu, hw⟩ := h i j v hv.1 hv.2 hl hr fun m => if hm : i ≤ m then w ⟨m, hm⟩ else 0
    refine ⟨u, (hT hv.2).symm ▸ hu, funext fun m => ?_⟩
    rw [(hd i v).fderiv]
    exact (hw m m.2).trans (dif_pos m.2)
  · intro h i j v hv hv' hl hr w
    obtain ⟨-, h⟩ := h i j ⟨v, hv, hv'⟩ hl hr
    obtain ⟨u, hu, hw⟩ := h fun m => w m
    refine ⟨u, hT hv' ▸ hu, fun m hm => ?_⟩
    rw [(hd i v).fderiv] at hw
    exact congrFun hw ⟨m, hm⟩

/-- If the pair of functions maps the whole submanifold into the open box, the transversality of the
proofs is the official condition. -/
theorem transversal_iff_of_inBox (hf : Differentiable ℝ f) (h : ∀ v ∈ N.carrier, I.InBox (f v)) :
    N.Transversal f I ↔
      IsCutTransversally ⟨N.carrier, N.isSubmanifold⟩ f fun i => (I.left i, I.right i) := by
  have e : overBox N I hf = ⟨N.carrier, N.isSubmanifold⟩ :=
    Subtype.ext (Set.inter_eq_left.2 h)
  rw [transversal_iff N I hf, e]

end Published3.Links.CutTransversally
