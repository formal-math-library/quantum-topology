import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.FiniteGauge.BundleLine
import Canon.Lemmas.Links3.Proofs.FiniteGauge.Bundle
import Canon.Other.Proofs.TQFT.FiniteGauge.Action

/-!
# Labellings of a principal bundle and choices of points

An equivariant labelling of the total space of a principal bundle by the group and a choice of a
point in every fibre are the same thing: the chosen points are those with the label `1`.  Both are
used to pull group cochains back to singular cochains of the base, and the results are equal, as are
the prism cochains of two labellings.

## Main results

* `labellingEquiv`: labellings correspond to choices of points.
* `isCircleCocycle_iff`: the two notions of a group cocycle agree.
* `pullbackEval_eq_chainPhase`: the values of the pulled back cochains on chains are equal.
* `evalChain_labellingPrism_eq_chainPhase`: the same for the prism cochains.
-/

open MulOpposite AlgebraicTopology groupCohomology Simplicial
open Canon.FiniteGauge (CircleCochain IsCircleCocycle edgeLabels)

noncomputable section

namespace Published3.Links.GaugeBundle

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X]
  {P : Canon.FiniteGauge.PrincipalBundle G X} {n : ℕ}

/-- The point with the label `1` in every fibre, for an equivariant labelling. -/
def unitPoints (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) :
    ∀ x, (toOfficial P).proj ⁻¹' {x} := fun x =>
  ⟨op (ψ.1 (P.isQuotientCoveringMap.surjective x).choose)⁻¹ •
      (P.isQuotientCoveringMap.surjective x).choose,
    (P.proj_smul _ _).trans (P.isQuotientCoveringMap.surjective x).choose_spec⟩

/-- The chosen points have the label `1`. -/
theorem apply_unitPoints (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) (x : X) :
    ψ.1 (unitPoints ψ x : P.TotalSpace) = 1 :=
  (ψ.2 _ _).trans (mul_inv_cancel _)

/-- A point of the bundle is the chosen point of its fibre, moved by the label. -/
theorem op_smul_unitPoints (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) {x : X}
    {p : P.TotalSpace} (hp : P.proj p = x) :
    op (ψ.1 p) • (unitPoints ψ x : P.TotalSpace) = p := by
  obtain ⟨g, hg⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
    (hp.trans (unitPoints ψ x).2.symm)
  have hg' : op g.unop • (unitPoints ψ x : P.TotalSpace) = p := hg
  have h := ψ.2 g.unop (unitPoints ψ x : P.TotalSpace)
  rw [apply_unitPoints ψ x, one_mul, hg'] at h
  rw [h, hg']

/-- The labelling for which the chosen points have the label `1`. -/
def labelling (S : ∀ x, (toOfficial P).proj ⁻¹' {x}) (p : P.TotalSpace) : G :=
  unop (P.isQuotientCoveringMap.fiberEquivGroup (S (P.proj p)) ⟨p, rfl⟩)

/-- The label of a point moves the chosen point of its fibre to the point. -/
theorem op_labelling_smul (S : ∀ x, (toOfficial P).proj ⁻¹' {x}) (p : P.TotalSpace) :
    op (labelling S p) • (S (P.proj p) : P.TotalSpace) = p :=
  P.isQuotientCoveringMap.fiberEquivGroup_smul_self (S (P.proj p)) (e' := ⟨p, rfl⟩)

/-- The label of a point is the only group element that moves the chosen point to the point. -/
theorem labelling_eq_of_smul (S : ∀ x, (toOfficial P).proj ⁻¹' {x}) {x : X} {p : P.TotalSpace}
    {g : G} (h : op g • (S x : P.TotalSpace) = p) : labelling S p = g := by
  obtain rfl : P.proj p = x := by rw [← h, P.proj_smul]; exact (S x).2
  exact op_injective (P.isQuotientCoveringMap.isCancelSMul.right_cancel' _ _ _
    ((op_labelling_smul S p).trans h.symm))

/-- The labelling of a choice of points is equivariant. -/
theorem isLabelling_labelling (S : ∀ x, (toOfficial P).proj ⁻¹' {x}) :
    P.IsLabelling (labelling S) := fun g p =>
  labelling_eq_of_smul S (x := P.proj p) (by rw [op_mul, mul_smul, op_labelling_smul])

variable (P) in
/-- Equivariant labellings of a bundle correspond to choices of a point in every fibre. -/
def labellingEquiv :
    {ψ : P.TotalSpace → G // P.IsLabelling ψ} ≃ ∀ x, (toOfficial P).proj ⁻¹' {x} where
  toFun := unitPoints
  invFun S := ⟨labelling S, isLabelling_labelling S⟩
  left_inv ψ := Subtype.ext (funext fun p => labelling_eq_of_smul _ (op_smul_unitPoints ψ rfl))
  right_inv S := funext fun x => Subtype.ext (by
    have h1 : labelling S (S x : P.TotalSpace) = 1 :=
      labelling_eq_of_smul S (by rw [op_one, one_smul])
    have h : op (labelling S (S x : P.TotalSpace)) • _ = _ :=
      op_smul_unitPoints ⟨labelling S, isLabelling_labelling S⟩ (S x).2
    rwa [h1, op_one, one_smul] at h)

/-- The transport of the bundle along a path, relative to the points with the label `1`, is the
quotient of the labels at the two ends of a lift of the path. -/
theorem transport_unitPoints (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) {x y : X}
    (γ : Path x y) {Γ : unitInterval → P.TotalSpace} (hΓ : Continuous Γ)
    (h : ∀ t, P.proj (Γ t) = γ t) :
    (toOfficial P).transport (unitPoints ψ) γ = ψ.1 (Γ 0) * (ψ.1 (Γ 1))⁻¹ := by
  have h0 := op_smul_unitPoints ψ ((h 0).trans γ.source)
  have h1 := op_smul_unitPoints ψ ((h 1).trans γ.target)
  rw [FiniteGauge.PrincipalBundleB.transport_eq_iff,
    P.isQuotientCoveringMap.isCoveringMap.monodromy_mk_eq_of_lift γ (unitPoints ψ x)
      (Γ := fun t => op (ψ.1 (Γ 0))⁻¹ • Γ t)
      ((P.isQuotientCoveringMap.continuous_const_smul _).comp hΓ)
      (fun t => (P.proj_smul _ _).trans (h t))
      (by rw [op_inv, inv_smul_eq_iff]; exact h0.symm),
    smul_smul, ← op_mul, inv_mul_cancel_left, op_inv, inv_smul_eq_iff]
  exact h1.symm

/-- The transport along an edge of a singular simplex is the quotient of the labels at its ends. -/
theorem edgeValue_unitPoints (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ})
    (σ : Canon.SingularSimplex X n) (i j : Fin (n + 1)) :
    ((toOfficial P).toPathTransport (unitPoints ψ)).edgeValue (SingularSimplex.ofMap σ) i j =
      P.vertexLabels ψ.1 σ i * (P.vertexLabels ψ.1 σ j)⁻¹ := by
  refine (transport_unitPoints ψ (SingularSimplex.vertexPath (SingularSimplex.ofMap σ) i j)
    (Γ := fun t => P.lift σ (SingularSimplex.stdVertexPath i j t)) (by fun_prop)
    fun t => P.proj_lift σ _).trans ?_
  simp [Canon.FiniteGauge.PrincipalBundle.vertexLabels, Canon.simplexVertex]

/-- The cochain pulled back along a labelling is the cochain of the chosen points. -/
theorem transportCochain_unitPoints (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ})
    (f : CircleCochain G n) (σ : Canon.SingularSimplex X n) :
    (toOfficial P).transportCochain (unitPoints ψ) (fun g => (f g).toMul)
      (SingularSimplex.ofMap σ) = P.pullbackCochain f ψ.1 σ := by
  show f (fun i => ((toOfficial P).toPathTransport (unitPoints ψ)).edgeValue
    (SingularSimplex.ofMap σ) i.castSucc i.succ) = f _
  simp only [edgeValue_unitPoints]
  rfl

/-- The value of a cochain on a chain, in the two versions of singular chains. -/
theorem evalChain_otherChainEquiv {A : Type} [AddCommGroup A] {F : Canon.SingularSimplex X n → A}
    {φ : singularCochain X A n} (h : ∀ σ, φ (SingularSimplex.ofMap σ) = F σ)
    (z : singularChain X n) :
    Canon.evalChain F (otherChainEquiv X n z) = Finsupp.linearCombination ℤ φ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [otherChainEquiv_single_ofMap, map_zsmul, Canon.evalChain_toChain,
      Finsupp.linearCombination_single, h]

/-- The value on a chain of the cochain pulled back along a labelling is the value of the cochain
of the chosen points. -/
theorem pullbackEval_eq_chainPhase (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ})
    (f : CircleCochain G n) (z : singularChain X n) :
    (P.pullbackEval f ψ.1 (otherChainEquiv X n z)).toMul =
      FiniteGauge.chainPhase
        ((toOfficial P).transportCochain (unitPoints ψ) fun g => (f g).toMul) z :=
  congrArg Additive.toMul (evalChain_otherChainEquiv (transportCochain_unitPoints ψ f) z)

/-- The group element by which the points of one labelling differ from those of another is the
quotient of the labels of any point of the fibre. -/
theorem gaugeDiff_unitPoints (ψ ψ' : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) {x : X}
    {p : P.TotalSpace} (hp : P.proj p = x) :
    (toOfficial P).gaugeDiff (unitPoints ψ) (unitPoints ψ') x = ψ.1 p * (ψ'.1 p)⁻¹ := by
  have h := op_smul_unitPoints ψ hp
  have h' := op_smul_unitPoints ψ' hp
  rw [FiniteGauge.PrincipalBundleB.gaugeDiff_eq_iff, op_mul, mul_smul, h, op_inv,
    inv_smul_eq_iff]
  exact h'.symm

/-- The tuples of the prism between two tuples of labels, in the two versions. -/
theorem prismTuple_eq (a b : Fin (n + 1) → G) (c : G) (i : Fin (n + 1)) (k : Fin (n + 2)) :
    prismTuple (fun j => c * (a j)⁻¹) (fun j => c * (b j)⁻¹) i k =
      c * (Canon.FiniteGauge.prismVertices a b i k)⁻¹ := by
  unfold prismTuple Canon.FiniteGauge.prismVertices
  by_cases h : (k : ℕ) ≤ (i : ℕ)
  · rw [if_pos (by rwa [Fin.le_def]), dif_pos h, Fin.predAbove_of_le_castSucc _ _ h]
    rfl
  · rw [if_neg (by rwa [Fin.le_def]), dif_neg h, Fin.predAbove_of_castSucc_lt _ _ (not_le.1 h)]
    rfl

/-- The prism cochain of two labellings is the prism cochain of the two choices of points. -/
theorem prism_unitPoints (ψ ψ' : {ψ : P.TotalSpace → G // P.IsLabelling ψ})
    (f : CircleCochain G (n + 1)) (σ : Canon.SingularSimplex X n) :
    ((toOfficial P).toPathTransport (unitPoints ψ)).prism (fun g => (f g).toMul)
      ((toOfficial P).gaugeDiff (unitPoints ψ) (unitPoints ψ')) (SingularSimplex.ofMap σ) =
      P.labellingPrism f ψ.1 ψ'.1 σ := by
  rw [PathTransport.prism_apply_eq_tuplePrism]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  have h1 : ((toOfficial P).toPathTransport (unitPoints ψ)).vertexLabel (SingularSimplex.ofMap σ) =
      fun j => P.vertexLabels ψ.1 σ 0 * (P.vertexLabels ψ.1 σ j)⁻¹ :=
    funext fun j => edgeValue_unitPoints ψ σ 0 j
  have h2 : ∀ j : Fin (n + 1), (toOfficial P).gaugeDiff (unitPoints ψ) (unitPoints ψ')
      (SingularSimplex.toMap (SingularSimplex.ofMap σ) (stdSimplex.vertex j)) =
        P.vertexLabels ψ.1 σ j * (P.vertexLabels ψ'.1 σ j)⁻¹ := fun j =>
    gaugeDiff_unitPoints ψ ψ' (p := P.lift σ (stdSimplex.vertex j))
      ((P.proj_lift σ _).trans (by rw [SingularSimplex.toMap_ofMap]))
  simp only [h1, h2, homogeneous, ofMul_toMul]
  congr 1
  funext k
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [prismTuple_eq, prismTuple_eq, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rfl

/-- The value on a chain of the prism cochain of two labellings is the value of the prism cochain
of the two choices of points. -/
theorem evalChain_labellingPrism_eq_chainPhase
    (ψ ψ' : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) (f : CircleCochain G (n + 1))
    (z : singularChain X n) :
    (Canon.evalChain (P.labellingPrism f ψ.1 ψ'.1) (otherChainEquiv X n z)).toMul =
      FiniteGauge.chainPhase (((toOfficial P).toPathTransport (unitPoints ψ)).prism
        (fun g => (f g).toMul) ((toOfficial P).gaugeDiff (unitPoints ψ) (unitPoints ψ'))) z :=
  congrArg Additive.toMul (evalChain_otherChainEquiv (prism_unitPoints ψ ψ' f) z)

/-- The two notions of a circle-valued group cocycle agree. -/
theorem isCircleCocycle_iff (f : CircleCochain G n) :
    IsCircleCocycle f ↔ IsMulCocycleOf (1 : G →* MulAut Circle) fun g => (f g).toMul := by
  refine funext_iff.trans (forall_congr' fun g => ?_)
  rw [← ofMul_eq_zero, ofMul_mulCoboundaryOf_one, inhomogeneousCochains.d_hom_apply]
  rfl

end Published3.Links.GaugeBundle
