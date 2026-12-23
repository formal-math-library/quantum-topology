import Canon.Bordism.Ends
import Canon.Bordism.OneDim.Duality
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.CylinderRecognition
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.OneManifold.Boundary
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Connected bordisms of dimension one

A connected oriented bordism of dimension one with an end point is an interval.  Which of its end
points is the first is read off from their signs, so two such bordisms with the same ends are
equivalent.

## Main results

* `Published2.Links.OneDimBordism.equiv_of_connectedSpace`: connected bordisms with the same ends.
-/

open BordismB Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.OneDimBordism

/-- The model of a point. -/
abbrev Pnt : Type := EuclideanSpace ℝ (Fin 0)

/-- A point of a manifold of dimension zero is an open submanifold. -/
theorem isLocalDiffeomorph_const (M : ClosedOrientedManifold 0) (x : M.carrier) :
    IsLocalDiffeomorph (𝓡 0) (𝓡 0) ∞ fun _ : Pnt => x := fun p => by
  have : DiscreteTopology M.carrier := discreteTopology_of_chartedSpace_euclidean_zero _
  have : DiscreteTopology Pnt := discreteTopology_of_chartedSpace_euclidean_zero _
  exact ⟨{ toFun := fun _ => x
           invFun := fun _ => 0
           source := Set.univ
           target := {x}
           map_source' := fun _ _ => rfl
           map_target' := fun _ _ => trivial
           left_inv' := fun _ _ => Subsingleton.elim _ _
           right_inv' := fun _ h => h.symm
           open_source := isOpen_univ
           open_target := isOpen_discrete _
           contMDiffOn_toFun := contMDiff_of_discreteTopology.contMDiffOn
           contMDiffOn_invFun := contMDiff_of_discreteTopology.contMDiffOn }, trivial,
    fun _ _ => rfl⟩

/-- At a positive point the orientation is the standard one. -/
theorem preserves_const_of_pos {M : ClosedOrientedManifold 0} {x : M.carrier}
    (h : pointSign M x = 1) :
    (Orientation.euclidean 0).Preserves M.orientation fun _ : Pnt => x := fun p => by
  have hloc := isLocalDiffeomorph_const M x p
  refine (Orientation.preservesAt_or_neg _ _
    (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right fun hneg => ?_
  have h1 := Orientation.toFun_eq_of_preservesAt_euclidean_zero hneg
  have h2 : M.orientation.toFun x = (Orientation.euclidean 0).toFun 0 := by
    by_contra hne
    rw [pointSign, if_neg hne] at h
    norm_num at h
  obtain rfl : p = 0 := Subsingleton.elim _ _
  exact Module.Ray.ne_neg_self _ (h2.trans h1.symm)

/-- At a negative point the orientation is the opposite one. -/
theorem preserves_const_of_neg {M : ClosedOrientedManifold 0} {x : M.carrier}
    (h : pointSign M x ≠ 1) :
    (-Orientation.euclidean 0).Preserves M.orientation fun _ : Pnt => x := fun p => by
  have hloc := isLocalDiffeomorph_const M x p
  have hbij := (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective
  refine (Orientation.preservesAt_or_neg _ _ hbij).resolve_right fun hneg => h ?_
  have h1 := Orientation.toFun_eq_of_preservesAt_euclidean_zero hneg
  obtain rfl : p = 0 := Subsingleton.elim _ _
  exact if_pos (neg_injective h1)

/-- Two collars of one end point of an interval have the same sign. -/
theorem ne_of_preserves {o : Orientation (𝓡 0) Pnt}
    {c c' : EuclideanHalfSpace 1 × Pnt → Set.Icc (0 : ℝ) 1}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ c) (hinj : Function.Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ c') (hinj' : Function.Injective c')
    (h : (halfLine.prod (-o)).Preserves (Orientation.icc 0 1) c)
    (h' : (halfLine.prod o).Preserves (Orientation.icc 0 1) c') :
    c (halfLineMk 0, 0) ≠ c' (halfLineMk 0, 0) := fun h0 => by
  obtain ⟨Φ, ε, hε, hΦ, -, hor⟩ := exists_diffeomorph_comp_collar_eq hc hinj hc' hinj'
    fun x => by rw [Subsingleton.elim x 0, h0]
  have h1 := ((hor _ _ h' (c (halfLineMk 0, 0))).comp (h (halfLineMk 0, 0))
    (Φ.contMDiff.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp)))
    |>.congr_of_eventuallyEq (g := c') (Filter.eventually_of_mem (setOf_coord_lt_mem_nhds hε 0) hΦ)
  rw [Orientation.prod_neg] at h1
  exact (h' (halfLineMk 0, 0)).not_neg (Orientation.preservesAt_neg_neg_iff.1
    (by rwa [Orientation.neg_neg]))

/-- The collar of a positive end point of an interval starts at `0`, that of a negative one at
`1`. -/
theorem collar_apply_zero {M : ClosedOrientedManifold 0}
    {c : EuclideanHalfSpace 1 × M.carrier → Set.Icc (0 : ℝ) 1}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ c) (hinj : Function.Injective c)
    (h : (halfLine.prod M.orientation).Preserves (Orientation.icc 0 1) c) (x : M.carrier)
    (hb : c (halfLineMk 0, x) = 0 ∨ c (halfLineMk 0, x) = 1) :
    c (halfLineMk 0, x) = if pointSign M x = 1 then 0 else 1 := by
  have hι := IsLocalDiffeomorph.prodMap
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
    (isLocalDiffeomorph_const M x)
  have hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ (c ∘ Prod.map id fun _ : Pnt => x) :=
    fun p => IsLocalDiffeomorphAt.comp _ _ (hι p) (hc _)
  have hdinj : Function.Injective (c ∘ Prod.map id fun _ : Pnt => x) := fun p q hpq =>
    Prod.ext (congrArg Prod.fst (hinj hpq) :) (Subsingleton.elim _ _)
  have hpres : ∀ o : Orientation (𝓡 0) Pnt, (o.Preserves M.orientation fun _ => x) →
      (halfLine.prod o).Preserves (Orientation.icc 0 1) (c ∘ Prod.map id fun _ : Pnt => x) :=
    fun o ho p => (h _).comp (Orientation.Preserves.prodMap (fun t => halfLine.preservesAt_id t) ho
      mdifferentiable_id ((isLocalDiffeomorph_const M x).mdifferentiable (by simp)) p)
      (hc.contMDiff.mdifferentiableAt (by simp)) (hι.contMDiff.mdifferentiableAt (by simp))
  split_ifs with hs
  · refine hb.resolve_right fun h1 => ne_of_preserves isLocalDiffeomorph_intervalOutCollar
      injective_intervalOutCollar hd hdinj preserves_intervalOutCollar_neg
      (hpres _ (preserves_const_of_pos hs)) (Eq.trans (Subtype.ext ?_) h1.symm)
    exact (coe_intervalOutCollar _).trans
      (by simp [collarProfile, halfLineCoord_mk_of_nonneg le_rfl])
  · refine hb.resolve_left fun h1 => ne_of_preserves hd hdinj isLocalDiffeomorph_intervalInCollar
      injective_intervalInCollar (hpres _ (preserves_const_of_neg hs)) preserves_intervalInCollar
      (Eq.trans h1 (Subtype.ext ?_))
    exact ((coe_intervalInCollar _).trans
      (by simp [collarProfile, halfLineCoord_mk_of_nonneg le_rfl])).symm

variable {M N : ClosedOrientedManifold 0}

/-- The incoming end points of a bordism lie on its boundary. -/
theorem isBoundaryPoint_inEnd (W : BordismB M N) (x : M.carrier) :
    (𝓡∂ 1).IsBoundaryPoint (W.inEnd x) := by
  have h : W.inEnd x ∈ (𝓡∂ (0 + 1)).boundary W.carrier :=
    W.boundary_eq ▸ Or.inl ⟨(halfLineMk 0, x), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  exact h

/-- The outgoing end points of a bordism lie on its boundary. -/
theorem isBoundaryPoint_outEnd (W : BordismB M N) (y : N.carrier) :
    (𝓡∂ 1).IsBoundaryPoint (W.outEnd y) := by
  have h : W.outEnd y ∈ (𝓡∂ (0 + 1)).boundary W.carrier :=
    W.boundary_eq ▸ Or.inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  exact h

/-- A connected bordism of dimension one with an end point is an interval, directed from the
positive incoming or negative outgoing end point to the other one. -/
theorem exists_diffeomorph_icc (W : BordismB M N) [ConnectedSpace W.carrier]
    (z : M.carrier ⊕ N.carrier) :
    ∃ e : W.carrier ≃ₘ^∞⟮𝓡∂ (0 + 1), 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      W.orientation.Preserves (Orientation.icc 0 1) e ∧
      (∀ x, e (W.inEnd x) = if pointSign M x = 1 then 0 else 1) ∧
      ∀ y, e (W.outEnd y) = if pointSign N y = 1 then 1 else 0 := by
  obtain ⟨e, he⟩ : ∃ e : Set.Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ (0 + 1)⟯ W.carrier,
      (Orientation.icc 0 1).Preserves W.orientation e := by
    rcases z with x | y
    · exact exists_diffeomorph_icc_preserves W.orientation (isBoundaryPoint_inEnd W x)
    · exact exists_diffeomorph_icc_preserves W.orientation (isBoundaryPoint_outEnd W y)
  have hb : ∀ w, (𝓡∂ 1).IsBoundaryPoint (M := W.carrier) w → e.symm w = 0 ∨ e.symm w = 1 :=
    fun w hw => by
      have h : e.symm w ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) :=
        (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (e.symm.isLocalDiffeomorph w)).1 hw
      rwa [boundary_Icc] at h
  have hs := he.diffeomorph_symm
  refine ⟨e.symm, hs, fun x => ?_, fun y => ?_⟩
  · exact collar_apply_zero (c := e.symm ∘ W.inCollar)
      (fun p => IsLocalDiffeomorphAt.comp _ _ (W.isLocalDiffeomorph_inCollar p)
        (e.symm.isLocalDiffeomorph _)) (e.symm.injective.comp W.injective_inCollar)
      (fun p => (hs _).comp (W.preserves_inCollar p) (e.symm.contMDiff.mdifferentiableAt (by simp))
        (W.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiableAt (by simp))) x
      (hb _ (isBoundaryPoint_inEnd W x))
  · refine (collar_apply_zero (M := N.reverse) (c := e.symm ∘ W.outCollar)
      (fun p => IsLocalDiffeomorphAt.comp _ _ (W.isLocalDiffeomorph_outCollar p)
        (e.symm.isLocalDiffeomorph _)) (e.symm.injective.comp W.injective_outCollar)
      (fun p => (hs _).comp (W.preserves_outCollar_neg p)
        (e.symm.contMDiff.mdifferentiableAt (by simp))
        (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiableAt (by simp))) y
      (hb _ (isBoundaryPoint_outEnd W y))).trans ?_
    have hneg : pointSign N.reverse y = -pointSign N y := pointSign_neg N y
    rcases pointSign_eq_one_or N y with h | h <;> simp [hneg, h]

/-- **Connected bordisms of dimension one** with the same end points are equivalent. -/
theorem equiv_of_connectedSpace (W W' : BordismB M N) [ConnectedSpace W.carrier]
    [ConnectedSpace W'.carrier] (z : M.carrier ⊕ N.carrier) : W.Equiv W' := by
  obtain ⟨e, he, hin, hout⟩ := exists_diffeomorph_icc W z
  obtain ⟨e', he', hin', hout'⟩ := exists_diffeomorph_icc W' z
  refine equiv_of_boundary (e.trans e'.symm) (he.diffeomorph_trans he'.diffeomorph_symm)
    (fun x => ?_) fun y => ?_
  · exact (e'.symm_apply_eq).2 ((hin x).trans (hin' x).symm)
  · exact (e'.symm_apply_eq).2 ((hout y).trans (hout' y).symm)

end Published2.Links.OneDimBordism
