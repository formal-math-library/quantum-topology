/-
Bordisms of closed manifolds as bordisms with corners which have no sides.
-/
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.Links3.Proofs.Bordism.Equivalence

/-!
# Bordisms of closed manifolds as bordisms between bordisms

A closed manifold of dimension `m + 1` is a bordism from the empty manifold to itself, and a bordism
between two closed manifolds is a bordism with corners between these, without sides and without
corners.  Only the model changes: `[0, ∞) × ℝ^(m + 1)` is embedded in `[0, ∞) × ([0, ∞) × ℝ^m)` by
the exponential of one coordinate.

## Main definitions

* `Published3.Links.OrientedBordism.closedEnd M`: a closed manifold as a bordism from the empty
  manifold to itself.
* `Published3.Links.OrientedBordism.withoutSides V`: a bordism as a bordism between bordisms.

## Main results

* `Published3.Links.OrientedBordism.equiv_iff_withoutSides_equiv`: the two official notions of
  equivalence agree on these.
* `Published3.Links.OrientedBordism.isEquivalent_iff_twoBordism_equiv`: equivalence of bordisms in
  the proofs is the case without sides of `BordismB.TwoBordism.Equiv`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published3.Links.OrientedBordism

open BordismB (ClosedOrientedManifold halfLine TwoBordism)
open Manifold (OverHalfSpace ModelChange halfSpaceProdHomeomorph)

variable {m : ℕ}

/-- The half-space of dimension `m + 2` inside the model of manifolds with corners: the coordinate
of the half line first, and the exponential of the next coordinate. -/
def cornerChart (m : ℕ) : OpenPartialHomeomorph (EuclideanHalfSpace (m + 1 + 1))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) :=
  (halfSpaceProdHomeomorph (m + 1)).symm.toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod (EuclideanHalfSpace.expChart (m + 1)))

/-- It is defined everywhere. -/
theorem mem_cornerChart_source (x : EuclideanHalfSpace (m + 1 + 1)) :
    x ∈ (cornerChart m).source :=
  ⟨mem_univ _, mem_univ _, mem_univ _⟩

/-- It is smooth. -/
theorem contMDiffOn_cornerChart (m : ℕ) (n : WithTop ℕ∞) :
    ContMDiffOn (𝓡∂ (m + 1 + 1)) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) n (cornerChart m)
      (cornerChart m).source := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun y : EuclideanSpace ℝ (Fin (m + 1 + 1)) =>
      ((WithLp.toLp 2 fun _ => y.ofLp 0 : EuclideanSpace ℝ (Fin 1)),
        (WithLp.toLp 2 (update (Fin.tail y.ofLp) 0 (Real.exp (y.ofLp 1))) :
          EuclideanSpace ℝ (Fin (m + 1)))))
    (cornerChart m).continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk
    (contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2) (contDiff_piLp' 2 fun i => ?_))
  by_cases h : i = 0
  · subst h
    simpa using (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (1 : Fin (m + 1 + 1)))).exp
  · simpa [h, Fin.tail] using contDiff_piLp_apply (𝕜 := ℝ) 2 (i := i.succ)

/-- Its inverse is smooth. -/
theorem contMDiffOn_cornerChart_symm (m : ℕ) (n : WithTop ℕ∞) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1 + 1)) n (cornerChart m).symm
      (cornerChart m).target := by
  refine Manifold.contMDiffOn_of_model_eq (U := {y | 0 < y.2.ofLp 0})
    (Φ := fun y : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (m + 1)) =>
      (WithLp.toLp 2 (Fin.cons (y.1.ofLp 0) (update y.2.ofLp 0 (Real.log (y.2.ofLp 0))) :
        Fin (m + 1 + 1) → ℝ) : EuclideanSpace ℝ (Fin (m + 1 + 1))))
    (cornerChart m).symm.continuousOn ?_ ?_ fun x _ => rfl
  · refine contDiffOn_euclidean.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact ((contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (0 : Fin 1))).comp contDiff_fst).contDiffOn
    · simp only [Fin.cons_succ]
      by_cases h : j = 0
      · subst h
        simp only [update_self]
        exact ((contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (0 : Fin (m + 1)))).comp
          contDiff_snd).contDiffOn.log fun y hy => ne_of_gt hy
      · simp only [ne_eq, h, not_false_eq_true, update_of_ne]
        exact ((contDiff_piLp_apply (𝕜 := ℝ) 2 (i := j)).comp contDiff_snd).contDiffOn
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2

/-- A closed manifold of dimension `m + 1` as a bordism from the empty manifold to itself, on the
same points. -/
def closedEnd (M : ClosedOrientedManifold (m + 1)) :
    BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m) :=
  BordismB.ofClosed (OverHalfSpace (m + 1) M.carrier)
    (OverHalfSpace.orientation (m + 1) M.orientation)

/-- The identity from a closed manifold to the same bordism without ends. -/
def closedEndDiffeomorph (M : ClosedOrientedManifold (m + 1)) :
    M.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ (closedEnd M).carrier :=
  OverHalfSpace.diffeomorph (m + 1) M.carrier ∞

/-- The identity preserves the orientation. -/
theorem preserves_closedEndDiffeomorph (M : ClosedOrientedManifold (m + 1)) :
    M.orientation.Preserves (closedEnd M).orientation (closedEndDiffeomorph M) :=
  ModelChange.preserves_equiv (Manifold.contMDiffOn_expChart (m + 1) 1)
    (Manifold.contMDiffOn_expChart_symm (m + 1) 1) M.orientation

/-- The space of a bordism over the model of manifolds with corners. -/
abbrev OverCorner (V : Type) [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) V] : Type :=
  ModelChange (cornerChart m) V fun _ => mem_cornerChart_source _

instance (V : Type) [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) V]
    [IsManifold (𝓡∂ (m + 1 + 1)) ∞ V] :
    IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (OverCorner (m := m) V) :=
  ModelChange.isManifold _ _ (contMDiffOn_cornerChart m ∞) (contMDiffOn_cornerChart_symm m ∞) V _

/-- The identity onto the space over the model of manifolds with corners. -/
def OverCorner.diffeomorph (V : Type) [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) V] [IsManifold (𝓡∂ (m + 1 + 1)) ∞ V] :
    V ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ OverCorner (m := m) V :=
  ModelChange.diffeomorph _ _ (contMDiffOn_cornerChart m ∞) (contMDiffOn_cornerChart_symm m ∞) V _

variable {M N : ClosedOrientedManifold (m + 1)}

/-- A collar, read over the model of manifolds with corners. -/
def cornerCollar {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) V]
    [IsManifold (𝓡∂ (m + 1 + 1)) ∞ V] (c : EuclideanHalfSpace 1 × M.carrier → V) :
    EuclideanHalfSpace 1 × (closedEnd M).carrier → OverCorner (m := m) V :=
  OverCorner.diffeomorph V ∘ c ∘ Prod.map id (closedEndDiffeomorph M).symm

section Collar

variable {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) V]
  [IsManifold (𝓡∂ (m + 1 + 1)) ∞ V] {c : EuclideanHalfSpace 1 × M.carrier → V}

/-- Reading the source of a collar over the half-space is a diffeomorphism. -/
def sourceDiffeomorph (M : ClosedOrientedManifold (m + 1)) :
    (EuclideanHalfSpace 1 × (closedEnd M).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡 (m + 1))⟯ (EuclideanHalfSpace 1 × M.carrier) :=
  Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) _ ∞) (closedEndDiffeomorph M).symm

/-- A collar stays a local diffeomorphism. -/
theorem isLocalDiffeomorph_cornerCollar
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (m + 1))) (𝓡∂ (m + 1 + 1)) ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (cornerCollar c) := fun p =>
  (((sourceDiffeomorph M).isLocalDiffeomorph p).comp _ _ (hc _)).comp _ _
    ((OverCorner.diffeomorph V).isLocalDiffeomorph _)

/-- A collar stays injective. -/
theorem injective_cornerCollar (hc : Injective c) : Injective (cornerCollar c) :=
  (OverCorner.diffeomorph V).injective.comp (hc.comp (sourceDiffeomorph M).injective)

/-- The orientation of a bordism over the model of manifolds with corners. -/
abbrev cornerOrientation (o : Manifold.Orientation (𝓡∂ (m + 1 + 1)) V) :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (OverCorner (m := m) V) :=
  ModelChange.orientation (contMDiffOn_cornerChart m 1) (contMDiffOn_cornerChart_symm m 1) o

/-- A collar preserves the orientations as before. -/
theorem preserves_cornerCollar {o : Manifold.Orientation (𝓡∂ (m + 1 + 1)) V}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (m + 1))) (𝓡∂ (m + 1 + 1)) ∞ c)
    (ho : (halfLine.prod M.orientation).Preserves o c) :
    (halfLine.prod (closedEnd M).orientation).Preserves (cornerOrientation o) (cornerCollar c) := by
  refine (ModelChange.preserves_equiv_comp_iff (contMDiffOn_cornerChart m 1)
    (contMDiffOn_cornerChart_symm m 1) ((hc.mdifferentiable (by simp)).comp
      ((sourceDiffeomorph M).mdifferentiable (by simp)))).2 fun x => ?_
  have h : (halfLine.prod (closedEnd M).orientation).Preserves (halfLine.prod M.orientation)
      (sourceDiffeomorph M) :=
    Manifold.Orientation.Preserves.prodMap (fun t => halfLine.preservesAt_id t)
      (preserves_closedEndDiffeomorph M).diffeomorph_symm mdifferentiable_id
      ((closedEndDiffeomorph M).symm.mdifferentiable (by simp))
  exact (ho _).comp (h x) (hc.mdifferentiable (by simp) _)
    ((sourceDiffeomorph M).mdifferentiable (by simp) _)

/-- The zero section of a collar, over the model of manifolds with corners. -/
theorem image_cornerCollar (c : EuclideanHalfSpace 1 × M.carrier → V) :
    cornerCollar c '' {p | p.1.1 0 = 0} =
      OverCorner.diffeomorph (m := m) V '' (c '' {p | p.1.1 0 = 0}) := by
  rw [cornerCollar, image_comp, image_comp]
  congr 2
  ext ⟨t, x⟩
  exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun h => ⟨(t, closedEndDiffeomorph M x), h,
    Prod.ext rfl ((closedEndDiffeomorph M).symm_apply_apply x)⟩⟩

end Collar

/-- **A bordism of closed manifolds as a bordism with corners** between them, on the same points;
the sides are empty. -/
def withoutSides (V : BordismB M N) : TwoBordism (closedEnd M) (closedEnd N) :=
  haveI := BordismB.isEmpty_cylinder_carrier (ClosedOrientedManifold.empty m)
  { carrier := OverCorner (m := m) V.carrier
    orientation := cornerOrientation V.orientation
    sourceCollar := cornerCollar V.inCollar
    targetCollar := cornerCollar V.outCollar
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := isLocalDiffeomorph_cornerCollar V.isLocalDiffeomorph_inCollar
    injective_sourceCollar := injective_cornerCollar V.injective_inCollar
    preserves_sourceCollar :=
      preserves_cornerCollar V.isLocalDiffeomorph_inCollar V.preserves_inCollar
    isLocalDiffeomorph_targetCollar :=
      isLocalDiffeomorph_cornerCollar V.isLocalDiffeomorph_outCollar
    injective_targetCollar := injective_cornerCollar V.injective_outCollar
    reverses_targetCollar := by
      have h := preserves_cornerCollar V.isLocalDiffeomorph_outCollar V.reverses_outCollar
      rwa [cornerOrientation, ModelChange.orientation_neg] at h
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      refine Disjoint.mono ?_ ?_
        (disjoint_image_of_injective (OverCorner.diffeomorph V.carrier).injective V.disjoint_range)
      all_goals
        rintro _ ⟨p, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, rfl⟩
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      have h : ∀ c : EuclideanHalfSpace 1 ×
          (BordismB.cylinder (ClosedOrientedManifold.empty m)).carrier →
            OverCorner (m := m) V.carrier, c '' {p | p.1.1 0 = 0} = ∅ := fun c =>
        eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => isEmptyElim p.2
      rw [image_cornerCollar, image_cornerCollar, ← image_union, ← V.boundary_eq, h, union_self,
        union_empty]
      exact ModelChange.boundary_eq (contMDiffOn_cornerChart m 1) (contMDiffOn_cornerChart_symm m 1)
        one_ne_zero V.carrier _ }

/-- The identity from a bordism to the same bordism with corners. -/
def withoutSidesDiffeomorph (V : BordismB M N) :
    V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (withoutSides V).carrier :=
  OverCorner.diffeomorph V.carrier

/-- The identity preserves the orientation. -/
theorem preserves_withoutSidesDiffeomorph (V : BordismB M N) :
    V.orientation.Preserves (withoutSides V).orientation (withoutSidesDiffeomorph V) :=
  ModelChange.preserves_equiv (contMDiffOn_cornerChart m 1) (contMDiffOn_cornerChart_symm m 1)
    V.orientation

/-- **The two official notions of equivalence** agree on the bordisms of closed manifolds. -/
theorem equiv_iff_withoutSides_equiv (V V' : BordismB M N) :
    V.Equiv V' ↔ (withoutSides V).Equiv (withoutSides V') := by
  have := BordismB.isEmpty_cylinder_carrier (ClosedOrientedManifold.empty m)
  constructor
  · rintro ⟨ψ, hψ, ⟨ε, hε, hin⟩, δ, hδ, hout⟩
    refine ⟨((withoutSidesDiffeomorph V).symm.trans ψ).trans (withoutSidesDiffeomorph V'),
      ((preserves_withoutSidesDiffeomorph V).diffeomorph_symm.diffeomorph_trans
        hψ).diffeomorph_trans (preserves_withoutSidesDiffeomorph V'), min ε δ, lt_min hε hδ,
      fun p hp => ?_, fun p hp => ?_, fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2⟩
    · exact congrArg (withoutSidesDiffeomorph V') (hin _ (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact congrArg (withoutSidesDiffeomorph V') (hout _ (lt_of_lt_of_le hp (min_le_right _ _)))
  · rintro ⟨ψ, hψ, ε, hε, hin, hout, -, -⟩
    refine ⟨((withoutSidesDiffeomorph V).trans ψ).trans (withoutSidesDiffeomorph V').symm,
      ((preserves_withoutSidesDiffeomorph V).diffeomorph_trans hψ).diffeomorph_trans
        (preserves_withoutSidesDiffeomorph V').diffeomorph_symm, ⟨ε, hε, fun p hp => ?_⟩,
      ⟨ε, hε, fun p hp => ?_⟩⟩
    · exact (withoutSidesDiffeomorph V').injective (hin (p.1, closedEndDiffeomorph M p.2) hp)
    · exact (withoutSidesDiffeomorph V').injective (hout (p.1, closedEndDiffeomorph N p.2) hp)

variable {X Y : Canon.ClosedOrientedManifold (m + 1)}

/-- **Equivalence of bordisms as the case without sides.**  Two bordisms of the proofs between
closed manifolds of dimension `m + 1` are equivalent exactly when the same bordisms with corners,
between the two closed manifolds, are equivalent in the sense of `BordismB.TwoBordism.Equiv`. -/
theorem isEquivalent_iff_twoBordism_equiv (W W' : Canon.Bordism X Y) :
    W.IsEquivalent W' ↔
      (withoutSides (official W)).Equiv (withoutSides (official W')) := by
  rw [isEquivalent_iff_equiv, equiv_iff_withoutSides_equiv]

end Published3.Links.OrientedBordism
