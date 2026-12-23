/-
Laws of the operations on chains on moduli spaces of surfaces with open and closed boundaries.
-/
import Canon.FurtherNotions.OpenClosedModuli.ChainOperations

/-!
# Laws of the operations on the chains on moduli spaces of surfaces

The composition and the disjoint union of chains on the moduli spaces of surfaces with open and
closed boundaries satisfy the laws of a differential graded symmetric monoidal category, because the
operations on the chains on classes of families do.
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open SurfaceChains (ofDegree boundary)

variable {L : Type u} {K : Type u} [CommRing K] {d : ℤ}
  {α α' α'' β β' β'' γ γ' δ : OpenClosedBoundary L} {m n : ℤ} {k : ℕ}

theorem negOnePow_smul (k : ℤ) (x : SurfaceChains (det K d α β)) :
    k.negOnePow • x = ((k.negOnePow : ℤ) : K) • x := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

theorem classEquiv_comp (g : SurfaceChains (det K d β γ)) (f : SurfaceChains (det K d α β)) :
    classEquiv K d α γ (comp K d α β γ g f) =
      ((surfaceCategory L).comp α β γ).cross K d (classEquiv K d β γ g) (classEquiv K d α β f) :=
  (isCompatible_isComposite α β γ).isProductMap_iff.1
    (existsUnique_isProductMap_isComposite K d α β γ).choose_spec.1 g f

theorem classEquiv_union (f : SurfaceChains (det K d α α')) (g : SurfaceChains (det K d β β')) :
    classEquiv K d (α.union β) (α'.union β') (union K d α α' β β' f g) =
      ((surfaceCategory L).union α α' β β').cross K d (classEquiv K d α α' f)
        (classEquiv K d β β' g) :=
  (isCompatible_isUnion α α' β β').isProductMap_iff.1
    (existsUnique_isProductMap_isUnion K d α α' β β').choose_spec.1 f g

theorem classEquiv_thin (e : BoundaryIso α β) :
    classEquiv K d α β (thin K d e) = (surfaceCategory L).stripChain K d e := by
  obtain ⟨x, hx, h⟩ := (existsUnique_isThin K d e).choose_spec.1
  exact (congrArg _ h.symm).trans ((classEquiv_surfaceChain x).trans (toChain_eq_of_isThin hx))

theorem toChain_mem (x : TwistedSimplex (det K d α β) k m) :
    toChain x ∈ ((surfaceCategory L).hom α β).ofDegree K d (k + m) := by
  obtain ⟨o, r, h⟩ := exists_line_eq x
  rw [toChain_eq h]
  by_cases he : m = d * x.1.degree
  · have h' := OrientedSimplicialSet.chain_mem (K := K) (d := d) (OrientedFamily.cls ⟨x.1, o⟩)
    rw [OrientedFamily.degree_cls] at h'
    exact Submodule.smul_mem _ r ((congrArg (fun j : ℤ => OrientedSimplicialSet.chain K d _ ∈
      ((surfaceCategory L).hom α β).ofDegree K d (k + j)) he).mpr h')
  · rw [eq_zero_of_ne h he, zero_smul]
    exact zero_mem _

theorem ofDegree_eq_comap (α β : OpenClosedBoundary L) (m : ℤ) : ofDegree (det K d α β) m =
    (((surfaceCategory L).hom α β).ofDegree K d m).comap (classEquiv K d α β).toLinearMap := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨n, e, x, rfl, rfl⟩
    exact (congrArg (· ∈ ((surfaceCategory L).hom α β).ofDegree K d _)
      (classEquiv_surfaceChain x)).mpr (toChain_mem x)
  · have h := OrientedSimplicialSet.mem_of_mem_ofDegree (classEquiv K d α β).symm.toLinearMap
      (ofDegree (det K d α β) m) (fun n σ hσ => ?_) hx
    · simpa using h
    · obtain ⟨x, rfl⟩ := OrientedFamily.cls_surjective σ
      rw [OrientedFamily.degree_cls] at hσ
      exact Submodule.subset_span ⟨n, _, ofOriented x, hσ, ofClassChains_chain x⟩

theorem mem_ofDegree_iff {x : SurfaceChains (det K d α β)} : x ∈ ofDegree (det K d α β) m ↔
    classEquiv K d α β x ∈ ((surfaceCategory L).hom α β).ofDegree K d m := by
  rw [ofDegree_eq_comap]
  rfl

theorem comp_mem {g : SurfaceChains (det K d β γ)} {f : SurfaceChains (det K d α β)}
    (hg : g ∈ ofDegree (det K d β γ) m) (hf : f ∈ ofDegree (det K d α β) n) :
    comp K d α β γ g f ∈ ofDegree (det K d α γ) (m + n) := by
  rw [mem_ofDegree_iff, classEquiv_comp]
  exact OrientedPairing.cross_mem _ (mem_ofDegree_iff.1 hg) (mem_ofDegree_iff.1 hf)

theorem boundary_comp {g : SurfaceChains (det K d β γ)} (hg : g ∈ ofDegree (det K d β γ) m)
    (f : SurfaceChains (det K d α β)) : boundary (det K d α γ) (comp K d α β γ g f) =
      comp K d α β γ (boundary (det K d β γ) g) f +
        m.negOnePow • comp K d α β γ g (boundary (det K d α β) f) :=
  (classEquiv K d α γ).injective (by
    rw [negOnePow_smul]
    simp only [classEquiv_boundary, classEquiv_comp, map_add, map_smul]
    exact OrientedPairing.boundary_cross _ (mem_ofDegree_iff.1 hg) _)

theorem union_mem {f : SurfaceChains (det K d α α')} {g : SurfaceChains (det K d β β')}
    (hf : f ∈ ofDegree (det K d α α') m) (hg : g ∈ ofDegree (det K d β β') n) :
    union K d α α' β β' f g ∈ ofDegree (det K d (α.union β) (α'.union β')) (m + n) := by
  rw [mem_ofDegree_iff, classEquiv_union]
  exact OrientedPairing.cross_mem _ (mem_ofDegree_iff.1 hf) (mem_ofDegree_iff.1 hg)

theorem boundary_union {f : SurfaceChains (det K d α α')} (hf : f ∈ ofDegree (det K d α α') m)
    (g : SurfaceChains (det K d β β')) :
    boundary (det K d (α.union β) (α'.union β')) (union K d α α' β β' f g) =
      union K d α α' β β' (boundary (det K d α α') f) g +
        m.negOnePow • union K d α α' β β' f (boundary (det K d β β') g) :=
  (classEquiv K d (α.union β) (α'.union β')).injective (by
    rw [negOnePow_smul, classEquiv_boundary, classEquiv_union, map_add, map_smul, classEquiv_union,
      classEquiv_union, classEquiv_boundary, classEquiv_boundary]
    exact OrientedPairing.boundary_cross _ (mem_ofDegree_iff.1 hf) _)

theorem thin_mem (e : BoundaryIso α β) : thin K d e ∈ ofDegree (det K d α β) 0 := by
  rw [mem_ofDegree_iff, classEquiv_thin]
  exact (surfaceCategory L).stripChain_mem e

theorem boundary_thin (e : BoundaryIso α β) : boundary (det K d α β) (thin K d e) = 0 :=
  (classEquiv K d α β).injective (by
    rw [classEquiv_boundary, classEquiv_thin, (surfaceCategory L).boundary_stripChain, map_zero])

theorem comp_thin_refl (f : SurfaceChains (det K d α β)) :
    comp K d α α β f (thin K d (.refl α)) = f :=
  (classEquiv K d α β).injective (by
    rw [classEquiv_comp, classEquiv_thin, (surfaceCategory L).comp_stripChain_refl])

theorem thin_refl_comp (f : SurfaceChains (det K d α β)) :
    comp K d α β β (thin K d (.refl β)) f = f :=
  (classEquiv K d α β).injective (by
    rw [classEquiv_comp, classEquiv_thin, (surfaceCategory L).stripChain_refl_comp])

theorem comp_assoc (h : SurfaceChains (det K d γ δ)) (g : SurfaceChains (det K d β γ))
    (f : SurfaceChains (det K d α β)) :
    comp K d α β δ (comp K d β γ δ h g) f = comp K d α γ δ h (comp K d α β γ g f) :=
  (classEquiv K d α δ).injective (by
    simp only [classEquiv_comp]
    exact (surfaceCategory L).comp_cross_assoc _ _ _)

theorem thin_comp_thin (e : BoundaryIso α β) (f : BoundaryIso β γ) :
    comp K d α β γ (thin K d f) (thin K d e) = thin K d (e.trans f) :=
  (classEquiv K d α γ).injective (by
    rw [classEquiv_comp, classEquiv_thin, classEquiv_thin, classEquiv_thin]
    exact (surfaceCategory L).comp_stripChain_stripChain e f)

theorem union_thin (e : BoundaryIso α γ) (f : BoundaryIso β δ) :
    union K d α γ β δ (thin K d e) (thin K d f) =
      thin (α := α.union β) (β := γ.union δ) K d (e.union f) :=
  (classEquiv K d (α.union β) (γ.union δ)).injective (by
    rw [classEquiv_union, classEquiv_thin, classEquiv_thin, classEquiv_thin]
    exact (surfaceCategory L).union_stripChain e f)

variable (K d) in
theorem union_thin_refl (α β : OpenClosedBoundary L) :
    union K d α α β β (thin K d (.refl α)) (thin K d (.refl β)) =
      thin (α := α.union β) (β := α.union β) K d (.refl _) := by
  rw [union_thin, BoundaryIso.union_refl_refl]

theorem comp_thin_symm (e : BoundaryIso α β) :
    comp K d α β α (thin K d e.symm) (thin K d e) = thin K d (.refl α) := by
  rw [thin_comp_thin, BoundaryIso.self_trans_symm]

variable (K d) in
theorem comp_thin_swap (α β : OpenClosedBoundary L) :
    comp K d (α.union β) (β.union α) (α.union β) (thin K d (.swap β α))
      (thin K d (.swap α β)) = thin K d (.refl _) := by
  rw [thin_comp_thin, BoundaryIso.swap_trans_swap]

variable (K d) in
theorem comp_thin_assoc (α β γ δ : OpenClosedBoundary L) :
    comp K d (((α.union β).union γ).union δ) ((α.union (β.union γ)).union δ)
        (α.union (β.union (γ.union δ)))
        (comp K d ((α.union (β.union γ)).union δ) (α.union ((β.union γ).union δ))
          (α.union (β.union (γ.union δ)))
          (union K d α α ((β.union γ).union δ) (β.union (γ.union δ)) (thin K d (.refl α))
            (thin K d (.assoc β γ δ))) (thin K d (.assoc α (β.union γ) δ)))
        (union K d ((α.union β).union γ) (α.union (β.union γ)) δ δ (thin K d (.assoc α β γ))
          (thin K d (.refl δ))) =
      comp K d (((α.union β).union γ).union δ) ((α.union β).union (γ.union δ))
        (α.union (β.union (γ.union δ))) (thin K d (.assoc α β (γ.union δ)))
        (thin K d (.assoc (α.union β) γ δ)) := by
  rw [union_thin, union_thin, thin_comp_thin, thin_comp_thin, thin_comp_thin]
  exact congrArg _ ((BoundaryIso.trans_assoc _ _ _).symm.trans BoundaryIso.assoc_pentagon)

variable (K d) in
theorem comp_thin_assoc_swap (α β γ : OpenClosedBoundary L) :
    comp K d ((α.union β).union γ) (α.union (β.union γ)) (β.union (γ.union α))
        (comp K d (α.union (β.union γ)) ((β.union γ).union α) (β.union (γ.union α))
          (thin K d (.assoc β γ α)) (thin K d (.swap α (β.union γ))))
        (thin K d (.assoc α β γ)) =
      comp K d ((α.union β).union γ) ((β.union α).union γ) (β.union (γ.union α))
        (comp K d ((β.union α).union γ) (β.union (α.union γ)) (β.union (γ.union α))
          (union K d β β (α.union γ) (γ.union α) (thin K d (.refl β))
            (thin K d (.swap α γ))) (thin K d (.assoc β α γ)))
        (union K d (α.union β) (β.union α) γ γ (thin K d (.swap α β))
          (thin K d (.refl γ))) := by
  rw [union_thin, union_thin, thin_comp_thin, thin_comp_thin, thin_comp_thin, thin_comp_thin]
  exact congrArg _ (((BoundaryIso.trans_assoc _ _ _).symm.trans BoundaryIso.swap_hexagon).trans
    (BoundaryIso.trans_assoc _ _ _))

theorem comp_union {f : SurfaceChains (det K d α α')} (f' : SurfaceChains (det K d α' α''))
    (g : SurfaceChains (det K d β β')) {g' : SurfaceChains (det K d β' β'')}
    (hf : f ∈ ofDegree (det K d α α') m) (hg' : g' ∈ ofDegree (det K d β' β'') n) :
    comp K d (α.union β) (α'.union β') (α''.union β'') (union K d α' α'' β' β'' f' g')
      (union K d α α' β β' f g) = (m * n).negOnePow •
        union K d α α'' β β'' (comp K d α α' α'' f' f) (comp K d β β' β'' g' g) :=
  (classEquiv K d (α.union β) (α''.union β'')).injective (by
    rw [negOnePow_smul, classEquiv_comp, classEquiv_union, classEquiv_union, map_smul,
      classEquiv_union, classEquiv_comp, classEquiv_comp]
    exact (surfaceCategory L).comp_union _ _ (mem_ofDegree_iff.1 hf) (mem_ofDegree_iff.1 hg'))

theorem comp_union_assoc (f : SurfaceChains (det K d α α')) (g : SurfaceChains (det K d β β'))
    (h : SurfaceChains (det K d γ γ')) :
    comp K d ((α.union β).union γ) ((α'.union β').union γ') (α'.union (β'.union γ'))
        (thin K d (.assoc α' β' γ'))
        (union K d (α.union β) (α'.union β') γ γ' (union K d α α' β β' f g) h) =
      comp K d ((α.union β).union γ) (α.union (β.union γ)) (α'.union (β'.union γ'))
        (union K d α α' (β.union γ) (β'.union γ') f (union K d β β' γ γ' g h))
        (thin K d (.assoc α β γ)) :=
  (classEquiv K d ((α.union β).union γ) (α'.union (β'.union γ'))).injective (by
    rw [classEquiv_comp, classEquiv_union, classEquiv_union, classEquiv_thin, classEquiv_comp,
      classEquiv_union, classEquiv_union, classEquiv_thin]
    exact (surfaceCategory L).comp_union_assoc _ _ _)

theorem comp_union_swap {f : SurfaceChains (det K d α α')} {g : SurfaceChains (det K d β β')}
    (hf : f ∈ ofDegree (det K d α α') m) (hg : g ∈ ofDegree (det K d β β') n) :
    comp K d (α.union β) (α'.union β') (β'.union α') (thin K d (.swap α' β'))
        (union K d α α' β β' f g) = (m * n).negOnePow •
      comp K d (α.union β) (β.union α) (β'.union α') (union K d β β' α α' g f)
        (thin K d (.swap α β)) :=
  (classEquiv K d (α.union β) (β'.union α')).injective (by
    rw [negOnePow_smul, classEquiv_comp, classEquiv_union, classEquiv_thin, map_smul,
      classEquiv_comp, classEquiv_union, classEquiv_thin]
    exact (surfaceCategory L).comp_union_swap (mem_ofDegree_iff.1 hf) (mem_ofDegree_iff.1 hg))

theorem comp_union_empty (f : SurfaceChains (det K d α β)) :
    comp K d ((OpenBoundary.empty L).1.union α) ((OpenBoundary.empty L).1.union β) β
        (thin K d (emptyUnion β)) (union K d (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 α β
          (thin K d (.refl _)) f) =
      comp K d ((OpenBoundary.empty L).1.union α) α β f (thin K d (emptyUnion α)) :=
  (classEquiv K d ((OpenBoundary.empty L).1.union α) β).injective (by
    rw [classEquiv_comp, classEquiv_union, classEquiv_thin, classEquiv_thin, classEquiv_comp,
      classEquiv_thin]
    exact (surfaceCategory L).comp_union_empty _)

end FurtherNotions.OpenClosedModuli
