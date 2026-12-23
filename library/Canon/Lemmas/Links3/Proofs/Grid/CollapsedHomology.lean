import Canon.Lemmas.Grid.MinusQuasiIso
import Canon.Lemmas.Grid.Torsion.Induced
import Canon.Lemmas.Links3.Grid.CollapsedHomology

/-!
# The collapsed grid complex on the generators `U^a x`

The proof on torsion in grid homology writes the collapsed grid complex as a vector space over the
field with two elements on the generators `U^a x`. The identification `Grid.monomialEquiv` of the
free modules carries its relations, its differential, its homology with the common variable and its
counts of rectangles with one `X` to the official ones.

## Main results

* `Published3.Links.CollapsedGrid.mem_collapseRel_iff`: the relations.
* `Published3.Links.CollapsedGrid.collapsedEquiv_collapsedBoundary`: the differential.
* `Published3.Links.CollapsedGrid.exists_addEquiv_collapsedHomology`: the homology and the common
  variable.
* `Published3.Links.CollapsedGrid.monomialEquiv_oneXOp`: the rectangles with one `X`.
-/

open MonomialGenerators

namespace Published3.Links.CollapsedGrid

open _root_.Grid _root_.Grid.Diagram

variable {n l : ℕ}

/-- **The relations.** A combination of the generators `U^a x` is a relation exactly when it is one
of the official complex. -/
theorem mem_collapseRel_iff (m : Fin (l + 1) → Fin n) (v : Gens n) :
    v ∈ collapseRel m ↔ monomialEquiv n (ZMod 2) v ∈ Published3.Grid.collapseRelations m := by
  constructor
  · intro h
    have h₁ : collapseRel m ≤ ((Published3.Grid.collapseRelations m).restrictScalars
        (ZMod 2)).comap (monomialEquiv n (ZMod 2)).toLinearMap := by
      refine iSup_le fun t => ?_
      rintro _ ⟨z, rfl⟩
      change monomialEquiv n (ZMod 2) (mulVar (ZMod 2) _ (m t) z + mulVar (ZMod 2) _ (m 0) z) ∈
        Published3.Grid.collapseRelations m
      rw [map_add, monomialEquiv_mulVar, monomialEquiv_mulVar, ← add_smul, ← CharTwo.sub_eq_add]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨t, 0, rfl⟩) Submodule.mem_top
    exact h₁ h
  · have key : ∀ p ∈ Ideal.span {p : MvPolynomial (Fin n) (ZMod 2) |
        ∃ i j, p = MvPolynomial.X (m i) - MvPolynomial.X (m j)}, ∀ w,
        (monomialEquiv n (ZMod 2)).symm (p • w) ∈ collapseRel m := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨i, j, rfl⟩ := hp
        intro w
        obtain ⟨z, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective w
        have h : ∀ t, mulVar (ZMod 2) _ (m t) z + mulVar (ZMod 2) _ (m 0) z ∈ collapseRel m :=
          fun t => Submodule.mem_iSup_of_mem t ⟨z, rfl⟩
        rw [sub_smul, ← monomialEquiv_mulVar, ← monomialEquiv_mulVar, ← map_sub,
          LinearEquiv.symm_apply_apply]
        simpa using sub_mem (h i) (h j)
      | zero => exact fun w => by rw [zero_smul, map_zero]; exact zero_mem _
      | add p q _ _ hp hq => exact fun w => by rw [add_smul, map_add]; exact add_mem (hp w) (hq w)
      | smul a p _ hp =>
        exact fun w => by rw [smul_eq_mul, mul_comm, mul_smul]; exact hp (a • w)
    intro h
    rw [← (monomialEquiv n (ZMod 2)).symm_apply_apply v]
    refine Submodule.smul_induction_on h (fun p hp w _ => key p hp w) fun a b ha hb => ?_
    rw [map_add]
    exact add_mem ha hb

/-- The identification of the two collapsed complexes. -/
noncomputable def collapsedEquiv (m : Fin (l + 1) → Fin n) : (Gens n ⧸ collapseRel m) ≃ₗ[ZMod 2]
    ((Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ⧸ Published3.Grid.collapseRelations m) :=
  (Submodule.Quotient.equiv (collapseRel m)
    ((Published3.Grid.collapseRelations m).restrictScalars (ZMod 2)) (monomialEquiv n (ZMod 2)) (by
      ext w
      obtain ⟨v, rfl⟩ := (monomialEquiv n (ZMod 2)).surjective w
      refine Iff.trans ?_ (mem_collapseRel_iff m v)
      exact (monomialEquiv n (ZMod 2)).injective.mem_set_image)).trans
    (Submodule.Quotient.restrictScalarsEquiv (ZMod 2) _)

/-- **The differential.** -/
theorem collapsedEquiv_collapsedBoundary (G : Diagram n) (m : Fin (l + 1) → Fin n)
    (x : Gens n ⧸ collapseRel m) : collapsedEquiv m (G.collapsedBoundary m x) =
      Published3.Grid.collapsedDifferential G m (collapsedEquiv m x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    have h : monomialEquiv n (ZMod 2) (G.countOp (ZMod 2) ∅ 0 z) =
        G.minusDifferential (ZMod 2) (fun _ => 1) (monomialEquiv n (ZMod 2) z) := by
      rw [G.minusDifferential_eq (ZMod 2) _ (isSignFunction_of_two_eq_zero (by decide) _),
        ← monomialEquiv_blockedBoundary, blockedBoundary_one_eq_countOp]
    exact congrArg (Submodule.Quotient.mk (p := Published3.Grid.collapseRelations m)) h

/-- **The homology and the common variable.** The identification of the complexes induces one of the
homologies, which carries the common variable to `U`. -/
theorem exists_addEquiv_collapsedHomology (G : Diagram n) (m : Fin (l + 1) → Fin n) :
    ∃ Φ : G.collapsedHomology m ≃+ Published3.Grid.collapsedHomology G m,
      (∀ (z : LinearMap.ker (G.collapsedBoundary m))
        (hz : collapsedEquiv m z ∈ LinearMap.ker (Published3.Grid.collapsedDifferential G m)),
        Φ (Submodule.Quotient.mk z) =
          (Submodule.Quotient.mk ⟨collapsedEquiv m z, hz⟩ :
            endHomology (Published3.Grid.collapsedDifferential G m))) ∧
      ∀ ξ, Φ (G.collapsedVar m ξ) = (Polynomial.X : Polynomial (ZMod 2)) • Φ ξ := by
  have hd := collapsedEquiv_collapsedBoundary G m
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_endHomology (G.collapsedBoundary m)
    (Published3.Grid.collapsedDifferential G m) (collapsedEquiv m).toAddEquiv.toAddMonoidHom
    (fun x hx => (hd x).symm.trans (by rw [hx, map_zero])) (fun x => ⟨_, (hd x).symm⟩)
    (fun x _ ⟨y, hy⟩ => by
      obtain ⟨y, rfl⟩ := (collapsedEquiv m).surjective y
      exact ⟨y, (collapsedEquiv m).injective ((hd y).trans hy)⟩)
    (fun y hy => by
      obtain ⟨x, rfl⟩ := (collapsedEquiv m).surjective y
      exact ⟨x, (collapsedEquiv m).injective ((hd x).trans (hy.trans (map_zero _).symm)), 0, by
        rw [map_zero]; exact (sub_self _).symm⟩)
  refine ⟨Φ, hΦ, fun ξ => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  have hker : ∀ y ∈ LinearMap.ker (G.collapsedBoundary m),
      collapsedEquiv m y ∈ LinearMap.ker (Published3.Grid.collapsedDifferential G m) :=
    fun y hy => (hd y).symm.trans (by rw [LinearMap.mem_ker.1 hy, map_zero])
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨hz, h⟩ := G.isInduced_collapsedVar m z hx
    refine (congrArg Φ h).trans ((hΦ ⟨_, hz⟩ (hker _ hz)).trans ?_)
    refine Eq.trans ?_ (congrArg (fun ξ : Published3.Grid.collapsedHomology G m =>
      (Polynomial.X : Polynomial (ZMod 2)) • ξ) (hΦ ⟨_, hx⟩ (hker _ hx))).symm
    refine Eq.trans ?_ (Published3.Grid.collapsedHomology_smul G m Polynomial.X _).symm
    rw [Polynomial.aeval_X, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact congrArg (Submodule.Quotient.mk (p := Published3.Grid.collapseRelations m))
      (monomialEquiv_mulVar (ZMod 2) (m 0) z)

/-- **The rectangles with one `X`.** -/
theorem monomialEquiv_oneXOp (G : Diagram n) (D : Finset (Fin n)) (v : Gens n) :
    monomialEquiv n (ZMod 2) (G.oneXOp D v) =
      ∑ j ∈ D, Published3.Grid.rectangleCount G (ZMod 2) (fun _ => 1)
        (fun r => ∀ i, r.chain (i, G.X i) = if i = j then 1 else 0)
        (monomialEquiv n (ZMod 2) v) := by
  rw [oneXOp, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => Published3.Grid.monomialEquiv_countOp_single G j v

end Published3.Links.CollapsedGrid
