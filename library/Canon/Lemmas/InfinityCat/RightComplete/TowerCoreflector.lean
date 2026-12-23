import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.RightComplete.TruncationTowers

/-!
# The coreflector onto the towers with terms of growing degree

For a t-structure the towers whose `k`-th term has degree at least `-k` are coreflective among all
towers: the covers of the terms of a tower make up its coreflection.

## Main results

* `InfinityCat.exists_isCoreflector_connectiveTowers`: the coreflector.
* `InfinityCat.IsCoreflector.app_mem_truncationTowers_iff`: when its values lie in the right
  completion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

/-- The covers of the terms of a tower make up a coreflection. -/
theorem exists_isCoreflectionArrow_tower (X : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌) :
    ∃ (a : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌) (g : Edge a X),
      (∀ k, IsTruncationEdge C P Q (nerveEquiv k).down
        (SSet.yonedaEquiv.symm (g.map (SSet.evalAt C k)).edge)) ∧
      IsCoreflectionArrow (connectiveTowers P) (SSet.yonedaEquiv.symm g.edge) := by
  have := h.isStableCategory.quasicategory
  choose x e he using fun k : (nerve (ULift.{u} ℤ)) _⦋0⦌ =>
    exists_isTruncationEdge h (nerveEquiv k).down ((SSet.evalAt C k).app _ X)
  obtain ⟨θ, rfl, hθ, hcor⟩ := exists_isCoreflectionArrow_diagram (connectiveFrom_subset_of_edge h)
    X (fun k => SSet.yonedaEquiv.symm (e k).edge) (fun k => (he k).isCoreflectionArrow h) fun k =>
      (yonedaEquiv_symm_app_vertex_one _).trans (e k).tgt_eq
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.symm.surjective θ
  refine ⟨_, Edge.mk s rfl (yonedaEquiv_symm_app_vertex_one s).symm, fun k => ?_, hcor⟩
  refine (congrArg (IsTruncationEdge C P Q _) ?_).mpr (he k)
  exact (SSet.yonedaEquiv_symm_comp s (SSet.evalAt C k)).symm.trans (hθ k)

/-- **The towers with terms of growing degree are coreflective.** -/
theorem exists_isCoreflector_connectiveTowers :
    ∃ R : (ihom (nerve (ULift.{u} ℤ))).obj C ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u}),
      IsCoreflector R := by
  have := h.isStableCategory.quasicategory
  refine exists_isCoreflector fun X => ?_
  obtain ⟨a, g, -, hg⟩ := exists_isCoreflectionArrow_tower h X
  exact ⟨_, hg, (yonedaEquiv_symm_app_vertex_one _).trans g.tgt_eq⟩

omit h in
/-- The value of a coreflector is the start of any coreflection. -/
theorem IsCoreflector.exists_isInvertibleEdge {W : Set (C _⦋0⦌)}
    {T : C ⟶ (fullSubcomplex C W : SSet.{u})} (hT : IsCoreflector T) {a x : C _⦋0⦌} {g : Edge a x}
    (hg : IsCoreflectionArrow W (SSet.yonedaEquiv.symm g.edge)) :
    ∃ e : Edge a (T.app _ x).1, IsInvertibleEdge e := by
  have ha : a ∈ W := (congrArg (· ∈ W) ((yonedaEquiv_symm_app_vertex_zero _).trans g.src_eq)).mp
    hg.start_mem
  let a' : (fullSubcomplex C W : SSet.{u}) _⦋0⦌ := ⟨a, (vertex_mem_fullSubcomplex_iff _).2 ha⟩
  have hx := hT.areNaturallyEquivalent_of_coreflection (SSet.const a' : (Δ[0] : SSet.{u}) ⟶ _)
    (snd _ _ ≫ SSet.yonedaEquiv.symm g.edge) (by
      rw [ι₀_snd_assoc, const_comp, const_comp, yonedaEquiv_symm_app_vertex_zero, g.src_eq]
      rfl) fun k => by rwa [lift_snd_assoc, Category.id_comp]
  rw [Category.assoc, ι₁_snd_assoc, const_comp, NatTrans.comp_app_apply,
    yonedaEquiv_symm_app_vertex_one, g.tgt_eq] at hx
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨e, he⟩ := hx.exists_edge p
  exact ⟨_, (isInvertibleEdge_of_edge_eq (f := e) (f' := e.ofEq
    (const_app_vertex a' p) (const_app_vertex _ p)) rfl he).map (fullSubcomplex C W).ι⟩

/-- The coreflection of a tower lies in the right completion exactly when the coreflectors of the
degrees invert the maps of the tower. -/
theorem IsCoreflector.app_mem_truncationTowers_iff
    {R : ∀ k : ℤ, C ⟶ (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u})}
    (hR : ∀ k, IsCoreflector (R k))
    {T : (ihom (nerve (ULift.{u} ℤ))).obj C ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u})}
    (hT : IsCoreflector T) (X : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌) :
    (T.app _ X).1 ∈ truncationTowers P Q ↔ ∀ {k l : (nerve (ULift.{u} ℤ)) _⦋0⦌} (e : Edge k l),
      IsInvertibleEdge ((e.map (homOfVertex X)).map (R (nerveEquiv k).down)) := by
  have := h.isStableCategory.quasicategory
  obtain ⟨a, g, hg, hcor⟩ := exists_isCoreflectionArrow_tower h X
  obtain ⟨e, he⟩ := hT.exists_isInvertibleEdge hcor
  obtain ⟨e', he'⟩ := exists_isInvertibleEdge_symm he
  rw [← source_mem_truncationTowers_iff hR h hg]
  exact ⟨mem_truncationTowers_of_isInvertibleEdge hR h he,
    mem_truncationTowers_of_isInvertibleEdge hR h he'⟩

end InfinityCat
