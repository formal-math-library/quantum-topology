/-
Piecewise-linear families of homeomorphisms as homeomorphisms over the space of parameters.
-/
import Canon.Lemmas.FurtherProofs.PLFragmentation.Families
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses

/-!
# Families of homeomorphisms

The simplices of homeomorphisms of a manifold that fix the boundary are the families of
`PLFamily.families` over the standard simplices that fix the boundary.

## Main definitions

* `FurtherProofs.BlobAction.toFamily`, `FurtherProofs.BlobAction.ofFamily`: the comparison.
-/

open Function PLBlob PLBlob.homeoGroup PLFamily Set Topology

noncomputable section

namespace FurtherProofs.BlobAction

/-- On a compact space finitely many affine maps suffice. -/
theorem isSelection_of_isAffineSelectionAt {Z V W : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {ι : Z → V} {f : Z → W}
    (h : ∀ x, PL.IsAffineSelectionAt ι f x) : IsSelection ι f := by
  classical
  choose u hu A hA using h
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover u hu
  refine ⟨t.biUnion A, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.ge (mem_univ x))
  obtain ⟨a, ha, hfa⟩ := hA y x hxy
  exact ⟨a, Finset.mem_biUnion.2 ⟨y, hy, ha⟩, hfa⟩

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {T : Set U} {P : Set V}

theorem isSelection_of_isPLFamily (hT : IsCompact T) (hP : IsCompact P) {f : T → P → P}
    (hf : IsPLFamily f) :
    IsSelection (Prod.map (Subtype.val : T → U) (Subtype.val : P → V))
      fun z : T × P => (f z.1 z.2 : V) := by
  have := isCompact_iff_compactSpace.1 (hT.prod hP)
  obtain ⟨A, hA⟩ := isSelection_of_isAffineSelectionAt (isPL_iff.1 hf).2
  exact ⟨A, fun z => hA ⟨(z.1, z.2), z.1.2, z.2.2⟩⟩

theorem isPLFamily_of_isSelection {f : T → P → P} (hc : Continuous fun z : T × P => f z.1 z.2)
    (hf : IsSelection (Prod.map (Subtype.val : T → U) (Subtype.val : P → V))
      fun z : T × P => (f z.1 z.2 : V)) : IsPLFamily f := by
  obtain ⟨A, hA⟩ := hf
  refine isPL_iff.2 ⟨hc.comp (f := fun z : (T ×ˢ P : Set (U × V)) =>
    ((⟨z.1.1, z.2.1⟩ : T), (⟨z.1.2, z.2.2⟩ : P))) (by fun_prop), fun x =>
      ⟨univ, Filter.univ_mem, A, fun z _ => hA (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)⟩⟩

variable {k : ℕ} {X : Manifold (k + 1)} {n : SimplexCategoryᵒᵖ}

/-- A simplex of homeomorphisms as a homeomorphism over the standard simplex. -/
def toFamily (f : (homeoGroup X).obj n) : families
    (Subtype.val : stdSimplex ℝ (Fin (n.unop.len + 1)) → _) (Subtype.val : X → _) :=
  have hT := isCompact_stdSimplex ℝ (Fin (n.unop.len + 1))
  ⟨{  toFun z := (z.1, member f z.1 z.2)
      invFun z := (z.1, (member f z.1).symm z.2)
      left_inv z := Prod.ext rfl ((member f z.1).symm_apply_apply z.2)
      right_inv z := Prod.ext rfl ((member f z.1).apply_symm_apply z.2)
      continuous_toFun := continuous_fst.prodMk (isPLFamily_member f).continuous_uncurry
      continuous_invFun := continuous_fst.prodMk (isPLFamily_member_symm f).continuous_uncurry },
    fun _ => rfl, isSelection_of_isPLFamily hT X.isCompact (isPLFamily_member f),
    isSelection_of_isPLFamily hT X.isCompact (isPLFamily_member_symm f)⟩

theorem toFamily_apply (f : (homeoGroup X).obj n) (t) (x : X) :
    (toFamily f).1 (t, x) = (t, member f t x) := rfl

/-- A homeomorphism over the standard simplex as a simplex of homeomorphisms. -/
def ofFamily (Φ : families (Subtype.val : stdSimplex ℝ (Fin (n.unop.len + 1)) → _)
    (Subtype.val : X → _)) (hΦ : ∀ x ∈ range X.incl, ∀ t, Φ.1 (t, x) = (t, x)) :
    (homeoGroup X).obj n :=
  homeoSimplices.mk (fun t x => (Φ.1 (t, x)).2)
    (isPLFamily_of_isSelection (continuous_snd.comp Φ.1.continuous) Φ.2.2.1)
    (fun t => bijective_iff_has_inverse.2 ⟨fun x => (Φ.1.symm (t, x)).2,
      fun x => (congrArg (fun z => (Φ.1.symm z).2) (mk_snd_apply Φ t x)).trans
        (congrArg Prod.snd (Φ.1.symm_apply_apply _)),
      fun x => (congrArg (fun z => (Φ.1 z).2) (mk_snd_symm_apply Φ t x)).trans
        (congrArg Prod.snd (Φ.1.apply_symm_apply _))⟩)
    fun t x => congrArg Prod.snd (hΦ _ (mem_range_self x) t)

theorem ofFamily_toFamily (f : (homeoGroup X).obj n) (h) : ofFamily (toFamily f) h = f :=
  homeoGroup.ext fun _ _ => rfl

end FurtherProofs.BlobAction

end
