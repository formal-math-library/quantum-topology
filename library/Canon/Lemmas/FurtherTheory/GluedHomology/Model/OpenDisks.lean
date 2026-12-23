import Canon.Lemmas.FurtherTheory.GluedHomology.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Open disks in the manifolds of a class

Around finitely many points of an open subset of a manifold there are disjoint disks in this subset.

## Main definitions and results

* `FurtherTheory.GluedHomology.Mfld.disks P k`: the disjoint union of `k` copies of `ℝ^n`.
* `FurtherTheory.GluedHomology.Mfld.exists_hom_disks`,
  `FurtherTheory.GluedHomology.Mfld.exists_isDiskUnion_range_subset`: disks around finitely many
  points.
* `FurtherTheory.GluedHomology.Mfld.nonempty_hom_disks`: in positive dimension `k` disks embed in
  one.
* `FurtherTheory.GluedHomology.Mfld.bijective_mk_disks`: the components of `k` disks.
-/

open CategoryTheory Topology Set

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{0} n}

/-- A point of a manifold of the class has a connected neighbourhood. -/
theorem Mfld.exists_isPreconnected_mem_nhds (M : Mfld P) (x : M) : ∃ N ∈ 𝓝 x, IsPreconnected N := by
  obtain ⟨g, hg, hx⟩ := P.exists_chart M.2 x
  exact ⟨range g, hg.isOpen_range.mem_nhds hx, isPreconnected_range hg.continuous⟩

/-- A point of an open subset of a manifold of the class lies in the image of an open embedding of
`ℝ^n` in this subset. -/
theorem Mfld.exists_isOpenEmbedding_range_subset (M : Mfld P) {O : Set M} (hO : IsOpen O) {x : M}
    (hx : x ∈ O) : ∃ g : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding g ∧ x ∈ range g ∧
      range g ⊆ O := by
  obtain ⟨g, hg, v, rfl⟩ := P.exists_chart M.2 x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hg.continuous) v hx
  let b := OpenPartialHomeomorph.univBall v r
  have hb : IsOpenEmbedding b := b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source v r)
  refine ⟨g ∘ b, hg.comp hb, ⟨0, congrArg g (OpenPartialHomeomorph.univBall_apply_zero v r)⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  refine hball ?_
  rw [← OpenPartialHomeomorph.univBall_target v hr]
  exact b.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)

variable (P) in
/-- The disjoint union of `k` copies of `ℝ^n`. -/
def Mfld.disks (k : ℕ) : Mfld P :=
  ⟨TopCat.of (Fin k × EuclideanSpace ℝ (Fin n)), P.of_homeomorph_fin_prod (Homeomorph.refl _)⟩

variable (P) in
/-- The disjoint union of `k` copies of `ℝ^n` is a disjoint union of disks. -/
theorem Mfld.isDiskUnion_disks (k : ℕ) : (disks P k).IsDiskUnion :=
  ⟨k, ⟨Homeomorph.refl _⟩⟩

/-- Around `k` points of an open subset of a manifold of the class there are `k` disjoint disks in
this subset. -/
theorem Mfld.exists_hom_disks (M : Mfld P) {O : Set M} (hO : IsOpen O) {k : ℕ} {s : Fin k → M}
    (hs : Function.Injective s) (hsO : ∀ i, s i ∈ O) :
    ∃ κ : disks P k ⟶ M, (∀ i, ∃ v, κ.1 (i, v) = s i) ∧ range κ.1 ⊆ O := by
  obtain ⟨U, hU, hd⟩ := (finite_range s).t2_separation
  choose g hg hx hr using fun i =>
    M.exists_isOpenEmbedding_range_subset (hO.inter (hU (s i)).2) ⟨hsO i, (hU (s i)).1⟩
  let κ : C(disks P k, M) := ⟨fun p => g p.1 p.2,
    continuous_prod_of_discrete_left.2 fun i => (hg i).continuous⟩
  refine ⟨Mfld.homOfInjective κ ?_, hx, ?_⟩
  · rintro ⟨i, v⟩ ⟨j, w⟩ (h : g i v = g j w)
    obtain rfl : i = j := by
      by_contra hij
      refine disjoint_left.1 (hd ⟨i, rfl⟩ ⟨j, rfl⟩ (hs.ne hij)) (hr _ ⟨v, rfl⟩).2 ?_
      rw [h]
      exact (hr _ ⟨w, rfl⟩).2
    rw [(hg i).injective h]
  · rintro _ ⟨⟨i, v⟩, rfl⟩
    exact (hr i ⟨v, rfl⟩).1

/-- Finitely many points of an open subset of a manifold of the class lie in the image of an
embedding of a disjoint union of disks in this subset. -/
theorem Mfld.exists_isDiskUnion_range_subset (M : Mfld P) {O S : Set M} (hO : IsOpen O)
    (hS : S.Finite) (hSO : S ⊆ O) :
    ∃ (D : Mfld P) (κ : D ⟶ M), D.IsDiskUnion ∧ S ⊆ range κ.1 ∧ range κ.1 ⊆ O := by
  have := hS.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  obtain ⟨κ, hκ, hr⟩ := M.exists_hom_disks hO (Subtype.val_injective.comp e.symm.injective)
    fun i => hSO (e.symm i).2
  refine ⟨disks P k, κ, isDiskUnion_disks P k, fun x hx => ?_, hr⟩
  obtain ⟨v, hv⟩ := hκ (e ⟨x, hx⟩)
  exact ⟨_, hv.trans (congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩))⟩

/-- In positive dimension every finite disjoint union of disks embeds in a disk. -/
theorem Mfld.nonempty_hom_disks [NeZero n] (k : ℕ) : Nonempty (disks P k ⟶ disks P 1) := by
  obtain ⟨κ, -⟩ := (disks P 1).exists_hom_disks isOpen_univ
    (s := fun i : Fin k => ((0 : Fin 1), EuclideanSpace.single (0 : Fin n) (i : ℝ)))
    (fun i j hij => Fin.val_injective (Nat.cast_injective (R := ℝ) (by
      simpa using congrArg (fun p : Fin 1 × EuclideanSpace ℝ (Fin n) => p.2 0) hij)))
    fun _ => trivial
  exact ⟨κ⟩

/-- The components of a disjoint union of disks are the disks. -/
theorem Mfld.bijective_mk_disks (k : ℕ) : Function.Bijective fun i : Fin k =>
    (ConnectedComponents.mk (i, 0) : ConnectedComponents (disks P k)) := by
  refine ⟨fun i j h => ?_, fun c => ?_⟩
  · have hc : Continuous (Prod.fst : disks P k → Fin k) := continuous_fst
    exact congrArg hc.connectedComponentsLift h
  · obtain ⟨⟨i, v⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    have hc : Continuous fun w : EuclideanSpace ℝ (Fin n) => ((i, w) : disks P k) := by fun_prop
    exact ⟨i, ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range hc).subset_connectedComponent
      ⟨v, rfl⟩ ⟨0, rfl⟩)⟩

end FurtherTheory.GluedHomology
