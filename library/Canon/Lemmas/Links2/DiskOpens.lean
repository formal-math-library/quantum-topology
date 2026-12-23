/-
Lemmas on open subsets that are finite disjoint unions of disks.
-/
import Canon.Lemmas.Links2.DiskOpens.Chart
import Canon.Published2.DiskOpens

/-!
# Finite disjoint unions of disks in a manifold: descriptions and constructions

## Main results

* `Published2.DiskOpens.mem_diskUnions_iff_exists_isOpenEmbedding`: a finite disjoint union of
  disks is the image of an open embedding of `Fin k × ℝⁿ`.
* `Published2.DiskOpens.mem_diskUnions_iff_exists_pieces`: it is the union of finitely many
  pairwise disjoint open subsets homeomorphic to `ℝⁿ`.
* `Published2.DiskOpens.mem_smoothDiskUnions_iff_exists_isLocalDiffeomorph`: in a smooth manifold
  it is the union of the disjoint images of finitely many smooth open embeddings of `ℝⁿ`.
* `Published2.DiskOpens.smoothDiskUnions_subset`: the smooth disjoint unions of disks are
  topological ones.
* `Published2.DiskOpens.mem_smoothDiskUnions_of_chart`: the domain of a chart onto `ℝⁿ` is a
  smooth disk.
* `Published2.DiskOpens.sup_mem_diskUnions`, `Published2.DiskOpens.sup_mem_smoothDiskUnions`: the
  union of two disjoint members is a member.
-/

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace Published2.DiskOpens

section Topological

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {U V : Opens M}

/-- The finite disjoint unions of disks in `M` are the images of the open embeddings of
`Fin k × ℝⁿ` in `M`. -/
theorem mem_diskUnions_iff_exists_isOpenEmbedding :
    U ∈ diskUnions n M ↔ ∃ (k : ℕ) (f : Fin k × EuclideanSpace ℝ (Fin n) → M),
      Topology.IsOpenEmbedding f ∧ range f = U := by
  constructor
  · rintro ⟨k, ⟨e⟩⟩
    refine ⟨k, fun p => (e.symm p : M), U.2.isOpenEmbedding_subtypeVal.comp
      e.symm.isOpenEmbedding, ?_⟩
    ext x
    refine ⟨?_, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨p, rfl⟩
    exact (e.symm p).2
  · rintro ⟨k, f, hf, hU⟩
    exact ⟨k, ⟨(Homeomorph.setCongr hU.symm).trans hf.toIsEmbedding.toHomeomorph.symm⟩⟩

/-- The finite disjoint unions of disks in `M` are the unions of finitely many pairwise disjoint
open subsets that are homeomorphic to `ℝⁿ`. -/
theorem mem_diskUnions_iff_exists_pieces :
    U ∈ diskUnions n M ↔ ∃ (k : ℕ) (W : Fin k → Opens M), Pairwise (onFun Disjoint W) ∧
      ⨆ i, W i = U ∧ ∀ i, Nonempty (W i ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  rw [mem_diskUnions_iff_exists_isOpenEmbedding]
  constructor
  · rintro ⟨k, f, hf, hU⟩
    have hi : ∀ i, Topology.IsOpenEmbedding fun x => f (i, x) := fun i =>
      hf.comp (.of_continuous_injective_isOpenMap (by fun_prop) (Prod.mk_right_injective i)
        fun s hs => by
          rw [← singleton_prod]
          exact (isOpen_discrete {i}).prod hs)
    refine ⟨k, fun i => ⟨range fun x => f (i, x), (hi i).isOpen_range⟩, fun i j hij => ?_, ?_,
      fun i => ⟨(hi i).toIsEmbedding.toHomeomorph.symm⟩⟩
    · rw [onFun, ← Opens.coe_disjoint, Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact hij (congrArg Prod.fst (hf.injective hy)).symm
    · apply Opens.ext
      rw [← hU, Opens.coe_iSup]
      ext x
      simp
  · rintro ⟨k, W, hW, rfl, e⟩
    refine ⟨k, fun p => ((e p.1).some.symm p.2 : M), ?_, ?_⟩
    · refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
      · rw [continuous_prod_of_discrete_left]
        exact fun i => continuous_subtype_val.comp (e i).some.symm.continuous
      · rintro ⟨i, x⟩ ⟨j, y⟩ h
        by_cases hij : i = j
        · subst hij
          exact Prod.ext rfl ((e i).some.symm.injective (Subtype.ext h))
        · have h1 : ((e i).some.symm x : M) ∈ W j := by
            rw [show ((e i).some.symm x : M) = (e j).some.symm y from h]
            exact ((e j).some.symm y).2
          exact (Set.disjoint_left.1 (Opens.coe_disjoint.2 (hW hij)) ((e i).some.symm x).2 h1).elim
      · rw [isOpenMap_prod_of_discrete_left]
        exact fun i => (W i).2.isOpenEmbedding_subtypeVal.isOpenMap.comp
          (e i).some.symm.isOpenMap
    · ext x
      simp only [mem_range, Opens.coe_iSup, mem_iUnion, Prod.exists]
      refine exists_congr fun i => ⟨?_, fun hx => ⟨(e i).some ⟨x, hx⟩, by simp⟩⟩
      rintro ⟨y, rfl⟩
      exact ((e i).some.symm y).2

/-- The union of a finite family of pairwise disjoint open subsets that are homeomorphic to `ℝⁿ`
is a finite disjoint union of disks. -/
theorem mem_diskUnions_of_finite {ι : Type*} [Finite ι] (W : ι → Opens M)
    (hW : Pairwise (onFun Disjoint W)) (hU : ⨆ i, W i = U)
    (h : ∀ i, Nonempty (W i ≃ₜ EuclideanSpace ℝ (Fin n))) : U ∈ diskUnions n M := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact mem_diskUnions_iff_exists_pieces.2 ⟨k, W ∘ e.symm, hW.comp_of_injective e.symm.injective,
    (e.symm.iSup_comp (g := W)).trans hU, fun i => h _⟩

/-- The empty set is the disjoint union of no disks. -/
theorem bot_mem_diskUnions : (⊥ : Opens M) ∈ diskUnions n M :=
  mem_diskUnions_of_finite (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (by simp) fun i => i.elim0

/-- The union of two disjoint members of `Disj(M)` is a member. -/
theorem sup_mem_diskUnions (hU : U ∈ diskUnions n M) (hV : V ∈ diskUnions n M)
    (h : Disjoint U V) : U ⊔ V ∈ diskUnions n M := by
  obtain ⟨k, W, hW, rfl, e⟩ := mem_diskUnions_iff_exists_pieces.1 hU
  obtain ⟨l, W', hW', rfl, e'⟩ := mem_diskUnions_iff_exists_pieces.1 hV
  refine mem_diskUnions_of_finite (Sum.elim W W') ?_ (iSup_sum.trans (by simp)) ?_
  · rintro (i | i) (j | j) hij
    · exact hW fun h' => hij (congrArg _ h')
    · exact h.mono (le_iSup W i) (le_iSup W' j)
    · exact (h.mono (le_iSup W j) (le_iSup W' i)).symm
    · exact hW' fun h' => hij (congrArg _ h')
  · rintro (i | i)
    exacts [e i, e' i]

/-- An open disk, an open subset homeomorphic to `ℝⁿ`, is a member of `Disj(M)`. -/
theorem mem_diskUnions_of_homeomorph (e : U ≃ₜ EuclideanSpace ℝ (Fin n)) : U ∈ diskUnions n M :=
  mem_diskUnions_of_finite (fun _ : Unit => U) (fun _ _ h => (h rfl).elim) (by simp) fun _ => ⟨e⟩

end Topological

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {U V : Opens M}

/-- The smooth finite disjoint unions of disks are finite disjoint unions of disks. -/
theorem smoothDiskUnions_subset : smoothDiskUnions I n M ⊆ diskUnions n M := by
  rintro U ⟨k, W, hW, hU, e⟩
  exact mem_diskUnions_iff_exists_pieces.2 ⟨k, W, hW, hU, fun i => (e i).map fun e =>
    e.toHomeomorph⟩

/-- The union of a finite family of pairwise disjoint open subsets that are diffeomorphic to `ℝⁿ`
is a smooth finite disjoint union of disks. -/
theorem mem_smoothDiskUnions_of_finite {ι : Type*} [Finite ι] (W : ι → Opens M)
    (hW : Pairwise (onFun Disjoint W)) (hU : ⨆ i, W i = U)
    (h : ∀ i, Nonempty (W i ≃ₘ⟮I, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))) :
    U ∈ smoothDiskUnions I n M := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨k, W ∘ e.symm, hW.comp_of_injective e.symm.injective,
    (e.symm.iSup_comp (g := W)).trans hU, fun i => h _⟩

/-- The union of two disjoint smooth finite disjoint unions of disks is one. -/
theorem sup_mem_smoothDiskUnions (hU : U ∈ smoothDiskUnions I n M)
    (hV : V ∈ smoothDiskUnions I n M) (h : Disjoint U V) : U ⊔ V ∈ smoothDiskUnions I n M := by
  obtain ⟨k, W, hW, rfl, e⟩ := hU
  obtain ⟨l, W', hW', rfl, e'⟩ := hV
  refine mem_smoothDiskUnions_of_finite (Sum.elim W W') ?_ (iSup_sum.trans (by simp)) ?_
  · rintro (i | i) (j | j) hij
    · exact hW fun h' => hij (congrArg _ h')
    · exact h.mono (le_iSup W i) (le_iSup W' j)
    · exact (h.mono (le_iSup W j) (le_iSup W' i)).symm
    · exact hW' fun h' => hij (congrArg _ h')
  · rintro (i | i)
    exacts [e i, e' i]

/-- An open subset diffeomorphic to `ℝⁿ` is a smooth finite disjoint union of disks. -/
theorem mem_smoothDiskUnions_of_diffeomorph (e : U ≃ₘ⟮I, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)) :
    U ∈ smoothDiskUnions I n M :=
  mem_smoothDiskUnions_of_finite (fun _ : Unit => U) (fun _ _ h => (h rfl).elim) (by simp)
    fun _ => ⟨e⟩

/-- The smooth finite disjoint unions of disks in `M` are the unions of the pairwise disjoint
images of finitely many smooth open embeddings of `ℝⁿ`, the injective local diffeomorphisms. -/
theorem mem_smoothDiskUnions_iff_exists_isLocalDiffeomorph :
    U ∈ smoothDiskUnions I n M ↔ ∃ (k : ℕ) (φ : Fin k → EuclideanSpace ℝ (Fin n) → M),
      (∀ i, IsLocalDiffeomorph (𝓡 n) I ∞ (φ i)) ∧ (∀ i, Injective (φ i)) ∧
        Pairwise (onFun Disjoint fun i => range (φ i)) ∧ ⋃ i, range (φ i) = U := by
  constructor
  · rintro ⟨k, W, hW, rfl, e⟩
    have hr : ∀ i, range (fun x => ((e i).some.symm x : M)) = W i := fun i => by
      ext x
      refine ⟨?_, fun hx => ⟨(e i).some ⟨x, hx⟩, by simp⟩⟩
      rintro ⟨y, rfl⟩
      exact ((e i).some.symm y).2
    refine ⟨k, fun i x => ((e i).some.symm x : M), fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
    · exact fun x => ((e i).some.symm.isLocalDiffeomorph x).comp I M
        (Manifold.isLocalDiffeomorph_subtype_val (W i) _)
    · exact Subtype.val_injective.comp (e i).some.symm.injective
    · rw [onFun, hr, hr, Opens.coe_disjoint]
      exact hW hij
    · simp_rw [hr, Opens.coe_iSup]
  · rintro ⟨k, φ, hφ, hinj, hd, hU⟩
    refine ⟨k, fun i => (hφ i).image, fun i j hij => Opens.coe_disjoint.1 (hd hij), ?_, fun i => ?_⟩
    · apply Opens.ext
      rw [← hU, Opens.coe_iSup]
      rfl
    · have h1 := Manifold.isLocalDiffeomorph_codRestrict_opens (hφ i) (hφ i).image mem_range_self
      refine ⟨(h1.diffeomorphOfBijective ⟨fun x y h => hinj i (congrArg Subtype.val h), ?_⟩).symm⟩
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩

/-- The domain of a chart of a smooth `n`-manifold that is onto `ℝⁿ` is a smooth disk. -/
theorem mem_smoothDiskUnions_of_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (ht : e.target = univ) :
    (⟨e.source, e.open_source⟩ : Opens M) ∈ smoothDiskUnions (𝓡 n) n M :=
  mem_smoothDiskUnions_of_finite (fun _ : Unit => _) (fun _ _ h => (h rfl).elim) (by simp)
    fun _ => nonempty_diffeomorph_source he ht

end Smooth

end Published2.DiskOpens
