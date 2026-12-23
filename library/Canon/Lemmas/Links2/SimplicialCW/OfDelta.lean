/-
The CW structure of a Δ-complex.
-/
import Canon.Lemmas.Links2.SimplicialCW.CharMap
import Canon.Lemmas.Topology.SimplexToClosedBallBijective

/-!
# The CW structure of a Δ-complex

A Hausdorff space with a Δ-complex structure is a CW complex, with one cell for each simplex.

## Main results

* `Published2.SimplicialCW.exists_cwSpace`: the cells of this CW complex are the open simplices.
-/

universe u

open Filter Set Topology Metric

namespace Published2.SimplicialCW

variable {X : Type u} [TopologicalSpace X]

/-- The map of the closed ball that a singular simplex gives, extended by a constant. -/
private noncomputable def ballMap {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) (y : Fin n → ℝ) :
    X :=
  open Classical in
  f ((stdSimplex.toClosedBallHomeomorph n).symm
    (if h : y ∈ closedBall 0 1 then ⟨y, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩))

private theorem ballMap_apply {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X))
    (t : stdSimplex ℝ (Fin (n + 1))) :
    ballMap f (stdSimplex.toClosedBallHomeomorph n t : closedBall (0 : Fin n → ℝ) 1) = f t := by
  simp [ballMap]

private theorem continuousOn_ballMap {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ContinuousOn (ballMap f) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (f.continuous.comp (stdSimplex.toClosedBallHomeomorph n).symm.continuous).congr
    fun y => ?_
  obtain ⟨t, rfl⟩ := (stdSimplex.toClosedBallHomeomorph n).surjective y
  simp [ballMap_apply]

private theorem mem_ball_iff {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    (stdSimplex.toClosedBallHomeomorph n t : Fin n → ℝ) ∈ ball 0 1 ↔ ∀ i, 0 < t i := by
  rw [mem_ball_zero_iff]
  exact stdSimplex.norm_toClosedBall_lt_one_iff n t

private theorem exists_eq {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ closedBall (0 : Fin n → ℝ) 1) :
    ∃ t, (stdSimplex.toClosedBallHomeomorph n t : Fin n → ℝ) = y :=
  ((stdSimplex.toClosedBallHomeomorph n).surjective ⟨y, hy⟩).imp fun _ h => congrArg _ h

private theorem image_ball {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ballMap f '' ball 0 1 = f '' {t | ∀ i, 0 < t i} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := exists_eq (ball_subset_closedBall hy)
    exact ⟨t, (mem_ball_iff t).1 hy, (ballMap_apply f t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (mem_ball_iff t).2 ht, ballMap_apply f t⟩

private theorem image_closedBall {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ballMap f '' closedBall 0 1 = range f := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, rfl⟩ := exists_eq hy
    exact ⟨t, (ballMap_apply f t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, (stdSimplex.toClosedBallHomeomorph n t).2, ballMap_apply f t⟩

/-- A point of a simplex with a vanishing coordinate lies on a face. -/
private theorem exists_face_eq {n : ℕ} (t : stdSimplex ℝ (Fin (n + 2))) (ht : ¬ ∀ i, 0 < t i) :
    ∃ (i : Fin (n + 2)) (s : stdSimplex ℝ (Fin (n + 1))), stdSimplex.map i.succAbove s = t := by
  obtain ⟨k, g, s, hg, hs, rfl⟩ := exists_face t
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, g j ≠ i := by
    by_contra! h
    refine ht fun i => ?_
    obtain ⟨j, rfl⟩ := h i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_pos (fun j _ => hs j) ⟨j, by simp⟩
  choose g' hg' using fun j => Fin.exists_succAbove_eq (hi j)
  refine ⟨i, stdSimplex.map g' s, ?_⟩
  rw [stdSimplex.map_comp_apply]
  exact congrArg (fun f => stdSimplex.map f s) (funext hg')

/-- A map of a closed ball that is injective on the open ball and keeps its image apart from that
of the sphere has a continuous inverse on the image of the open ball. -/
private theorem continuousOn_symm [T2Space X] {n : ℕ} {f : (Fin n → ℝ) → X}
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (ball 0 1))
    (hs : Disjoint (f '' sphere 0 1) (f '' ball 0 1)) :
    ContinuousOn (hinj.toPartialEquiv f (ball 0 1)).symm (f '' ball 0 1) := by
  set e := hinj.toPartialEquiv f (ball 0 1)
  intro x hx
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun G hG => ?_
  have hmem : ∀ᶠ y in G, y ∈ f '' ball 0 1 := hG self_mem_nhdsWithin
  have hball : ∀ᶠ y in G, e.symm y ∈ closedBall 0 1 :=
    hmem.mono fun y hy => ball_subset_closedBall (e.map_target hy)
  obtain ⟨z, hz, hGz⟩ := (isCompact_closedBall 0 1).ultrafilter_le_nhds (G.map e.symm)
    (le_principal_iff.2 hball)
  have hfz : f z = x := by
    refine tendsto_nhds_unique (f := f ∘ e.symm) (l := G)
      ((hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hGz, hball⟩)) ?_
    exact (tendsto_id.mono_left (hG.trans nhdsWithin_le_nhds)).congr'
      (hmem.mono fun y hy => (e.right_inv hy).symm)
  have hzb : z ∈ ball 0 1 := by
    by_contra h
    exact Set.disjoint_left.1 hs ⟨z, closedBall_sdiff_ball.subset ⟨hz, h⟩, hfz⟩ hx
  have : e.symm x = z := by
    rw [← hfz]
    exact e.left_inv hzb
  rw [this]
  exact hGz

/-- A Hausdorff space with a Δ-complex structure is a CW complex whose open cells are the open
simplices. -/
theorem exists_cwSpace [T2Space X] (K : DeltaComplexStructure X) :
    ∃ c : CWSpace X, ∃ σ : ∀ n, K.simplex n ≃ c.cell n, ∀ n α,
      RelCWComplex.openCell (C := (univ : Set X)) n (σ n α) =
        K.charMap n α '' {t | ∀ i, 0 < t i} := by
  have hinj : ∀ n (α : K.simplex n), InjOn (ballMap (K.charMap n α)) (ball 0 1) := by
    intro n α y hy z hz h
    obtain ⟨s, rfl⟩ := exists_eq (ball_subset_closedBall hy)
    obtain ⟨t, rfl⟩ := exists_eq (ball_subset_closedBall hz)
    rw [ballMap_apply, ballMap_apply] at h
    rw [K.injOn_charMap n α ((mem_ball_iff s).1 hy) ((mem_ball_iff t).1 hz) h]
  have hdisj : ∀ p q : Σ n, K.simplex n, ∀ x, x ∈ ballMap (K.charMap p.1 p.2) '' ball 0 1 →
      x ∈ ballMap (K.charMap q.1 q.2) '' ball 0 1 → p = q := by
    intro p q x hp hq
    rw [image_ball] at hp hq
    exact (K.existsUnique_mem x).unique hp hq
  have hmaps : ∀ n (α : K.simplex n), ∃ I : ∀ m, Finset (K.simplex m),
      ballMap (K.charMap n α) '' sphere 0 1 ⊆
        ⋃ (m < n) (j ∈ I m), ballMap (K.charMap m j) '' closedBall 0 1 := by
    rintro (_ | n) α
    · refine ⟨fun _ => ∅, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim y 0, norm_zero] at hy
      exact absurd hy zero_ne_one
    · classical
      choose β hβ using K.face_eq n α
      refine ⟨fun m => if h : m = n then Finset.univ.image fun i => h ▸ β i else ∅, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨t, rfl⟩ := exists_eq (sphere_subset_closedBall hy)
      obtain ⟨i, s, rfl⟩ := exists_face_eq t fun h => by
        have := mem_ball_zero_iff.1 ((mem_ball_iff t).2 h)
        rw [mem_sphere_zero_iff_norm.1 hy] at this
        exact lt_irrefl _ this
      simp only [mem_iUnion]
      refine ⟨n, n.lt_succ_self, β i, by simp, ?_⟩
      rw [image_closedBall, ballMap_apply, hβ]
      exact mem_range_self s
  have hlower : ∀ n (α : K.simplex n),
      Disjoint (ballMap (K.charMap n α) '' sphere 0 1) (ballMap (K.charMap n α) '' ball 0 1) := by
    intro n α
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hx
    obtain ⟨t, rfl⟩ := exists_eq (sphere_subset_closedBall hy)
    obtain ⟨k, g, s, hg, hs, rfl⟩ := exists_face t
    obtain ⟨β, hβ⟩ := exists_charMap_face K α g hg
    rw [image_ball, ballMap_apply, hβ] at hx
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1
      ((K.existsUnique_mem _).unique (y₁ := ⟨n, α⟩) (y₂ := ⟨k, β⟩) hx ⟨s, hs, rfl⟩)
    rw [hg.eq_id, stdSimplex.map_id_apply] at hy
    have := mem_ball_zero_iff.1 ((mem_ball_iff s).2 hs)
    rw [mem_sphere_zero_iff_norm.1 hy] at this
    exact lt_irrefl _ this
  let c : CWComplex (univ : Set X) :=
    { cell := K.simplex
      map := fun n α => (hinj n α).toPartialEquiv _ _
      source_eq := fun _ _ => rfl
      continuousOn := fun n α => continuousOn_ballMap (K.charMap n α)
      continuousOn_symm := fun n α =>
        continuousOn_symm (continuousOn_ballMap _) (hinj n α) (hlower n α)
      pairwiseDisjoint' := fun p _ q _ hpq =>
        Set.disjoint_left.2 fun x hp hq => hpq (hdisj p q x hp hq)
      mapsTo' := fun n α => (hmaps n α).imp fun I hI => mapsTo_iff_image_subset.2 hI
      closed' := fun A _ hA => by
        rw [← isOpen_compl_iff, K.isOpen_iff]
        intro n α
        rw [preimage_compl, isOpen_compl_iff]
        have : IsClosed (A ∩ ballMap (K.charMap n α) '' closedBall 0 1) := hA n α
        rw [image_closedBall] at this
        simpa using this.preimage (K.charMap n α).continuous
      union' := by
        refine eq_univ_of_forall fun x => ?_
        obtain ⟨⟨n, α⟩, ⟨t, -, rfl⟩, -⟩ := K.existsUnique_mem x
        exact mem_iUnion₂.2 ⟨n, α, (image_closedBall (K.charMap n α)).symm ▸ mem_range_self t⟩ }
  exact ⟨{ toT2Space := ‹_›, toCWComplex := c }, fun _ => Equiv.refl _,
    fun n α => image_ball (K.charMap n α)⟩

end Published2.SimplicialCW
