import Canon.Bridge.Proofs.JSJ.Seifert

/-!
# Seifert fibrations as partitions

`Canon.IsSeifertFibration F` says that the set `F` of subsets of a space is a partition into
circles that have fibred solid tori for neighbourhoods.  `Manifold3.SeifertFibration M` is such a
partition of an orientable 3-manifold `M`, given as an equivalence relation.  On an orientable
3-manifold the two notions agree: each partition of the first kind is the partition into fibres of
exactly one Seifert fibration of the second kind.

## Main results

* `Published2.Links.SeifertFibration.seifertFibrationEquiv`: the bijection.
* `Published2.Links.SeifertFibration.isSeifertFibration_iff`: the same for one partition.
-/

noncomputable section

open Set Topology

namespace Published2.Links.SeifertFibration

/-- A fibred solid torus in the sense of `Manifold3.fibredSolidTorus` is, after the two factors of
the solid torus have been exchanged, one in the sense of `Canon.fibredSolidTorusFiber`. -/
theorem exists_fibredSolidTorusFiber {p q : ℤ} (h : IsCoprime p q) (hq : q ≠ 0) :
    ∃ (p' : ℤ) (q' : ℕ), 0 < q' ∧ IsCoprime p' (q' : ℤ) ∧ ∀ x : Canon.SolidTorus,
      Canon.fibredSolidTorusFiber p' q' x =
        {y | (Manifold3.fibredSolidTorus p q).r (x.2, x.1) (y.2, y.1)} := by
  rcases lt_or_gt_of_ne hq with h0 | h0
  · refine ⟨p, q.natAbs, Int.natAbs_pos.2 hq, ?_, fun x => Set.ext fun y => ?_⟩
    · rw [Int.ofNat_natAbs_of_nonpos h0.le]
      exact h.neg_right
    · rw [Canon.mem_fibredSolidTorusFiber_iff, Int.ofNat_natAbs_of_nonpos h0.le]
      refine ⟨fun hv => ?_, Manifold3.fibredSolidTorus_neg_neg_le _ _⟩
      have := Manifold3.fibredSolidTorus_neg_neg_le _ _ hv
      rwa [neg_neg, neg_neg] at this
  · refine ⟨-p, q.natAbs, Int.natAbs_pos.2 hq, ?_, fun x => Set.ext fun y => ?_⟩
    · rw [Int.natAbs_of_nonneg h0.le]
      exact h.neg_left
    · rw [Canon.mem_fibredSolidTorusFiber_iff, Int.natAbs_of_nonneg h0.le, neg_neg]
      rfl

variable {M : Type*} [TopologicalSpace M]

/-- The fibres of a Seifert fibration in the sense of `Manifold3.SeifertFibration` form a Seifert
fibration in the sense of `Canon.IsSeifertFibration`. -/
theorem isSeifertFibration_classes (S : Manifold3.SeifertFibration M) :
    Canon.IsSeifertFibration S.fibres.classes := by
  refine ⟨S.fibres.isPartition_classes, S.isCircle, fun C hC => ?_⟩
  obtain ⟨a, rfl⟩ := hC
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds a
  obtain ⟨p', q', hq', hco, hfib⟩ := exists_fibredSolidTorusFiber hpq hq
  refine ⟨p', q', fun x => (e.symm (x.2, x.1)).1, hq', hco,
    IsEmbedding.subtypeVal.comp
      (e.symm.isEmbedding.comp (Homeomorph.prodComm Circle _).isEmbedding), ?_, fun x => ?_⟩
  · exact Filter.mem_of_superset hN fun y hy =>
      ⟨((e ⟨y, hy⟩).2, (e ⟨y, hy⟩).1), congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩
  · rw [hfib]
    refine ⟨(e.symm (x.2, x.1)).1, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      refine S.fibres.symm ((he (e.symm _) (e.symm _)).2 ?_)
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    · have hyN : y ∈ N := hsat _ (e.symm (x.2, x.1)).2 y (S.fibres.symm hy)
      refine ⟨((e ⟨y, hyN⟩).2, (e ⟨y, hyN⟩).1), ?_,
        congrArg Subtype.val (e.symm_apply_apply ⟨y, hyN⟩)⟩
      have := (he (e.symm (x.2, x.1)) ⟨y, hyN⟩).1 (S.fibres.symm hy)
      rwa [e.apply_symm_apply] at this

/-- A Seifert fibration in the sense of `Canon.IsSeifertFibration` of an orientable 3-manifold, as
a Seifert fibration in the sense of `Manifold3.SeifertFibration` with the same fibres. -/
def ofPartition (hM : Manifold3.IsOrientableManifold M) {F : Set (Set M)}
    (h : Canon.IsSeifertFibration F) : Manifold3.SeifertFibration M where
  isOrientableManifold := hM
  fibres := Setoid.mkClasses F h.1.2
  isCircle := by
    rw [Setoid.classes_mkClasses F h.1]
    exact h.2.1
  exists_fibredSolidTorus := by
    rw [Setoid.classes_mkClasses F h.1]
    intro C hC
    obtain ⟨p, q, φ, hq, hco, hφ, hN, himg⟩ := h.2.2 C hC
    have hself (v : Canon.SolidTorus) : v ∈ Canon.fibredSolidTorusFiber p q v :=
      ⟨1, Prod.ext (by simp) (Subtype.ext (by simp [Canon.rotateDisc]))⟩
    have huniq {D : Set M} (hD : D ∈ F) {v : Canon.SolidTorus} (hv : φ v ∈ D) :
        D = φ '' Canon.fibredSolidTorusFiber p q v :=
      (h.1.2 (φ v)).unique ⟨hD, hv⟩ ⟨himg v, v, hself v, rfl⟩
    let e : range φ ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
      hφ.toHomeomorph.symm.trans (Homeomorph.prodComm Circle _)
    have he (v : Canon.SolidTorus) : e ⟨φ v, v, rfl⟩ = (v.2, v.1) :=
      congrArg Prod.swap (hφ.toHomeomorph.symm_apply_apply v)
    refine ⟨range φ, -p, q, e, hN, ?_, hco.neg_left, by exact_mod_cast hq.ne', ?_⟩
    · rintro D hD ⟨_, hvD, v, rfl⟩
      rw [huniq hD hvD]
      exact image_subset_range φ _
    · ext ⟨_, v, rfl⟩ ⟨_, w, rfl⟩
      rw [Setoid.comap_rel, Setoid.comap_rel, he, he]
      refine Iff.trans ?_ (hφ.injective.mem_set_image.trans Canon.mem_fibredSolidTorusFiber_iff)
      rw [Setoid.eq_eqv_class_of_mem h.1.2 (himg v) ⟨v, hself v, rfl⟩]
      exact Setoid.comm' _

/-- On an orientable 3-manifold the Seifert fibrations in the sense of `Manifold3.SeifertFibration`
are, through their sets of fibres, those in the sense of `Canon.IsSeifertFibration`. -/
def seifertFibrationEquiv (hM : Manifold3.IsOrientableManifold M) :
    Manifold3.SeifertFibration M ≃ {F : Set (Set M) // Canon.IsSeifertFibration F} where
  toFun S := ⟨S.fibres.classes, isSeifertFibration_classes S⟩
  invFun F := ofPartition hM F.2
  left_inv S := by
    obtain ⟨h, r, hc, hr⟩ := S
    simp only [ofPartition, Setoid.mkClasses_classes]
  right_inv F := Subtype.ext (Setoid.classes_mkClasses F.1 F.2.1)

/-- On an orientable 3-manifold, a set of subsets is a Seifert fibration in the sense of
`Canon.IsSeifertFibration` exactly when it is the set of fibres of a Seifert fibration in the sense
of `Manifold3.SeifertFibration`. -/
theorem isSeifertFibration_iff (hM : Manifold3.IsOrientableManifold M) (F : Set (Set M)) :
    Canon.IsSeifertFibration F ↔ ∃ S : Manifold3.SeifertFibration M, S.fibres.classes = F :=
  ⟨fun h => ⟨ofPartition hM h, Setoid.classes_mkClasses F h.1⟩,
    fun ⟨S, hS⟩ => hS ▸ isSeifertFibration_classes S⟩

end Published2.Links.SeifertFibration
