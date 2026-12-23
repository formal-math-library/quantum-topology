/-
A set that locally consists of framed arcs, cut into finitely many framed arcs.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Stars

/-!
# Cutting a set of framed points into framed arcs

A set of oriented framed points that locally consists of framed arcs and whose points form a
compact set is cut by finitely many of its points into finitely many framed arcs: the components
of the complement are the inner points of framed arcs with ends in the finite set.

## Main definitions

* `FurtherTheorems.SLnInjective.pieces`: the components of the complement of some points.
* `FurtherTheorems.SLnInjective.IsPieceArc`: a framed arc whose inner points form a piece.

## Main results

* `FurtherTheorems.SLnInjective.exists_finite_pieces`: the arcs.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

omit [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The inner points of an embedded arc, open in `X`, between two consecutive times at which the
arc meets `Q` form a component of the complement of `Q` in `X`. -/
theorem connectedComponentIn_eq_image [T2Space S] {X Q U : Set (S × ℝ)} {f : ℝ → S × ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hinj : InjOn f (Icc 0 1)) (hU : IsOpen U)
    (hXU : X ∩ U = f '' Ioo 0 1) {s t u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hsQ : f s ∈ Q) (htQ : f t ∈ Q) (hu : u ∈ Ioo s t) (hQ : ∀ r ∈ Ioo s t, f r ∉ Q) :
    connectedComponentIn (X \ Q) (f u) = f '' Ioo s t := by
  have hst : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
  have hst' : Ioo s t ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hs.1 ht.2
  have hclosed : ∀ K : Set ℝ, _root_.IsClosed K → K ⊆ Icc 0 1 → _root_.IsClosed (f '' K) :=
    fun K hK hsub => ((isCompact_Icc.of_isClosed_subset hK hsub).image_of_continuousOn
      (hf.mono hsub)).isClosed
  refine Subset.antisymm ?_ ?_
  · have hc := isPreconnected_connectedComponentIn (x := f u) (F := X \ Q)
    have hx : f u ∈ connectedComponentIn (X \ Q) (f u) :=
      mem_connectedComponentIn ⟨(hXU.superset ⟨u, hst' hu, rfl⟩).1, hQ u hu⟩
    set v₁ := U \ f '' (Icc 0 1 \ Ioo s t) with hv₁
    set v₂ := (f '' Icc s t)ᶜ with hv₂
    have h₁ : IsOpen v₁ := hU.sdiff (hclosed _ (isClosed_Icc.sdiff isOpen_Ioo) sdiff_subset)
    have h₂ : IsOpen v₂ := (hclosed _ isClosed_Icc hst).isOpen_compl
    have key : ∀ y ∈ X, y ∈ v₁ → y ∈ f '' Ioo s t := by
      rintro y hy ⟨hyU, hyn⟩
      obtain ⟨r, hr, rfl⟩ := hXU.subset ⟨hy, hyU⟩
      refine ⟨r, ?_, rfl⟩
      by_contra hne
      exact hyn ⟨r, ⟨Ioo_subset_Icc_self hr, hne⟩, rfl⟩
    have hcov : connectedComponentIn (X \ Q) (f u) ⊆ v₁ ∪ v₂ := by
      intro y hy
      have hy' := connectedComponentIn_subset _ _ hy
      by_cases hyv : y ∈ v₂
      · exact Or.inr hyv
      obtain ⟨r, hr, rfl⟩ := not_not.1 hyv
      have hr' : r ∈ Ioo s t := by
        refine ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
        · rintro rfl
          exact hy'.2 hsQ
        · rintro rfl
          exact hy'.2 htQ
      refine Or.inl ⟨(hXU.superset ⟨r, hst' hr', rfl⟩).2, ?_⟩
      rintro ⟨r', hr1, he⟩
      have := hinj hr1.1 (hst hr) he
      exact hr1.2 (this ▸ hr')
    rcases isPreconnected_iff_subset_of_disjoint.1 hc v₁ v₂ h₁ h₂ hcov (by
      refine eq_empty_iff_forall_notMem.2 fun y hy => hy.2.2 ?_
      obtain ⟨r, hr, rfl⟩ := key y (connectedComponentIn_subset _ _ hy.1).1 hy.2.1
      exact ⟨r, Ioo_subset_Icc_self hr, rfl⟩) with h | h
    · exact fun y hy => key y (connectedComponentIn_subset _ _ hy).1 (h hy)
    · exact absurd ⟨u, Ioo_subset_Icc_self hu, rfl⟩ (h hx)
  · refine (isPreconnected_Ioo.image f (hf.mono (hst'.trans Ioo_subset_Icc_self))).subset_connectedComponentIn
      ⟨u, hu, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨(hXU.superset ⟨r, hst' hr, rfl⟩).1, hQ r hr⟩

/-- The components of the set of points of `A` outside `Q`. -/
def pieces (A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) (Q : Set (S × ℝ)) :
    Set (Set (S × ℝ)) :=
  (fun x => connectedComponentIn (Sigma.fst '' A \ Q) x) '' (Sigma.fst '' A \ Q)

/-- The framed arc `γ` belongs to `A`, has its ends in `Q` and has the inner points `C`. -/
structure IsPieceArc (A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) (Q C : Set (S × ℝ))
    (γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- The arc is regular. -/
  framed : IsFramedCurve γ (Icc 0 1)
  /-- The arc is embedded. -/
  injOn : InjOn (fun t => (γ t).proj) (Icc 0 1)
  /-- The arc belongs to the set. -/
  subset : framedPoints γ (Icc 0 1) ⊆ A
  /-- The set has no other framed points over the inner points of the arc. -/
  mem_framedPoints : ∀ x ∈ A, x.1 ∈ C → x ∈ framedPoints γ (Icc 0 1)
  /-- Its ends are in the finite set. -/
  mem_end : ∀ b, (γ (endTime b)).proj ∈ Q
  /-- Its inner points are those of the piece. -/
  image_eq : (fun t => (γ t).proj) '' Ioo 0 1 = C

/-- **A set that locally consists of framed arcs is cut by finitely many points into finitely many
framed arcs.** -/
theorem exists_finite_pieces [T2Space S] {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))}
    (hA : IsCompact (Sigma.fst '' A)) (st : ∀ p ∈ Sigma.fst '' A, Nonempty (Star A p))
    {V : Set (S × ℝ)} (hV : V.Finite) (hVA : V ⊆ Sigma.fst '' A) :
    ∃ Q : Set (S × ℝ), Q.Finite ∧ V ⊆ Q ∧ Q ⊆ Sigma.fst '' A ∧ (pieces A Q).Finite ∧
      ∀ C ∈ pieces A Q, ∃ γ, IsPieceArc A Q C γ := by
  obtain ⟨m, G, hG, hcov⟩ := exists_arcs hA st
  set Q : Set (S × ℝ) := V ∪ ⋃ i, (fun t => (G i t).proj) '' {0, 1} with hQdef
  have hQ : Q.Finite := hV.union (finite_iUnion fun i => (toFinite _).image _)
  have hend : ∀ i, ∀ t, t = 0 ∨ t = 1 → (G i t).proj ∈ Q := fun i t ht =>
    Or.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  set T : Fin m → Set ℝ := fun i => {t ∈ Icc 0 1 | (G i t).proj ∈ Q} with hTdef
  have hT : ∀ i, (T i).Finite := fun i =>
    Set.Finite.of_finite_image (f := fun t => (G i t).proj)
      (hQ.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2))
      ((hG i).2.1.mono fun t ht => ht.1)
  have key : ∀ x ∈ Sigma.fst '' A \ Q, ∃ i, ∃ s ∈ T i, ∃ t ∈ T i, s < t ∧
      connectedComponentIn (Sigma.fst '' A \ Q) x = (fun t => (G i t).proj) '' Ioo s t := by
    rintro x ⟨hx, hxQ⟩
    rw [hcov] at hx
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
    have hu0 : u ≠ 0 := fun h => hxQ (hend i u (Or.inl h))
    have hu1 : u ≠ 1 := fun h => hxQ (hend i u (Or.inr h))
    obtain ⟨s, ⟨hs, hsu⟩, hsmax⟩ := exists_max_image (T i ∩ Iio u) id ((hT i).inter_of_left _)
      ⟨0, ⟨by simp, hend i 0 (Or.inl rfl)⟩, lt_of_le_of_ne hu.1 (Ne.symm hu0)⟩
    obtain ⟨t, ⟨ht, htu⟩, htmin⟩ := exists_min_image (T i ∩ Ioi u) id ((hT i).inter_of_left _)
      ⟨1, ⟨by simp, hend i 1 (Or.inr rfl)⟩, lt_of_le_of_ne hu.2 hu1⟩
    obtain ⟨U, hU, hXU⟩ := (hG i).2.2.2.2
    refine ⟨i, s, hs, t, ht, (mem_Iio.1 hsu).trans htu,
      connectedComponentIn_eq_image (hG i).1.1.continuousOn (hG i).2.1 hU hXU hs.1 ht.1 hs.2 ht.2
        ⟨hsu, htu⟩ fun r hr hrQ => ?_⟩
    have hrT : r ∈ T i := ⟨⟨hs.1.1.trans hr.1.le, hr.2.le.trans ht.1.2⟩, hrQ⟩
    rcases lt_trichotomy r u with h | rfl | h
    · exact not_lt.2 (hsmax r ⟨hrT, h⟩) hr.1
    · exact hxQ hrQ
    · exact not_lt.2 (htmin r ⟨hrT, h⟩) hr.2
  refine ⟨Q, hQ, subset_union_left, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact hVA hx
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      rw [hcov]
      refine mem_iUnion.2 ⟨i, t, ?_, rfl⟩
      rcases ht with rfl | rfl <;> simp
  · have hfin : (⋃ i, (fun p : ℝ × ℝ => (fun t => (G i t).proj) '' Ioo p.1 p.2) ''
        (T i ×ˢ T i)).Finite := finite_iUnion fun i => ((hT i).prod (hT i)).image _
    refine hfin.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, s, hs, t, ht, -, he⟩ := key x hx
    exact mem_iUnion.2 ⟨i, (s, t), ⟨hs, ht⟩, he.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, s, hs, t, ht, hst, he⟩ := key x hx
    have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1.1 ht.1.2
    refine ⟨subArc (G i) s t, isRegularCurve_subArc (hG i).1 hst hsub,
      injOn_subArc (hG i).2.1 hst hsub, fun y hy => ?_, fun y hy hyC => ?_, fun b => ?_, ?_⟩
    · obtain ⟨r, hr, hy⟩ := (mem_framedPoints_subArc (hG i).1 hst hsub).1 hy
      exact (hG i).2.2.1 ⟨r, hsub hr, hy⟩
    · have hyC' : y.1 ∈ (fun t => (G i t).proj) '' Ioo s t := he ▸ hyC
      obtain ⟨r, hr, hry⟩ := hyC'
      obtain ⟨r', hr', a, b, c, ha, hb, hy'⟩ := (hG i).2.2.2.1 y hy
        ⟨r, Ioo_subset_Ioo hs.1.1 ht.1.2 hr, hry⟩
      obtain rfl : r = r' := (hG i).2.1 (hsub (Ioo_subset_Icc_self hr)) hr'
        (hry.trans (congrArg Sigma.fst hy'))
      exact (mem_framedPoints_subArc (hG i).1 hst hsub).2
        ⟨r, Ioo_subset_Icc_self hr, a, b, c, ha, hb, hy'⟩
    · cases b
      · simpa [subArc, affineTime, endTime] using hs.2
      · simpa [subArc, affineTime, endTime] using ht.2
    · rw [image_subArc_Ioo hst]
      exact he.symm

end FurtherTheorems.SLnInjective
