/-
The wings of two triangulations of one simple polyhedron.
-/
import Canon.Lemmas.Links2.Proofs.DualTriangulation.Wings

/-!
# The wings of two triangulations of a simple polyhedron

Let two complexes triangulate one simple polyhedron.  A wing of the first matches a wing of the
second when somewhere on the singular edge of the second the two lie on one sheet.  Every wing of
the second is matched, and wings that follow each other are matched with wings that follow each
other.

## Main definitions and results

* `Published2.Links.DualTriangulation.WingOn`, `Published2.Links.DualTriangulation.Matches`: a wing
  on a sheet, and matching wings.
* `Published2.Links.DualTriangulation.exists_matches`: wings are matched.
* `Published2.Links.DualTriangulation.wingLinked_of_matches`: following each other is kept.
-/

noncomputable section

open Canon Canon.GluingSpines Filter Geometry Set SpineModel SpinePointKinds Topology

namespace Published2.Links.DualTriangulation

variable {X : Type*} [TopologicalSpace X] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F]
  {L : SimplicialComplex ℝ E} {M : SimplicialComplex ℝ F} (hL : L.faces.Finite)
  (hM : M.faces.Finite) (θ : X ≃ₜ L.space) (ψ : X ≃ₜ M.space) {x : X} {B : Set X}
  {p p' : Finset E × Finset E} {r r' : Finset F × Finset F}

/-- The wing `p` has the point `x` on its edge, and near it lies on a sheet with `B`. -/
def WingOn (B : Set X) (x : X) (p : Finset E × Finset E) : Prop :=
  IsWing hL p ∧ (θ x : E) ∈ convexHull ℝ (p.1 : Set E) ∧ OnSheet x (cell θ p.2) B

/-- Somewhere on the singular edge of the wing `r` the wing `p` is on one sheet with it. -/
def Matches (r : Finset F × Finset F) (p : Finset E × Finset E) : Prop :=
  ∃ x ∈ cell ψ r.1, WingOn hL θ (cell ψ r.2) x p

/-- A wing is on the sheet of a set near the points of a closed set. -/
theorem isClosed_wingOn (B : Set X) (p : Finset E × Finset E) : IsClosed {x | WingOn hL θ B x p} :=
  isClosed_const.inter (((p.1.finite_toSet.isClosed_convexHull ℝ).preimage
    (isEmbedding_coe θ).continuous).inter (isClosed_onSheet _ _))

/-- There are finitely many wings. -/
theorem finite_wings : {p | IsWing hL p}.Finite :=
  (hL.prod hL).subset fun _ hp => ⟨hp.1, ((mem_trianglesAt hL).1 hp.2.2.2).1.1⟩

variable {hL hM θ ψ} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : IsSimpleSpine L.space)
  (h' : IsSimpleSpine M.space)

include h' in
/-- The edge of a wing lies on a triple line. -/
theorem tripleLine_of_isWing (hr : IsWing hM r) (hx : x ∈ cell ψ r.1) :
    IsSpinePointOfKind X tripleLine x :=
  ((cell_kinds hM h' hr.1 hr.2.1 hx).resolve_left fun hd => by have := hr.2.2.1; omega).2

include h h' in
/-- On the edge of a wing of the second complex, the sheet of the wing has a wing of the first. -/
theorem exists_wingOn (hL : L.faces.Finite) (θ : X ≃ₜ L.space) (hr : IsWing hM r)
    (hx : x ∈ cell ψ r.1) : ∃ p, WingOn hL θ (cell ψ r.2) x p := by
  obtain ⟨⟨ht, htc⟩, hrt⟩ := (mem_trianglesAt hM).1 hr.2.2.2
  exact exists_isWing_onSheet hL h θ (tripleLine_of_isWing h' hr hx) (isOpen_cell hM h' ht htc)
    (fun z => disc_of_mem_cell hM h' ht htc) (mem_closure_cell ht
      (convexHull_mono (Finset.coe_subset.2 hrt) (openFace_subset_convexHull _ hx)))

include h h' in
/-- Wings on one sheet with a wing of the second complex follow each other. -/
theorem wingLinked_of_wingOn (hk : IsSpinePointOfKind X tripleLine x) (hr : IsWing hM r)
    (hp : WingOn hL θ (cell ψ r.2) x p) (hp' : WingOn hL θ (cell ψ r.2) x p') :
    WingLinked hL p p' := by
  obtain ⟨⟨ht, htc⟩, -⟩ := (mem_trianglesAt hM).1 hr.2.2.2
  exact wingLinked_of_onSheet hL h hk hp.1 hp'.1 hp.2.1 hp'.2.1
    (hp.2.2.trans hp'.2.2.symm ht fun z => disc_of_mem_cell hM h' ht htc)

include h h' in
/-- The wings that match one wing follow each other. -/
theorem wingLinked_of_matches_same (hr : IsWing hM r) (hp : Matches hL θ ψ r p)
    (hp' : Matches hL θ ψ r p') : WingLinked hL p p' := by
  obtain ⟨x, hx, hp⟩ := hp
  obtain ⟨x', hx', hp'⟩ := hp'
  refine (isPreconnected_preimage ψ (convex_openFace r.1).isPreconnected
    (openFace_subset_space hr.1)).induction₂ (fun x x' => ∀ p p', WingOn hL θ (cell ψ r.2) x p →
      WingOn hL θ (cell ψ r.2) x' p' → WingLinked hL p p') (fun x hx => ?_)
    (fun x y z _ hy _ h1 h2 p p' hp hp' => ?_)
    (fun x y _ _ h1 p p' hp hp' => (h1 p' p hp' hp).symm) hx hx' p p' hp hp'
  · have h1 : ∀ᶠ y in 𝓝 x, ∀ p ∈ {p | IsWing hL p}, WingOn hL θ (cell ψ r.2) y p →
        WingOn hL θ (cell ψ r.2) x p := by
      refine (eventually_all_finite (finite_wings hL)).2 fun p _ => ?_
      by_cases hp : WingOn hL θ (cell ψ r.2) x p
      · exact .of_forall fun _ _ => hp
      · filter_upwards [(isClosed_wingOn hL θ _ p).isOpen_compl.mem_nhds hp] with y hy h1 using
          absurd h1 hy
    filter_upwards [nhdsWithin_le_nhds h1] with y hy p p' hp hp'
    exact wingLinked_of_wingOn h h' (tripleLine_of_isWing h' hr hx) hr hp (hy p' hp'.1 hp')
  · obtain ⟨q, hq⟩ := exists_wingOn h h' hL θ hr hy
    exact (h1 p q hp hq).trans (h2 q p' hq hp')

include h h' in
/-- **Wings are matched**, also at the ends of the singular edge: a wing has a matching wing on its
sheet near each point of the closure of a part of its edge, matching on this part. -/
theorem exists_matches (hL : L.faces.Finite) (θ : X ≃ₜ L.space) (hr : IsWing hM r) {S : Set X}
    (hS : S ⊆ cell ψ r.1) (hx : x ∈ closure S) :
    ∃ p, (∃ y ∈ S, WingOn hL θ (cell ψ r.2) y p) ∧ WingOn hL θ (cell ψ r.2) x p := by
  have h1 : S ⊆ ⋃ p ∈ {p | ∃ y ∈ S, WingOn hL θ (cell ψ r.2) y p},
      {y | WingOn hL θ (cell ψ r.2) y p} := fun y hy => by
    obtain ⟨p, hp⟩ := exists_wingOn h h' hL θ hr (hS hy)
    exact mem_biUnion (x := p) ⟨y, hy, hp⟩ hp
  have hfin : {p | ∃ y ∈ S, WingOn hL θ (cell ψ r.2) y p}.Finite :=
    (finite_wings hL).subset fun p ⟨_, _, hp⟩ => hp.1
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1
    (closure_minimal h1 (hfin.isClosed_biUnion fun p _ => isClosed_wingOn hL θ _ p) hx)
  exact ⟨p, hp, hxp⟩

include h h' in
/-- **Wings that follow each other match wings that follow each other.** -/
theorem wingLinked_of_matches (hr : IsWing hM r) (hl : WingLinked hM r r')
    (hp : Matches hL θ ψ r p) (hp' : Matches hL θ ψ r' p') : WingLinked hL p p' := by
  induction hl generalizing p' with
  | refl => exact wingLinked_of_matches_same h h' hr hp hp'
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, -, w, hwb, hwc, h2, harc⟩ := hbc
    obtain ⟨⟨hbf, hb3⟩, hbt⟩ := (mem_trianglesAt hM).1 hb.2.2.2
    obtain ⟨⟨hcf, hc3⟩, hct⟩ := (mem_trianglesAt hM).1 hc.2.2.2
    have hw : {w} ∈ M.faces := M.down_closed hb.1 (by simpa) (Finset.singleton_nonempty w)
    have hwM : w ∈ M.space := M.convexHull_subset_space hw (by simp)
    let x := ψ.symm ⟨w, hwM⟩
    have hx : (ψ x : F) = w := by simp [x]
    have hk : IsSpinePointOfKind X tripleLine x := by
      have := h'.2.2.1
      refine (kind_openEmbedding_iff ψ.isOpenEmbedding
        TetrahedralCone.isConeModel_tripleLine x).1 ?_
      rcases vertex_kinds hM h' hw (hqQ := hwM) with ⟨-, hn⟩ | ⟨hk, -⟩ | ⟨-, hn⟩
      · exact absurd (h2.symm.trans hn.card_branch) (by norm_num)
      · simpa [x] using hk
      · exact absurd (h2.symm.trans hn.card_branch) (by norm_num)
    obtain ⟨pb, hpb, hxb⟩ := exists_matches h h' hL θ hb subset_rfl
      (mem_closure_cell hb.1 (x := x) (hx ▸ subset_convexHull ℝ _ hwb))
    obtain ⟨pc, hpc, hxc⟩ := exists_matches h h' hL θ hc subset_rfl
      (mem_closure_cell hc.1 (x := x) (hx ▸ subset_convexHull ℝ _ hwc))
    have hbc := linked_of_arcLinked hM harc
    rw [Finset.insert_erase (hbt hwb), Finset.insert_erase (hct hwc)] at hbc
    have ho := onSheet_of_linked hM h' (θ := ψ) (x := x) hbf hb3
      (Finset.singleton_subset_iff.2 (hbt hwb)) (by simp [cell, openFace_singleton, hx]) hbc
    refine (ih hpb).trans (.trans ?_ (wingLinked_of_matches_same h h' hc hpc hp'))
    exact wingLinked_of_onSheet hL h hk hxb.1 hxc.1 hxb.2.1 hxc.2.1
      ((hxb.2.2.trans ho hbf fun z => disc_of_mem_cell hM h' hbf hb3).trans hxc.2.2.symm hcf
        fun z => disc_of_mem_cell hM h' hcf hc3)

end Published2.Links.DualTriangulation
