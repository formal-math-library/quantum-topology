/-
The pieces in a disc of product foams.
-/
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam

/-!
# What product foams have inside a disc

The straight product foam over a web, and the stack of two of them, whose map is the identity, are
walls outside a disc and have inside it a piece that depends only on the segments there.

* `FloerLinks.productFoam`: the stack.
* `FloerLinks.isWallsOutside_productFoam`, `FloerLinks.localPieces_productFoam_congr`.
* `FloerLinks.foamMap_productFoam`: its map is the identity.
-/

namespace FloerLinks

open GlFoam FoamCat Set

variable {Γ Δ : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- The segment under a triangle of a straight product foam. -/
def cellEdge : SubdivisionCell Γ Γ → Fin Γ.numEdges
  | .inl (e, _) => e
  | .inr (.inl (e, _)) => e
  | .inr (.inr (.inl (e, _))) => e
  | .inr (.inr (.inr e)) => e

/-- The triangle in the same place over another segment. -/
def moveCell (e : Fin Δ.numEdges) : SubdivisionCell Γ Γ → SubdivisionCell Δ Δ
  | .inl (_, j) => .inl (e, j)
  | .inr (.inl (_, j)) => .inr (.inl (e, j))
  | .inr (.inr (.inl (_, j))) => .inr (.inr (.inl (e, j)))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr e))

/-- Where a triangle of a straight product foam is: two ends and the middle of a segment. -/
theorem downFoam_vertex_cases (u : SubdivisionCell Γ Γ) :
    (∀ k, ((IsSubdivision.refl Γ).downFoam.vertex (subdivisionCell Γ Γ u) k).1 ∈
      segment ℝ (Γ.tail (cellEdge u)) (Γ.head (cellEdge u))) ∧
    ((IsSubdivision.refl Γ).downFoam.vertex (subdivisionCell Γ Γ u) 2).1 =
      (1 / 2 : ℝ) • (Γ.tail (cellEdge u) + Γ.head (cellEdge u)) ∧
    (((IsSubdivision.refl Γ).downFoam.vertex (subdivisionCell Γ Γ u) 0).1 = Γ.tail (cellEdge u) ∨
      ((IsSubdivision.refl Γ).downFoam.vertex (subdivisionCell Γ Γ u) 0).1 =
        Γ.head (cellEdge u)) := by
  have hv : (IsSubdivision.refl Γ).downFoam.vertex (subdivisionCell Γ Γ u) =
      ![rimTail Γ Γ false u, rimHead Γ Γ false u, fanApex Γ Γ false (cellFan Γ Γ id u)] :=
    subdivisionVertex_cell (parent := id) (rev := false) u
  have hm : ∀ e, (2⁻¹ : ℝ) • Γ.tail e + (2⁻¹ : ℝ) • Γ.head e ∈
      segment ℝ (Γ.tail e) (Γ.head e) := fun e =>
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  rw [hv]
  rcases u with ⟨e, l⟩ | ⟨e, l⟩ | ⟨e, l⟩ | e <;> refine ⟨fun k => ?_, ?_, ?_⟩ <;>
    try fin_cases k
  all_goals try fin_cases l
  all_goals
    simp [cellEdge, cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, left_mem_segment, right_mem_segment, hm]

/-- Triangles in the same place over segments with the same ends are the same. -/
theorem downFoam_vertex_moveCell (u : SubdivisionCell Γ Γ) (e : Fin Δ.numEdges)
    (ht : Δ.tail e = Γ.tail (cellEdge u)) (hh : Δ.head e = Γ.head (cellEdge u))
    (hth : Δ.thickness e = Γ.thickness (cellEdge u)) :
    (IsSubdivision.refl Δ).downFoam.vertex (subdivisionCell Δ Δ (moveCell e u)) =
        (IsSubdivision.refl Γ).downFoam.vertex (subdivisionCell Γ Γ u) ∧
      subdivisionLabel Δ Δ (subdivisionCell Δ Δ (moveCell e u)) =
        subdivisionLabel Γ Γ (subdivisionCell Γ Γ u) := by
  have hv : ∀ {Θ : PlaneWeb} (u : SubdivisionCell Θ Θ),
      (IsSubdivision.refl Θ).downFoam.vertex (subdivisionCell Θ Θ u) =
      ![rimTail Θ Θ false u, rimHead Θ Θ false u, fanApex Θ Θ false (cellFan Θ Θ id u)] :=
    fun {Θ} u => subdivisionVertex_cell (Γ := Θ) (Γ' := Θ) (parent := id) (rev := false) u
  rw [hv, hv]
  rcases u with ⟨e₀, l⟩ | ⟨e₀, l⟩ | ⟨e₀, l⟩ | e₀ <;>
    simp only [cellEdge] at ht hh hth <;>
    simp [subdivisionLabel, moveCell, cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
      PlaneWeb.segmentMiddle, ht, hh, hth]

/-- A triangle of a straight product foam is over the set only if its segment is. -/
theorem cellEdge_mem (hΓ : IsClearOutside U Γ) (u : SubdivisionCell Γ Γ)
    (hall : ∀ k, ((IsSubdivision.refl Γ).downFoam.vertex (subdivisionCell Γ Γ u) k).1 ∈ U) :
    Γ.tail (cellEdge u) ∈ U ∧ Γ.head (cellEdge u) ∈ U := by
  obtain ⟨-, hmid, hend⟩ := downFoam_vertex_cases u
  refine (hΓ (cellEdge u)).elim id fun h => ?_
  rcases h.2 with h' | ⟨ht, hh⟩
  · exact absurd (hmid ▸ hall 2) h'
  · rcases hend with e | e
    exacts [absurd (e ▸ hall 0) ht, absurd (e ▸ hall 0) hh]

theorem localPieces_downFoam_subset (hΓ : IsClearOutside U Γ)
    (hsub : innerSegments U Γ ⊆ innerSegments U Δ) :
    localPieces U (IsSubdivision.refl Γ).downFoam ⊆
      localPieces U (IsSubdivision.refl Δ).downFoam := by
  rintro p ⟨t, r, hall, h₁, h₂⟩
  obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ).surjective t
  obtain ⟨ht, hh⟩ := cellEdge_mem hΓ u hall
  obtain ⟨e, -, -, he⟩ := hsub ⟨_, ht, hh, rfl⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨hv, hl⟩ := downFoam_vertex_moveCell u e he.1.symm he.2.1.symm he.2.2.symm
  exact ⟨subdivisionCell Δ Δ (moveCell e u), r, by rwa [hv], by rwa [hv],
    h₂.trans hl.symm⟩

/-- A straight product foam is walls outside. -/
theorem isWallsOutside_downFoam (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ) :
    IsWallsOutside U (IsSubdivision.refl Γ).downFoam := by
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ).surjective t
    obtain ⟨hseg, -, -⟩ := downFoam_vertex_cases u
    obtain ⟨i, hi⟩ := ht
    have hout : Γ.tail (cellEdge u) ∉ U ∨ Γ.head (cellEdge u) ∉ U := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hi (hU.segment_subset h.1 h.2 (hseg i))
    refine (convexHull_min (t := segment ℝ (Γ.tail (cellEdge u)) (Γ.head (cellEdge u)) ×ˢ
      Icc (0 : ℝ) 1) ?_ ((convex_segment _ _).prod (convex_Icc _ _))).trans ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨hseg k, (IsSubdivision.refl Γ).downFoam.mem_slab _
        (Finset.mem_image.2 ⟨(_, k), Finset.mem_univ _, rfl⟩)⟩
    · refine prod_mono (fun x hx => ⟨mem_iUnion₂.2 ⟨_, ⟨_, hout, rfl⟩, hx⟩, fun hx' => ?_⟩)
        subset_rfl
      rcases hΓ (cellEdge u) with h | h
      · exact hout.elim (fun q => q h.1) fun q => q h.2
      · exact Set.eq_empty_iff_forall_notMem.1 h.1 x ⟨hx, hx'⟩
  · rw [foamSupport_downFoam_refl]
    exact prod_mono sdiff_subset subset_rfl

/-- Two straight product foams, stacked. -/
noncomputable def productFoam (Γ : PlaneWeb) : FoamBetween Γ Γ :=
  (IsSubdivision.refl Γ).downFoam.stack (IsSubdivision.refl Γ).downFoam

theorem isUndecorated_productFoam (Γ : PlaneWeb) : IsUndecorated (productFoam Γ) :=
  isUndecorated_stack (fun _ => rfl) fun _ => rfl

/-- **Its map is the identity.** -/
theorem foamMap_productFoam (Γ : PlaneWeb) (N : ℕ) :
    StateSpace.foamMap N ℤ (productFoam Γ) = LinearMap.id :=
  foamMap_stack_self (IsSubdivision.refl Γ).carriesColourings_down

/-- Its points. -/
theorem foamSupport_productFoam (Γ : PlaneWeb) :
    foamSupport (productFoam Γ) = webSupport Γ ×ˢ Icc (0 : ℝ) 1 := by
  rw [productFoam, foamSupport_stack, foamSupport_downFoam_refl]
  ext ⟨x, z⟩
  constructor
  · rintro (⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩) <;>
      simp only [lowerHalf, upperHalf, Prod.ext_iff] at e <;>
      exact ⟨(Prod.ext e.1.1 e.1.2 : a = x) ▸ ha,
        by linarith [e.2, hb.1, hb.2], by linarith [e.2, hb.1, hb.2]⟩
  · rintro ⟨hx, h0, h1⟩
    rcases le_total z (1 / 2) with h | h
    · exact Or.inl ⟨(x, 2 * z), ⟨hx, by linarith, by linarith⟩,
        Prod.ext rfl (show 2 * z / 2 = z by ring)⟩
    · exact Or.inr ⟨(x, 2 * z - 1), ⟨hx, by linarith, by linarith⟩,
        Prod.ext rfl (show (2 * z - 1 + 1) / 2 = z by ring)⟩

/-- **It is walls outside.** -/
theorem isWallsOutside_productFoam (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ) :
    IsWallsOutside U (productFoam Γ) :=
  (isWallsOutside_downFoam hU hΓ).stack hU (isWallsOutside_downFoam hU hΓ) rfl

/-- **Its piece depends only on the segments inside.** -/
theorem localPieces_productFoam_congr (hΓ : IsClearOutside U Γ) (hΔ : IsClearOutside U Δ)
    (h : innerSegments U Γ = innerSegments U Δ) :
    localPieces U (productFoam Γ) = localPieces U (productFoam Δ) := by
  rw [productFoam, productFoam, localPieces_stack, localPieces_stack,
    (localPieces_downFoam_subset hΓ h.le).antisymm (localPieces_downFoam_subset hΔ h.ge)]

/-- **Its piece has the thickness of the segments inside.** -/
theorem thickness_localPieces_productFoam (hΓ : IsClearOutside U Γ) {m : ℕ}
    (hone : ∀ e, Γ.tail e ∈ U → Γ.head e ∈ U → Γ.thickness e = m) :
    ∀ p ∈ localPieces U (productFoam Γ), p.2 = m := by
  have key : ∀ p ∈ localPieces U (IsSubdivision.refl Γ).downFoam, p.2 = m := by
    rintro p ⟨t, r, hall, -, h₂⟩
    obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ).surjective t
    obtain ⟨ht, hh⟩ := cellEdge_mem hΓ u hall
    rw [h₂]
    show subdivisionLabel Γ Γ (subdivisionCell Γ Γ u) = m
    rw [← hone _ ht hh]
    rcases u with ⟨e, l⟩ | ⟨e, l⟩ | ⟨e, l⟩ | e <;> simp [subdivisionLabel, cellEdge]
  intro p hp
  rw [productFoam, localPieces_stack] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> exact key q hq

end FloerLinks
