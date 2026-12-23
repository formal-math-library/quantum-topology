/-
The colours that comparisons keep inside and outside a disc.
-/
import Canon.Lemmas.FloerLinks.Locality.Basic
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Completions
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Halves

/-!
# Colours along passed drawings

Let a change of placement between two drawings of a link move each free point in a disc along
its free arc and let a trace follow the free arcs from the one to the other.  A colour inside the
disc is then kept by the trace.  If the same holds for the drawings of a second link that agree
with these outside the disc, two colourings that agree outside go to colourings that agree
outside, when every free point off the disc is joined in both second drawings to the image of one
point off it of both first drawings.

## Main definitions

* `FloerLinks.OuterPassing.Passes`: the trace follows a change of placement that keeps the
  free arcs in the disc.

## Main results

* `FloerLinks.OuterPassing.colour_eq_of_free`: one colour on a free arc.
* `FloerLinks.OuterPassing.Passes.sameInnerColours`: the colours inside are kept.
* `FloerLinks.OuterPassing.sameOuterColours_top`: agreement outside is kept.
-/

noncomputable section

open Set GlFoam GlFoam.FoamBetween FoamCat FloerLinks.TraceMatching FloerLinks.RootValue
  FloerLinks.Locality

namespace FloerLinks.OuterPassing

set_option maxSynthPendingDepth 3

/-- The trace follows the free arcs along a homeomorphism that carries the free points of the one
diagram onto those of the other and moves those in the set along their free arcs. -/
structure Passes (U : Set (ℝ × ℝ)) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (ω : PlaneIsotopy)
    (D D₁ : DrawnDiagram) : Prop where
  /-- Free points in the set stay on their free arcs. -/
  joined : ∀ x ∈ freeSupport D, x ∈ U → JoinedIn (freeSupport D₁) (g x) x
  /-- The free points go onto the free points. -/
  free : g '' freeSupport D = freeSupport D₁
  /-- Plain points are traced along free arcs. -/
  follows : ∀ x ∈ plainSupport D, JoinedIn (freeSupport D₁) (g x) (ω.toFun 1 x)

variable {N : ℕ} {D D₁ : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- **One colour on a free arc.** -/
theorem colour_eq_of_free (hD : CrossingsApart D) (hu : D.IsUncoloured) {r : D.State}
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)} (hγ : (D.resolution r).IsColouring γ)
    {x y : ℝ × ℝ} (hx : x ∈ plainSupport D) (hy : y ∈ plainSupport D)
    (hxy : JoinedIn (freeSupport D) x y) {a b : Fin (D.resolution r).numEdges}
    (ha : x ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a))
    (hb : y ∈ segment ℝ ((D.resolution r).tail b) ((D.resolution r).head b)) : γ a = γ b := by
  classical
  let col : Fin D.numEdges → Finset (Fin N) := fun e =>
    if he : D.IsPlain e then γ (exists_segment_plain (r := r) he).choose else ∅
  have hval : ∀ e (_ : D.IsPlain e) z, z ∈ segment ℝ (D.tail e) (D.head e) →
      ∀ a, z ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a) → col e = γ a := by
    intro e he z hz a ha
    simp only [col, dif_pos he]
    obtain ⟨h₁, h₂⟩ := (exists_segment_plain (r := r) he).choose_spec
    exact colour_eq_of_not_isVertex hγ (not_isVertex_of_mem_plainSupport hu
      (mem_iUnion₂.2 ⟨e, he, hz⟩)) (by rwa [h₁, h₂]) ha
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
  obtain ⟨e', he', hye⟩ := mem_iUnion₂.1 hy
  rw [← hval e he x hxe a ha, ← hval e' he' y hye b hb]
  refine apply_eq_of_joinedIn hD col (fun p q hp hq hpq => ?_) he he' hxe hye hxy
  obtain ⟨i, h₁, h₂⟩ := exists_segment_plain (r := r) hq
  have hz : D.head p ∈ segment ℝ ((D.resolution r).tail i) ((D.resolution r).head i) := by
    rw [h₁, h₂, ← hpq]
    exact left_mem_segment ℝ _ _
  rw [hval p hp _ (right_mem_segment ℝ _ _) i hz,
    hval q hq _ (hpq ▸ left_mem_segment ℝ _ _) i hz]

section Top

variable {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {ω : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D₁.numCrossings} {F : GradedChainMap N D D₁ 0}
  {r : D.State} {r₁ : D₁.State} {T : FoamBetween (D.resolution r) (D₁.resolution r₁)}
  {m m₁ : ℕ}

/-- A plain point joined in the second diagram to the image of one of the first has its colour. -/
theorem Passes.topPigments_eq (hP : Passes U g ω D D₁) (hF : IsTraceMap ω σ F)
    (hD₁ : CrossingsApart D₁) (hT : IsTraceFoam ω T) (x : Colouring N T.toFoam) {p u : ℝ × ℝ}
    (hp : p ∈ plainSupport D) (hu : u ∈ plainSupport D₁)
    (hpu : JoinedIn (freeSupport D₁) (g p) u) {a : Fin (D.resolution r).numEdges}
    {b : Fin (D₁.resolution r₁).numEdges}
    (ha : p ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a))
    (hb : u ∈ segment ℝ ((D₁.resolution r₁).tail b) ((D₁.resolution r₁).head b)) :
    T.topPigments x b = T.bottomPigments x a := by
  have hq : ω.toFun 1 p ∈ plainSupport D₁ := hF.plain.subset ⟨p, hp, rfl⟩
  obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 hq
  obtain ⟨c, h₁, h₂⟩ := exists_segment_plain (r := r₁) he
  have hqc : ω.toFun 1 p ∈
      segment ℝ ((D₁.resolution r₁).tail c) ((D₁.resolution r₁).head c) := by rwa [h₁, h₂]
  rw [← TraceMatching.topPigments_eq (Trace.polyhedron_of_isTraceFoam ω hT) x hqc
    (not_isVertex_of_mem_plainSupport hF.uncoloured hp) ha]
  exact colour_eq_of_free hD₁ hF.uncoloured' (T.isColouring_topPigments x) hu hq
    (hpu.symm.trans (hP.follows p hp)) hb hqc

/-- **The colours inside the disc are kept.** -/
theorem Passes.sameInnerColours (hP : Passes U g ω D D₁) (hF : IsTraceMap ω σ F)
    (hD : CrossingsApart D) (hD₁ : CrossingsApart D₁) (hU : Convex ℝ U)
    (hint : (interior U).Nonempty) (hfit : FitsDisc D U m) (hfit₁ : FitsDisc D₁ U m₁)
    (hs : SameInside D D₁ U m m₁) (hr : ∀ i, innerState D m r i = innerState D₁ m₁ r₁ i)
    (hT : IsTraceFoam ω T) (x : Colouring N T.toFoam) :
    SameInnerColours U (T.bottomPigments x) (T.topPigments x) := by
  intro a b hat hah hbt hbh
  -- a plain point of both in the disc has one colour in both
  have fixed : ∀ {u}, u ∈ U → u ∈ plainSupport D → u ∈ plainSupport D₁ →
      ∀ {a b}, u ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a) →
      u ∈ segment ℝ ((D₁.resolution r₁).tail b) ((D₁.resolution r₁).head b) →
      T.bottomPigments x a = T.topPigments x b := fun {u} hu hp hp₁ {a b} ha hb =>
    (hP.topPigments_eq hF hD₁ hT x hp hp₁
      (hP.joined u (plainSupport_subset_freeSupport hp) hu) ha hb).symm
  have hne := D.pieceThickness_pieceAt r a
  have ht : (D.resolution r).tail a = D.pieceTail (D.pieceAt r a) := rfl
  have hh : (D.resolution r).head a = D.pieceHead (D.pieceAt r a) := rfl
  generalize D.pieceAt r a = z at ht hh hne
  rcases z with e | ⟨c, i⟩
  · have hplain := D.isPlain_of_present r hne
    replace ht : (D.resolution r).tail a = D.tail e := ht
    replace hh : (D.resolution r).head a = D.head e := hh
    obtain ⟨e', he', qt, qh⟩ := exists_inDisc_of_sameInside hs
      (show InDisc D U e from ⟨ht ▸ hat, hh ▸ hah⟩)
    exact fixed (ht ▸ hat) (mem_iUnion₂.2 ⟨e, hplain, left_mem_segment ℝ _ _⟩)
      (mem_iUnion₂.2 ⟨e', isPlain_of_sameInside hU hint hs hfit₁ he' qt hplain,
        qt ▸ left_mem_segment ℝ _ _⟩)
      (by rw [ht]; exact left_mem_segment ℝ _ _) (by rw [hbt, ht]; exact left_mem_segment ℝ _ _)
  replace ht : (D.resolution r).tail a = D.node c (ladderSource i) := ht
  replace hh : (D.resolution r).head a = D.node c (ladderTarget i) := hh
  have hc : m ≤ (c : ℕ) := by
    by_contra hlt
    obtain ⟨hend, -⟩ := piece_mem_interior c i
    rcases hend with q | q
    · exact notMem_of_mem_interior hU hint (hfit.2.2.1 c (not_le.1 hlt)) q
        (show D.node c (ladderSource i) ∈ U from ht ▸ hat)
    · exact notMem_of_mem_interior hU hint (hfit.2.2.1 c (not_le.1 hlt)) q
        (show D.node c (ladderTarget i) ∈ U from hh ▸ hah)
  obtain ⟨c', hc', hcc, q₁, q₂, q₃, q₄⟩ := exists_crossing_of_sameInside hs hc
  obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
  have hstate : (r₁ c' : ℕ) = r c := by
    have hi := hr ((c : ℕ) - m)
    have hlt : m + ((c : ℕ) - m) < D.numCrossings := by omega
    have hlt' : m₁ + ((c : ℕ) - m) < D₁.numCrossings := by have := c'.isLt; omega
    rw [innerState, innerState, dif_pos hlt, dif_pos hlt'] at hi
    have e₁ : (⟨m + ((c : ℕ) - m), hlt⟩ : Fin D.numCrossings) = c := Fin.ext (by simp; omega)
    have e₂ : (⟨m₁ + ((c : ℕ) - m), hlt'⟩ : Fin D₁.numCrossings) = c' := Fin.ext (by simp; omega)
    rw [e₁, e₂] at hi
    exact hi.symm
  refine colour_eq_ladder hF.uncoloured hF.uncoloured' hnode.symm hstate
    (T.isColouring_bottomPigments x) (T.isColouring_topPigments x) (fun k hk a b ha hb => ?_)
    ⟨ht, hh⟩ ⟨hbt.trans ht, hbh.trans hh⟩ hne
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hfit.2.2.2 c hc
  refine fixed ?_ (node_mem_plainSupport hD hk) ?_ ha hb
  · exact convexHull_min (by rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU
      (D.node_mem_hull c k)
  · rw [hnode]
    exact node_mem_plainSupport hD₁ hk

end Top

variable {D' D₁' : DrawnDiagram} {g g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {ω ω' : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D₁.numCrossings} {σ' : Fin D'.numCrossings ≃ Fin D₁'.numCrossings}
  {F : GradedChainMap N D D₁ 0} {F' : GradedChainMap N D' D₁' 0} {r : D.State} {r' : D'.State}
  {r₁ : D₁.State} {s : D₁'.State} {T : FoamBetween (D.resolution r) (D₁.resolution r₁)}
  {T' : FoamBetween (D'.resolution r') (D₁'.resolution s)} {m m₁ : ℕ}

/-- **Agreement outside the disc is kept.** -/
theorem sameOuterColours_top (hP : Passes U g ω D D₁) (hP' : Passes U g' ω' D' D₁')
    (hcover : ∀ y ∈ freeSupport D₁, y ∉ U → ∃ z ∈ freeSupport D, z ∉ U ∧ g' z = g z ∧
      JoinedIn (freeSupport D₁) (g z) y ∧ JoinedIn (freeSupport D₁') (g z) y)
    (hF : IsTraceMap ω σ F) (hF' : IsTraceMap ω' σ' F') (hD : CrossingsApart D)
    (hD' : CrossingsApart D') (hD₁ : CrossingsApart D₁) (hD₁' : CrossingsApart D₁')
    (hag : AgreeOutside D D' U m) (hag₁ : AgreeOutside D₁ D₁' U m₁)
    (hr : SameOuter D D' m r r') (hr₁ : SameOuter D₁ D₁' m₁ r₁ s) (hT : IsTraceFoam ω T)
    (hT' : IsTraceFoam ω' T') (x : Colouring N T.toFoam) (x' : Colouring N T'.toFoam)
    (hbot : SameOuterColours U (T.bottomPigments x) (T'.bottomPigments x')) :
    SameOuterColours U (T.topPigments x) (T'.topPigments x') := by
  obtain ⟨hU, -, hint, -, -, hfit₁, -, -, hcross⟩ := id hag₁
  -- plain points of both joined to one point off the disc have one colour
  have passed : ∀ {u y}, u ∈ plainSupport D₁ → u ∈ plainSupport D₁' → y ∉ U →
      JoinedIn (freeSupport D₁) u y → JoinedIn (freeSupport D₁') u y →
      ∀ {b b'}, u ∈ segment ℝ ((D₁.resolution r₁).tail b) ((D₁.resolution r₁).head b) →
      u ∈ segment ℝ ((D₁'.resolution s).tail b') ((D₁'.resolution s).head b') →
      T.topPigments x b = T'.topPigments x' b' := by
    intro u y hu hu' hy huy huy' b b' hb hb'
    obtain ⟨z, hz, hzU, hgz, hzy, hzy'⟩ := hcover y huy.target_mem hy
    obtain ⟨p, hp, hp', hzp, hzp', hseg⟩ := exists_plain_of_free hag hD hD' hz hzU
    obtain ⟨a, ha, hpa⟩ := hseg r
    obtain ⟨a', e₁, e₂⟩ := exists_sameSegment (outerSegments_resolution_congr hag r r' hr) ha
    have moved : ∀ {G G₁ : DrawnDiagram} {χ : PlaneIsotopy} {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)},
        Passes U k χ G G₁ → JoinedIn (freeSupport G) z p → JoinedIn (freeSupport G₁) u (k z) →
        JoinedIn (freeSupport G₁) (k p) u := by
      intro G G₁ χ k hQ hj hju
      obtain ⟨path, hpath⟩ := hj
      have hmap : JoinedIn (freeSupport G₁) (k z) (k p) :=
        ⟨path.map k.continuous, fun t => hQ.free.subset ⟨_, hpath t, rfl⟩⟩
      exact hmap.symm.trans hju.symm
    rw [hP.topPigments_eq hF hD₁ hT x hp hu (moved hP hzp (huy.trans hzy.symm)) hpa hb,
      hP'.topPigments_eq hF' hD₁' hT' x' hp' hu'
        (moved hP' hzp' (hgz ▸ huy'.trans hzy'.symm)) (by rwa [e₁, e₂]) hb']
    exact hbot a a' ha e₁ e₂
  intro b b' hb hbt hbh
  have hne := D₁.pieceThickness_pieceAt r₁ b
  have ht : (D₁.resolution r₁).tail b = D₁.pieceTail (D₁.pieceAt r₁ b) := rfl
  have hh : (D₁.resolution r₁).head b = D₁.pieceHead (D₁.pieceAt r₁ b) := rfl
  generalize D₁.pieceAt r₁ b = z at ht hh hne
  rcases z with e | ⟨c, i⟩
  · have hplain := D₁.isPlain_of_present r₁ hne
    replace ht : (D₁.resolution r₁).tail b = D₁.tail e := ht
    replace hh : (D₁.resolution r₁).head b = D₁.head e := hh
    obtain ⟨e', -, et, eh, ep⟩ := exists_outer_segment hag₁
      (show ¬ InDisc D₁ U e from not_and_or.2 (by rwa [LeavesDisc, ht, hh] at hb))
    have key : ∀ u, u ∈ segment ℝ (D₁.tail e) (D₁.head e) → u ∉ U →
        T.topPigments x b = T'.topPigments x' b' := fun u hue hu => by
      have h₁ : u ∈ plainSupport D₁ := mem_iUnion₂.2 ⟨e, hplain, hue⟩
      have h₂ : u ∈ plainSupport D₁' := mem_iUnion₂.2 ⟨e', ep hplain, by rwa [et, eh]⟩
      exact passed h₁ h₂ hu (.refl (plainSupport_subset_freeSupport h₁))
        (.refl (plainSupport_subset_freeSupport h₂)) (by rwa [ht, hh])
        (by rwa [hbt, hbh, ht, hh])
    rcases hb with q | q
    · exact key _ (left_mem_segment ℝ _ _) (ht ▸ q)
    · exact key _ (right_mem_segment ℝ _ _) (hh ▸ q)
  replace ht : (D₁.resolution r₁).tail b = D₁.node c (ladderSource i) := ht
  replace hh : (D₁.resolution r₁).head b = D₁.node c (ladderTarget i) := hh
  have hc : (c : ℕ) < m₁ := by
    by_contra hge
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hfit₁.2.2.2 c (not_lt.1 hge)
    have hsub : convexHull ℝ (FoamCat.corners D₁ c) ⊆ U := convexHull_min (by
      rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU.convex
    exact hb.elim (fun q => q (ht ▸ hsub (D₁.node_mem_hull c _))) fun q =>
      q (hh ▸ hsub (D₁.node_mem_hull c _))
  obtain ⟨c', hcc⟩ : ∃ c' : Fin D₁'.numCrossings, (c : ℕ) = c' :=
    ⟨⟨c, lt_of_lt_of_le hc hag₁.2.2.2.2.2.2.1.1⟩, rfl⟩
  obtain ⟨q₁, q₂, q₃, q₄⟩ := hcross c c' hcc hc
  obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
  refine colour_eq_ladder hF.uncoloured' hF'.uncoloured' hnode.symm (hr₁ c c' hcc hc).symm
    (T.isColouring_topPigments x) (T'.isColouring_topPigments x') (fun k hk a a' ha ha' => ?_)
    ⟨ht, hh⟩ ⟨hbt.trans ht, hbh.trans hh⟩ hne
  obtain ⟨h₁, h₂, y, hy, j₁, j₂⟩ :=
    exists_free_of_corner hag₁ hD₁ hD₁' hc (node_mem_corners c hk)
  exact passed h₁ h₂ hy j₁ j₂ ha ha'

end FloerLinks.OuterPassing

end
