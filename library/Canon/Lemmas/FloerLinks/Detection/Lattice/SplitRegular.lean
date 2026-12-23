/-
Lemmas only: the split by a slab keeps a layout regular.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitLayout
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitSector

/-!
# A regular layout split by a slab stays regular

At a vertex of the refined lattice the old sheets are normal to the axes on whose coarse planes
the vertex lies, and nothing old changes along the others.  A slab is admissible there if in each
old sector it is a unate set of cubes, the cubes outside it are all above or all below when it
is present, and where the sector reaches old sheets and the vertex is on two coarse planes it does
not change across free steps normal to coarse planes.

## Main results

* `FloerLinks.Lattice.Layout.isRegular_split`
-/

open Grid.Cubical

namespace FloerLinks.Lattice

/-- An axis different from two given ones is the third. -/
theorem eq_of_ne_of_ne {p q r : Plane} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) (s : Plane)
    (hsp : s ≠ p) (hsq : s ≠ q) : s = r :=
  ((plane_cases hpq hrp.symm hrq.symm s).resolve_left hsp).resolve_left hsq

namespace Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {v : Vertex}
  {o a : Octant} {p q : Plane}

/-- The old sheets do not change along an axis off the coarse planes. -/
theorem isFlatAlong_refined (hM : 0 < M) (h : ¬OnCoarse M v q) :
    IsFlatAlong (L.refined M).sheets (L.refined M).neg v o q := by
  intro a _
  refine ⟨fun he => h ((isExposed_refine_iff hM (mem_refined hM)).1 he).1, fun p he => ?_⟩
  obtain ⟨hp, he⟩ := (isExposed_refine_iff hM (mem_refined hM)).1 he
  have hc : ∀ b, coarseSquare M (octantFace v b p) =
      octantFace (coarseCube M v) (coarseOctant M v b) p :=
    fun b => ((isSubsquare_octantFace_iff hM _).2 ⟨hp, rfl⟩).coarseSquare_eq hM
  refine ⟨(isExposed_refine_iff hM (mem_refined hM)).2
    ⟨hp, by rwa [coarseOctant_flip_of_not_on h]⟩, ?_⟩
  simp [refined, hc, coarseOctant_flip_of_not_on h]

/-- An octant across a plane off the coarse ones reaches the same old sheets. -/
theorem isExposed_refined_flip (hM : 0 < M) (h : ¬OnCoarse M v q)
    (he : IsExposed (L.refined M).sheets v a p) : IsExposed (L.refined M).sheets v (a.flip q) p :=
  ((isFlatAlong_refined (o := a) hM h a .refl).2 p he).1

/-- Where one coarse plane passes through the vertex a sector reaches its sheet everywhere or
nowhere. -/
theorem isExposed_refined_of_sameSector (hM : 0 < M) (honly : ∀ q, q ≠ p → ¬OnCoarse M v q)
    (he : IsExposed (L.refined M).sheets v o p) (ha : SameSector (L.refined M).sheets v o a) :
    IsExposed (L.refined M).sheets v a p := by
  induction ha with
  | refl => exact he
  | @tail b c _ hbc ih =>
    obtain ⟨s, hs, rfl⟩ := hbc
    exact isExposed_refined_flip hM (honly s fun e => hs (e ▸ ih)) ih

open Classical in
/-- The sheets of the split at a vertex: the refined ones and the changes of the slab. -/
theorem isSplitAt_split (L : Layout) (M : ℕ) (slab : Finset Vertex) (above : Vertex → Bool)
    (v : Vertex) : IsSplitAt (L.refined M).sheets (L.split M slab above).sheets v
      fun o => decide (octantCube v o ∈ slab) := by
  intro o p
  simp only [IsExposed, mem_split]
  refine or_congr_right ?_
  rw [← cubeOn_octantFace v o p, ← cubeOn_octantFace_not v o p]
  cases o.side p <;> simp only [Bool.not_true, Bool.not_false, ne_comm]

open Classical in
/-- An admissible slab colours the octants tamely. -/
theorem isTameColouring_split (hM : 0 < M) (hacute : IsAcuteAt (L.refined M).sheets v)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hline : ∀ o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab)) :
    IsTameColouring (L.refined M).sheets v fun o => decide (octantCube v o ∈ slab) := by
  refine isTameColouring_of_isUnateAt hacute (fun o => ?_) fun o p he a ha hn => ?_
  · obtain ⟨P, hP, hPs⟩ := hunate o
    exact ⟨P, hP, fun a ha => by simpa using hPs a ha⟩
  · obtain ⟨q, hqp, hq⟩ : ∃ q, q ≠ p ∧ OnCoarse M v q := by
      by_contra hno
      push Not at hno
      exact hn (isExposed_refined_of_sameSector hM hno he ha)
    have hp := ((isExposed_refine_iff hM (mem_refined hM)).1 he).1
    simpa using hline o p a p q he ha hqp.symm hp hq hn

open Classical in
/-- **The new faces of a new sector show one sign.** -/
theorem exists_isNegFace_split (v : Vertex) (o : Octant)
    (hside : ∀ a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b)) :
    ∃ w : Bool, ∀ a p, SameSector (L.split M slab above).sheets v o a →
      ¬IsExposed (L.refined M).sheets v a p → IsExposed (L.split M slab above).sheets v a p →
        (IsNegFace (L.split M slab above).sheets (L.split M slab above).neg v a p ↔ w = true) := by
  set old := (L.refined M).sheets
  have hsplit := isSplitAt_split L M slab above v
  by_cases hmix : ∃ c d, SameSector old v o c ∧ SameSector old v o d ∧
      octantCube v c ∈ slab ∧ octantCube v d ∉ slab
  swap
  · refine ⟨true, fun a p ha hn he => ((hsplit a p).1 he).elim (absurd · hn) fun hne => ?_⟩
    have hs := (hsplit.sameSector ha).1
    exact absurd (decide_eq_decide.2 ⟨fun h => by_contra fun h' =>
        hmix ⟨_, a, hs.trans (SameSector.flip hn), hs, h, h'⟩,
      fun h => by_contra fun h' => hmix ⟨a, _, hs, hs.trans (SameSector.flip hn), h, h'⟩⟩) hne
  obtain ⟨c, d, hc, hd, hcs, hds⟩ := hmix
  refine ⟨if octantCube v o ∈ slab then !above (octantCube v d) else above (octantCube v d),
    fun a p ha hn he => ?_⟩
  obtain ⟨hsa, hca⟩ := hsplit.sameSector ha
  simp only [decide_eq_decide] at hca
  have hne := ((hsplit a p).1 he).resolve_left hn
  simp only [ne_eq, decide_eq_decide] at hne
  have hval : ∀ b, SameSector old v o b → octantCube v b ∉ slab →
      above (octantCube v b) = above (octantCube v d) := fun b hb hbs =>
    hside b d c (hc.symm.trans hb) (hc.symm.trans hd) hcs hbs hds
  have hflip := hsa.trans (SameSector.flip hn)
  have hmem : octantFace v a p ∉ (L.refined M).sheets := hn
  rw [IsNegFace, and_iff_right he, split_neg_of_notMem hmem]
  have e₁ := cubeOn_octantFace v a p
  have e₂ := cubeOn_octantFace_not v a p
  by_cases hcb : octantCube v a ∈ slab
  · have hfs : octantCube v (a.flip p) ∉ slab := fun h => hne (iff_of_true h hcb)
    rw [if_pos (hca.1 hcb)]
    cases hsd : a.side p <;> simp only [hsd, Bool.not_true, Bool.not_false] at e₁ e₂ <;>
      simp [e₁, e₂, hcb, hfs, hval _ hflip hfs]
  · have hfs : octantCube v (a.flip p) ∈ slab := by_contra fun h => hne (iff_of_false h hcb)
    rw [if_neg fun h => hcb (hca.2 h)]
    cases hsd : a.side p <;> simp only [hsd, Bool.not_true, Bool.not_false] at e₁ e₂ <;>
      simp [e₁, e₂, hcb, hfs, hval _ hsa hcb]

open Classical in
/-- **The split keeps the layout regular** if the slab is admissible at every vertex. -/
theorem isRegular_split (hM : 0 < M) (hL : L.IsRegular)
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab)) :
    (L.split M slab above).IsRegular := by
  set old := (L.refined M).sheets with hold
  set L' := L.split M slab above with hL'
  have href : (L.refined M).IsRegular :=
    hL.refine hM (mem_refined hM) fun _ _ _ hs => (refined_keep hM hs).1
  have hsplit : ∀ v, IsSplitAt old L'.sheets v fun o => decide (octantCube v o ∈ slab) :=
    isSplitAt_split L M slab above
  have htame : ∀ v, IsTameColouring old v fun o => decide (octantCube v o ∈ slab) := fun v =>
    isTameColouring_split hM (href.acute v) (hunate v) (hline v)
  have hplain : ∀ v o, IsPlainSplit old (L.refined M).neg v o
      fun o => decide (octantCube v o ∈ slab) := by
    intro v o
    by_cases hex : ∃ a e, SameSector old v o a ∧ IsExposed old v a e
    swap
    · exact .inr (.inl fun a p ha he => hex ⟨a, p, ha, he⟩)
    obtain ⟨a₁, e, ha₁, he⟩ := hex
    have hon := ((isExposed_refine_iff hM (mem_refined hM)).1 he).1
    by_cases hex₂ : ∃ q, q ≠ e ∧ OnCoarse M v q
    swap
    · push Not at hex₂
      exact .inr (.inr (.inl ⟨e, fun a ha => isExposed_refined_of_sameSector hM hex₂ he
        (ha₁.symm.trans ha), fun q hq => isFlatAlong_refined hM (hex₂ q hq)⟩))
    obtain ⟨q, hqe, hq⟩ := hex₂
    obtain ⟨r, her, hqr⟩ := exists_plane_ne e q
    -- the colour does not change across free steps on coarse planes
    have step : ∀ b s, SameSector old v o b → OnCoarse M v s → ¬IsExposed old v b s →
        decide (octantCube v (b.flip s) ∈ slab) = decide (octantCube v b ∈ slab) := by
      intro b s hb hs hn
      obtain ⟨t, hts, ht⟩ : ∃ t, t ≠ s ∧ OnCoarse M v t := by
        by_cases h : s = e
        exacts [⟨q, h ▸ hqe, hq⟩, ⟨e, Ne.symm h, hon⟩]
      simpa using hline v a₁ e b s t he (ha₁.symm.trans hb) hts.symm hs ht hn
    have hone : ∀ s, s ≠ r → OnCoarse M v s := fun s hs => by
      rcases plane_cases hqe.symm her hqr s with rfl | rfl | rfl
      exacts [hon, hq, absurd rfl hs]
    by_cases hr : OnCoarse M v r
    · refine .inl fun a ha => ?_
      induction ha with
      | refl => rfl
      | @tail b c hb hbc ih =>
        obtain ⟨s, hs, rfl⟩ := hbc
        exact (step b s hb (if h : s = r then h ▸ hr else hone s h) hs).trans ih
    · refine .inr (.inr (.inr ⟨r, isFlatAlong_refined hM hr, fun a b ha hb hab => ?_⟩))
      have hpath := (href.acute v).reflTransGen_isEdgeStep ha hb hab
      clear hab hb
      induction hpath with
      | refl => rfl
      | @tail c d hc hcd ih =>
        obtain ⟨s, hsr, hs, rfl⟩ := hcd
        exact ih.trans (step c s (ha.trans (sameSector_of_isEdgeStep hc).1) (hone s hsr) hs).symm
  have hkeep : ∀ v a p, IsExposed old v a p →
      L'.neg (octantFace v a p) = (L.refined M).neg (octantFace v a p) :=
    fun _ _ _ he => split_neg_of_mem he
  -- the new faces of a new sector show one sign
  have hnew : ∀ v o, ∃ w : Bool, ∀ a p, SameSector L'.sheets v o a → ¬IsExposed old v a p →
      IsExposed L'.sheets v a p → (IsNegFace L'.sheets L'.neg v a p ↔ w = true) :=
    fun v o => exists_isNegFace_split v o (hside v)
  refine ⟨fun v => (htame v).isAcuteAt (hsplit v), fun v => ?_, fun v => ?_⟩
  · refine isNegConnectedAt_of_forall fun o => ?_
    obtain ⟨w, hw⟩ := hnew v o
    exact isNegConnectedFrom_split (htame v) (hsplit v) (hkeep v)
      (fun a b p q h h' hn hn' => href.negFaces v a b p q (h.symm.trans h') hn hn') hw (hplain v o)
  · refine isNegConnectedAt_of_forall fun o => ?_
    obtain ⟨w, hw⟩ := hnew v o
    refine isNegConnectedFrom_split (neg := fun s => !(L.refined M).neg s) (w := !w) (htame v)
      (hsplit v) (fun a p he => by simp [hkeep v a p he])
      (fun a b p q h h' hn hn' => href.posFaces v a b p q (h.symm.trans h') hn hn')
      (fun a p ha hn he => ?_) (hplain v o).not
    have := hw a p ha hn he
    simp only [IsNegFace, he, true_and] at this ⊢
    revert this
    clear hw hnew
    generalize L'.neg (octantFace v a p) = n, a.side p = b
    cases n <;> cases b <;> cases w <;> decide

end Layout

end FloerLinks.Lattice
