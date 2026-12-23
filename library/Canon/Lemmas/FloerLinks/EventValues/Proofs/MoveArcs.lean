/-
The arcs of a move over a disc around it.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.EventValues.Proofs.RimArcs
import Canon.Lemmas.FoamCategories.Lasagna.Placement

/-!
# The arcs of a move over a disc around it

A round disc contains the disc of a move, its rim is clean, and no crossing or vertex outside the
disc of the move lies over it.  Then the arcs of the picture over it are those of the move: two
segments of the move lie over one arc only if they lie on one arc of the move.  So they descend,
unless the move has three crossings that go round a triangle with each arc over the next, and then
three of them make a cyclic triangle.

## Main definitions

* `FloerLinks.EventValues.IsCyclicTriangle`.

## Main results

* `FloerLinks.EventValues.exists_descendingArcs_or_cyclicArcs`.
-/

noncomputable section

open Set GlFoam FoamCat Real
open scoped Manifold ContDiff

namespace FloerLinks.EventValues

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Three crossings in the disc of which each has the lower strand on the arc of the higher strand
of the next. -/
def IsCyclicTriangle (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Prop :=
  ∃ c₁ c₂ c₃ : Fin D.numCrossings, m ≤ (c₁ : ℕ) ∧ m ≤ (c₂ : ℕ) ∧ m ≤ (c₃ : ℕ) ∧
    SameArc D U (D.underEdge c₁) (D.overEdge c₂) ∧ SameArc D U (D.underEdge c₂) (D.overEdge c₃) ∧
    SameArc D U (D.underEdge c₃) (D.overEdge c₁)

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a k n : ℕ} {L : Knot.Link 𝓘(ℝ, E3) E3 n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ}

/-- The crossings in a disc are those numbered from `m` on. -/
theorem le_of_crossPoint_mem (hU : StrictConvex ℝ U) (hne : (interior U).Nonempty)
    (hfit : FitsDisc D U m) {i : Fin D.numCrossings} {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D i p) (hpU : p ∈ U) : m ≤ (i : ℕ) := by
  by_contra hlt
  obtain ⟨z, hz⟩ := hne
  obtain ⟨p', hp', hne₁, hne₂, hne₃, hne₄⟩ := Placement.exists_crossPoint i
  obtain rfl := Placement.crossPoint_unique hp' hp
  set u := D.head (D.overEdge i) - D.tail (D.overEdge i) with hu
  set v := D.head (D.underEdge i) - D.tail (D.underEdge i) with hv
  have hd : det2 u v ≠ 0 := (D.crosses i).1
  obtain ⟨x, hx, ex⟩ := (segment_eq_image' ℝ _ _).subset hp'.1
  obtain ⟨y, hy, ey⟩ := (segment_eq_image' ℝ _ _).subset hp'.2
  have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.lt_of_ne fun e => hne₁ (by simp [← ex, ← e]),
    hx.2.lt_of_ne fun e => hne₂ (by simp [← ex, e])⟩
  have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.lt_of_ne fun e => hne₃ (by simp [← ey, ← e]),
    hy.2.lt_of_ne fun e => hne₄ (by simp [← ey, e])⟩
  obtain ⟨α, β, hαβ⟩ : ∃ α β : ℝ, z - p' = α • u + β • v := by
    refine ⟨det2 (z - p') v / det2 u v, det2 u (z - p') / det2 u v, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> simp only [det2] <;> ring
  -- points near `p'` in any direction lie in the hull of the corners
  obtain ⟨ε, hε, hε1, hxε, hyε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ x + 2 * ε * α ∈ Icc (0 : ℝ) 1 ∧
      y + 2 * ε * β ∈ Icc (0 : ℝ) 1 := by
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε ≤ 1 ∧ x + 2 * ε * α ∈ Icc (0 : ℝ) 1 ∧
        y + 2 * ε * β ∈ Icc (0 : ℝ) 1 := by
      refine nhdsWithin_le_nhds ((eventually_le_nhds zero_lt_one).and (Filter.Eventually.and
        ((Continuous.tendsto (by fun_prop) 0).eventually_mem (Icc_mem_nhds (a := (0 : ℝ)) (b := 1)
          (by simpa using hx'.1) (by simpa using hx'.2)))
        ((Continuous.tendsto (by fun_prop) 0).eventually_mem (Icc_mem_nhds (a := (0 : ℝ)) (b := 1)
          (by simpa using hy'.1) (by simpa using hy'.2)))))
    obtain ⟨ε, ⟨h₁, h₂, h₃⟩, h₀⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ε, h₀, h₁, h₂, h₃⟩
  have hhull : ∀ q₁ ∈ segment ℝ (D.tail (D.overEdge i)) (D.head (D.overEdge i)),
      ∀ q₂ ∈ segment ℝ (D.tail (D.underEdge i)) (D.head (D.underEdge i)),
        (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ ∈ convexHull ℝ (corners D i) := fun q₁ h₁ q₂ h₂ => by
    refine convex_convexHull ℝ _
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_)
        h₁)
      ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_)
        h₂) (by norm_num) (by norm_num) (by norm_num) <;> simp [corners]
  have hmem : ∀ (e : Fin D.numEdges) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      D.tail e + s • (D.head e - D.tail e) ∈ segment ℝ (D.tail e) (D.head e) := fun e s hs =>
    (segment_eq_image' ℝ _ _).symm.subset ⟨s, hs, rfl⟩
  have hin : p' + ε • (z - p') ∈ interior U := by
    rw [show p' + ε • (z - p') = (1 - ε) • p' + ε • z by module]
    rcases hε1.lt_or_eq with e | e
    · rcases eq_or_ne p' z with rfl | hne'
      · simpa [← add_smul] using hz
      · exact hU hpU (interior_subset hz) hne' (by linarith) hε (by ring)
    · simpa [e] using hz
  refine eq_empty_iff_forall_notMem.1 (hfit.2.2.1 i (not_le.1 hlt)) _ ⟨?_, hin⟩
  convert hhull _ (hmem _ _ hxε) _ (hmem _ _ hyε) using 1
  rw [hαβ]
  have ex' : p' = D.tail (D.overEdge i) + x • u := ex.symm
  have ey' : p' = D.tail (D.underEdge i) + y • v := ey.symm
  rw [← hu, ← hv]
  linear_combination (norm := module) (1 / 2 : ℝ) • ex' + (1 / 2 : ℝ) • ey'

/-- Two segments share a point of space only where one follows the other. -/
theorem consecutive_of_eq {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
    (hu : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      planeProj (L (comp e) (u e s)) = h (AffineMap.lineMap (D.tail e) (D.head e) s))
    (hover : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
        AffineMap.lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' →
      L (comp (D.underEdge c)) (u (D.underEdge c) s') 2 <
        L (comp (D.overEdge c)) (u (D.overEdge c) s) 2)
    {e f : Fin D.numEdges} (hne : e ≠ f) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (he : L (comp e) (u e s) = L (comp f) (u f t)) :
    D.tail f = D.head e ∧ planeProj (L (comp e) (u e s)) = h (D.tail f) ∨
      D.tail e = D.head f ∧ planeProj (L (comp e) (u e s)) = h (D.tail e) := by
  rw [hu e s hs]
  have ep : AffineMap.lineMap (k := ℝ) (D.tail e) (D.head e) s =
      AffineMap.lineMap (D.tail f) (D.head f) t :=
    h.injective (((hu e s hs).symm.trans (congrArg planeProj he)).trans (hu f t ht))
  set p := AffineMap.lineMap (k := ℝ) (D.tail e) (D.head e) s with hp
  have hpe : p ∈ segment ℝ (D.tail e) (D.head e) := by
    rw [segment_eq_image_lineMap]; exact ⟨s, hs, rfl⟩
  have hpf : p ∈ segment ℝ (D.tail f) (D.head f) := by
    rw [segment_eq_image_lineMap, ep]; exact ⟨t, ht, rfl⟩
  obtain ⟨hpe', hpf'⟩ := D.meet e f hne (fun c => ⟨fun ⟨eo, eu⟩ => by
    subst eo eu
    exact (hover c s hs t ht ep).ne (congrArg (fun x : E3 => x 2) he).symm, fun ⟨eo, eu⟩ => by
    subst eo eu
    exact (hover c t ht s hs ep.symm).ne (congrArg (fun x : E3 => x 2) he)⟩) ⟨hpe, hpf⟩
  rcases hpe' with e₁ | e₁ <;> rcases hpf' with f₁ | f₁
  · obtain ⟨q, hq, -⟩ := D.existsUnique_prev e
    exact absurd ((D.existsUnique_next q).unique hq.symm ((f₁.symm.trans e₁).trans hq.symm))
      hne
  · exact .inr ⟨e₁.symm.trans f₁, congrArg h e₁⟩
  · exact .inl ⟨f₁.symm.trans e₁, congrArg h f₁⟩
  · obtain ⟨q, hq, -⟩ := D.existsUnique_next e
    exact absurd ((D.existsUnique_prev q).unique hq.symm ((f₁.symm.trans e₁).trans hq.symm))
      hne

/-- Every component leaves a disc over which no vertex outside the disc of a move lies. -/
theorem exists_notMem_roundDisc (hD : Draws D L h) (hs : IsMoveShape D U m a k)
    (hvert : ∀ e, D.tail e ∉ U → h (D.tail e) ∉ Canon.roundDisc c r) (i : Fin n) :
    ∃ w, L.toPeriodOne.shadow i w ∉ Canon.roundDisc c r := by
  by_contra hno
  push Not at hno
  obtain ⟨-, -, comp, u, hu, hjoin, hall, -⟩ := hD
  have htail : ∀ e, comp e = i → D.tail e ∈ U := fun e he => by
    by_contra hout
    refine hvert e hout ?_
    have h0 := (hu e).2.2 0 ⟨le_rfl, zero_le_one⟩
    rw [AffineMap.lineMap_apply_zero, he] at h0
    rw [← h0]
    have := hno (u e 0 / (2 * π))
    change planeProj (L.toPeriodOne.curve i (u e 0 / (2 * π))) ∈ _ at this
    rwa [Knot.Link.toPeriodOne_curve, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at this
  have hnext : ∀ e e', D.tail e' = D.head e → comp e' = comp e := fun e e' he =>
    (L.injective (hjoin e e' he)).1
  have hin : ∀ e, comp e = i → InDisc D U e := fun e he => by
    obtain ⟨e', he', -⟩ := D.existsUnique_next e
    exact ⟨htail e he, he' ▸ htail e' ((hnext e e' he').trans he)⟩
  have hsame : ∀ e e', SameArc D U e e' → comp e' = comp e := fun e e' he => by
    induction he with
    | refl => rfl
    | tail _ hn ih =>
      rcases hn.2.2 with e₁ | e₁
      · exact (hnext _ _ e₁).trans ih
      · exact (hnext _ _ e₁).symm.trans ih
  obtain ⟨e, s, -, he⟩ := hall i 0
  obtain rfl := (L.injective he).1
  obtain ⟨-, -, harc, -⟩ := hs
  obtain ⟨x, hx, hxe⟩ := harc e (hin e rfl)
  obtain ⟨e', he', -⟩ := D.existsUnique_prev x
  exact hx.2 e' he' (hin e' ((hnext e' x he'.symm).symm.trans (hsame x e hxe).symm))

/-- The points of a segment in space. -/
private def piece (L : Knot.Link 𝓘(ℝ, E3) E3 n) (comp : Fin D.numEdges → Fin n)
    (u : Fin D.numEdges → ℝ → ℝ) (e : Fin D.numEdges) : Set E3 :=
  (fun s => L (comp e) (u e s)) '' Icc 0 1

section Pieces

variable {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
  (hu : ∀ e, ContinuousOn (u e) (Icc 0 1) ∧ StrictMonoOn (u e) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      planeProj (L (comp e) (u e s)) = h (AffineMap.lineMap (D.tail e) (D.head e) s))
  (hover : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
      AffineMap.lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' →
    L (comp (D.underEdge c)) (u (D.underEdge c) s') 2 <
      L (comp (D.overEdge c)) (u (D.overEdge c) s) 2)
  (hall : ∀ i θ, ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, L i θ = L (comp e) (u e s))
  {l : ℕ} {comp' : Fin l → Fin L.toPeriodOne.numComponents} {lo hi : Fin l → ℝ}

include hu

/-- A segment in the disc of the move lies over one arc. -/
private theorem exists_piece_subset (hU : StrictConvex ℝ U) (hKR : h '' U ⊆ Canon.roundDisc c r)
    (hA : L.toPeriodOne.IsRimArcs c r comp' lo hi)
    (hleave : ∀ i, ∃ w, L.toPeriodOne.shadow i w ∉ Canon.roundDisc c r)
    {e : Fin D.numEdges} (he : InDisc D U e) :
    ∃ j, piece L comp u e ⊆ L.toPeriodOne.curve (comp' j) '' Icc (lo j) (hi j) := by
  refine hA.exists_subset hleave
    (isPreconnected_Icc.image _ ((L.contDiff (comp e)).continuous.comp_continuousOn (hu e).1))
    ((nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  have ec : L.toPeriodOne.curve (comp e) (u e s / (2 * π)) = L (comp e) (u e s) := by
    rw [Knot.Link.toPeriodOne_curve, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  refine ⟨comp e, u e s / (2 * π), ec, ?_⟩
  show planeProj (L.toPeriodOne.curve (comp e) (u e s / (2 * π))) ∈ _
  rw [ec, (hu e).2.2 s hs]
  refine hKR ⟨_, hU.convex.segment_subset he.1 he.2 ?_, rfl⟩
  rw [segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

include hover hall

/-- Segments over one arc lie on one arc of the move. -/
private theorem sameArc_of_subset (hvert : ∀ e, D.tail e ∉ U → h (D.tail e) ∉ Canon.roundDisc c r)
    (hA : L.toPeriodOne.IsRimArcs c r comp' lo hi) {x y : Fin D.numEdges} (hx : InDisc D U x)
    (hy : InDisc D U y) {j : Fin l}
    (hxj : piece L comp u x ⊆ L.toPeriodOne.curve (comp' j) '' Icc (lo j) (hi j))
    (hyj : piece L comp u y ⊆ L.toPeriodOne.curve (comp' j) '' Icc (lo j) (hi j)) :
    SameArc D U x y := by
  by_contra hxy
  let isA : Fin D.numEdges → Prop := fun e => InDisc D U e ∧ SameArc D U x e ∨
    ¬InDisc D U e ∧
      ∃ g, InDisc D U g ∧ SameArc D U x g ∧ (D.tail e = D.head g ∨ D.head e = D.tail g)
  have hstep : ∀ e f, isA e → (D.tail f = D.head e ∧ D.tail f ∈ U ∨
      D.tail e = D.head f ∧ D.tail e ∈ U) → isA f := by
    intro e f hA hadj
    rcases hA with ⟨he, hxe⟩ | ⟨he, g, hg, hxg, hge⟩
    · by_cases hf : InDisc D U f
      · exact .inl ⟨hf, hxe.tail ⟨he, hf, hadj.imp And.left And.left⟩⟩
      · exact .inr ⟨hf, e, he, hxe, hadj.imp And.left fun e' => e'.1.symm⟩
    rcases hge with hge | hge <;> rcases hadj with ⟨e', hv⟩ | ⟨e', hv⟩
    · exact absurd ⟨hge ▸ hg.2, e' ▸ hv⟩ he
    · obtain rfl := (D.existsUnique_prev e).unique e'.symm hge.symm
      exact .inl ⟨hg, hxg⟩
    · obtain rfl := (D.existsUnique_next e).unique e' hge.symm
      exact .inl ⟨hg, hxg⟩
    · exact absurd ⟨hv, hge ▸ hg.1⟩ he
  have hPc : ∀ e, IsClosed (piece L comp u e) := fun e => (isCompact_Icc.image_of_continuousOn
    ((L.contDiff (comp e)).continuous.comp_continuousOn (hu e).1)).isClosed
  have hsub : L.toPeriodOne.curve (comp' j) '' Icc (lo j) (hi j) ⊆
      (⋃ e : {e // isA e}, piece L comp u e) ∪ ⋃ e : {e // ¬isA e}, piece L comp u e := by
    rintro _ ⟨v, -, rfl⟩
    obtain ⟨e, s, hs, he⟩ := hall (comp' j) (2 * π * v)
    by_cases hA : isA e
    exacts [.inl (mem_iUnion.2 ⟨⟨e, hA⟩, s, hs, he.symm⟩),
      .inr (mem_iUnion.2 ⟨⟨e, hA⟩, s, hs, he.symm⟩)]
  obtain ⟨z, hzC, hzA, hzB⟩ := isPreconnected_closed_iff.1
    ((isPreconnected_Icc (a := lo j) (b := hi j)).image _
      (L.toPeriodOne.smooth (comp' j)).continuous.continuousOn)
    (⋃ e : {e // isA e}, piece L comp u e) (⋃ e : {e // ¬isA e}, piece L comp u e)
    (isClosed_iUnion_of_finite fun e => hPc e.1) (isClosed_iUnion_of_finite fun e => hPc e.1)
    hsub
    ⟨_, hxj ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩,
      mem_iUnion.2 ⟨⟨x, .inl ⟨hx, .refl⟩⟩, 0, left_mem_Icc.2 zero_le_one, rfl⟩⟩
    ⟨_, hyj ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩,
      mem_iUnion.2 ⟨⟨y, fun hyA => hyA.elim (fun h' => hxy h'.2) fun h' => h'.1 hy⟩, 0,
        left_mem_Icc.2 zero_le_one, rfl⟩⟩
  obtain ⟨⟨e, he⟩, s, hs, rfl⟩ := mem_iUnion.1 hzA
  obtain ⟨⟨f, hf⟩, t, ht, hef⟩ := mem_iUnion.1 hzB
  obtain ⟨v, hv, hev⟩ := hzC
  have hdisc : planeProj (L (comp e) (u e s)) ∈ Canon.roundDisc c r := by
    rw [show L (comp e) (u e s) = L.toPeriodOne.curve (comp' j) v from hev.symm]
    exact hA.mem_disc j v hv
  have hne' : e ≠ f := fun eq => hf (by rwa [← eq])
  rcases consecutive_of_eq (fun e => (hu e).2.2) hover hne' hs ht hef.symm
    with ⟨e', ev⟩ | ⟨e', ev⟩
  · exact hf (hstep e f he (.inl ⟨e', by_contra fun hv => hvert f hv (ev ▸ hdisc)⟩))
  · exact hf (hstep e f he (.inr ⟨e', by_contra fun hv => hvert e hv (ev ▸ hdisc)⟩))

omit hover in
/-- A point of the link over a crossing is on one of its strands. -/
private theorem exists_strand_of_proj_eq {i : Fin D.numCrossings} {p : ℝ × ℝ}
    (hip : Placement.IsCrossPoint D i p) {z : E3} (hz : z ∈ L.carrier) (ez : planeProj z = h p) :
    ∃ e, (e = D.overEdge i ∨ e = D.underEdge i) ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      z = L (comp e) (u e s) ∧ p = AffineMap.lineMap (D.tail e) (D.head e) s := by
  obtain ⟨i', θ, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨e, s, hs, he⟩ := hall i' θ
  have ep : p = AffineMap.lineMap (D.tail e) (D.head e) s := by
    refine h.injective ?_
    rw [← ez, he, (hu e).2.2 s hs]
  refine ⟨e, ?_, s, hs, he, ep⟩
  obtain ⟨p', hp', q₁, q₂, -, -⟩ := Placement.exists_crossPoint i
  obtain rfl := Placement.crossPoint_unique hip hp'
  by_contra hne'
  push Not at hne'
  have hpe : p ∈ segment ℝ (D.tail e) (D.head e) := by
    rw [segment_eq_image_lineMap]; exact ⟨s, hs, ep.symm⟩
  by_cases hc : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = D.overEdge i) ∧
      ¬(D.overEdge c = D.overEdge i ∧ D.underEdge c = e)
  · rcases (D.meet e (D.overEdge i) hne'.1 hc ⟨hpe, hip.1⟩).2 with e' | e'
    exacts [q₁ e', q₂ e']
  push Not at hc
  obtain ⟨c', hc'⟩ := hc
  by_cases h₁ : D.overEdge c' = e ∧ D.underEdge c' = D.overEdge i
  · obtain rfl := Placement.crossPoint_injective
      (show Placement.IsCrossPoint D c' p from ⟨h₁.1 ▸ hpe, h₁.2 ▸ hip.1⟩) hip
    exact hne'.1 h₁.1.symm
  · obtain ⟨h₂, h₃⟩ := hc' fun a b => h₁ ⟨a, b⟩
    obtain rfl := Placement.crossPoint_injective
      (show Placement.IsCrossPoint D c' p from ⟨h₂ ▸ hip.1, h₃ ▸ hpe⟩) hip
    exact hne'.2 h₃.symm

end Pieces

/-- The arcs of a move can be ranked with the over strand of each crossing in the disc above the
under one, unless they make a cyclic triangle. -/
private theorem exists_rank {ι : Type} (hfit : FitsDisc D U m) (hs : IsMoveShape D U m a k)
    (hk : k = 0 ∨ a = 3) (J : Fin D.numEdges → ι)
    (hJ : ∀ e f, InDisc D U e → InDisc D U f → (J e = J f ↔ SameArc D U e f)) :
    (∃ rk : ι → ℕ, ∀ i : Fin D.numCrossings, m ≤ (i : ℕ) →
      rk (J (D.underEdge i)) < rk (J (D.overEdge i))) ∨ IsCyclicTriangle D U m := by
  classical
  by_cases hcyc : IsCyclicTriangle D U m
  · exact .inr hcyc
  let below : ι → ι → Prop := fun j j' =>
    ∃ i : Fin D.numCrossings, m ≤ (i : ℕ) ∧ J (D.underEdge i) = j ∧ J (D.overEdge i) = j'
  refine .inl ⟨fun j => if ∃ j', below j' j then
    if ∃ j' j'', below j'' j' ∧ below j' j then 2 else 1 else 0, fun c₂ hc₂ => ?_⟩
  simp only
  set j := J (D.underEdge c₂) with hj
  set j' := J (D.overEdge c₂) with hj'
  have hb : below j j' := ⟨c₂, hc₂, rfl, rfl⟩
  suffices hlong : ¬∃ j₁ j₀, below j₀ j₁ ∧ below j₁ j by
    rw [if_pos (⟨j, hb⟩ : ∃ i, below i j'), if_neg hlong]
    by_cases hj : ∃ i, below i j
    · obtain ⟨i, hi⟩ := hj
      rw [if_pos ⟨i, hi⟩, if_pos ⟨j, i, hi, hb⟩]
      exact one_lt_two
    · rw [if_neg hj]
      split_ifs <;> norm_num
  rintro ⟨j₁, j₀, ⟨c₀, hc₀, hu₀, ho₀⟩, c₁, hc₁, hu₁, ho₁⟩
  obtain ⟨hnum, hcard, harc, hself, hpair⟩ := hs
  rcases hk with rfl | rfl
  · have := c₂.isLt
    omega
  obtain ⟨io₀, iu₀⟩ := hfit.2.2.2 c₀ hc₀
  obtain ⟨io₁, iu₁⟩ := hfit.2.2.2 c₁ hc₁
  obtain ⟨io₂, iu₂⟩ := hfit.2.2.2 c₂ hc₂
  have hne : ∀ i : Fin D.numCrossings, m ≤ (i : ℕ) →
      J (D.overEdge i) ≠ J (D.underEdge i) := fun i hi e =>
    hself (by norm_num) i hi ((hJ _ _ (hfit.2.2.2 i hi).1 (hfit.2.2.2 i hi).2).1 e)
  have htwo : ∀ i i' : Fin D.numCrossings, m ≤ (i : ℕ) → m ≤ (i' : ℕ) →
      J (D.overEdge i) = J (D.underEdge i') → J (D.underEdge i) ≠ J (D.overEdge i') :=
    fun i i' hi hi' e e' => by
    obtain ⟨ho, hun⟩ := hfit.2.2.2 i hi
    obtain ⟨ho', hun'⟩ := hfit.2.2.2 i' hi'
    obtain rfl := hpair rfl i i' hi hi' (.inr ⟨(hJ _ _ ho hun').1 e, (hJ _ _ hun ho').1 e'⟩)
    exact hne i hi e
  -- two of four segments lie on the arc of one entry
  choose ent hent hentarc using harc
  let q : Fin 4 → {e // InDisc D U e} :=
    ![⟨_, iu₀⟩, ⟨_, iu₁⟩, ⟨_, iu₂⟩, ⟨_, io₂⟩]
  let S : Set (Fin D.numEdges) :=
    {e | InDisc D U e ∧ ∀ e', D.head e' = D.tail e → ¬InDisc D U e'}
  let g : Fin 4 → S := fun v => ⟨ent _ (q v).2, hent _ _⟩
  obtain ⟨v, w, hvw, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin]
    exact hcard.trans_lt (by norm_num))
  have hJeq : J (q v).1 = J (q w).1 := by
    rw [← (hJ _ _ (g v).2.1 (q v).2).2 (hentarc _ _),
      ← (hJ _ _ (g w).2.1 (q w).2).2 (hentarc _ _), hg]
  have n₀₃ : j₀ ≠ j' := fun e' => hcyc ⟨c₀, c₂, c₁, hc₀, hc₂, hc₁,
    (hJ _ _ iu₀ io₂).1 (hu₀.trans e'), (hJ _ _ iu₂ io₁).1 ho₁.symm,
    (hJ _ _ iu₁ io₀).1 (hu₁.trans ho₀.symm)⟩
  have n₀ := hne c₀ hc₀
  have n₁ := hne c₁ hc₁
  have n₂ := hne c₂ hc₂
  have n₀₂ := htwo c₀ c₁ hc₀ hc₁ (ho₀.trans hu₁.symm)
  have n₁₃ := htwo c₁ c₂ hc₁ hc₂ ho₁
  rw [hu₀, ho₀] at n₀
  rw [hu₁, ho₁] at n₁
  rw [hu₀, ho₁] at n₀₂
  rw [hu₁, ← hj'] at n₁₃
  have hinj : Function.Injective ![j₀, j₁, j, j'] := by
    intro v w e
    fin_cases v <;> fin_cases w <;>
      first
        | rfl
        | exact absurd e n₀₃
        | exact absurd e.symm n₀₃
        | exact absurd e n₀.symm
        | exact absurd e n₀
        | exact absurd e n₁.symm
        | exact absurd e n₁
        | exact absurd e n₂.symm
        | exact absurd e n₂
        | exact absurd e n₀₂
        | exact absurd e.symm n₀₂
        | exact absurd e n₁₃
        | exact absurd e.symm n₁₃
  have hq : ∀ v, J (q v).1 = ![j₀, j₁, j, j'] v := fun v => by
    fin_cases v
    exacts [hu₀, hu₁, rfl, rfl]
  exact hvw (hinj ((hq v).symm.trans (hJeq.trans (hq w))))

/-- **The arcs of a move descend over a disc around it, unless they make a cyclic triangle.** -/
theorem exists_descendingArcs_or_cyclicArcs (hD : Draws D L h) (hU : StrictConvex ℝ U)
    (hne : (interior U).Nonempty) (hfit : FitsDisc D U m) (hs : IsMoveShape D U m a k)
    (hk : k = 0 ∨ a = 3 ∧ k = 3) (hgen : L.toPeriodOne.IsGeneric) (hr : 0 < r)
    (hKR : h '' U ⊆ Canon.roundDisc c r)
    (hcross : ∀ i p, Placement.IsCrossPoint D i p → p ∉ U → h p ∉ Canon.roundDisc c r)
    (hvert : ∀ e, D.tail e ∉ U → h (D.tail e) ∉ Canon.roundDisc c r)
    (hrim : L.toPeriodOne.HasCleanRim c r) :
    (∃ l, Nonempty (L.toPeriodOne.DescendingArcs c r l)) ∨
      ∃ l, Nonempty (L.toPeriodOne.CyclicArcs c r l) := by
  classical
  have hleave := exists_notMem_roundDisc hD hs hvert
  obtain ⟨l, comp', lo, hi, hA⟩ :=
    Canon.Link.exists_isRimArcs (L := L.toPeriodOne) fun i s e => (hrim i s e).1
  obtain ⟨-, -, comp, u, hu, hends, hall, hover⟩ := id hD
  let C : Fin l → Set E3 := fun j => L.toPeriodOne.curve (comp' j) '' Icc (lo j) (hi j)
  have hCu : ∀ j j', ∀ x ∈ C j, x ∈ C j' → j = j' := by
    rintro j j' _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    exact (hA.eq_imp j j' v hv w hw e.symm).1
  have hJ' : ∀ e, ∃ j : Option (Fin l), InDisc D U e →
      ∃ i, j = some i ∧ piece L comp u e ⊆ C i := fun e => by
    by_cases he : InDisc D U e
    · obtain ⟨i, hi⟩ := exists_piece_subset hu hU hKR hA hleave he
      exact ⟨some i, fun _ => ⟨i, rfl, hi⟩⟩
    · exact ⟨none, fun h => absurd h he⟩
  choose J hJ using hJ'
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hsame : ∀ e f, SameArc D U e f → J e = J f := fun e f hef => by
    induction hef with
    | refl => rfl
    | @tail b d _ hn ih =>
      obtain ⟨hb, hd, hor⟩ := hn
      obtain ⟨jb, eb, hjb⟩ := hJ b hb
      obtain ⟨jd, ed, hjd⟩ := hJ d hd
      rw [ih, eb, ed]
      refine congrArg some ?_
      rcases hor with e₁ | e₁
      · exact hCu jb jd _ (hjb ⟨1, h₁, rfl⟩) (hjd ⟨0, h₀, hends _ _ e₁⟩)
      · exact hCu jb jd _ (hjb ⟨0, h₀, hends _ _ e₁⟩) (hjd ⟨1, h₁, rfl⟩)
  have hJiff : ∀ e f, InDisc D U e → InDisc D U f → (J e = J f ↔ SameArc D U e f) :=
    fun e f he hf => ⟨fun eq => by
      obtain ⟨je, ee, hje⟩ := hJ e he
      obtain ⟨jf, ef, hjf⟩ := hJ f hf
      obtain rfl : je = jf := Option.some.inj (ee.symm.trans (eq.trans ef))
      exact sameArc_of_subset hu hover hall hvert hA he hf hje hjf, hsame e f⟩
  -- two points over one place over the disc are those of a crossing of the move
  have hlower : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ t ∈ Icc (lo j') (hi j'),
      L.toPeriodOne.shadow (comp' j) s = L.toPeriodOne.shadow (comp' j') t →
      L.toPeriodOne.curve (comp' j) s 2 < L.toPeriodOne.curve (comp' j') t 2 →
      ∃ (i : Fin D.numCrossings) (σ : ℝ), m ≤ (i : ℕ) ∧
        J (D.underEdge i) = some j ∧ J (D.overEdge i) = some j' ∧
        L.toPeriodOne.curve (comp' j) s = L (comp (D.underEdge i)) (u (D.underEdge i) σ) ∧
        Placement.IsCrossPoint D i (AffineMap.lineMap (D.tail (D.underEdge i))
          (D.head (D.underEdge i)) σ) := by
    intro j j' s hs' t ht e hlt
    set x : E3 := L.toPeriodOne.curve (comp' j) s
    set y : E3 := L.toPeriodOne.curve (comp' j') t
    have hx : x ∈ L.carrier := mem_iUnion.2 ⟨_, _, rfl⟩
    have hy : y ∈ L.carrier := mem_iUnion.2 ⟨_, _, rfl⟩
    have exy : planeProj x = planeProj y := e
    obtain ⟨i, hip⟩ := Placement.exists_crossPoint_of_double hD hx hy
      (fun e => hlt.ne (congrArg (fun v : E3 => v 2) e)) exy
    set p := h.symm (planeProj x)
    have ep : h p = planeProj x := h.apply_symm_apply _
    have hpU : p ∈ U := by_contra fun hout => hcross i p hip hout (ep ▸ hA.mem_disc j s hs')
    have him := le_of_crossPoint_mem hU hne hfit hip hpU
    obtain ⟨e', he, σ, hσ, hxe, hpe⟩ := exists_strand_of_proj_eq hu hall hip hx ep.symm
    obtain ⟨f, hf, τ, hτ, hyf, hpf⟩ :=
      exists_strand_of_proj_eq hu hall hip hy (exy.symm.trans ep.symm)
    have hlt' : L (comp e') (u e' σ) 2 < L (comp f) (u f τ) 2 := hxe ▸ hyf ▸ hlt
    have hne' : e' ≠ f := fun eq => by
      subst eq
      rw [AffineMap.lineMap_injective ℝ (D.tail_ne_head e') (hpe.symm.trans hpf)] at hlt'
      exact lt_irrefl _ hlt'
    obtain ⟨rfl, rfl⟩ : e' = D.underEdge i ∧ f = D.overEdge i := by
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact absurd rfl hne'
      · exact absurd hlt' (hover i σ hσ τ hτ (hpe.symm.trans hpf)).le.not_gt
      · exact ⟨rfl, rfl⟩
      · exact absurd rfl hne'
    obtain ⟨ho, hun⟩ := hfit.2.2.2 i him
    obtain ⟨ju, eu, hju⟩ := hJ _ hun
    obtain ⟨jo, eo, hjo⟩ := hJ _ ho
    obtain rfl := hCu ju j x (hju ⟨σ, hσ, hxe.symm⟩) ⟨s, hs', rfl⟩
    obtain rfl := hCu jo j' y (hjo ⟨τ, hτ, hyf.symm⟩) ⟨t, ht, rfl⟩
    exact ⟨i, σ, him, eu, eo, hxe, hpe ▸ hip⟩
  rcases exists_rank hfit hs (hk.imp_right And.left) J hJiff with ⟨rk, hrk⟩ | hcyc
  · refine .inl ⟨l, hA.exists_descendingArcs hgen hr hrim hleave (fun j => rk (some j))
      fun j j' s hs' t ht e hlt => ?_⟩
    obtain ⟨i, -, him, eu, eo, -⟩ := hlower j j' s hs' t ht e hlt
    simpa [eu, eo] using hrk i him
  obtain ⟨hnum, -, -, hself, -⟩ := hs
  rcases hk with rfl | ⟨rfl, rfl⟩
  · obtain ⟨i, -, -, hi, -⟩ := hcyc
    have := i.isLt
    omega
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, s₁₂, s₂₃, s₃₁⟩ := hcyc
  -- the crossing over which the side `v` lies under the next
  let cs : Fin 3 → Fin D.numCrossings := ![c₁, c₃, c₂]
  have hcs : ∀ v, m ≤ (cs v : ℕ) := by intro v; fin_cases v <;> assumption
  choose side hside hsideC using fun v => hJ _ (hfit.2.2.2 (cs v) (hcs v)).2
  have hnext : ∀ v, J (D.overEdge (cs v)) = some (side (v + 1)) := fun v => by
    rw [← hside (v + 1)]
    fin_cases v
    exacts [(hsame _ _ s₃₁).symm, (hsame _ _ s₂₃).symm, (hsame _ _ s₁₂).symm]
  have hadj : ∀ v, side v ≠ side (v + 1) := fun v e =>
    hself (by norm_num) (cs v) (hcs v)
      ((hJiff _ _ (hfit.2.2.2 _ (hcs v)).1 (hfit.2.2.2 _ (hcs v)).2).1
        (by rw [hnext v, hside v, e]))
  have hinj : Function.Injective side := fun v w e => by
    by_contra hvw
    have key : ∀ v w : Fin 3, v = w ∨ w = v + 1 ∨ v = w + 1 := by decide
    have := (key v w).resolve_left hvw
    rcases this with rfl | rfl
    exacts [hadj v e, hadj w e.symm]
  have hcsinj : Function.Injective cs := fun v w e =>
    hinj (Option.some.inj ((hside v).symm.trans ((congrArg (fun i => J (D.underEdge i)) e).trans
      (hside w))))
  have hcsall : ∀ i : Fin D.numCrossings, m ≤ (i : ℕ) → ∃ v, cs v = i := by
    intro i hi
    let f : Fin 3 → Fin 3 := fun v => ⟨cs v - m, by have := (cs v).isLt; have := hcs v; omega⟩
    have hf : Function.Injective f := fun v w e => hcsinj (Fin.ext (by
      have := congrArg Fin.val e
      have := hcs v
      have := hcs w
      simp only [f] at *
      omega))
    obtain ⟨v, hv⟩ := (Finite.injective_iff_surjective.1 hf) ⟨i - m, by have := i.isLt; omega⟩
    refine ⟨v, Fin.ext ?_⟩
    have := congrArg Fin.val hv
    have := hcs v
    simp only [f] at *
    omega
  refine .inr ⟨l, ⟨{
    comp := comp'
    lo := lo
    hi := hi
    radius_pos := hr
    isRimArcs := hA
    rim := hrim
    leaves := hleave
    side := side
    side_injective := hinj
    lower_before := fun j j' s hs' t ht e hlt => ?_
    existsUnique_crossing := fun v => ?_ }⟩⟩
  · obtain ⟨i, -, him, eu, eo, -⟩ := hlower j j' s hs' t ht e hlt
    obtain ⟨v, rfl⟩ := hcsall i him
    exact ⟨v, (Option.some.inj ((hside v).symm.trans eu)).symm,
      (Option.some.inj ((hnext v).symm.trans eo)).symm⟩
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint (cs v)
  obtain ⟨hpo, hpu⟩ := hp
  rw [segment_eq_image_lineMap] at hpo hpu
  obtain ⟨τ, hτ, rfl⟩ := hpo
  obtain ⟨σ, hσ, eσ⟩ := hpu
  obtain ⟨jo, eo, hjo⟩ := hJ _ (hfit.2.2.2 (cs v) (hcs v)).1
  obtain rfl := Option.some.inj (eo.symm.trans (hnext v))
  obtain ⟨s, hs', es⟩ := hsideC v ⟨σ, hσ, rfl⟩
  obtain ⟨t, ht, et⟩ := hjo ⟨τ, hτ, rfl⟩
  have hproj : planeProj (L.toPeriodOne.curve (comp' (side v)) s) =
      planeProj (L.toPeriodOne.curve (comp' (side (v + 1))) t) := by
    rw [es, et, (hu _).2.2 σ hσ, (hu _).2.2 τ hτ, eσ]
  have hlt : L.toPeriodOne.curve (comp' (side v)) s 2 <
      L.toPeriodOne.curve (comp' (side (v + 1))) t 2 := by
    rw [es, et]
    exact hover _ τ hτ σ hσ eσ.symm
  refine ⟨(s, t), ⟨hs', ht, hproj, hlt⟩, fun ⟨s', t'⟩ ⟨hs'', ht', e', hlt'⟩ => ?_⟩
  obtain ⟨i, σ', him, eu, eo', hxe, hip⟩ := hlower _ _ s' hs'' t' ht' e' hlt'
  obtain ⟨w, rfl⟩ := hcsall i him
  obtain rfl := hinj (Option.some.inj ((hside w).symm.trans eu))
  obtain rfl : σ' = σ := AffineMap.lineMap_injective ℝ (D.tail_ne_head _)
    ((Placement.crossPoint_unique hip
      (show Placement.IsCrossPoint D (cs w) _ from
        ⟨by rw [segment_eq_image_lineMap]; exact ⟨τ, hτ, rfl⟩,
          by rw [segment_eq_image_lineMap]; exact ⟨σ, hσ, eσ⟩⟩)).trans eσ.symm)
  obtain rfl := (hA.eq_imp _ _ s' hs'' s hs' (hxe.trans es.symm)).2
  have ez : L.toPeriodOne.curve (comp' (side (w + 1))) t' =
      L.toPeriodOne.curve (comp' (side (w + 1))) t := by
    obtain ⟨e₁, he₁, τ', hτ', hye, hpe⟩ := exists_strand_of_proj_eq hu hall
      (show Placement.IsCrossPoint D (cs w) _ from hip)
      (mem_iUnion.2 ⟨comp' (side (w + 1)), _, rfl⟩)
      (show planeProj _ = h _ from (e'.symm.trans (congrArg planeProj hxe)).trans
        ((hu _).2.2 _ hσ))
    have hye' : L.toPeriodOne.curve (comp' (side (w + 1))) t' = L (comp e₁) (u e₁ τ') := hye
    rw [hye', et]
    rcases he₁ with rfl | rfl
    · exact congrArg _ (congrArg _ (AffineMap.lineMap_injective ℝ (D.tail_ne_head _)
        (hpe.symm.trans eσ)))
    · refine absurd hlt' (le_of_eq ?_).not_gt
      rw [hye', hxe, AffineMap.lineMap_injective ℝ (D.tail_ne_head _) hpe.symm]
  rw [(hA.eq_imp _ _ t' ht' t ht ez).2]

end FloerLinks.EventValues

end
