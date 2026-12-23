/-
Simple `C_k`-moves generate `C_k`-equivalence of links in any oriented 3-manifold.
-/
import Canon.Lemmas.Links2.Proofs.Clasper.CkEquivalence

/-!
# Simple moves are enough

A `C_k`-move is surgery on a strict tree clasper of degree `k`, and it is simple if every disk-leaf
of the clasper meets the link in one point.  The simple moves and the ambient isotopies generate
`C_k`-equivalence of links: a `C_k`-equivalence is made of replacements of straight strands by the
braid of a tree, such a replacement is made of insertions of Brunnian braids and their inverses, and
these are realised by simple claspers.

## Main results

* `cEquivalent_iff_simpleCEquivalent`: the two relations agree in every oriented 3-manifold, with or
  without boundary, for every `k ≥ 1`.
-/

open Set Clasper
open scoped Manifold ContDiff

namespace Published2.Links.SimpleMoves

open Canon (IsSlabChart BraidWord SlabTangle)
open Canon.BraidWord (strand box thinTangle IsTreeWord)
open Canon.SlabTangle (slotBox slot IsInsertion IsInserted)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M]
  {a c n N : ℕ} {P : Fin a × Bool → M} {o : Manifold.Orientation J M}

/-- Insertions of realised braids in the slab of a chart are simple moves. -/
theorem relatesInsertions_isSimpleCMove (γ₀ : Link J M P c) {e : EuclideanSpace ℝ (Fin 3) → M}
    {L : Canon.ProperLink J M c a} (hch : IsSlabChart o.toOther n e L)
    (hL : ∀ i b, L.arc i (fromEnd b 0) = P (i, b)) {b : BraidWord (N + 2)}
    (hb : SlabTangle.IsRealised N b) :
    SlabTangle.RelatesInsertions (fun X Y : SlabTangle n 0 =>
      (γ₀.ofProperLink (hch.linkOf X) (Link.arc_end_linkOf hch hL X)).IsSimpleCMove o (N + 1)
        (γ₀.ofProperLink (hch.linkOf Y) (Link.arc_end_linkOf hch hL Y))) b := by
  intro obst hobst
  obtain rfl | ⟨p, hp⟩ := obst.eq_empty_or_nonempty
  swap
  · -- no fixed line passes a box, so no slot is an obstacle
    obtain ⟨X, -, -, hX, -⟩ := hb.exists_insertion hobst
    refine ⟨X, hX, fun e' γ γ' hI => ?_⟩
    obtain ⟨⟨j, -⟩, -⟩ := hI.2.2.1.symm.subset
      (mem_image_of_mem e' (mem_iUnion₂.2 ⟨p, hp, 0, by norm_num, rfl⟩))
    exact j.elim0
  obtain ⟨μ, hμ⟩ := ModelBridge.exists_backModel_isCarrying
  obtain ⟨Φ, hΦ, hmove⟩ := Link.exists_isSimpleCMove_of_isRealised (J := J) (P := P) (c := c)
    (o := o) _ hμ ModelBridge.backModel_axis ModelBridge.forthModel hb
  refine ⟨fun p => Φ '' (strand b p '' Icc (-1) 2),
    ⟨b, Φ, rfl, hΦ, fun p => rfl, by simp⟩, fun e' X Y hI => ?_⟩
  obtain ⟨hpos, hheight, -, hX, hY, hout⟩ := hI
  simp only [Finset.notMem_empty, not_false_eq_true, iUnion_true] at hX hY
  set j : EuclideanSpace ℝ (Fin 3) → M := e ∘ e' with hj
  have hjs : ContMDiff (𝓡 3) J ∞ j := hch.isPositiveEmbedding.2.1.comp hpos.2.1
  have hjor := hch.isPositiveEmbedding.isOrientationPreserving.comp hpos.isOrientationPreserving
    (hch.isPositiveEmbedding.2.1.mdifferentiable (by simp)) (hpos.2.1.mdifferentiable (by simp))
  have hor : (Manifold.Orientation.euclidean 3).Preserves o j := fun x => by
    refine ((Manifold.Orientation.euclidean 3).preservesAt_iff_other o _ _).2 ?_
    have := hjor x
    rw [← Manifold.Orientation.toOther_euclidean 3] at this
    exact this
  have hslab : e' '' slotBox (N + 2) ⊆ {p | p 2 ∈ Icc (0 : ℝ) 1} := by
    rintro _ ⟨x, hx, rfl⟩
    exact Ioo_subset_Icc_self (hheight x hx)
  have hei := hch.isPositiveEmbedding.1.injective
  set G := γ₀.ofProperLink (hch.linkOf X) (Link.arc_end_linkOf hch hL X)
  -- the part of the first link in the ball
  have hmeet : G.carrier ∩ j '' slotBox (N + 2) = j '' ⋃ p : Fin (N + 2), slot p := by
    simp only [G, Link.carrier_ofProperLink, hj, image_comp]
    rw [← hX, image_inter hei]
    refine Subset.antisymm (fun y hy => ⟨?_, hy.2⟩) fun y hy => ⟨?_, hy.2⟩
    · exact (hch.linkOf_inter_slab X).subset ⟨hy.1, image_mono hslab hy.2⟩
    · exact ((hch.linkOf_inter_slab X).symm.subset hy.1).1
  obtain ⟨γ₁, ⟨T, γ₂, hT, hS, hs, hdeg, hsurg, heq⟩, hcar, harc, hcirc⟩ :=
    hmove (hch.isPositiveEmbedding.1.comp hpos.1) hjs hor G hmeet
  refine ⟨T, γ₂, hT, hS, hs, hdeg, hsurg, heq.trans (.of_isIsotopic (.trans _ _ _ ?_
    (.symm _ _ (Link.isIsotopic_toProperLink_ofProperLink γ₀ _ _))))⟩
  -- the first link runs like the given one off the box of the segments
  have hbox : j '' slotBox (N + 2) ⊆ e '' {p | p 2 ∈ Icc (0 : ℝ) 1} := by
    rw [hj, image_comp]
    exact image_mono hslab
  have hoff : ∀ x ∈ L.image, x ∉ e '' box n →
      IsSlabChart.place e X x = x ∧ x ∉ j '' slotBox (N + 2) := fun x hx hb =>
    ⟨IsSlabChart.place_of_notMem X (hch.notMem_slab hx hb),
      fun hm => hch.notMem_slab hx hb (hbox hm)⟩
  refine hch.isIsotopic_linkOf_of_image_eq ?_ (fun i t ht => ?_) fun i t htI ht => ?_
  · have himg : X.image \ e' '' slotBox (N + 2) = Y.image \ e' '' slotBox (N + 2) := by
      simp only [SlabTangle.image, iUnion_sdiff]
      exact iUnion_congr hout
    have hYimg : Y.image = X.image \ e' '' slotBox (N + 2) ∪
        e' '' ⋃ p, Φ '' (strand b p '' Icc (-1) 2) := by
      rw [himg, ← hY, sdiff_union_inter]
    rw [Link.image_toProperLink, hcar, Link.carrier_ofProperLink, hch.linkOf_image_eq,
      hch.linkOf_image_eq, hYimg, image_union, image_sdiff hei, image_comp, image_comp,
      union_sdiff_distrib, union_assoc]
    congr 1
    exact (disjoint_left.2 fun y hy hy' => hy.2 (image_mono hslab hy')).sdiff_eq_left
  · obtain ⟨h₁, h₂⟩ := hoff _ (Canon.BraidWord.circle_mem_image L i t) ht
    have hG : G.toFun i (2 * Real.pi * t) = L.circle i t := by
      show IsSlabChart.place e X (L.circle i ((2 * Real.pi)⁻¹ * (2 * Real.pi * t))) = _
      rw [inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), h₁]
    rw [Link.toProperLink_circle, hcirc i _ (hG.symm ▸ h₂), hG]
  · obtain ⟨h₁, h₂⟩ := hoff _ (Canon.BraidWord.arc_mem_image L i htI) ht
    have hG : G.arc i (projIcc 0 1 zero_le_one t) = L.arc i t := by
      show IsSlabChart.place e X (L.arc i (projIcc 0 1 zero_le_one t : Icc (0 : ℝ) 1)) = _
      rw [projIcc_of_mem _ htI, h₁]
    rw [Link.toProperLink_arc, harc i _ (hG.symm ▸ h₂), hG]

/-- Replacing the braid of a tree by straight strands is made of simple moves. -/
theorem simpleCEquivalent_of_replacesBraid (γ₀ : Link J M P c) {w : BraidWord (N + 2)}
    (ht : IsTreeWord N w) {g g' : Canon.ProperLink J M c a} (hr : g.ReplacesBraid o.toOther w g')
    (hg : ∀ i b, g.arc i (fromEnd b 0) = P (i, b))
    (hg' : ∀ i b, g'.arc i (fromEnd b 0) = P (i, b)) :
    (γ₀.ofProperLink g hg).SimpleCEquivalent o (N + 1) (γ₀.ofProperLink g' hg') := by
  have hw := ht.isPure
  obtain ⟨e, hch, hgY⟩ := hr.exists_isSlabChart hw
  -- the insertion of the word is made of insertions of Brunnian braids
  let R : SlabTangle (N + 2) 0 → SlabTangle (N + 2) 0 → Prop := fun X Y =>
    (γ₀.ofProperLink (hch.linkOf X) (Link.arc_end_linkOf hch hg' X)).SimpleCEquivalent o (N + 1)
      (γ₀.ofProperLink (hch.linkOf Y) (Link.arc_end_linkOf hch hg' Y))
  have hR : Equivalence R :=
    ⟨fun X => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩
  have hmove : ∀ {b : BraidWord (N + 2)}, SlabTangle.IsRealised N b →
      SlabTangle.RelatesInsertions R b := fun hb obst hobst =>
    (relatesInsertions_isSimpleCMove γ₀ hch hg' hb obst hobst).imp fun X hX =>
      ⟨hX.1, fun e' Y Y' hI => .rel _ _ (.inl (hX.2 e' Y Y' hI))⟩
  have key : R _ (thinTangle w hw) := SlabTangle.rel_of_treeWord ht
    (fun h => absurd (Finset.mem_univ (0 : Fin (N + 2))) (h ▸ Finset.notMem_empty _))
    (⟨w, Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞, rfl, fun _ _ => rfl, fun p => by
        simp, by simp⟩ :
      IsInsertion ∅ (Canon.BraidGroup.ofWord w) fun p => strand w p '' Icc (-1) 2)
    (Canon.BraidWord.isInserted_thinTangle w hw) hR
    (fun hi => .rel _ _ (.inr (Link.equivalent_ofProperLink γ₀ (hch.isIsotopic_linkOf hi) _ _)))
    (hmove (SlabTangle.isRealised_brunnianWord N))
    (hmove (SlabTangle.isRealised_invWord_brunnianWord N))
  exact .trans _ _ _ (.rel _ _ (.inr (Link.equivalent_ofProperLink γ₀ hgY hg _)))
    (.trans _ _ _ (.symm _ _ key)
      (.rel _ _ (.inr (Link.equivalent_ofProperLink γ₀ hch.isIsotopic_linkOf_thinTangle_nil _
        hg'))))

/-- Links that are `C_k`-equivalent in the sense of the proofs are related by simple moves. -/
theorem simpleCEquivalent_of_isCkEquivalent {k : ℕ} (hk : 1 ≤ k) {γ γ' : Link J M P c}
    (h : γ.toProperLink.IsCkEquivalent o.toOther k γ'.toProperLink) :
    γ.SimpleCEquivalent o k γ' := by
  have key : ∀ L L', Canon.ProperLink.IsCkEquivalent o.toOther k L L' →
      ∀ (hL : ∀ i b, L.arc i (fromEnd b 0) = P (i, b))
        (hL' : ∀ i b, L'.arc i (fromEnd b 0) = P (i, b)),
        (γ.ofProperLink L hL).SimpleCEquivalent o k (γ.ofProperLink L' hL') := by
    intro L L' h
    induction h with
    | refl => exact fun _ _ => .refl _
    | symm _ _ _ ih => exact fun hL hL' => .symm _ _ (ih hL' hL)
    | trans A B C h h' ih ih' =>
      intro hL hL'
      have hB : ∀ i b, B.arc i (fromEnd b 0) = P (i, b) := fun i b =>
        (CkEquivalence.arc_fromEnd_eq h' i b).trans (hL' i b)
      exact .trans _ _ _ (ih hL hB) (ih' hB hL')
    | rel A B h =>
      intro hL hL'
      rcases h with ⟨g, g', hg, hg', w, hw, hr⟩ | h
      swap
      · exact .rel _ _ (.inr (Link.equivalent_ofProperLink γ h hL hL'))
      have h₁ : ∀ i b, g.arc i (fromEnd b 0) = P (i, b) := fun i b =>
        (Link.arc_end_eq_of_isIsotopic hg i b).symm.trans (hL i b)
      have h₂ : ∀ i b, g'.arc i (fromEnd b 0) = P (i, b) := fun i b =>
        (Link.arc_end_eq_of_isIsotopic hg' i b).trans (hL' i b)
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hk
      refine .trans _ _ _ (.rel _ _ (.inr (Link.equivalent_ofProperLink γ hg hL h₁)))
        (.trans _ _ _ ?_ (.rel _ _ (.inr (Link.equivalent_ofProperLink γ hg' h₂ hL'))))
      rcases hr with hr | hr
      · exact simpleCEquivalent_of_replacesBraid γ hw hr h₁ h₂
      · exact .symm _ _ (simpleCEquivalent_of_replacesBraid γ hw hr h₂ h₁)
  have hends : ∀ (δ : Link J M P c) i b, δ.toProperLink.arc i (fromEnd b 0) = P (i, b) := by
    intro δ i b
    cases b <;> simp [fromEnd, projIcc_left, projIcc_right, δ.arc_zero, δ.arc_one]
  have hback : ∀ δ : Link J M P c,
      δ.Equivalent (γ.ofProperLink δ.toProperLink (hends δ)) := fun δ =>
    .of_isIsotopic (.symm _ _ (Link.isIsotopic_toProperLink_ofProperLink γ _ _))
  exact .trans _ _ _ (.rel _ _ (.inr (hback γ)))
    (.trans _ _ _ (key _ _ h (hends γ) (hends γ')) (.symm _ _ (.rel _ _ (.inr (hback γ')))))

/-! ### Manifolds over any model -/

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'} {a c k : ℕ} {P : Fin a × Bool → M} {P' : Fin a × Bool → M'}
  {γ γ' : Link I M P c}

/-- An orientation-preserving diffeomorphism carries simple `C_k`-moves to simple `C_k`-moves. -/
theorem isSimpleCMove_mapDiffeomorph (h : γ.IsSimpleCMove o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).IsSimpleCMove o' k (γ'.mapDiffeomorph Φ hP) := by
  obtain ⟨G, γ₁, ht, hst, hsi, hdeg, ⟨f, hf, harc, hcirc⟩, he⟩ := h
  have hγ : ∀ x, Φ x ∈ (γ.mapDiffeomorph Φ hP).carrier ↔ x ∈ γ.carrier :=
    γ.apply_mem_carrier_mapDiffeomorph_iff Φ hP
  refine ⟨G.mapDiffeomorph Φ hor hγ, γ₁.mapDiffeomorph Φ hP, ht.mapDiffeomorph Φ hor hγ,
    hst.mapDiffeomorph Φ hor hγ, fun d => ?_, hdeg,
    ⟨_, hf.mapDiffeomorph Φ hor hor' hγ, fun i t => by simp [harc], fun j s => by simp [hcirc]⟩,
    he.mapDiffeomorph Φ hP⟩
  obtain ⟨x, hx⟩ := hsi d
  refine ⟨Φ x, ?_⟩
  change Φ '' G.diskLeaf d ∩ (γ.mapDiffeomorph Φ hP).carrier = {Φ x}
  rw [Link.carrier_mapDiffeomorph, ← image_singleton, ← hx]
  exact (image_inter (f := ⇑Φ) Φ.injective).symm

/-- An orientation-preserving diffeomorphism carries links related by simple moves to such links. -/
theorem simpleCEquivalent_mapDiffeomorph (h : γ.SimpleCEquivalent o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).SimpleCEquivalent o' k (γ'.mapDiffeomorph Φ hP) := by
  induction h with
  | rel A B hAB =>
    exact .rel _ _ (hAB.imp (fun h => isSimpleCMove_mapDiffeomorph h Φ hP hor hor')
      (fun h => h.mapDiffeomorph Φ hP))
  | refl A => exact .refl _
  | symm A B _ ih => exact ih.symm _ _
  | trans A B C _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Links are related by simple moves when their images under an orientation-preserving
diffeomorphism are. -/
theorem simpleCEquivalent_of_mapDiffeomorph {Φ : M ≃ₘ^∞⟮I, I'⟯ M'} {hP : ∀ e, Φ (P e) = P' e}
    (h : (γ.mapDiffeomorph Φ hP).SimpleCEquivalent o' k (γ'.mapDiffeomorph Φ hP))
    (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) : γ.SimpleCEquivalent o k γ' := by
  have hP' : ∀ e, Φ.symm (P' e) = P e := fun e => by rw [← hP e]; exact Φ.symm_apply_apply _
  have h' := simpleCEquivalent_mapDiffeomorph h Φ.symm hP' hor' hor
  rwa [Link.mapDiffeomorph_symm_mapDiffeomorph, Link.mapDiffeomorph_symm_mapDiffeomorph] at h'

/-- **Simple moves are enough.** In an oriented 3-manifold, with or without boundary, two links are
`C_k`-equivalent exactly when they are related by simple `C_k`-moves and ambient isotopies, for
every `k ≥ 1`. -/
theorem cEquivalent_iff_simpleCEquivalent (hE : Module.finrank ℝ E = 3) (hk : 1 ≤ k) :
    γ.CEquivalent o k γ' ↔ γ.SimpleCEquivalent o k γ' := by
  refine ⟨fun h => ?_, Relation.EqvGen.mono (fun _ _ h => h.imp
    (fun ⟨T, γ₁, ht, hs, _, hd, h⟩ => ⟨T, γ₁, ht, hs, hd, h⟩) id) _ _⟩
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; simp)
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let o' : Manifold.Orientation (I.transContinuousLinearEquiv e) M :=
    Manifold.Orientation.ofOther (o.toOther.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor' : o'.Preserves o Φ.symm := (o'.preserves_toOther_iff o Φ.symm).1
    (o.toOther.isOrientationPreserving_comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor : o.Preserves o' Φ := hor'.diffeomorph_symm
  have hP : ∀ p, Φ (P p) = P p := fun _ => rfl
  exact simpleCEquivalent_of_mapDiffeomorph (simpleCEquivalent_of_isCkEquivalent hk
    ((CkEquivalence.isCkEquivalent_toProperLink_iff hk).2 (h.mapDiffeomorph Φ hP hor hor'))) hor
    hor'

end Model

end Published2.Links.SimpleMoves
