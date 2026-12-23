/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PictureReplace
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowMoves
import Canon.Lemmas.Skein.SLnTriangle.LocalEnds

/-!
# Rows of webs with standard ends at a wall

Some ends of a web on a wall are next to each other and straight, as in the standard pictures of
the relations at a wall.

## Main definitions

* `FurtherTheorems.SLnInjective.HasLegs`: the first ends of the list are a standard picture.

## Main results

* `FurtherTheorems.SLnInjective.HasEnds.of_agree`: the ends of a web which agrees with another one.
* `FurtherTheorems.SLnInjective.HasLegs.exists_isWallMove`: the strands are replaced by a picture
  without ends.
-/

open Set Skein Skein.WebPicture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {κ : Type*}

/-- In the half-ball with the coordinates `ψ` and `f` the web `W` consists of standard strands that
end at the first `m` ends of the list `p`, in the order of the heights, and there is no other end
between them. -/
structure HasLegs (o : Manifold.Orientation (𝓡∂ 2) S) (W : FramedWeb (𝓡∂ 2) S n)
    (p : Fin m ⊕ κ → S × ℝ) (d : Fin m ⊕ κ → Bool) (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) :
    Prop where
  /-- The half-disc. -/
  halfDisc : IsOrientedHalfDisc o ψ
  /-- The heights. -/
  height : IsHeightChange f
  /-- The strands. -/
  frames : W.frames ∩ pairsOver (Prod.map ψ f '' standardHalfBall) =
    tangentPairMap (Prod.map ψ f) ''
      ((⋃ i, oriented (d (.inl i)) (wallStrand (strandPos m i) (strandPos m i) (strandPos m i))) ∩
        pairsOver standardHalfBall)
  /-- There are no vertices. -/
  vertices : ∀ q ∈ standardHalfBall, Prod.map ψ f q ∉ W.vertices
  /-- The ends of the strands. -/
  leg : ∀ i, p (.inl i) = Prod.map ψ f (wallPoint (strandPos m i))
  /-- The other ends are not in the half-ball. -/
  notMem : ∀ j, p (.inr j) ∉ Prod.map ψ f '' standardHalfBall
  /-- There is no other end between those of the strands. -/
  noEndBetween : NoEndBetween (𝓡∂ 2) (W.carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
    {(ψ 0, f (-1))} {(ψ 0, f 1)}

section

variable {ι : Type*} {W W' : FramedWeb (𝓡∂ 2) S n} {p : ι → S × ℝ} {d : ι → Bool}

/-- The points of a web on the walls are its ends. -/
theorem HasEnds.exists_eq (h : HasEnds W p d) {q : S × ℝ} (hq : q ∈ W.carrier)
    (hb : q.1 ∈ (𝓡∂ 2).boundary S) : ∃ i, p i = q := by
  obtain ⟨nC, nE, c, e, s, x, hp, hf, hv, hs, hx, hr, hx'⟩ := h
  obtain ⟨y, hy, rfl⟩ := hq
  rw [hf] at hy
  rcases hy with hy | hy <;> obtain ⟨l, t, ht, a, b, g, -, -, he⟩ := mem_iUnion.1 hy
  · have h1 : y.1 = (c l t).proj := congrArg Sigma.fst he
    exact (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary ((hp.1 l).2.2 t)
      (h1 ▸ hb)).elim
  have h1 : y.1 = (e l t).proj := congrArg Sigma.fst he
  obtain ⟨b', rfl⟩ : ∃ b', t = endTime b' := by
    by_contra! hne
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      ((hp.2.1 l).2 t ⟨lt_of_le_of_ne ht.1 (hne false).symm, lt_of_le_of_ne ht.2 (hne true)⟩)
      (h1 ▸ hb)
  obtain ⟨i, hi⟩ := hr.superset (show (endFrame e (l, b')).proj.1 ∈ (𝓡∂ 2).boundary S from
    h1 ▸ hb)
  exact ⟨i, (hx' i).1.symm.trans (hi ▸ h1.symm)⟩

/-- A web which agrees with `W` outside a closed set, and has no other ends, has the ends of `W`
there. -/
theorem HasEnds.of_agree [T2Space S] (h : HasEnds W p d) {B : Set (S × ℝ)}
    (hB : _root_.IsClosed B) (hWW : W.frames \ pairsOver B = W'.frames \ pairsOver B) {e : κ → ι}
    (he : Function.Injective e) (hout : ∀ j, p (e j) ∉ B)
    (hends : ∀ q ∈ W'.carrier, q.1 ∈ (𝓡∂ 2).boundary S → ∃ j, p (e j) = q) :
    HasEnds W' (p ∘ e) (d ∘ e) := by
  obtain ⟨nC, nE, c, e₀, s, x, hp, hf, hv, hs, hx, hr, hx'⟩ := h
  obtain ⟨nC', nE', c', e', s', hp', hf', hv', hs'⟩ := W'.exists_param
  have hb : ∀ i, (endFrame e₀ (x i)).proj.1 ∈ (𝓡∂ 2).boundary S := fun i =>
    hr.subset (mem_range_self i)
  choose y hy using fun j => SLnTriangle.exists_endFrame_eq_of_agree hp hp' hB
    (by rw [← hf, ← hf', hWW]) (hb (e j)) (by rw [(hx' _).1]; exact hout j)
  have hyb : ∀ j, (endFrame e' (y j)).proj.1 ∈ (𝓡∂ 2).boundary S := fun j => by
    rw [(hy j).1]
    exact hb _
  refine ⟨nC', nE', c', e', s', y, hp', hf', hv', hs', fun i j hij => he (hx ?_),
    Subset.antisymm ?_ fun z hz => ?_, fun j => ⟨(hy j).1.trans (hx' _).1,
      (hx' _).2.trans (congrArg (!·) (hy j).2.symm)⟩⟩
  · exact hp.eq_of_boundary (hb _) (by rw [← (hy i).1, hij, (hy j).1])
  · rintro _ ⟨j, rfl⟩
    exact hyb j
  · obtain ⟨j, hj⟩ := hends (endFrame e' z).proj (by
      rw [FramedWeb.carrier, hf']
      exact (mem_fst_image_webFrames c' e').2 _ _ (endTime_mem_Icc _)) hz
    exact ⟨j, hp'.eq_of_boundary hz (by rw [(hy j).1, (hx' _).1, hj])⟩

end

variable {o : Manifold.Orientation (𝓡∂ 2) S} {W : FramedWeb (𝓡∂ 2) S n} {p : Fin m ⊕ κ → S × ℝ}
  {d : Fin m ⊕ κ → Bool} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- With any states at its ends the web shows the strands with their states. -/
theorem HasLegs.hasPicture (hL : HasLegs o W p d ψ f) (h : HasEnds W p d)
    (s : Fin m ⊕ κ → Fin n) : (h.restate s).HasPicture (Prod.map ψ f) standardHalfBall
      (⋃ i, oriented (d (.inl i)) (wallStrand (strandPos m i) (strandPos m i) (strandPos m i))) ∅
      (wallStates fun i => s (.inl i)) := by
  refine ⟨hL.frames, ?_, fun k => Set.ext fun q => ⟨?_, ?_⟩⟩
  · rw [empty_inter, image_empty]
    exact eq_empty_iff_forall_notMem.2 fun q ⟨hq, q', hq', e⟩ => hL.vertices q' hq' (e ▸ hq)
  · rintro ⟨⟨i | j, hi, rfl⟩, hB⟩
    · exact ⟨_, ⟨⟨i, hi, rfl⟩, SLnTriangle.wallPoint_mem_standardHalfBall i⟩, (hL.leg i).symm⟩
    · exact absurd hB (hL.notMem j)
  · rintro ⟨_, ⟨⟨i, hi, rfl⟩, hB⟩, rfl⟩
    exact ⟨⟨.inl i, hi, hL.leg i⟩, mem_image_of_mem _ hB⟩

/-- **The strands at a wall may be replaced by a picture without ends.**  The new web agrees with
the old one outside the half-ball and has the other ends, and with the same states there it makes a
move at the wall with the webs that have any states at the ends of the strands. -/
theorem HasLegs.exists_isWallMove [T2Space S] [Nonempty (Fin n)] (hL : HasLegs o W p d ψ f)
    (h : HasEnds W p d) {K : Set (EuclideanHalfSpace 2 × ℝ)}
    {A : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : Set (EuclideanHalfSpace 2 × ℝ)} (hA : ∀ s : Fin m → Fin n, IsWallPicture K
      (⋃ i, oriented (d (.inl i)) (wallStrand (strandPos m i) (strandPos m i) (strandPos m i))) ∅
      (wallStates s) A V fun _ => ∅) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n) (h' : HasEnds W' (p ∘ Sum.inr) (d ∘ Sum.inr)),
      W.frames \ pairsOver (Prod.map ψ f '' standardHalfBall) =
        W'.frames \ pairsOver (Prod.map ψ f '' standardHalfBall) ∧
      W.vertices \ Prod.map ψ f '' standardHalfBall =
        W'.vertices \ Prod.map ψ f '' standardHalfBall ∧
      ∀ {J : Type*} (σ : J → Fin m → Fin n) (t : κ → Fin n),
        FramedWeb.IsWallMove o
          (fun i : Option J => i.elim (h'.restate t) fun j => h.restate (Sum.elim (σ j) t))
          (fun i => i.elim A fun _ => ⋃ i, oriented (d (.inl i))
            (wallStrand (strandPos m i) (strandPos m i) (strandPos m i)))
          (fun i => i.elim V fun _ => ∅) fun i =>
            i.elim (fun _ => ∅) fun j => wallStates (σ j) := by
  set Φ := Prod.map ψ f with hΦ
  set s₀ : Fin m ⊕ κ → Fin n := fun _ => Classical.arbitrary _
  have hB : _root_.IsClosed (Φ '' standardHalfBall) :=
    ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
      (hL.halfDisc.1.continuous.prodMap hL.height.1.continuous)).isClosed
  obtain ⟨W', hP, hW'⟩ := exists_replace hL.halfDisc hL.height (hL.hasPicture h s₀)
    (hA fun i => s₀ (.inl i)) (by simp) (by simp)
  -- the new web has no ends in the half-ball
  have hnew : ∀ q ∈ W'.carrier, q.1 ∈ (𝓡∂ 2).boundary S → q ∉ Φ '' standardHalfBall := by
    rintro _ ⟨x, hx, rfl⟩ hb hxB
    obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := hP.1.subset ⟨hx, hxB⟩
    have h0 : y.1.1.1 0 = 0 := (hL.halfDisc.2.2.2 _).1 hb
    by_cases hyK : y.1 ∈ K
    · rcases (hA fun i => s₀ (.inl i)).isWebAt _ hyK ⟨y, hy, rfl⟩ with h1 | ⟨-, -, ⟨k, hk, -⟩, -⟩
      · exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary h1.1
          ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 h0)
      · exact hk
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (((hA fun i => s₀ (.inl i)).frames y hyB hyK).1 hy)
      exact ((hA fun i => s₀ (.inl i)).states _ _ hyB hyK).2
        ⟨i, rfl, (SLnTriangle.exists_of_mem_wallStrand hi h0).1⟩
  have h' : HasEnds W' (p ∘ Sum.inr) (d ∘ Sum.inr) := by
    refine h.of_agree hB hW'.1 Sum.inr_injective hL.notMem fun q hq hb => ?_
    have hqB := hnew q hq hb
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨i | j, hi⟩ := h.exists_eq ⟨x, (hW'.1.superset ⟨hx, hqB⟩).1, rfl⟩ hb
    · exact absurd (hi ▸ hL.leg i ▸ mem_image_of_mem Φ
        (SLnTriangle.wallPoint_mem_standardHalfBall i)) hqB
    · exact ⟨j, hi⟩
  refine ⟨W', h', hW'.1, hW'.2.1, fun {J} σ t => ?_⟩
  have key : ∀ i : Option J, (i.elim (h'.restate t) fun j => h.restate (Sum.elim (σ j) t)).frames \
      pairsOver (Φ '' standardHalfBall) = W.frames \ pairsOver (Φ '' standardHalfBall) ∧
      (i.elim (h'.restate t) fun j => h.restate (Sum.elim (σ j) t)).vertices \
        Φ '' standardHalfBall = W.vertices \ Φ '' standardHalfBall ∧
      ∀ k, (i.elim (h'.restate t) fun j => h.restate (Sum.elim (σ j) t)).states k \
        Φ '' standardHalfBall = {q | ∃ j, t j = k ∧ p (.inr j) = q} \ Φ '' standardHalfBall := by
    rintro (- | j)
    · exact ⟨hW'.1.symm, hW'.2.1.symm, fun k => rfl⟩
    · refine ⟨rfl, rfl, fun k => Set.ext fun q => ⟨?_, ?_⟩⟩
      · rintro ⟨⟨i | l, hi, rfl⟩, hq⟩
        · exact absurd (hL.leg i ▸ mem_image_of_mem Φ
            (SLnTriangle.wallPoint_mem_standardHalfBall i)) hq
        · exact ⟨⟨l, hi, rfl⟩, hq⟩
      · rintro ⟨⟨l, hi, rfl⟩, hq⟩
        exact ⟨⟨.inr l, hi, rfl⟩, hq⟩
  refine ⟨ψ, f, hL.halfDisc, hL.height, ?_, fun i j => ⟨(key i).1.trans (key j).1.symm,
    (key i).2.1.trans (key j).2.1.symm, fun k => ((key i).2.2 k).trans ((key j).2.2 k).symm⟩, ?_⟩
  · rintro (- | j)
    · refine ⟨hP.1, hP.2.1, fun k => Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨⟨l, -, rfl⟩, hq⟩
        exact absurd hq (hL.notMem l)
      · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
        exact hq.elim
    · exact hL.hasPicture h (Sum.elim (σ j) t)
  · rintro i q ⟨⟨x, hx, rfl⟩, hq⟩
    exact hL.noEndBetween x.1 ⟨⟨x, ((key i).1.subset ⟨hx, hq⟩).1, rfl⟩, hq⟩

end FurtherTheorems.SLnInjective
