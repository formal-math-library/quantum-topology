/-
Families of link pictures made of families of pictures of knots.
-/
import Canon.Lemmas.Kontsevich.Link.Family
import Canon.Lemmas.Kontsevich.Link.PresentsMorseLike

/-!
# Families of link pictures made of families of pictures of knots

Families of pictures of knots, one for each component, are put together to a family of link
pictures, `LinkPictureFamily.ofBlocks`: at each time it is the link picture
`LinkPicture.ofBlocks` of the pictures of the knots at that time.  If the families present the
components of a family of links, the family of link pictures presents the family of links, and
it has the properties of the families of pictures of Morse links as soon as the families of the
components have them: the properties that concern one component are those of its block, and
edges and critical points of different components do not meet because different components of
a link have no common point.

## Main definitions

* `Kontsevich.LinkInvariance.LinkPictureFamily.ofBlocks`: the family of link pictures made of
  given families of pictures of knots, numbered block after block.

## Main statements

* `LinkPictureFamily.ofBlocks_presentsOn`: the family of the blocks presents a family of links
  whose components the blocks present.
* `LinkPictureFamily.ofBlocks_isMorseLikeOn`: it has the properties of the families of pictures
  of Morse links.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPictureFamily

/-- The family of link pictures made of the families `P i` of pictures of knots: its edges are
the edges of `P 0` in their order, followed by those of `P 1`, and so on; an edge has the
component, the direction, the intervals of heights and the positions that it has in its
family.  At each time `u` it is the link picture `LinkPicture.ofBlocks fun i => (P i).pic u`. -/
def ofBlocks (P : Fin k → PictureFamily) : LinkPictureFamily k where
  c := ∑ i, (P i).c
  up e := (P (finSigmaFinEquiv.symm e).1).up (finSigmaFinEquiv.symm e).2
  lo e := (P (finSigmaFinEquiv.symm e).1).lo (finSigmaFinEquiv.symm e).2
  hi e := (P (finSigmaFinEquiv.symm e).1).hi (finSigmaFinEquiv.symm e).2
  pos e := (P (finSigmaFinEquiv.symm e).1).pos (finSigmaFinEquiv.symm e).2
  comp e := (finSigmaFinEquiv.symm e).1
  order i := (List.finRange (P i).c).map fun e => finSigmaFinEquiv ⟨i, e⟩

/-- The family of link pictures made of families of pictures that present the components of a
family of links presents the family of links. -/
theorem ofBlocks_presentsOn {F : ℝ → Link3 k} {Λ : Set ℝ} (P : Fin k → PictureFamily)
    (hP : ∀ i, (P i).PresentsOn (fun u => (F u).component i) Λ) :
    (ofBlocks P).PresentsOn F Λ := fun u hu =>
  ⟨fun i => (P i).pic u, finSigmaFinEquiv, LinkPicture.ofBlocks_isAssembly fun i => (P i).pic u,
    fun i => hP i u hu⟩

/-- **The family of link pictures of a family of Morse links.**  The family of link pictures
made of families of pictures of Morse knots that present the components of a family of links
has the properties of the families of pictures of Morse links. -/
theorem ofBlocks_isMorseLikeOn {F : ℝ → Link3 k} {Λ : Set ℝ} (P : Fin k → PictureFamily)
    (hM : ∀ i, (P i).IsMorseLikeOn Λ)
    (hP : ∀ i, (P i).PresentsOn (fun u => (F u).component i) Λ) :
    (ofBlocks P).IsMorseLikeOn Λ := by
  set Q : LinkPictureFamily k := ofBlocks P
  let φ : (Σ i, Fin (P i).c) ≃ Fin Q.c := finSigmaFinEquiv
  have hA : ∀ u, (Q.pic u).IsAssembly (fun i => (P i).pic u) φ := fun u =>
    LinkPicture.ofBlocks_isAssembly fun i => (P i).pic u
  -- the data of an edge are those of its block
  have hup : ∀ x : Σ i, Fin (P i).c, Q.up (φ x) = (P x.1).up x.2 := fun x => (hA 0).up x
  have hlo : ∀ (x : Σ i, Fin (P i).c) (u : ℝ), Q.lo (φ x) u = (P x.1).lo x.2 u := fun x u =>
    (hA u).lo x
  have hhi : ∀ (x : Σ i, Fin (P i).c) (u : ℝ), Q.hi (φ x) u = (P x.1).hi x.2 u := fun x u =>
    (hA u).hi x
  have hpos : ∀ (x : Σ i, Fin (P i).c) (u : ℝ), Q.pos (φ x) u = (P x.1).pos x.2 u := fun x u =>
    (hA u).pos x
  have hsucc : ∀ x : Σ i, Fin (P i).c, Q.succ (φ x) = φ ⟨x.1, finRotate (P x.1).c x.2⟩ :=
    fun x => (hA 0).succ_apply x
  have halive : ∀ (x : Σ i, Fin (P i).c) (u t : ℝ),
      (Q.pic u).Alive (φ x) t ↔ ((P x.1).pic u).Alive x.2 t := fun x u t => (hA u).alive_iff x t
  have hlevel : ∀ (x : Σ i, Fin (P i).c) (u : ℝ),
      (Q.pic u).tipLevel (φ x) = ((P x.1).pic u).tipLevel x.2 := fun x u =>
    (hA u).tipLevel_apply x
  have hheight : ∀ (x : Σ i, Fin (P i).c) (u v : ℝ),
      (Q.pic u).tipHeight (φ x) v = ((P x.1).pic u).tipHeight x.2 v := fun x u v =>
    (hA u).tipHeight_apply x v
  -- the parameters of the arcs of the edges
  choose s hs using fun (i : Fin k) (u : Λ) => Picture.presents_iff.1 (hP i u u.2)
  choose f δ hδ hf hsep1 hsep2 using fun i => (hM i).tips
  -- one size for the charts of all components
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ i, δ₀ ≤ δ i := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ,
        (Finset.lt_inf'_iff _).2 fun i _ => hδ i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  -- an edge passes, at each of its heights, through a point of its component
  have hedge : ∀ (u : ℝ), u ∈ Λ → ∀ (x : Σ i, Fin (P i).c) (t : ℝ), (Q.pic u).Alive (φ x) t →
      ∃ y, ((F u).component x.1).height 0 y = t ∧
        integral.planar ((F u).component x.1) 0 y = Q.pos (φ x) u t := by
    intro u hu x t ht
    obtain ⟨y, hy, rfl⟩ := (hs x.1 ⟨u, hu⟩).exists_mem_Ioo_height_eq ((halive x u t).1 ht)
    exact ⟨y, rfl, by rw [hpos x u]; exact ((hs x.1 ⟨u, hu⟩).pos x.2 y hy).symm⟩
  -- the centre of the chart at a critical point is a point of its component on the level
  have hslice : ∀ u : ℝ, ContDiff ℝ ∞ fun t : ℝ => (u, t) := fun u =>
    contDiff_const.prodMk contDiff_id
  have htip : ∀ (u : ℝ), u ∈ Λ → ∀ x : Σ i, Fin (P i).c,
      ∃ y, ((F u).component x.1).height 0 y = (Q.pic u).tipLevel (φ x) ∧
        integral.planar ((F u).component x.1) 0 y = f x.1 x.2 u 0 := by
    intro u hu x
    have hc : Continuous (f x.1 x.2 u) :=
      (contDiffOn_univ.1 ((hf x.1 x.2).1.comp (hslice u).contDiffOn
        fun t _ => ⟨hu, mem_univ t⟩)).continuous
    exact ⟨s x.1 ⟨u, hu⟩ x.2.succ,
      ((hlevel x u).trans ((hs x.1 ⟨u, hu⟩).tipLevel_eq x.2)).symm,
      ((hs x.1 ⟨u, hu⟩).chart_zero_eq (hδ x.1) hc
        fun v hv => (((hf x.1 x.2).2 u hu).2.2 v hv).1).symm⟩
  -- the charts of the family of link pictures
  obtain ⟨G, hG⟩ : ∃ G : Fin Q.c → ℝ → ℝ → ℂ, ∀ x : Σ i, Fin (P i).c, G (φ x) = f x.1 x.2 :=
    ⟨fun e => f (φ.symm e).1 (φ.symm e).2, fun x => by
      change f (φ.symm (φ x)).1 (φ.symm (φ x)).2 = f x.1 x.2
      rw [Equiv.symm_apply_apply]⟩
  refine
    { nodup_order := (hA 0).nodup_order
      mem_order := (hA 0).mem_order
      lo_lt_hi := fun u hu e => ?_
      up_succ := fun e => ?_
      hi_succ := fun u hu e he => ?_
      lo_succ := fun u hu e he => ?_
      smooth_lo := fun e => ?_
      smooth_hi := fun e => ?_
      smooth := fun e => ?_
      pos_ne := fun u hu e g t heg he hg => ?_
      tips := ⟨G, δ₀, hδ₀, fun e => ?_, fun u hu e g hge hgs hg => ?_,
        fun u hu e e' hee' hlev => ?_⟩ }
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hlo, hhi]
    exact (hM x.1).lo_lt_hi u hu x.2
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hsucc, hup, hup]
    exact (hM x.1).up_succ x.2
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hup] at he
    rw [hsucc, hhi, hhi]
    exact (hM x.1).hi_succ u hu x.2 he
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hup] at he
    rw [hsucc, hlo, hlo]
    exact (hM x.1).lo_succ u hu x.2 he
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [show Q.lo (φ x) = (P x.1).lo x.2 from funext (hlo x)]
    exact (hM x.1).smooth_lo x.2
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [show Q.hi (φ x) = (P x.1).hi x.2 from funext (hhi x)]
    exact (hM x.1).smooth_hi x.2
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [show Q.lo (φ x) = (P x.1).lo x.2 from funext (hlo x),
      show Q.hi (φ x) = (P x.1).hi x.2 from funext (hhi x),
      show Q.pos (φ x) = (P x.1).pos x.2 from funext (hpos x)]
    exact (hM x.1).smooth x.2
  · obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective e
    obtain ⟨⟨j, b⟩, rfl⟩ := φ.surjective g
    by_cases hij : i = j
    · subst hij
      rw [hpos, hpos]
      exact (hM i).pos_ne u hu a b t (fun hab => heg (by rw [hab]))
        ((halive _ u t).1 he) ((halive _ u t).1 hg)
    · intro hpos'
      obtain ⟨y, hy, hyp⟩ := hedge u hu ⟨i, a⟩ t he
      obtain ⟨z, hz, hzp⟩ := hedge u hu ⟨j, b⟩ t hg
      exact hij (eq_of_planar_eq_of_height_eq (hyp.trans (hpos'.trans hzp.symm))
        (hy.trans hz.symm))
  · obtain ⟨x, rfl⟩ := φ.surjective e
    rw [hG]
    refine ⟨(hf x.1 x.2).1, fun u hu => ⟨((hf x.1 x.2).2 u hu).1, ?_, fun v hv => ?_⟩⟩
    · rw [hlo, hhi]
      exact lt_of_le_of_lt (pow_le_pow_left₀ hδ₀.le (hδ₀le x.1) 2) ((hf x.1 x.2).2 u hu).2.1
    · have hv' : v ∈ Ioo (0 : ℝ) (δ x.1) := ⟨hv.1, lt_of_lt_of_le hv.2 (hδ₀le x.1)⟩
      rw [hsucc, hheight, hpos, hpos]
      exact ((hf x.1 x.2).2 u hu).2.2 v hv'
  · obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective e
    obtain ⟨⟨j, b⟩, rfl⟩ := φ.surjective g
    rw [hG]
    by_cases hij : i = j
    · subst hij
      rw [hsucc] at hgs
      rw [hlevel, hpos]
      rw [hlevel, halive] at hg
      exact hsep1 i u hu a b (fun hba => hge (by rw [hba])) (fun hba => hgs (by rw [hba])) hg
    · intro hpos'
      obtain ⟨y, hy, hyp⟩ := htip u hu ⟨i, a⟩
      obtain ⟨z, hz, hzp⟩ := hedge u hu ⟨j, b⟩ _ hg
      exact hij (eq_of_planar_eq_of_height_eq (hyp.trans (hpos'.symm.trans hzp.symm))
        (hy.trans hz.symm))
  · obtain ⟨⟨i, a⟩, rfl⟩ := φ.surjective e
    obtain ⟨⟨j, b⟩, rfl⟩ := φ.surjective e'
    rw [hG, hG]
    by_cases hij : i = j
    · subst hij
      rw [hlevel, hlevel] at hlev
      exact hsep2 i u hu a b (fun hab => hee' (by rw [hab])) hlev
    · intro hpos'
      obtain ⟨y, hy, hyp⟩ := htip u hu ⟨i, a⟩
      obtain ⟨z, hz, hzp⟩ := htip u hu ⟨j, b⟩
      exact hij (eq_of_planar_eq_of_height_eq (hyp.trans (hpos'.trans hzp.symm))
        (hy.trans (hlev.trans hz.symm)))

end LinkPictureFamily

end LinkInvariance

end Kontsevich

end
