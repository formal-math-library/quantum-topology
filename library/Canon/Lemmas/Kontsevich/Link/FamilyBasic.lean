/-
Constant families of link pictures and the members of a family of pictures of Morse links.
-/
import Canon.Lemmas.Kontsevich.Link.Family

/-!
# Constant families and members of families of link pictures

The picture of a Morse link, taken at all times, is a family of pictures of Morse links; and
each member of such a family is the picture of a Morse link.

## Main results

* `Kontsevich.LinkInvariance.LinkPicture.IsMorseLike.const`: the constant family.
* `Kontsevich.LinkInvariance.LinkPictureFamily.IsMorseLikeOn.pic`: the member at a time.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- The constant family of the picture of a Morse link is a family of pictures of Morse links,
over all times: the charts at the critical points do not depend on the time. -/
theorem LinkPicture.IsMorseLike.const {M : LinkPicture k} (h : M.IsMorseLike) :
    M.const.IsMorseLikeOn univ := by
  obtain ⟨f, δ, hδ, hf, hsep1, hsep2⟩ := h.tips
  exact
    { nodup_order := h.nodup_order
      mem_order := h.mem_order
      lo_lt_hi := fun _ _ e => h.lo_lt_hi e
      up_succ := h.up_succ
      hi_succ := fun _ _ => h.hi_succ
      lo_succ := fun _ _ => h.lo_succ
      smooth_lo := fun _ => contDiffOn_const
      smooth_hi := fun _ => contDiffOn_const
      smooth := fun e => (h.smooth e).comp contDiff_snd.contDiffOn fun p hp => ⟨hp.2.1, hp.2.2⟩
      pos_ne := fun _ _ => h.pos_ne
      tips := ⟨fun e _ => f e, δ, hδ,
        fun e => ⟨((hf e).1.comp contDiff_snd).contDiffOn,
          fun _ _ => ⟨(hf e).2.1, (hf e).2.2.1, (hf e).2.2.2⟩⟩,
        fun _ _ => hsep1, fun _ _ => hsep2⟩ }

/-- The member at a time `u` of `Λ` of a family of pictures of Morse links over the set `Λ` of
times is the picture of a Morse link: its charts are the charts of the family at the time
`u`. -/
theorem LinkPictureFamily.IsMorseLikeOn.pic {F : LinkPictureFamily k} {Λ : Set ℝ}
    (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) : (F.pic u).IsMorseLike := by
  obtain ⟨f, δ, hδ, hf, hsep1, hsep2⟩ := h.tips
  have hslice : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  exact
    { nodup_order := h.nodup_order
      mem_order := h.mem_order
      lo_lt_hi := h.lo_lt_hi u hu
      up_succ := h.up_succ
      hi_succ := h.hi_succ u hu
      lo_succ := h.lo_succ u hu
      smooth := fun e => (h.smooth e).comp hslice.contDiffOn fun t ht => ⟨hu, ht.1, ht.2⟩
      pos_ne := h.pos_ne u hu
      tips := ⟨fun e => f e u, δ, hδ,
        fun e => ⟨contDiffOn_univ.1 ((hf e).1.comp hslice.contDiffOn fun t _ => ⟨hu, mem_univ t⟩),
          ((hf e).2 u hu).1, ((hf e).2 u hu).2.1, ((hf e).2 u hu).2.2⟩,
        hsep1 u hu, hsep2 u hu⟩ }

end LinkInvariance

end Kontsevich

end
