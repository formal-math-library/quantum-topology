/-
Families of pictures over a smaller set of times.
-/
import Canon.Lemmas.Kontsevich.Link.Family

/-!
# Families of pictures over fewer times

The properties of a family of pictures of knots over a set of times
(`Kontsevich.Invariance.PictureFamily.IsMorseLikeOn`,
`Kontsevich.Invariance.PictureFamily.PresentsOn`) hold over every smaller set of times:
`Kontsevich.Invariance.PictureFamily.IsMorseLikeOn.mono`,
`Kontsevich.Invariance.PictureFamily.PresentsOn.mono`.
-/

open scoped ContDiff

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable {F : PictureFamily} {Λ Λ' : Set ℝ}

/-- A family of pictures with the properties of the pictures of a smooth family of Morse knots
over a set of times has them over every smaller set of times. -/
theorem IsMorseLikeOn.mono (h : F.IsMorseLikeOn Λ) (hsub : Λ' ⊆ Λ) : F.IsMorseLikeOn Λ' := by
  obtain ⟨f, δ, hδ, hf, hne, hne'⟩ := h.tips
  exact
    { lo_lt_hi := fun u hu => h.lo_lt_hi u (hsub hu)
      up_succ := h.up_succ
      hi_succ := fun u hu => h.hi_succ u (hsub hu)
      lo_succ := fun u hu => h.lo_succ u (hsub hu)
      smooth_lo := fun e => (h.smooth_lo e).mono hsub
      smooth_hi := fun e => (h.smooth_hi e).mono hsub
      smooth := fun e => (h.smooth e).mono fun _ hp => ⟨hsub hp.1, hp.2⟩
      pos_ne := fun u hu => h.pos_ne u (hsub hu)
      tips := ⟨f, δ, hδ,
        fun e => ⟨(hf e).1.mono (Set.prod_mono hsub subset_rfl), fun u hu => (hf e).2 u (hsub hu)⟩,
        fun u hu => hne u (hsub hu), fun u hu => hne' u (hsub hu)⟩ }

/-- A family of pictures that presents a family of knots over a set of times presents it over
every smaller set of times. -/
theorem PresentsOn.mono {G : ℝ → Knot3} (h : F.PresentsOn G Λ) (hsub : Λ' ⊆ Λ) :
    F.PresentsOn G Λ' :=
  fun u hu => h u (hsub hu)

end PictureFamily

end Invariance

end Kontsevich
