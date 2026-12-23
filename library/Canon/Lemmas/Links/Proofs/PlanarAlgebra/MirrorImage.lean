import Canon.PlanarAlgebra.Shaded.PrincipalGraph

/-!
# The mirror image of a planar algebra

The mirror image of a planar algebra has the same spaces and the same involution, and a tangle acts
as its mirror image did. The involution is a conjugate-linear isomorphism between the two, so the
mirror image of a subfactor planar algebra is one again. It is needed to compare conventions which
read the points of a box clockwise with those which read them counterclockwise.

## Main definitions and results

* `Published.Links.MirrorImage.mirror`: the mirror image of a planar algebra.
* `Published.Links.MirrorImage.isSubfactor_mirror`: it is a subfactor planar algebra if the planar
  algebra is one.
-/

namespace Published.Links.MirrorImage

open ShadedPlanar
open scoped ComplexConjugate

universe u

variable {P : Colour → Type u}

/-- The mirror image of a planar algebra: the same spaces and the same involution, a tangle acting
as its mirror image did. -/
def mirror (O : Operations P) : Operations P where
  act T x := O.act T.mirror x
  star := O.star

variable [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}

/-- The involution exchanges a planar algebra and its mirror image. -/
theorem mirror_act (h : IsPlanarStarAlgebra O) {ι : Type} {X : ι → Colour} {Y : Colour}
    (T : Picture X Y) (x : ∀ i, P (X i)) :
    (mirror O).act T x = O.star (O.act T fun i => O.star (x i)) := by
  rw [← h.act_mirror]
  exact congrArg (O.act T.mirror) (funext fun i => (h.star_star (x i)).symm)

/-- The mirror image of a planar algebra with involution is one. -/
theorem isPlanarStarAlgebra_mirror (h : IsPlanarStarAlgebra O) :
    IsPlanarStarAlgebra (mirror O) where
  multilinear T := h.multilinear T.mirror
  isotopic hT x := by rw [mirror_act h, mirror_act h, h.isotopic hT]
  act_one x := by rw [mirror_act h, h.act_one, h.star_star]
  act_relabel T e x := by
    rw [mirror_act h, mirror_act h]
    exact congrArg O.star (h.act_relabel T e fun i => O.star (x i))
  act_glue T S x := by
    rw [mirror_act h, mirror_act h, h.act_glue]
    refine congrArg (fun z => O.star (O.act T z)) (funext fun j => ?_)
    rw [mirror_act h, h.star_star]
  star_star := h.star_star
  star_add := h.star_add
  star_smul := h.star_smul
  act_mirror T x := by
    rw [mirror_act h]
    show O.star (O.act T.mirror fun i => O.star (O.star (x i))) = O.star (O.act T.mirror x)
    exact congrArg (fun z => O.star (O.act T.mirror z)) (funext fun i => h.star_star (x i))

/-- The values of diagrams without points agree. -/
theorem scalar_mirror (O : Operations P) (s : Bool) (x : P (s, 0)) :
    (mirror O).scalar s x = O.scalar s x := rfl

/-- The involution conjugates the values of diagrams without points. -/
theorem scalar_star (h : IsPlanarStarAlgebra O) (hO : ∀ s, O.empty s ≠ 0)
    (hx : ∀ (s : Bool) (x : P (s, 0)), ∃ c : ℂ, c • O.empty s = x) (s : Bool) (x : P (s, 0)) :
    O.scalar s (O.star x) = conj (O.scalar s x) := by
  have hs : ∀ c : ℂ, O.scalar s (c • O.empty s) = c := fun c => by
    have hu : ∃! a : ℂ, a • O.empty s = c • O.empty s :=
      ⟨c, rfl, fun a ha => smul_left_injective ℂ (hO s) ha⟩
    rw [Operations.scalar, dif_pos hu]
    exact smul_left_injective ℂ (hO s) hu.exists.choose_spec
  have he : O.star (O.empty s) = O.empty s := by
    refine (h.act_mirror (Picture.empty s) nofun).symm.trans ?_
    exact congrArg (O.act (Picture.empty s)) (funext nofun)
  obtain ⟨c, rfl⟩ := hx s x
  rw [h.star_smul, he, hs, hs]

variable {δ : ℝ}

/-- The trace of an element of the mirror image. -/
theorem rightTrace_mirror (h : IsSubfactor O δ) {s : Bool} {n : ℕ} (x : P (s, n)) :
    (mirror O).rightTrace x = conj (O.rightTrace (O.star x)) := by
  rw [Operations.rightTrace, scalar_mirror, mirror_act h.toIsPlanarStarAlgebra,
    scalar_star h.toIsPlanarStarAlgebra h.empty_ne_zero h.exists_smul_empty]
  rfl

/-- The left trace of an element of the mirror image. -/
theorem leftTrace_mirror (h : IsSubfactor O δ) {s : Bool} {n : ℕ} (x : P (s, n)) :
    (mirror O).leftTrace x = conj (O.leftTrace (O.star x)) := by
  rw [Operations.leftTrace, scalar_mirror, mirror_act h.toIsPlanarStarAlgebra,
    scalar_star h.toIsPlanarStarAlgebra h.empty_ne_zero h.exists_smul_empty]
  rfl

/-- The product of the mirror image. -/
theorem mul_mirror (h : IsPlanarStarAlgebra O) {s : Bool} {n : ℕ} (x y : P (s, n)) :
    (mirror O).mul x y = O.star (O.mul (O.star x) (O.star y)) := by
  rw [Operations.mul, mirror_act h]
  refine congrArg (fun z => O.star (O.act (Picture.mul s n) z)) (funext fun b => ?_)
  cases b <;> rfl

/-- The mirror image of a subfactor planar algebra is a subfactor planar algebra with the same loop
value. -/
theorem isSubfactor_mirror (h : IsSubfactor O δ) : IsSubfactor (mirror O) δ where
  toIsPlanarStarAlgebra := isPlanarStarAlgebra_mirror h.toIsPlanarStarAlgebra
  finiteDimensional := h.finiteDimensional
  empty_ne_zero := h.empty_ne_zero
  exists_smul_empty := h.exists_smul_empty
  pos_delta := h.pos_delta
  loop T T' u v p hT' hT x := by
    rw [mirror_act h.toIsPlanarStarAlgebra, mirror_act h.toIsPlanarStarAlgebra,
      h.loop T T' u v p hT' hT, h.star_smul, Complex.conj_ofReal]
  spherical s n x := by rw [leftTrace_mirror h, rightTrace_mirror h, h.spherical]
  positive n x hx := by
    have hx' : O.star x ≠ 0 := fun h0 => hx (by
      rw [← h.star_star x, h0]
      have := h.star_smul (c := (false, n)) 0 0
      rwa [zero_smul, map_zero, zero_smul] at this)
    obtain ⟨r, hr, e⟩ := h.positive n (O.star x) hx'
    refine ⟨r, hr, ?_⟩
    rw [rightTrace_mirror h, mul_mirror h.toIsPlanarStarAlgebra, h.star_star]
    show conj (O.rightTrace (O.mul (O.star (O.star x)) (O.star x))) = (r : ℂ)
    rw [e, Complex.conj_ofReal]

end Published.Links.MirrorImage
