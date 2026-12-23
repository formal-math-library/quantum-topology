import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Knot.Complement
import Canon.Other.Proofs.Lemmas.Knot.CirclePushOff
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryClass
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

/-!
# The complement of a framed link

The set `Canon.SpatialFramedLink.exterior` of the proofs is the complement of the curves of a framed
link, officially `Knot.Link.complement`.  It is larger than the official exterior
`FramedLink.exterior`, from which open tubes around the curves are removed as well.

## Main results

* `Published3.Links.LinkExterior.exterior_eq_complement`: agreement with the official complement.
* `Published3.Links.LinkExterior.mem_exterior_iff`: the exact relation with the official exterior of
  tubes around the curves.
* `Published3.Links.LinkExterior.exists_exterior_ne`: the two differ for a framed unknot.
-/

open Set unitInterval
open scoped Manifold

noncomputable section

namespace Published3.Links.LinkExterior

/-- **The complement of a framed link.**  It is the official complement of the link, whose
components have period `2π` instead of one. -/
theorem exterior_eq_complement (L : Canon.SpatialFramedLink) :
    L.exterior = (Knot.Link.ofPeriodOne L.toLink (Equiv.refl _)).complement := by
  rw [Knot.Link.complement, TopologicalSpace.Opens.coe_mk, Knot.Link.carrier_ofPeriodOne]
  ext x
  simp [Canon.SpatialFramedLink.exterior, Canon.Link.image]

/-- **The exterior of tubes around a framed link.**  Let the tubes of `T` have the curves of `L` as
their cores.  A point lies in the complement of the curves exactly when it lies in the exterior of
`T`, or in one of the open tubes but not on its core. -/
theorem mem_exterior_iff (L : Canon.SpatialFramedLink) (T : FramedLink (ℝ × ℝ × ℝ))
    (hT : T.coreSet = (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1, x 2)) '' L.image)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ L.exterior ↔ (x 0, x 1, x 2) ∈ T.exterior ∨
      ∃ (k : T.ι) (θ : Circle) (s u : I), (s : ℝ) ∈ Ioo 0 1 ∧ (u : ℝ) ∈ Ioo 0 1 ∧
        ¬ ((s : ℝ) = 1 / 2 ∧ (u : ℝ) = 1 / 2) ∧ T.toFun k (θ, s, u) = (x 0, x 1, x 2) := by
  have hinj : Function.Injective fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1, x 2) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    ext i
    fin_cases i
    exacts [hxy.1, hxy.2.1, hxy.2.2]
  have hx : x ∈ L.exterior ↔ (x 0, x 1, x 2) ∉ T.coreSet := by
    rw [hT, hinj.mem_set_image (a := x)]
    simp [Canon.SpatialFramedLink.exterior, Canon.Link.image]
  rw [hx]
  constructor
  · intro h
    by_cases hmem : (x 0, x 1, x 2) ∈ T.exterior
    · exact Or.inl hmem
    · rw [FramedLink.exterior, notMem_compl_iff, mem_iUnion] at hmem
      obtain ⟨k, ⟨θ, s, u⟩, ⟨hs, hu⟩, hk⟩ := hmem
      refine Or.inr ⟨k, θ, s, u, hs, hu, fun ⟨h1, h2⟩ => h ⟨k, θ, ?_⟩, hk⟩
      obtain rfl : s = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext h1
      obtain rfl : u = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext h2
      exact hk
  · rintro h ⟨k, θ, hk⟩
    rcases h with h | ⟨k', θ', s, u, -, -, hsu, hk'⟩
    · exact h (mem_iUnion.2 ⟨k, _, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, hk⟩)
    · have := T.injective (a₁ := (k', θ', s, u))
        (a₂ := (k, θ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩))
        (hk'.trans hk.symm)
      simp only [Prod.mk.injEq] at this
      exact hsu ⟨congrArg Subtype.val this.2.2.1, congrArg Subtype.val this.2.2.2⟩

/-- **The two exteriors differ.**  The tube of the positively twisted unknot `T` runs round the unit
circle, the curve of a framed link `L`, and a point lies in the complement of the circle but not in
the exterior of the tube. -/
theorem exists_exterior_ne :
    ∃ (L : Canon.SpatialFramedLink) (T : FramedLink (ℝ × ℝ × ℝ)),
      T.coreSet = (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1, x 2)) '' L.image ∧
        ∃ x ∈ L.exterior, (x 0, x 1, x 2) ∉ T.exterior := by
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun x => (x 0, x 1, x 2)
  have hcurve : ∀ i t, Canon.CircleFraming.twistedUnknot.curve i t =
      Canon.HopfPair.horizontalCircle t := fun i t =>
    congrFun (Canon.CircleFraming.curve_unlink_one i) t
  have hval : ∀ k t, FramedLink.positiveUnknot.core k (Circle.exp (2 * Real.pi * t)) =
      φ (Canon.HopfPair.horizontalCircle t) := fun k t => by
    simp [φ, FramedLink.positiveUnknot, FramedLink.core, Canon.HopfPair.horizontalCircle,
      Circle.coe_exp, Complex.exp_re, Complex.exp_im]
  have hcore : FramedLink.positiveUnknot.coreSet =
      φ '' Canon.CircleFraming.twistedUnknot.image := by
    ext y
    constructor
    · rintro ⟨k, θ, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
      obtain ⟨u, rfl⟩ : ∃ u, t = 2 * Real.pi * u := ⟨t / (2 * Real.pi), by field_simp⟩
      exact ⟨_, mem_iUnion.2 ⟨(0 : Fin 1), u, rfl⟩, (congrArg φ (hcurve _ u)).trans (hval k u).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(), Circle.exp (2 * Real.pi * t), (hval _ t).trans (congrArg φ (hcurve i t)).symm⟩
  refine ⟨Canon.CircleFraming.twistedUnknot, FramedLink.positiveUnknot, hcore,
    !₂[17 / 16, 0, 0], (mem_exterior_iff _ _ hcore _).2 (Or.inr ⟨(), 1,
      ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩, by norm_num,
      by norm_num, by norm_num, ?_⟩), fun h => h (mem_iUnion.2 ⟨(), (1,
      ⟨3 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨by norm_num,
      by norm_num⟩, ?_⟩)⟩
  all_goals
    simp [FramedLink.positiveUnknot]
    norm_num

end Published3.Links.LinkExterior
