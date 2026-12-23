/-
The link exteriors of the proofs about torsion are the official exteriors with open collars.
-/
import Canon.Knot.Quandle
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingRecord
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings

/-!
# Exteriors of links as manifolds with torus ends

The proofs about the torsion side take the exterior of a link with a tube as the complement of the
link, a manifold with torus ends.  The part outside the open halves of the ends is the official
exterior: `Knot.Tube.exterior`, which for each component removes the same open solid torus as
`Knot.neighbourhoodExterior`.  The ends are collars of the boundary tori.

## Main results

* `Published2.Links.SeibergWitten.exterior_eq_iInter`: the two official exteriors.
* `Published2.Links.SeibergWitten.image_compl_torusEnd`: the exterior of a link with a tube.
* `Published2.Links.SeibergWitten.image_torusEnd_zero`: its boundary tori.
* `Published2.Links.SeibergWitten.braidClosure_exterior`,
  `Published2.Links.SeibergWitten.tubedLink_piece`: the two exteriors of the proofs.
-/

open Set Metric Knot SeibergWitten.TorsionSide
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SeibergWitten

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The exterior of a link with a tube is the intersection of the exteriors that the tubes of the
components leave, each tube being read as a map of `S¹ × ℂ`. -/
theorem exterior_eq_iInter (T : Tube L) :
    T.exterior = ⋂ i, neighbourhoodExterior fun p : Circle × ℂ => T i (Complex.arg p.1, p.2) := by
  have h : ∀ i, T i '' (univ ×ˢ ball (0 : ℂ) 1) =
      (fun p : Circle × ℂ => T i (Complex.arg p.1, p.2)) '' {p | ‖p.2‖ < 1} := by
    intro i
    ext x
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(Circle.exp t, w), mem_ball_zero_iff.1 hw, ?_⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      exact T.apply_eq_iff.2 ⟨rfl, rfl, m, by linarith⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(Complex.arg z, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩
  rw [Tube.exterior, Tube.openTube, compl_iUnion]
  exact iInter_congr fun i => congrArg compl (h i)

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]

/-- **The exterior of a link with a tube.**  The complement of the link as a manifold with torus
ends, in the sense of the proofs, is outside the open halves of its ends the official exterior. -/
theorem image_compl_torusEnd (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    Subtype.val '' (⋃ i, (linkPiece T o).torusEnd i '' {p | 0 < p.2})ᶜ = T.exterior := by
  have h : ∀ i, punctMap T i '' {p | 0 < p.2} = T i '' {p | p.2 ≠ 0 ∧ 0 < -Real.log ‖p.2‖} :=
    fun i => image_punctMap T i fun s => 0 < s
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ hmem
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hx⟩ := mem_iUnion.1 hmem
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact (Link.mem_complement L _).1 y.2 i t ((T.core i t).symm.trans hx)
    obtain ⟨p, hp, hp'⟩ : (y : M) ∈ punctMap T i '' {p | 0 < p.2} := h i ▸ ⟨(t, w), ⟨hw0,
      neg_pos.2 (Real.log_neg (norm_pos_iff.2 hw0) (mem_ball_zero_iff.1 hw))⟩, hx⟩
    exact hy (mem_iUnion.2 ⟨i, p, hp, Subtype.ext hp'⟩)
  · intro hx
    refine ⟨⟨x, exterior_subset_compl_carrier T hx⟩, fun hmem => ?_, rfl⟩
    obtain ⟨i, p, hp, hp'⟩ : ∃ i : Fin n, (⟨x, _⟩ : L.complement) ∈ punctEnd T i '' {p | 0 < p.2} :=
      mem_iUnion.1 hmem
    have hx' : x = punctMap T i p := (congrArg Subtype.val hp').symm
    rw [hx', punctMap, T.apply_mem_exterior_iff, norm_exp_smul] at hx
    exact hx.not_gt (Real.exp_lt_one_iff.2 (neg_neg_of_pos hp))

/-- The tori at the parameter zero of the ends are the official boundary tori of the exterior. -/
theorem image_torusEnd_zero (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) (i : Fin n) :
    Subtype.val '' ((linkPiece T o).torusEnd i '' {p | p.2 = 0}) = T.boundaryTorus i := by
  refine (image_comp _ (punctEnd T i) _).symm.trans
    ((image_punctMap T i fun s => s = 0).trans (congrArg (T i '' ·) (Set.ext fun p => ?_)))
  simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_sphere_zero_iff_norm, neg_eq_zero]
  constructor
  · rintro ⟨h0, h⟩
    exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 h0) h
  · intro h
    exact ⟨norm_ne_zero_iff.1 (h.symm ▸ one_ne_zero), by rw [h, Real.log_one]⟩

/-- The exterior of a closed braid with a tube in the sense of the proofs, a manifold with torus
ends, is outside the open halves of its ends the official exterior of the closure. -/
theorem braidClosure_exterior (d : Σ x, BraidClosure x) :
    Subtype.val '' (⋃ i, (BraidClosure.exterior d).torusEnd i '' {p | 0 < p.2})ᶜ =
      d.2.tube.exterior :=
  image_compl_torusEnd _ _

/-- The piece of a link of the 3-sphere with a tube, in the sense of the proofs, is a manifold with
torus ends which outside the open halves of its ends is the official exterior of the link. -/
theorem tubedLink_piece (d : TubedLink) :
    Subtype.val '' (⋃ i, d.piece.1.torusEnd i '' {p | 0 < p.2})ᶜ = d.tube.exterior :=
  image_compl_torusEnd _ _

end Published2.Links.SeibergWitten
