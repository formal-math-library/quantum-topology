/-
The splitting of the 3-sphere along the Clifford torus.
-/
import Canon.Lemmas.Links3.Manifold3.GreatCircleCoordinates
import Canon.Published3.Manifold3.TorusSplitting

/-!
# The splitting of the 3-sphere along the Clifford torus

The Clifford torus splits the 3-sphere into two solid tori.  With open ends these are the
complements of two great circles, which the exchange of the complex coordinates maps to each other.

## Main definition

* `Published3.CliffordSplitting.splitting`: this splitting.
-/

noncomputable section

namespace Published3.CliffordSplitting

open Set Knot.SphereTube Kirby
open scoped Manifold ContDiff

/-- **The Clifford torus** splits the 3-sphere into two open solid tori, the complements of two
great circles. -/
def splitting : threeSphere.TorusSplitting Unit fun _ : Bool => greatCircleComplement where
  side := (Equiv.sumEmpty _ _).trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)
  gluing _ := Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞
  incl := incl
  isLocalDiffeomorph_incl b := by
    have h := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) greatCircle.complement
    cases b
    · exact h
    · exact fun z => (h z).comp (𝓡 3) S3 (swapDiffeomorph.isLocalDiffeomorph _)
  preserves_incl b := by
    have h := (Manifold.sphereOrientation 3).restrictOpens_preserves greatCircle.complement
    cases b
    · exact h
    · exact fun z => (preserves_swapDiffeomorph _).comp (h z)
        (swapDiffeomorph.mdifferentiable (by simp) _)
        ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) greatCircle.complement
          z).mdifferentiableAt (by simp))
  surjective_incl := incl_surjective
  incl_end k := k.elim
  incl_eq_incl_iff x y := by
    constructor
    · obtain ⟨b, z⟩ := x
      obtain ⟨c, w⟩ := y
      intro h
      have key (z w : greatCircleComplement.carrier) (h : z.1 = swapDiffeomorph w.1) : ∃ q t,
          z = greatCircleComplement.torusEnd () (q, t) ∧
            w = greatCircleComplement.torusEnd () (q.swap, -t) := by
        have h1 : zCoord z.1 ≠ 0 := by
          rw [h, zCoord_swap]
          exact (mem_complement_iff _).1 w.2
        obtain ⟨⟨q, t⟩, h2⟩ := exists_puncture h1 ((mem_complement_iff _).1 z.2)
        refine ⟨q, t, Subtype.ext h2.symm, Subtype.ext ?_⟩
        refine swapDiffeomorph.injective (h.symm.trans ?_)
        exact h2.symm.trans (swap_puncture q t).symm
      cases b <;> cases c
      · exact .inl (congrArg _ (Subtype.ext h))
      · obtain ⟨q, t, rfl, rfl⟩ := key z w h
        exact .inr ⟨(), q, t, rfl⟩
      · obtain ⟨q, t, rfl, rfl⟩ := key w z h.symm
        exact .inr ⟨(), q, t, Sym2.eq_swap⟩
      · exact .inl (congrArg _ (Subtype.ext (swapDiffeomorph.injective h)))
    · rintro (rfl | ⟨s, q, t, h⟩)
      · rfl
      · have h1 : incl ⟨false, greatCircleComplement.torusEnd () (q, t)⟩ =
            incl ⟨true, greatCircleComplement.torusEnd () (q.swap, -t)⟩ := (swap_puncture q t).symm
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact h1.symm

end Published3.CliffordSplitting
