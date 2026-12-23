import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.EndsBoundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Raises
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.RationalSphereOfCohomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Radical
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.Handles.Cut
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.SpinCut

/-!
# Monotonicity along cobordisms without rational classes

A connected bordism between rational homology spheres without rational classes of degree one and
two is cut by the indices of its handles along a level.  The level is again a rational homology
sphere: the lower piece has no classes of degree one and two, so none of degree two relative to
its boundary, and its boundary none of degree one.  So correction terms do not decrease along the
bordism once they do not along negative definite bordisms of one- and two-handles, and along
those of two- and three-handles without rational classes of degree two.  This is said for any
relation that reads correction terms, so over the integers as modulo two.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.subsingleton_outEnd_one`: the ends
  have no classes of degree one.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.raises_of_subsingleton`:
  monotonicity.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.le_of_raises`: its form without
  squares. -/

open scoped Manifold ContDiff

open Set Function Module AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance

open FurtherProofs.DInvariant

variable {δ : CorrectionTermFamily} {A B : BordismB.ClosedOrientedManifold 3}

/-- The ends of a four-dimensional bordism without rational classes of degree one and two have
no rational classes of degree one. -/
theorem subsingleton_outEnd_one (W : BordismB A B) [Nonempty B.carrier]
    [Subsingleton (singularCohomologyB ℚ W.carrier ℚ 1)]
    [Subsingleton (singularCohomologyB ℚ W.carrier ℚ 2)] :
    Subsingleton (singularCohomologyB ℚ B.carrier ℚ 1) := by
  have hb := W.isBoundary_sumElim_ends
  obtain ⟨c, hc, hci, hc0, hrev⟩ := hb.exists_collar_reverses W.contMDiff_sumElim_ends
  let Z := Manifold.bordismOfCollar hc hci hc0 hb.2.2.1 hrev
  have h : Injective (relativeCohomology.forget ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2) :=
    (isRelativeRestrictionBijective_of_surjective Z fun a =>
      ⟨0, Subsingleton.elim (α := singularCohomologyB ℚ W.carrier ℚ 2) _ a⟩).1
  have := relativeCohomology.subsingleton_of_forget_injective ℚ ℚ (n := 1) h
  have : Subsingleton (singularCohomologyB ℚ (A.carrier ⊕ B.carrier) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1
      W.boundaryHomeomorph.symm.toHomotopyEquiv).toEquiv.subsingleton
  obtain ⟨b⟩ := ‹Nonempty B.carrier›
  let r : C(A.carrier ⊕ B.carrier, B.carrier) :=
    ⟨Sum.elim (fun _ => b) id, continuous_const.sumElim continuous_id⟩
  refine subsingleton_of_forall_eq 0 fun u => ?_
  rw [← LinearMap.id_apply (R := ℚ) u, ← singularCohomologyB.map_id,
    show ContinuousMap.id B.carrier = r.comp ⟨Sum.inr, continuous_inr⟩ from rfl,
    singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 r u) 0, map_zero]

/-- **Monotonicity.**  If negative definite bordisms of one- and two-handles between rational
homology spheres, and bordisms of two- and three-handles with vanishing second Betti number,
raise correction terms, so does every connected bordism between rational homology spheres with
vanishing second Betti number and no rational classes of degree one. -/
theorem raises_of_subsingleton
    (honeTwo : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasHandlesIn W {1, 2} → Raises δ W)
    (htwoThree : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0 →
      HasHandlesIn W {2, 3} → Raises δ W)
    (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        ∃ d, δ M t d)
    {M N : BordismB.ClosedOrientedManifold 3} (W : BordismB M N) [ConnectedSpace W.carrier]
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    [Subsingleton (singularCohomologyB ℚ W.carrier ℚ 1)]
    (hb : finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0) :
    Raises δ W := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace N.carrier := hN.2.2.2.2.1
  obtain ⟨N₀, W₁, W₂, k₁, k₂, hG, hN₀, hI₁, hI₂, -, hH₁, hk⟩ :=
    exists_handle_cut W (hM.subsingleton_singularCohomologyB_two M.orientation) inferInstance
      (P := ∅) finite_empty
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) W.carrier
  have := hn.finite_singularCohomologyB_rat 2
  have : Subsingleton (singularCohomologyB ℚ W.carrier ℚ 2) := finrank_zero_iff.1
    ((finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) W.carrier 1).symm.trans hb)
  have : Subsingleton (singularCohomologyB ℚ W₁.carrier ℚ 2) := hk.2.subsingleton
  have := subsingleton_outEnd_one W₁
  have hN₀' : Manifold3.IsRationalHomologySphere (𝓡 3) N₀.carrier :=
    Manifold3.isRationalHomologySphere_of_subsingleton_singularCohomologyB_one
  have hcut := hasSpinCuts_of_isGluing hG hM hN₀' hN
  obtain ⟨hb₁, hb₂⟩ := Nat.add_eq_zero_iff.1 (hcut.1.symm.trans hb)
  exact (honeTwo M N₀ W₁ hM hN₀' (isNegativeDefinite_of_finrank_eq_zero W₁ hM hN₀' hb₁) hI₁).trans
    (htwoThree N₀ N W₂ hN₀' hN hb₂ hI₂) hcut fun t => hdef N₀ t hN₀'

/-- Monotonicity in the form read from a structure: correction terms do not decrease. -/
theorem le_of_raises {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
    (hW : Raises δ W) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hb : finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0)
    {s : SpinCStructure W.orientation} {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {t' : Manifold.VectorFieldClass (𝓡 3) N.carrier}
    (hin : RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t)
    (hout : RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t') {d d' : ℚ}
    (hd : δ M t d)
    (hd' : δ N t' d') : d ≤ d' := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace W.orientation
  obtain ⟨q, hq, -⟩ := existsUnique_isChernSquare
    (isRelativeRestrictionBijective_bordism W hM hN) hz s
  have h := hW s t t' hin hout d d' q hd hd' hq
  rw [hq.eq_zero_of_finrank_eq_zero hM hN hb, hb, Nat.cast_zero] at h
  linarith

end FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance
