import Canon.Lemmas.FurtherNotions.FredholmK.FrameMatrix
import Canon.Lemmas.FurtherNotions.FredholmK.Join
import Canon.Lemmas.FurtherNotions.FredholmK.ToKaroubi

/-!
# From Karoubi's group to Fredholm families

Over a compact Hausdorff space the homomorphism from Karoubi's group to the group of Fredholm
families is inverse to the one that sends a family to the class of its second gradation.

## Main definitions

* `FurtherNotions.FredholmK.ofKaroubi`: the homomorphism.

## Main results

* `FurtherNotions.FredholmK.ofKaroubi_toKaroubi`: the composite is the identity.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

variable {τ : EquivariantTwist} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {M : TwistFrame τ n} {s a : τ.space → Matrix n n ℂ}

/-- Renamed fields have the same class. -/
lemma signClass_reindex (hs : M.IsSign s) (ha : M.IsSign a) (r : n ≃ m) :
    signClass (hs.reindex r).bandSign (ha.reindex r).bandSign =
      signClass hs.bandSign ha.bandSign := by
  obtain ⟨R, hl, hr, hc, h⟩ := exists_renaming r
  have hR : (M.reindex r).fullBand.Intertwines M.fullBand fun _ => R :=
    TwistFrame.intertwines_fullBand continuous_const fun e x => by rw [hc]; exact (h _).symm
  have h' (A : Matrix n n ℂ) (v : m → ℂ) :
      R *ᵥ (A.submatrix r.symm r.symm *ᵥ v) = A *ᵥ (R *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, h]
  exact KaroubiK.mk_iso ⟨_, BandFrame.isIsoMap_isoMap hR hR.adjoint (fun _ => hl) fun _ => hr,
    fun x v => Subtype.ext (h' _ v.1), fun x v => Subtype.ext (h' _ v.1)⟩

namespace FredholmK

variable [CompactSpace τ.space] [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)]

/-- **The class of a Fredholm family of a triple.** -/
def ofKaroubi : KaroubiK τ →+ FredholmK τ := isFrameInvariant_framePairClass.hom

lemma ofKaroubi_signClass (hs : M.IsSign s) (ha : M.IsSign a) :
    ofKaroubi (signClass hs.bandSign ha.bandSign) = frameClass hs ha := by
  rw [← signClass_reindex hs ha (Fintype.equivFin n),
    ← frameClass_reindex hs ha (Fintype.equivFin n)]
  exact isFrameInvariant_framePairClass.hom_triple
    ⟨_, M.reindex (Fintype.equivFin n), _, _, hs.reindex _, ha.reindex _⟩

/-- **A family is recovered from its class in Karoubi's group.** -/
theorem ofKaroubi_toKaroubi [τ.kernel.FiniteIndex] (b : FredholmK τ) :
    ofKaroubi (toKaroubi b) = b := by
  classical
  refine DFunLike.congr_fun (hom_ext (f := ofKaroubi.comp toKaroubi) (g := .id _) fun P => ?_) b
  let η := P.operator.second
  have hk := P.operator.isCompactOperator_diff_second
  obtain ⟨r, f, hf, hη⟩ := P.bundle.exists_isCaptured (F := fun _ => η)
    (η.toFun.continuous.comp continuous_snd) fun _ => hk
  have h := P.bundle.isBandMap_inducedVectors hf
  show ofKaroubi (toKaroubi (mk P)) = mk P
  rw [toKaroubi_mk, η.bandClass_eq hk h (hη 0)]
  refine (ofKaroubi_signClass (TwistFrame.isSign_of_fullBand h.sign) (TwistFrame.isSign_of_fullBand
    (h.isGapped_compress η (hη 0)).isSign_flatField)).trans ?_
  exact (η.cls_eq_frameClass h (hη 0) hk).symm.trans P.operator.cls_turned

end FredholmK

end FurtherNotions

end
