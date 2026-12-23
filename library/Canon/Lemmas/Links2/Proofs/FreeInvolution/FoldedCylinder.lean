/-
Folded cylinders and twisted interval bundles of free involutions.
-/
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Links2.Proofs.Bordism.UnorientedComp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Fold
import Canon.Published2.FreeInvolution.NullBordism

/-!
# Folded cylinders and twisted interval bundles

A free involution `ν` of a closed manifold `X` gives two manifolds with boundary `X`: the folded
cylinder of the proofs, which is `X × [0, 1]` with `(x, s)` and `(ν x, 1 - s)` identified, and the
official twisted interval bundle, which is `[0, 1] × X` with `(t, x)` and `(1 - t, ν x)` identified.
They are the same manifold, and the same bordism from the empty manifold to `X`.

## Main definitions

* `Published2.Links.FreeInvolution.officialEquiv`: the free involutions of the proofs are the
  official ones.
* `Published2.Links.FreeInvolution.spaceDiffeomorph`: the diffeomorphism of the twisted interval
  bundle onto the folded cylinder.

## Main results

* `Published2.Links.FreeInvolution.spaceDiffeomorph_mk`: on classes the diffeomorphism exchanges the
  factors of the cylinder.
* `Published2.Links.FreeInvolution.official_foldBordism_equiv`: the two bordisms are equivalent.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function BordismB
open Canon.Manifold (intervalFlip)
open Published2.FreeInvolution (IntervalBundle nullBordism)
open Published2.Links.UnorientedBordism
open Unoriented.BordismB.ClosedManifold (ofOther)

namespace Published2.Links.FreeInvolution

variable {m : ℕ} {X : Canon.ClosedManifold m}

/-! ### The involutions -/

/-- The free involutions of a closed manifold in the proofs, which are diffeomorphisms, are the
official ones, which are smooth maps. -/
@[simps apply_toFun]
def officialEquiv : X.FreeInvolution ≃ Published2.FreeInvolution (ofOther X) where
  toFun ν := ⟨ν.toDiffeomorph, ν.toDiffeomorph.contMDiff, ν.apply_apply, ν.apply_ne⟩
  invFun ν := ⟨⟨ν.involutive.toPerm, ν.contMDiff, ν.contMDiff⟩, ν.involutive, ν.ne_self⟩
  left_inv _ := (Canon.ClosedManifold.FreeInvolution.mk.injEq ..).mpr
    (DFunLike.ext _ _ fun _ => rfl)
  right_inv _ := rfl

variable (ν : X.FreeInvolution)

/-! ### The spaces -/

section Space

variable (k : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1)
  (hk : ∀ t, k (unitInterval.symm t) = unitInterval.symm (k t))

/-- The map of the twisted interval bundle to the folded cylinder, `[t, x] ↦ [x, k t]`, for a
diffeomorphism `k` of the segment which commutes with its reversal. -/
def toSpace : (officialEquiv ν).IntervalBundle → ν.Space :=
  Quot.lift (fun p => ν.fold (p.2, k p.1)) fun p _ h => h ▸ ν.fold_eq_fold_iff.2
    (.inr (Prod.ext rfl (hk p.1)))

/-- The map is a bijection. -/
theorem bijective_toSpace : Bijective (toSpace ν k hk) := by
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h
    refine (IntervalBundle.mk_eq_mk_iff _).2
      ((ν.fold_eq_fold_iff.1 h).imp (fun e => ?_) fun e => ?_)
    · exact Prod.ext (k.injective (congrArg Prod.snd e)) (congrArg Prod.fst e)
    · exact Prod.ext (k.injective ((congrArg Prod.snd e).trans (hk p.1).symm)) (congrArg Prod.fst e)
  · intro y
    obtain ⟨⟨x, s⟩, rfl⟩ := ν.surjective_fold y
    exact ⟨IntervalBundle.mk _ (k.symm s, x),
      congrArg (fun s => ν.fold (x, s)) (k.apply_symm_apply s)⟩

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_toSpace :
    IsLocalDiffeomorph (𝓡∂ (m + 1)) (Canon.collarModel m) ∞ (toSpace ν k hk) := by
  rintro ⟨p⟩
  let D := Manifold.ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × X.carrier) ∞
  let e := (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) X.carrier ∞).trans
    ((Diffeomorph.refl (𝓡 m) X.carrier ∞).prodCongr k)
  exact Manifold.isLocalDiffeomorphAt_of_comp_right
    (M := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X.carrier))
    (IntervalBundle.isLocalDiffeomorph_mk (officialEquiv ν) p)
    (((D.symm.isLocalDiffeomorph p).comp _ _ (e.isLocalDiffeomorph _)).comp _ _
      (ν.isLocalDiffeomorph_fold _))

/-- The diffeomorphism `[t, x] ↦ [x, k t]` of the twisted interval bundle onto the folded
cylinder. -/
def stretch : (officialEquiv ν).IntervalBundle ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ ν.Space :=
  (isLocalDiffeomorph_toSpace ν k hk).diffeomorphOfBijective (bijective_toSpace ν k hk)

end Space

/-- **The folded cylinder is the twisted interval bundle.**  The diffeomorphism exchanges the
factors of the cylinder: the class of `(t, x)` goes to that of `(x, t)`. -/
def spaceDiffeomorph :
    (officialEquiv ν).IntervalBundle ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯ ν.Space :=
  stretch ν (Diffeomorph.refl _ _ _) fun _ => rfl

/-- On classes the diffeomorphism exchanges the factors. -/
theorem spaceDiffeomorph_mk (p : Icc (0 : ℝ) 1 × X.carrier) :
    spaceDiffeomorph ν (IntervalBundle.mk (officialEquiv ν) p) = ν.fold p.swap :=
  rfl

/-! ### The bordisms -/

/-- The mean of a cylinder reparametrisation and its mirror image is one. -/
theorem isCylinderReparam_mean {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    IsCylinderReparam fun u => (β u + (1 - β (1 - u))) / 2 := by
  have hc : ContDiff ℝ ∞ fun u => (β u + (1 - β (1 - u))) / 2 :=
    (hβ.contDiff.add (contDiff_const.sub
      (hβ.contDiff.comp (contDiff_const.sub contDiff_id)))).div_const 2
  have hd : ∀ t, HasDerivAt β (deriv β t) t := fun t =>
    (hβ.contDiff.differentiable (by simp) t).hasDerivAt
  refine ⟨hc, fun t => ?_, fun u hu => ?_, fun u hu => ?_, fun z => ?_⟩
  · have h : HasDerivAt (fun u => (β u + (1 - β (1 - u))) / 2)
        ((deriv β t + -(deriv β (1 - t) * -1)) / 2) t :=
      ((hd t).add (((hd (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).const_sub 1)).div_const 2
    rw [h.deriv]
    linarith [hβ.deriv_pos t, hβ.deriv_pos (1 - t)]
  · show (β u + (1 - β (1 - u))) / 2 = _
    rw [hβ.eq_left u hu, hβ.eq_right (1 - u) (by rwa [sub_sub_cancel]), sub_sub_cancel 1 u]
    ring
  · show (β u + (1 - β (1 - u))) / 2 = _
    rw [hβ.eq_right u hu, hβ.eq_left (1 - u) hu]
    ring
  · obtain ⟨a, rfl⟩ := hβ.surjective z
    obtain ⟨b, hb⟩ := hβ.surjective (1 - β a)
    have hm := hβ.strictMono.monotone
    refine mem_range_of_exists_le_of_exists_ge hc.continuous ⟨min a (1 - b), ?_⟩
      ⟨max a (1 - b), ?_⟩
    · linarith [hm (min_le_left a (1 - b)), hm (le_sub_comm.1 (min_le_right a (1 - b)))]
    · linarith [hm (le_max_left a (1 - b)), hm (sub_le_comm.1 (le_max_right a (1 - b)))]

/-- A cylinder reparametrisation restricts to a diffeomorphism of the segment. -/
theorem exists_segmentDiffeomorph {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    ∃ k : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1, ∀ z, (k z : ℝ) = β z := by
  have hmem : ∀ z : Icc (0 : ℝ) 1, β z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨hβ.nonneg z.2.1, hβ.le_one z.2.2⟩
  have hmem' : ∀ z : Icc (0 : ℝ) 1, invFun β z ∈ Icc (0 : ℝ) 1 := fun z => by
    obtain ⟨u, hu, he⟩ := hβ.exists_eq z.2
    rwa [← he, hβ.invFun_apply]
  have hrange : ∀ z : Icc (0 : ℝ) 1, (z : ℝ) ∈ range β := fun z => mem_range.2 (hβ.surjective z)
  have hinv := MonotoneInterpolation.contDiffOn_invFun hβ.contDiff hβ.deriv_pos
  exact ⟨{
    toFun := fun z => ⟨β z, hmem z⟩
    invFun := fun z => ⟨invFun β z, hmem' z⟩
    left_inv := fun z => Subtype.ext (hβ.invFun_apply z)
    right_inv := fun z => Subtype.ext (MonotoneInterpolation.apply_invFun (hrange z))
    contMDiff_toFun := contMDiff_iff_comp_subtypeVal_Icc.2
      ⟨(hβ.contDiff.continuous.comp continuous_subtype_val).subtype_mk _,
        hβ.contDiff.contMDiff.comp contMDiff_subtypeVal_Icc⟩
    contMDiff_invFun := contMDiff_iff_comp_subtypeVal_Icc.2
      ⟨(hinv.continuousOn.comp_continuous continuous_subtype_val hrange).subtype_mk _,
        hinv.contMDiffOn.comp_contMDiff contMDiff_subtypeVal_Icc hrange⟩ },
    fun _ => rfl⟩

/-- **The two bordisms agree.**  The folded cylinder of a free involution of `X`, as a bordism from
the empty manifold to `X`, is equivalent to the official twisted interval bundle. -/
theorem official_foldBordism_equiv :
    (official ν.foldBordism).Equiv (nullBordism (officialEquiv ν)) := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨k, hk⟩ := exists_segmentDiffeomorph (isCylinderReparam_mean hβ)
  have hs : ∀ t, (k.trans intervalFlip) (unitInterval.symm t) =
      unitInterval.symm ((k.trans intervalFlip) t) := fun t => Subtype.ext <| by
    show 1 - (k (unitInterval.symm t) : ℝ) = 1 - (1 - (k t : ℝ))
    rw [hk, hk, unitInterval.coe_symm_eq, sub_sub_cancel (1 : ℝ) (t : ℝ)]
    ring
  refine Unoriented.BordismB.Equiv.symm ⟨(stretch ν _ hs).trans (officialDiffeomorph ν.foldBordism),
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, 1 / 16, by norm_num, fun p hp => ?_⟩
  refine congrArg (fun s => officialPoint ν.foldBordism (ν.fold (p.2, s))) (Subtype.ext ?_)
  have h0 := Manifold.halfLineCoord_nonneg p.1
  have hp' : Manifold.halfLineCoord p.1 ≤ 1 / 16 := hp.le
  show 1 - (k (cylinderOutCollar X.carrier p).1 : ℝ) =
    Canon.Manifold.collarProfile (Manifold.halfLineCoord p.1)
  rw [hk, cylinderOutCollar_fst,
    (isCylinderReparam_mean hβ).apply_one_sub_collarProfile h0 (by linarith), sub_sub_cancel,
    Canon.Manifold.collarProfile_of_le hp']

end Published2.Links.FreeInvolution

end
