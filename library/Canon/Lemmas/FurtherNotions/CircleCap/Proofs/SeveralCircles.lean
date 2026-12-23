/-
Capping several circles.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.StandingSummand
import Canon.Lemmas.ChainFactorization.ClosedSector.CircleMorphisms
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenExtension
import Canon.Lemmas.FurtherNotions.CircleCap.CapsHomology
import Canon.Lemmas.FurtherNotions.CircleCap.CapsUnion
import Canon.Lemmas.FurtherNotions.CircleCap.Gaps.Apart
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Beside
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Grafts
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Proofs.FreeRims

/-!
# Capping several circles

Gluing an annulus to each outgoing circle is a quasi-isomorphism from all surfaces onto those whose
new intervals are rims.  The circles are capped one after the other.  Beside a circle, surfaces with
given rims compose to the surfaces with these rims that no annulus touches.  There, capping the
circle is a quasi-isomorphism onto the surfaces whose new rim does not touch the others, and these
are all surfaces with the larger set of rims, up to quasi-isomorphism.

## Main definitions

* `FurtherNotions.CircleCap.besideRims`: surfaces with given rims, beside open boundaries.

## Main results

* `FurtherNotions.CircleCap.IsRimCap.union_cap`: one more circle.
* `FurtherNotions.CircleCap.isRimCap_stripsCaps`: all circles.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open CategoryTheory Set ChainFactorization ChainFactorization.CellList
open ChainFactorization.DerivedExtension ChainFactorization.AnnulusFreeness
open ChainFactorization.ClosedSector

variable {K L : Type u} [Field K] [CharZero K] {d : ℤ} {α β c Y : OpenClosedBoundary L}

theorem unionMarks_empty_right (J : Set (Fin Y.numOpen)) :
    unionMarks J (∅ : Set (Fin β.numOpen)) = Fin.castAdd _ '' J :=
  (congrArg _ (image_empty _)).trans (union_empty _)

variable (K d) in
/-- The surfaces with the rims `J`, beside open boundaries. -/
def besideRims (hY : Y.numClosed = 0) (J : Set (Fin Y.numOpen)) :
    StandingSummand (openInclusion K d L) ⟨Y⟩ where
  part t := rimsSummand (β := Y.union t.obj.boundary) (Fin.castAdd _ '' J)
  proj_comp {a t t'} φ z := by
    have h := rimsProj_glueChain_beside hY t.property J z φ.hom
    rw [unionMarks_empty_right, unionMarks_empty_right] at h
    exact h

/-- **Beside a circle**, the composites of surfaces with the rims `J` are the surfaces with these
rims that no annulus touches. -/
theorem total_besideRims (hY : Y.numClosed = 0) (J : Set (Fin Y.numOpen)) (a : Open K d L) :
    (besideRims K d hY J).total a (oneCircle K d L) =
      freeRimChains K d a.obj.boundary (circleRims J) := by
  have h₁ := (besideRims K d hY J).total_eq_iSup (a := a) (homPresentation (oneCircle K d L))
  have h₂ := iSup_map_range_rimsProj (K := K) (d := d) (C := circleBoundary L) a.property hY J
  rw [h₁, ← show _ = freeRimChains K d a.obj.boundary _ from h₂]
  refine iSup_congr fun w => le_antisymm ?_ ?_ <;>
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩

omit [CharZero K] in
/-- Changing the sign of chains. -/
theorem isHomologyIso_koszul_smul_id {M : Type*} [AddCommGroup M] [Module K M] (D : M →ₗ[K] M)
    (n : ℤ) : IsHomologyIso D D (GComplex.koszul K n • LinearMap.id) :=
  have h (z : M) : (GComplex.koszul K n • LinearMap.id) ((GComplex.koszul K n • LinearMap.id) z) =
      z := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, GComplex.koszul_self, one_smul]
  .of_bijective (LinearMap.ext fun z => by simp) (Function.bijective_iff_has_inverse.2 ⟨_, h, h⟩)

/-- **One more circle.**  If `κ` caps circles beside all open boundaries, then `κ` and an annulus
cap these circles and a further one. -/
theorem IsRimCap.union_cap (hY : Y.numClosed = 0) {κ : SurfaceChains K d c Y} {k : ℤ}
    (hκ : κ ∈ chainsOfDegree K d c Y (-k)) (hd : boundaryChain K d c Y κ = 0)
    {J : Set (Fin Y.numOpen)} (h : ∀ t : OpenClosedBoundary L, t.numClosed = 0 →
      IsRimCap (Fin.castAdd _ '' J) k (unionChains K d c Y t t κ (surfaceId K d t))) (b : L) :
    IsRimCap (insert (capSlot Y b) (slotRims b J)) (k + d)
      (unionChains K d c Y _ _ κ (chainClass K d (capCell b))) := by
  intro a
  let D := boundaryChain K d a.obj.boundary (Y.union (capInterval b))
  let A := apartRimChains K d a.obj.boundary (capSlot Y b) (slotRims b J)
  obtain ⟨r₁, d₁, hr₁, hd₁, h₁⟩ := (besideRims K d hY J).exists_isHomologyIso_total (a := a)
    (k := k) (c := ⟨c⟩) (κ := κ) (pairingData (openSplitting K d L))
    (fun a a' => (bijective_map_openInclusion K d L a a').2) hκ hd
    (fun t => h t.obj.boundary t.property a) (oneCircle K d L)
  have e := total_besideRims (K := K) (d := d) hY J a
  let E : (besideRims K d hY J).total a (oneCircle K d L) →ₗ[K]
      freeRimChains K d a.obj.boundary (circleRims J) :=
    { toFun z := ⟨z.1, e.le z.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hE : IsHomologyIso d₁ (GComplex.koszul K k • (boundaryChain K d a.obj.boundary
      (Y.union (circleBoundary L))).restrict fun _ => boundary_mem_freeRimChains (J := J) hY b) E :=
    .of_bijective (LinearMap.ext fun z => Subtype.ext (hd₁ z))
      ⟨fun z w h => Subtype.ext (show (E z).1 = (E w).1 by rw [h]),
        fun z => ⟨⟨z.1, e.ge z.2⟩, rfl⟩⟩
  have h₂ := DerivedExtension.isHomologyIso_smul
    (isHomologyIso_cap_freeRims (K := K) (d := d) (J := J) (b := b) a.property hY) k
  have hβ : (Y.union (capInterval b)).numClosed = 0 := hY
  have hA : ∀ x ∈ A, ((((k + d).negOnePow : ℤ) : K) • D) x ∈ A :=
    fun _ hx => Submodule.smul_mem _ _ (boundary_mem_apartRimChains hβ hx)
  have h₃ := isHomologyIso_apartRimChains (K := K) (d := d) (α := a.obj.boundary)
    (o := capSlot Y b) (J := slotRims b J) (by
      rintro ⟨o, -, h⟩
      exact (Fin.castAdd_lt 1 o).ne (congrArg Fin.val h)) hβ
    (k + d).negOnePow hA (fun _ hx => Submodule.smul_mem _ _ (by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨_, (boundaryChain_rimsProj y).symm⟩)) (by
    rw [range_rimsProj_eq_rimChains (mem_insert _ _)]
    exact chainsOf_le_iff.2 fun l s h => chainClass_mem_chainsOf ⟨h.1, h.2.hasRims⟩)
  have h₁₂ := (h₁.comp hE).comp h₂
  have e₂ : GComplex.koszul K k • (((d.negOnePow : ℤ) : K) • D).restrict (fun _ hx =>
      A.smul_mem _ (boundary_mem_apartRimChains hβ hx)) = LinearMap.restrict _ hA :=
    LinearMap.ext fun z => Subtype.ext ((mul_smul (GComplex.koszul K k) (GComplex.koszul K d)
      (D z.1)).symm.trans (congrArg (· • D z.1) (GComplex.koszul_add k d).symm))
  rw [e₂] at h₁₂
  refine ⟨_, fun y => ?_, (isHomologyIso_koszul_smul_id (boundaryChain K d a.obj.boundary
    (c.union (circleBoundary L))) (k * d)).comp (h₁₂.comp h₃)⟩
  have h₄ := glueChain_unionChains (K := K) (d := d) (surfaceId K d Y)
    (surfaceId K d (circleBoundary L)) hκ (chainClass_mem (capCell b))
  rw [glueChain_id, surfaceId_comp, degree_capCell, neg_mul_neg] at h₄
  refine (congrArg (cap K d a.obj.boundary Y b) (hr₁ (GComplex.koszul K (k * d) • y))).trans
    ((glueChain_assoc (GComplex.koszul K (k * d) • y) (unionChains K d c Y _ _ κ
      (surfaceId K d (circleBoundary L))) _).trans ?_)
  rw [h₄, map_smul, LinearMap.map_smul₂]
  exact (mul_smul _ _ (_ : SurfaceChains K d a.obj.boundary _)).symm.trans
    ((congrArg (· • _) (GComplex.koszul_self (k * d))).trans (chains_one_smul _))

theorem hasRims_empty (l : CellList α β) : HasRims l ∅ := by
  have h : outSlots l ∅ = ∅ := by simp [outSlots]
  rw [HasRims, h]
  exact ⟨fun _ h => h.elim, fun _ => ⟨1, one_mem _, fun _ h => h.elim⟩⟩

omit [CharZero K] in
theorem rimsProj_empty (x : SurfaceChains K d α β) : rimsProj K d α ∅ x = x :=
  LinearMap.congr_fun (g := LinearMap.id) (surfaceChains_ext fun l hl =>
    rimsProj_chainClass hl (hasRims_empty l)) x

/-- No circles. -/
theorem isRimCap_surfaceId (X : OpenClosedBoundary L) :
    IsRimCap (∅ : Set (Fin X.numOpen)) 0 (surfaceId K d X) := fun a =>
  ⟨LinearMap.codRestrict _ LinearMap.id fun y => (rimsSummand _).mem_range.2 (rimsProj_empty y),
    fun y => (glueChain_id y).symm, .of_bijective (LinearMap.ext fun y => Subtype.ext
      ((congrArg (fun e : K => e • boundaryChain K d _ X y) (by simp)).trans
        (chains_one_smul (K := K) (boundaryChain K d a.obj.boundary X y))).symm)
      ⟨fun _ _ h => congrArg Subtype.val h, fun z => ⟨z.1, rfl⟩⟩⟩

/-- **Capping circles** is a quasi-isomorphism onto the surfaces whose new intervals are rims. -/
theorem isRimCap_stripsCaps (X : OpenClosedBoundary L) (b : L) (n : ℕ) (hX : X.numClosed = 0) :
    IsRimCap (newIntervals X b n) (n * d) (stripsCaps K d X b n) := by
  have h₀ (X : OpenClosedBoundary L) : IsRenumbering (newIntervals X b 0) ∅ (stripsCaps K d X b 0)
      (surfaceId K d X) :=
    (isRenumbering_swap surfaceId_mem surfaceId_mem).trans (isRenumbering_empty _ _ _)
  induction n generalizing X with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact (isRimCap_surfaceId X).of_isRenumbering (h₀ X)
  | succ n ih =>
    have hY : (X.union (capIntervals b n)).numClosed = 0 := by
      rw [capIntervals_eq]
      exact hX
    have h := IsRimCap.union_cap (K := K) (d := d) hY (stripsCaps_mem X b n)
      (boundaryChain_stripsCaps X b n) (J := newIntervals X b n) (fun t ht => by
        have h₁ := (IsRenumbering.refl (newIntervals X b n) (stripsCaps K d X b n)).union
          (h₀ t).symm (stripsCaps_mem X b n) (stripsCaps_mem t b 0)
        rw [unionMarks_empty_right] at h₁
        exact (ih (X.union t) (congrArg₂ (· + ·) hX ht)).of_isRenumbering
          (h₁.trans (isRenumbering_stripsCaps X t b n 0))) b
    have h₁ := isRenumbering_assoc (K := K) (d := d) ∅ univ univ (surfaceId K d X) (caps K d b n)
      (chainClass K d (capCell b))
    have e : insert (capSlot (X.union (capIntervals b n)) b) (slotRims b (newIntervals X b n)) =
        unionMarks (newIntervals X b n) univ :=
      union_singleton.symm.trans (congrArg _ (image_univ.trans range_unique).symm)
    rw [e] at h
    rw [unionMarks_univ] at h₁
    rw [show ((n + 1 : ℕ) : ℤ) * d = n * d + d by push_cast; ring]
    exact h.of_isRenumbering h₁.symm

end FurtherNotions.CircleCap

end
