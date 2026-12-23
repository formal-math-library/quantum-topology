/-
The skein algebra acts on the space of a surface with banded points.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointMap
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.MappingCylinder
import Canon.Lemmas.Skein.AlgebraHomOfLinear
import Canon.Lemmas.Skein.CurveLink

/-!
# The skein algebra acts on the space of a surface with banded points

The cylinder over a surface is the gluing of two cylinders, so the operator of a framed link of the
thickened surface that is stacked above another one is the composite of their operators: the action
of the skeins on the space of the surface with banded points is one of the skein algebra.

## Main results

* `FurtherNotions.PointAction.exists_isGluing_stack`: the stack of two framed links in the gluing of two
  cylinders.
* `FurtherNotions.PointAction.pointMap_one`, `FurtherNotions.PointAction.pointMap_mul`: the action is a
  homomorphism of algebras.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumAction (cylinder collarChart collarHeight collarHeight_lt)
open Skein (SkeinModule SkeinAlgebra FramedLink)

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- The images of two unions with a common part. -/
theorem image_union_union_image_union {α β : Type*} {f g : α → β} {a b s : Set α} {a' b' t : Set β}
    (ha : f '' a = a') (hb : g '' b = b') (hs : f '' s ∪ g '' s = t) :
    f '' (a ∪ s) ∪ g '' (b ∪ s) = a' ∪ b' ∪ t := by
  subst ha hb hs
  rw [image_union, image_union]
  ac_rfl

/-- **Stacked links in the cylinder.**  The cylinder over a surface is the gluing of two cylinders.
A framed link in the second one and a framed link in the first one make their stack. -/
theorem exists_isGluing_stack
    (L₁ L₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    ∃ (l₁ l₂ : (BordismB.cylinder S.surface).carrier → (BordismB.cylinder S.surface).carrier)
      (U : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)),
      (cylinder S).IsGluing (cylinder S) (cylinder S) l₁ l₂ ∧
      l₂ '' (offSqueeze P '' L₁ ∪ P.strands) ∪ l₁ '' (offSqueeze P '' L₂ ∪ P.strands) =
        offSqueeze P '' U ∪ P.strands ∧
      SkeinModule.mk (offOrientation P) ℂ A U =
        SkeinModule.mk (offOrientation P) ℂ A L₁ * SkeinModule.mk (offOrientation P) ℂ A L₂ := by
  obtain ⟨T, hT⟩ := (L₁.isCompact_coe.image continuous_snd).bddBelow
  have hε : 0 < Real.sigmoid T := Real.sigmoid_pos T
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨l, hl, hlS, -, hl1⟩ := exists_isGluing_inCollar (P := P) (cylinder S) (K := P.strands) hε
    (fun q _ => by
      change (cylinderDiffeomorph S.surface ((cylinderDiffeomorph S.surface).symm
        (cylinderInCollar _ q))).2 ∈ P.cableSet ↔ _
      rw [Diffeomorph.apply_symm_apply]
      rfl) hβ
  -- the second link lies below the first one in the collar
  have h0 : ∀ t, 0 < collarHeight (Real.sigmoid T) β t := fun t =>
    (SmoothReparam.shrink_zero hε).symm.trans_lt
      (SmoothReparam.strictMono_shrink hε (hβ.pos (QuantumAction.sigmoid_mem_Ioo t).1))
  obtain ⟨hs, hd, hv⟩ :=
    QuantumAction.collarProfile_comp (QuantumAction.contDiff_collarHeight hβ) h0
  obtain ⟨g, hg, hgd, hgh⟩ := QuantumAction.exists_sigmoid_eq hs (fun t => by
    obtain ⟨a, ha, h⟩ := hd t
    exact (mul_pos ha (QuantumAction.deriv_collarHeight_pos hε hβ t)).trans_eq h.deriv.symm) hv
  have hgT : ∀ t, g t < T := fun t => Real.sigmoid_strictMono.lt_iff_lt.1 (by
    rw [hgh]
    exact (div_le_self (h0 t).le (by linarith [h0 t])).trans_lt (collarHeight_lt hε t))
  have hL₂' := FramedLink.coe_map (Skein.Height.contMDiff_prodMap_id (IF := 𝓡 2) hg)
    (injective_id.prodMap (Skein.Height.injective_of_deriv_pos hgd))
    (Skein.thickenedOrientation_preserves_prodMap_id (S.surface.orientation.restrictOpens
      (QuantumRep.punctured (intervalSet P))) (hg.differentiable (by simp)) hgd) L₂
  set L₂' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ) :=
    L₂.map (Prod.map id g)
  have hiso : L₂'.BandIsotopic L₂ := FramedLink.bandIsotopic_heightChange (L := L₂) hg hgd
    contDiff_id Skein.Height.deriv_id_pos hL₂' (by simp)
  have habove : ∀ q ∈ (L₁ : Set (QuantumRep.punctured (intervalSet P) × ℝ)),
      ∀ q' ∈ (L₂' : Set (QuantumRep.punctured (intervalSet P) × ℝ)), q.1 = q'.1 → q'.2 < q.2 := by
    intro q hq q' hq' _
    obtain ⟨r, -, rfl⟩ := hL₂'.subset hq'
    exact (hgT r.2).trans_le (hT ⟨q, hq, rfl⟩)
  have hU := FramedLink.coe_union (L := L₁) (L' := L₂') (disjoint_left.2 fun q hq hq' =>
    (habove q hq q hq' rfl).false)
  refine ⟨_, l, L₁.union L₂', hl, ?_, ?_⟩
  · have h1 : l '' (offSqueeze P '' L₁) = offSqueeze P '' L₁ := by
      refine (image_congr fun w hw => hl1 w ?_).trans (image_id _)
      obtain ⟨r, hr, rfl⟩ := hw
      intro q hq h
      have h2 : ((cylinderInCollar S.surface.carrier q).1 : ℝ) = Real.sigmoid r.2 := by
        rw [← offSqueeze_fst, ← h]
        exact congrArg (fun w => (w.1 : ℝ))
          ((cylinderDiffeomorph S.surface).apply_symm_apply _).symm
      rw [cylinderInCollar_fst] at h2
      have h3 := halfLineCoord_nonneg q.1
      have h4 : Real.sigmoid T ≤ Real.sigmoid r.2 :=
        Real.sigmoid_strictMono.monotone (hT ⟨r, hr, rfl⟩)
      exact absurd ((div_le_self h3 (by linarith)).trans_lt hq) (h2 ▸ h4.not_gt)
    have h2 : collarChart (BordismB.cylinder S.surface) (Real.sigmoid T) β '' (offSqueeze P '' L₂) =
        offSqueeze P '' L₂' := by
      rw [hL₂', image_image, image_image]
      refine image_congr fun q _ => ?_
      refine (QuantumAction.collarChart_squeeze _ hβ _).trans ?_
      change (cylinderDiffeomorph S.surface).symm (projIcc 0 1 zero_le_one (collarProfile
        (halfLineCoord (halfLineMk _))), _) = _
      rw [halfLineCoord_mk_of_nonneg (h0 _).le, ← hgh]
      rfl
    rw [hU, image_union]
    exact image_union_union_image_union h1 h2 hlS
  · rw [← Skein.SkeinAlgebra.mk_mul_mk_of_above _ ℂ A habove hU,
      Skein.SkeinModule.mk_eq_of_isotopic _ ℂ A hiso.isotopic]

variable (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

/-- The empty link acts as the identity. -/
theorem pointMap_one (P : BandedPoints S) :
    pointMap hp hA P (1 : SkeinAlgebra (S.surface.orientation.restrictOpens
      (QuantumRep.punctured (intervalSet P))) ℂ A) = 1 := by
  rw [Skein.SkeinAlgebra.one_def, pointMap_mk]
  refine PointStateSpace.hom_ext fun F => ?_
  obtain ⟨j₁, j₂, hj, hjT, -, -⟩ := exists_isGluing_collar F
  refine pointOperator_mk hp hA hj ∅ F.2.2.2 ?_
  rw [show ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ)) :
    Set (QuantumRep.punctured (intervalSet P) × ℝ)) = ∅ from rfl, image_empty, empty_union, hjT]

/-- **The skein algebra acts.**  The operator of a product of skeins is the composite of their
operators. -/
theorem pointMap_mul (P : BandedPoints S) (x y : SkeinAlgebra (S.surface.orientation.restrictOpens
      (QuantumRep.punctured (intervalSet P))) ℂ A) :
    pointMap hp hA P (x * y) = pointMap hp hA P x * pointMap hp hA P y := by
  refine SkeinAlgebra.map_mul_of_forall_mk_mul (pointMap hp hA P) (fun L₁ L₂ => ?_) x y
  obtain ⟨l₁, l₂, U, hl, hlU, hU⟩ := exists_isGluing_stack (A := A) L₁ L₂
  rw [← hU, pointMap_mk, pointMap_mk, pointMap_mk]
  refine PointStateSpace.hom_ext fun F => ?_
  obtain ⟨j₁, j₂, hj, hjT, -, hjc⟩ := exists_isGluing_collar F
  have hG := image_union_union j₂ (offSqueeze P '' L₂) hjT
  set G : PointFilling P := ⟨F.1, F.2.1, _, isTangle_collar hj hjc L₂⟩
  obtain ⟨k₁, k₂, hk, hkT, -, hkc⟩ := exists_isGluing_collar G
  rw [Module.End.mul_apply, pointOperator_mk hp hA hj L₂ G.2.2.2 hG]
  refine (pointOperator_mk hp hA (hj.assoc hl hk) U (isTangle_collar hk hkc L₁) ?_).trans
    (pointOperator_mk hp hA hk L₁ _ (image_union_union k₂ (offSqueeze P '' L₁) hkT)).symm
  rw [image_union_union k₂ _ hkT, ← hlU]
  exact (congrArg₂ _ (congrArg _ hG) rfl).trans (image_gluing_assoc hj.1 hl.1 hk.1 _ _ _)

end FurtherNotions.PointAction
