/-
The operator of a skein of a surface read off from a 3-manifold cut along the surface.
-/
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.CollarLink
import Canon.Lemmas.FurtherNotions.QuantumAction.SeamLink

/-!
# Matrix coefficients of the action of the thickened surface

Let a closed extended 3-manifold be cut along the level `0` of an embedded thickened surface into
two bordisms.  The class of a skein of the thickened surface, put together with a framed link off
it, is a matrix coefficient of the operator of the skein: the vector and the functional are those
of the two parts of the link.

## Main results

* `FurtherNotions.QuantumAction.mk_heightChange`: a change of heights keeps the class of a link.
* `FurtherNotions.QuantumAction.exists_coefficient`: the matrix coefficient.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

/-- A change of heights keeps the class of a framed link of the thickened surface. -/
theorem mk_heightChange {S : ClosedOrientedManifold 2} {A : ℂˣ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    {K K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)}
    (hK : (K' : Set (S.carrier × ℝ)) = Prod.map id h '' (K : Set (S.carrier × ℝ))) :
    SkeinModule.mk (thickenedOrientation S.orientation) ℂ A K' =
      SkeinModule.mk (thickenedOrientation S.orientation) ℂ A K :=
  SkeinModule.mk_eq_of_isotopic _ _ _ (FramedLink.bandIsotopic_heightChange (L := K) hh hd
    contDiff_id Height.deriv_id_pos hK (by simp)).isotopic

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)

variable {S E E' : ExtendedSurface} [IsEmpty E.surface.carrier] {W₁ : ExtendedBordismB E S}
  {W₂ : ExtendedBordismB S E'} {X : ExtendedBordismB E E'}
  {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}

/-- **Matrix coefficients.**  Let the 3-manifold `X` be cut along the level `0` of an embedded
thickened surface `c`, and let `J` be a framed link of `X` off the thickened surface.  There are a
vector of `V_p(S)` and a linear map on it such that the class of every skein of the thickened
surface together with `J` is the image of the vector under the operator of the skein followed by
this map. -/
theorem exists_coefficient (h : W₁.IsGluing W₂ X j₁ j₂)
    {c : S.surface.carrier × ℝ → X.toBordismB.carrier}
    (hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (ho : (thickenedOrientation S.surface.orientation).Preserves X.toBordismB.orientation c)
    {ε : ℝ} (hε : 0 < ε) (hcj : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < ε →
        j₂ (W₂.toBordismB.inCollar q) = c (q.2, Manifold.halfLineCoord q.1))
    {J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hJ : Disjoint (range c) (J : Set X.toBordismB.carrier))
    {q : SkeinModule X.toBordismB.orientation ℂ A →ₗ[ℂ] StateSpace p A E'}
    (hq : ∀ L, q (SkeinModule.mk X.toBordismB.orientation ℂ A L) = StateSpace.mk p A X L) :
    ∃ (v : StateSpace p A S) (φ : StateSpace p A S →ₗ[ℂ] StateSpace p A E'),
      ∀ x : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A,
        φ (surfaceMap hp hA S x v) =
          q (SkeinModule.unionRight _ X.toBordismB.orientation ℂ A c J x) := by
  obtain ⟨L₁, L₂, hL⟩ := exists_links_of_isGluing h.1 J fun y hy => by
    rw [hcj _ (by rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl])] at hy
    exact hJ.le_bot ⟨mem_range_self _, hy⟩
  refine ⟨StateSpace.mk p A W₁ L₁, (theory hp hA).linkMap W₂ L₂, fun x => ?_⟩
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  suffices hmk : ((theory hp hA).linkMap W₂ L₂).comp
      ((surfaceMap hp hA S).flip (StateSpace.mk p A W₁ L₁)) =
      q.comp (SkeinModule.unionRight _ X.toBordismB.orientation ℂ A c J) from
    LinearMap.congr_fun hmk x
  refine SkeinModule.hom_ext _ ℂ A fun K => ?_
  -- the link in the collar of the second bordism
  obtain ⟨hκ, hκi, hκo⟩ := collar_embedding W₂ hε hβ
  set κ := fun q : S.surface.carrier × ℝ =>
    W₂.toBordismB.inCollar (Manifold.halfLineMk (collarHeight ε β q.2), q.1)
  have hκc : ∀ q, j₂ (κ q) = c (Prod.map id (collarHeight ε β) q) := fun q => by
    have h0 := collarHeight_nonneg hε hβ q.2
    have h1 : Manifold.halfLineCoord (Manifold.halfLineMk (collarHeight ε β q.2)) =
      collarHeight ε β q.2 := Manifold.halfLineCoord_mk_of_nonneg h0
    refine (hcj _ (h1.trans_lt (collarHeight_lt hε _))).trans ?_
    rw [h1]
    rfl
  have hoff : ∀ w ∈ L₂, j₂ w ∉ range c := fun w hw hr =>
    hJ.le_bot ⟨hr, hL ▸ Or.inr ⟨w, hw, rfl⟩⟩
  have hκL : Disjoint (range κ) (L₂ : Set W₂.toBordismB.carrier) := by
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ hq
    exact hoff _ hq ⟨_, (hκc q).symm⟩
  have hJ₂ := FramedLink.coe_map_union hκ hκi hκo K hκL
  have h1 := linkMap_collar hp hA W₂ hε hβ (K := K) (L := L₂) (J := (K.map κ).union L₂)
    (fun q hq hqL => hoff _ hqL ⟨_, (hcj q hq).symm⟩) hJ₂
  -- the link at the heights of the collar
  have hh := contDiff_collarHeight (ε := ε) hβ
  have hd := deriv_collarHeight_pos hε hβ
  have hK' := FramedLink.coe_map (Height.contMDiff_prodMap_id (IF := 𝓡 2) hh)
    (injective_id.prodMap (Height.injective_of_deriv_pos hd))
    (thickenedOrientation_preserves_prodMap_id S.surface.orientation (hh.differentiable (by simp))
      hd) K
  have hX := FramedLink.coe_map_union hc hinj ho (K.map (Prod.map id (collarHeight ε β))) hJ
  have h2 := theory_linkMap_mk hp hA h (K := L₁) (L := (K.map κ).union L₂)
    (J := ((K.map (Prod.map id (collarHeight ε β))).map c).union J) (by
      rw [hX, hK', hJ₂, hL, image_union, image_image, image_image, union_left_comm]
      exact congrArg (_ ∪ ·) (congrArg (· ∪ _) (image_congr fun q _ => (hκc q).symm)))
  rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.comp_apply, ← mk_heightChange hh hd hK',
    SkeinModule.unionRight_mk hc hinj ho hJ, hq, ← h2, h1, mk_heightChange hh hd hK']
  rfl

end FurtherNotions.QuantumAction
