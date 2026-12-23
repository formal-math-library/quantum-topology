/-
Negligible combinations of planar links in closed extended 3-manifolds.
-/
import Canon.Bridge.Proofs.Export.Skein.PlanarNegligible
import Canon.Bridge.Proofs.Export.Skein.ThreadingKilled
import Canon.Bridge.Proofs.GilmerMasbaum.GluedFunctional
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ColourKilled
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PositiveEmbedding
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SkeinValue

/-!
# Negligible combinations in closed 3-manifolds

Let `A` be a primitive `2p`-th root of unity, `p` odd.  Links of a closed extended 3-manifold agree
outside coordinates of space and carry there, between straight lines, the matchings of a negligible
element of the Temperley-Lieb algebra.  Their values of the invariant combine to zero, as the
invariant kills the colour `p - 1`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_killingFunctional`
* `FurtherTheorems.GraphLikeBasis.exists_skeinFunctional_isNegligible`
-/

noncomputable section

open BordismB Set Function Polynomial
open Canon (FramedLink SkeinModule PlanarMatching)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.BoxAlgebra (AgreesOff CarriesMatching IsPlanarOver)
open Canon.Skein.Encircling (rowLines)
open Canon.Skein.LineKink (Space framed)
open Manifold (OverVectorSpace)
open Skein.OtherBridge
open WRT (IsExtendedValue)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

section Transport

variable {F H F' H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {g : M → N} (hg : ContMDiff I J ∞ g) (hgi : Injective g)
  (hgd : ∀ x, Injective (mfderiv I J g x)) {φ : Space → M} {L L' : FramedLink I M}

/-- The framed points of the image of a link. -/
theorem support_map : (L.map hg hgi hgd).support = tangentMap I J g '' L.support := by
  simp only [FramedLink.support, image_iUnion, ← range_comp]
  rfl

/-- The image of a planar link is planar. -/
theorem isPlanarOver_map (hφ : MDifferentiable (𝓡 3) I φ) {P : Set (ℝ × ℝ)}
    (h : IsPlanarOver φ L P) : IsPlanarOver (g ∘ φ) (L.map hg hgi hgd) P := by
  have e : framed J (g ∘ φ) = tangentMap I J g ∘ framed I φ := funext fun q =>
    tangentMap_comp_at _ (hg.mdifferentiableAt (by simp)) (hφ _)
  rw [IsPlanarOver, e, image_comp, ← h, support_map]
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, q, hq⟩
    exact ⟨w, ⟨hw, q, hgi hq⟩, rfl⟩
  · rintro ⟨w, ⟨hw, q, hq⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, q, congrArg g hq⟩

/-- The images of links that agree outside coordinates agree outside their images. -/
theorem agreesOff_map (h : AgreesOff φ L L') :
    AgreesOff (g ∘ φ) (L.map hg hgi hgd) (L'.map hg hgi hgd) := by
  have e : ∀ K : FramedLink I M, {z ∈ (K.map hg hgi hgd).support | z.proj ∉ range (g ∘ φ)} =
      tangentMap I J g '' {z ∈ K.support | z.proj ∉ range φ} := fun K => by
    rw [support_map]
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hq⟩
      exact ⟨w, ⟨hw, fun ⟨q, e⟩ => hq ⟨q, congrArg g e⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hq⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun ⟨q, e⟩ => hq ⟨q, hgi e⟩⟩
  exact (e L).trans ((congrArg _ h).trans (e L').symm)

/-- A germ of bands along the image of a link, carried back, is a germ along the link. -/
theorem isIsotopic_bandLink_of_isGermOf_map {κ : M ≃ₘ^∞⟮I, J⟯ N}
    (hd : ∀ x, Injective (mfderiv I J κ x)) {b : Fin L.numComponents → ℝ × ℝ → N}
    (hb : IsGermOf (L.map κ.contMDiff κ.injective hd) b) :
    L.IsIsotopic (bandLink (isBandGerm_comp_diffeomorph hb.1 κ.symm)) := by
  have e : (bandLink (isBandGerm_comp_diffeomorph hb.1 κ.symm)).band = L.band := by
    funext i t
    refine (tangentMap_comp_at _ (κ.symm.mdifferentiable (by simp) _)
      ((hb.1.1 i).mdifferentiable (by simp) _)).trans ((congrArg _ (hb.2 i t)).trans ?_)
    show tangentMap J I κ.symm (tangentMap I J κ (L.band i t)) = L.band i t
    rw [← tangentMap_comp_at _ (κ.symm.mdifferentiable (by simp) _) (κ.mdifferentiable (by simp) _),
      show κ.symm ∘ κ = id from funext κ.symm_apply_apply, tangentMap_id]
    rfl
  have h : ∀ K, L = K → L.IsIsotopic K := fun K hK => hK ▸ .refl L
  refine h _ ?_
  show (⟨_, L.band, L.isFramedLinkBand⟩ : FramedLink I M) = _
  congr
  exact e.symm

end Transport

variable {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier]

/-- The values of the links of a closed extended 3-manifold are those of one functional on its skein
module.  On the same manifold charted over space it kills the skeins that thread `S_(r-1)`, where
`r` is the order of `A ^ 4`. -/
theorem exists_killingFunctional (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {r : ℕ}
    (hr : 2 ≤ r) (hAr : orderOf (A ^ 4) = r) (X : ExtendedBordismB E E') :
    ∃ Φ : SkeinModule (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ℂ A →ₗ[ℂ] ℂ,
      (∀ (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
        IsExtendedValue p A X K z → z = Φ (SkeinModule.mk (I := Canon.collarModel 2)
          X.toBordismB.toOther.orientation ℂ A (X.toBordismB.toOtherLink K))) ∧
      ∃ (κ : X.toBordismB.toOther.carrier ≃ₘ^∞⟮Canon.collarModel 2, 𝓡 (2 + 1)⟯
          OverVectorSpace (𝓡∂ (2 + 1)) X.toBordismB.carrier)
        (q : SkeinModule (OverVectorSpace.orientation X.toBordismB.orientation).toOther ℂ A →ₗ[ℂ]
          ℂ), (Manifold.Orientation.ofOther X.toBordismB.toOther.orientation).Preserves
          (OverVectorSpace.orientation X.toBordismB.orientation) κ ∧
        (∀ L hd, q (SkeinModule.mk _ ℂ A (L.map κ.contMDiff κ.injective hd)) =
          Φ (SkeinModule.mk _ ℂ A L)) ∧
        ∀ G (i : Fin G.numComponents) (P : Fin G.numComponents → ℂ[X]),
          P i = Chebyshev.S ℂ ((r : ℤ) - 1) → q (SkeinModule.threadEach _ A G P) = 0 := by
  obtain ⟨Φ, hΦ⟩ := WRT.exists_skeinFunctional hp hA X
  obtain ⟨Ψ, hΨ⟩ := FurtherNotions.PointAction.exists_skeinValue hp hA X
  let o := OverVectorSpace.orientation X.toBordismB.orientation
  let d := OverVectorSpace.diffeomorph (𝓡∂ (2 + 1)) X.toBordismB.carrier ∞
  have hd : X.toBordismB.orientation.Preserves o d := OverVectorSpace.preserves_equiv _
  have hd' : o.Preserves X.toBordismB.orientation d.symm := hd.diffeomorph_symm
  have : SecondCountableTopology (OverVectorSpace (𝓡∂ (2 + 1)) X.toBordismB.carrier) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin (2 + 1))) _
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 3 := finrank_euclideanSpace_fin
  let q := Ψ ∘ₗ Skein.SkeinModule.map o X.toBordismB.orientation ℂ A d.symm
  refine ⟨Φ, hΦ, X.toBordismB.toOtherDiffeomorph.symm.trans d,
    q ∘ₗ (skeinModuleEquiv o hE ℂ A).toLinearMap, fun x => ?_, fun L hL => ?_, fun G i P hP =>
      Export.map_threadEach_eq_zero o hE A q _ (fun n b hb P i hi => ?_) G i P hP⟩
  · exact (hd _).comp (Manifold.ModelChange.preserves_equiv_symm _ _ X.toBordismB.orientation x)
      (d.mdifferentiable (by simp) _)
      (X.toBordismB.toOtherDiffeomorph.symm.mdifferentiable (by simp) x)
  · obtain ⟨b, hb⟩ := exists_isGermOf (L := L.map _ _ hL) fun _ _ =>
      BoundarylessManifold.isInteriorPoint
    obtain ⟨ε, hε, hw⟩ := exists_pos_forall_isBandFamily hb.1
    have hbε := hw ε hε le_rfl
    have hb' := hbε.comp_of_preserves d.symm.contMDiff d.symm.injective hd'
    let U : Skein.FramedLink (𝓡 (2 + 1)) (OverVectorSpace (𝓡∂ (2 + 1)) X.toBordismB.carrier) :=
      ⟨_, _, _, hbε, rfl⟩
    have hU := skeinModuleEquiv_mk o hE ℂ A _ U ((linkClass_eq_germClass hb).trans
      (germClass_eq hb.1 hε hbε U rfl))
    refine (congrArg q hU).trans ((congrArg Ψ (Skein.SkeinModule.map_mk d.symm.contMDiff
      d.symm.injective hd' U)).trans ((hΦ _ _ (hΨ _)).trans (congrArg Φ
        (WRT.mk_toOtherLink_eq (X := X) (K := U.map d.symm) hb' ?_ ?_))))
    · exact (Skein.FramedLink.coe_map d.symm.contMDiff d.symm.injective hd' U).trans
        (Skein.bandSet_comp d.symm _).symm
    · exact (isIsotopic_bandLink_of_isGermOf_map hL hb).trans _ _ _
        ((isIsotopic_bandLink_thinBand _ hε _).symm _ _)
  · exact (congrArg Ψ (Skein.SkeinModule.map_thread_comp d.symm.contMDiff d.symm.injective hd' P
      hb)).trans (value_threadFamily_eq_zero hp ((orderOf_units ..).symm.trans hA.eq_orderOf.symm)
        hr hAr hΨ (hb.comp_of_preserves d.symm.contMDiff d.symm.injective hd') hi)

/-- **Negligible combinations in a closed 3-manifold.**  The values of the links are those of a
functional.  Links that agree outside coordinates of space and carry there the matchings of a
negligible combination: their values, each divided by its loop values, combine to zero. -/
theorem exists_skeinFunctional_isNegligible {δ : ℂ}
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0) (hp : 3 ≤ p) (hodd : Odd p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (X : ExtendedBordismB E E') :
    ∃ Φ : SkeinModule (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ℂ A →ₗ[ℂ] ℂ,
      (∀ (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
        IsExtendedValue p A X K z → z = Φ (SkeinModule.mk (I := Canon.collarModel 2)
          X.toBordismB.toOther.orientation ℂ A (X.toBordismB.toOtherLink K))) ∧
      ∀ {ι : Type*} {N : ℕ} (s : Finset ι) (a : ι → ℂ) (D : ι → PlanarMatching N N),
        Canon.TL.IsNegligible (∑ j ∈ s, a j • Canon.TL.diagram δ (D j)) →
        ∀ {φ : Space → X.toBordismB.toOther.carrier},
        IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation φ →
        ∀ {x : Fin N → ℝ}, (∀ i, |x i| < 1) → StrictMono x →
        ∀ {L₀ : FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier},
        IsPlanarOver φ L₀ (rowLines x) →
        ∀ {c : ι → ℕ} {L : ι → FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier},
        (∀ j ∈ s, CarriesMatching φ L₀ x (D j) (c j) (L j)) →
        ∑ j ∈ s, (a j * (δ ^ c j)⁻¹) • Φ (SkeinModule.mk (I := Canon.collarModel 2)
          X.toBordismB.toOther.orientation ℂ A (L j)) = 0 := by
  have hA4 : orderOf (A ^ 4) = p := by
    have h2 : orderOf A = 2 * p := (orderOf_units ..).symm.trans hA.eq_orderOf.symm
    obtain ⟨m, rfl⟩ := hodd
    rw [orderOf_pow' A four_ne_zero, h2, show 2 * (2 * m + 1) = 2 + m * 4 by ring,
      Nat.gcd_add_mul_right_left]
    norm_num
    omega
  obtain ⟨Φ, hΦ, κ, q, hκ, hq, hkill⟩ := exists_killingFunctional hp hA (by omega) hA4 X
  refine ⟨Φ, hΦ, fun {ι N} s a D hz {φ} hφ {x} hx hm {L₀} h₀ {c L} hL => ?_⟩
  have hd : ∀ z, Injective (mfderiv (Canon.collarModel 2) (𝓡 (2 + 1)) κ z) := fun z =>
    (κ.mfderivToContinuousLinearEquiv (by simp) z).injective
  have h := Export.PlanarNegligible.sum_smul_apply_mk_eq_zero (q := q) (by simp) hδ hδ0 (by omega)
    hA4 (by exact_mod_cast (by omega : p ≠ 0)) hkill s a D hz
    (IntegralForm.isPositiveEmbedding_comp hφ κ.injective (fun _ => κ.contMDiff _) fun z =>
      hκ (φ z)) hx hm (isPlanarOver_map κ.contMDiff κ.injective hd
        (hφ.2.1.mdifferentiable (by simp)) h₀) (c := c)
    (L := fun j => (L j).map κ.contMDiff κ.injective hd) fun j hj => by
      obtain ⟨T, h1, h2, h3, h4⟩ := hL j hj
      exact ⟨T, h1, h2, isPlanarOver_map _ _ _ (hφ.2.1.mdifferentiable (by simp)) h3,
        agreesOff_map _ _ _ h4⟩
  simpa only [hq] using h

end FurtherTheorems.GraphLikeBasis
