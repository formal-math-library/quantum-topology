/-
A cylinder which continues a bordism inside a larger manifold, cut along a level.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorCoordinates
import Canon.Lemmas.Bordism.BentCylinderLoop
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LevelProfiles

/-!
# Outer cylinders

A bordism `H` lies in a manifold, and the cylinder over its outgoing end continues it outside.  A
function on the manifold which is negative on the bordism cuts the cylinder, and the bordism with
the inner part of the cylinder is the sublevel set of the function.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsOuterCylinder o κ μ`: the cylinder continues the bordism.
* `FurtherTheorems.GraphLikeBasis.outerMap β θ`: the cylinder on the lines of a collar.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsOuterCylinder.exists_cut`: the cut of the cylinder.
* `FurtherTheorems.GraphLikeBasis.IsOuterCylinder.exists_map`: the bordism with the inner part of the
  cylinder in the manifold.
* `FurtherTheorems.GraphLikeBasis.exists_isOuterCylinder`: a collar continued outside gives such a
  cylinder.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Function Filter

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

open FieldTheoryResults.Orbifold.Rigidity (saturate contDiff_saturate saturate_of_le_one saturate_of_two_le
  deriv_saturate_pos)

variable {m : ℕ} {E S : ClosedOrientedManifold m} {H : BordismB E S}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Type*} [TopologicalSpace B]
  {I : ModelWithCorners ℝ V B} {W : Type*} [TopologicalSpace W] [ChartedSpace B W]
  [IsManifold I 1 W]

/-- The cylinder over the outgoing end of the bordism `H`, mapped by `μ`, continues the bordism,
mapped by `κ`, outside. -/
structure IsOuterCylinder (o : Manifold.Orientation I W) (κ : H.carrier → W)
    (μ : (cylinder S).carrier → W) : Prop where
  /-- The cylinder is mapped smoothly. -/
  contMDiff : ContMDiff (𝓡∂ (m + 1)) I ∞ μ
  /-- The cylinder is mapped injectively. -/
  injective : Injective μ
  /-- The cylinder is immersed, with its orientation, below its outgoing end. -/
  preservesAt : ∀ z, ((cylinderDiffeomorph S z).1 : ℝ) < 1 →
    (cylinder S).orientation.PreservesAt o μ z
  /-- The cylinder meets the bordism in its incoming end. -/
  eq_iff : ∀ w z, κ w = μ z ↔ ∃ y, w = H.outCollar (Manifold.halfLineMk 0, y) ∧
    z = (cylinder S).inCollar (Manifold.halfLineMk 0, y)
  /-- The collars of the common end fit together. -/
  isLocalDiffeomorphAt_bicollar : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞
    (bicollar H (cylinder S) κ μ) (0, y)

namespace IsOuterCylinder

variable {o : Manifold.Orientation I W} {κ : H.carrier → W} {μ : (cylinder S).carrier → W}
  (hμ : IsOuterCylinder o κ μ)
include hμ

/-- **A function cuts an outer cylinder.**  If a function is a negative constant on the incoming end
and positive on the outgoing end, and zero is a regular value, then the cylinder is a gluing of the
parts where the function is at most zero and at least zero. -/
theorem exists_cut {h : W → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ w, h w = 0 → mfderiv I 𝓘(ℝ, ℝ) h w ≠ 0) {a : ℝ} (ha : 0 < a)
    (h0 : ∀ y, h (μ ((cylinder S).inEnd y)) = -a) (h1 : ∀ y, 0 < h (μ ((cylinder S).outEnd y))) :
    ∃ (T : ClosedOrientedManifold m) (D : BordismB S T) (C : BordismB T S)
      (l₁ : D.carrier → (cylinder S).carrier) (l₂ : C.carrier → (cylinder S).carrier),
      BordismB.IsGluing D C (cylinder S) l₁ l₂ ∧ ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ l₁ ∧
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ l₂ ∧
      D.orientation.Preserves (cylinder S).orientation l₁ ∧
      C.orientation.Preserves (cylinder S).orientation l₂ ∧
      range l₁ = {z | h (μ z) ≤ 0} ∧ range l₂ = {z | 0 ≤ h (μ z)} := by
  have hg : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (h ∘ μ) := hh.comp hμ.contMDiff
  obtain ⟨b, hb, hbh⟩ := isCompact_univ.exists_forall_le'
    (f := fun y => h (μ ((cylinder S).outEnd y))) (a := 0)
    (hg.continuous.comp ((cylinder S).isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (Continuous.prodMk_right _))).continuousOn fun y _ => h1 y
  obtain ⟨ψ, hψ, hψ', hψa, hψ0, hψb⟩ := exists_increasing_values ha hb
  have hψm : StrictMono ψ := strictMono_of_deriv_pos hψ'
  set φ : ℝ → ℝ := fun s => saturate (ψ s + 1) / 2 with hφ
  have hφs : ContDiff ℝ ∞ φ := (contDiff_saturate.comp (hψ.add contDiff_const)).div_const 2
  have hφ0 : φ 0 = 1 / 2 := by
    show saturate (ψ 0 + 1) / 2 = 1 / 2
    rw [hψ0, zero_add, saturate_of_le_one le_rfl]
  have hφ1 : ∀ s, φ s ≤ 1 / 2 ↔ s ≤ 0 := fun s => by
    show saturate (ψ s + 1) / 2 ≤ 1 / 2 ↔ s ≤ 0
    rw [div_le_div_iff_of_pos_right two_pos, saturate_le_one_iff, add_le_iff_nonpos_left]
    exact Iff.trans (by rw [hψ0]) (hψm.le_iff_le (a := s) (b := 0))
  have hφ2 : ∀ s, 1 / 2 ≤ φ s ↔ 0 ≤ s := fun s => by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · by_contra hn
      rw [not_le] at hn
      have h1 : ψ s + 1 < 1 := by linarith [hψm hn]
      have h2 : φ s = (ψ s + 1) / 2 := congrArg (· / 2) (saturate_of_le_one h1.le)
      linarith
    · rcases hs.eq_or_lt with rfl | hs
      · exact hφ0.ge
      · exact (lt_of_not_ge fun h' => not_le.2 hs ((hφ1 s).1 h')).le
  obtain ⟨d, hd, hφd⟩ : ∃ d ≠ 0, HasDerivAt φ d 0 := by
    have h2 : HasDerivAt (fun s : ℝ => ψ s + 1) (deriv ψ 0) 0 :=
      (hψ.differentiable (by simp) 0).hasDerivAt.add_const 1
    have h3 : HasDerivAt saturate (deriv saturate 1) ((fun s : ℝ => ψ s + 1) 0) := by
      show HasDerivAt saturate (deriv saturate 1) (ψ 0 + 1)
      rw [hψ0, zero_add]
      exact (contDiff_saturate.differentiable (by simp) 1).hasDerivAt
    exact ⟨_, (div_pos (mul_pos (deriv_saturate_pos one_lt_two) (hψ' 0)) two_pos).ne',
      (HasDerivAt.comp (h₂ := saturate) 0 h3 h2).div_const 2⟩
  have hcrit : ∀ z, φ (h (μ z)) = 1 / 2 →
      ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (φ ∘ h ∘ μ) z := fun z hz hc => by
    have hz0 : h (μ z) = 0 := le_antisymm ((hφ1 _).1 hz.le) ((hφ2 _).1 hz.ge)
    have hz1 : ((cylinderDiffeomorph S z).1 : ℝ) < 1 := by
      refine lt_of_le_of_ne (cylinderDiffeomorph S z).1.2.2 fun he => ?_
      have h2 := h1 (cylinderDiffeomorph S z).2
      rw [show (cylinder S).outEnd (cylinderDiffeomorph S z).2 = z from
        (cylinderDiffeomorph S).injective (Prod.ext (Subtype.ext
          (((cylinderOutCollar_fst _).trans (by simp [collarProfile])).trans he.symm)) rfl),
        hz0] at h2
      exact lt_irrefl _ h2
    obtain ⟨A, hA, -⟩ := hμ.preservesAt z hz1
    refine hreg _ hz0 (ContinuousLinearMap.ext fun v => ?_)
    have hd1 : HasMFDerivAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (φ ∘ h ∘ μ) z _ :=
      HasMFDerivAt.comp z (hz0 ▸ hφd.hasFDerivAt.hasMFDerivAt)
        (((hh _).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
          ((hμ.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt)
    let Λ : TangentSpace I (μ z) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h (μ z)
    have hd2 : Λ (mfderiv (𝓡∂ (m + 1)) I μ z (A.symm v)) * d = 0 :=
      DFunLike.congr_fun (hd1.mfderiv.symm.trans hc.2) (A.symm v)
    rw [← hA, A.apply_symm_apply] at hd2
    exact (mul_eq_zero.1 hd2).resolve_right hd
  obtain ⟨T, D, C, l₁, l₂, hl, ⟨hl₁, -⟩, ⟨hl₂, -⟩, ⟨ho₁, ho₂⟩, ⟨hr₁, hr₂⟩, -, -⟩ :=
    exists_cut_of_regular_level (W := cylinder S) (φ ∘ h ∘ μ) (hφs.contMDiff.comp hg)
      (fun y => by
        show saturate (ψ (h (μ ((cylinder S).inEnd y))) + 1) / 2 = 0
        rw [h0, hψa, neg_add_cancel, saturate_of_le_one zero_le_one, zero_div])
      (fun y => by
        show saturate (ψ (h (μ ((cylinder S).outEnd y))) + 1) / 2 = 1
        rw [saturate_of_two_le, div_self two_ne_zero]
        have := hψm.monotone (hbh y (mem_univ y))
        rw [hψb] at this
        linarith)
      (c := 1 / 2) (by norm_num) (by norm_num) hcrit
  exact ⟨T, D, C, l₁, l₂, hl, hl₁, hl₂, ho₁, ho₂, hr₁.trans (Set.ext fun z => hφ1 _),
    hr₂.trans (Set.ext fun z => hφ2 _)⟩

/-- **The bordism with a part of its outer cylinder** lies in the manifold: the maps of the bordism
and of the cylinder fit together on every gluing. -/
theorem exists_map (hκ : ContMDiff (𝓡∂ (m + 1)) I ∞ κ) (hκi : Injective κ)
    (hκo : H.orientation.Preserves o κ) {T : ClosedOrientedManifold m} {D : BordismB S T}
    {C : BordismB T S} {l₁ : D.carrier → (cylinder S).carrier}
    {l₂ : C.carrier → (cylinder S).carrier} (hl : BordismB.IsGluing D C (cylinder S) l₁ l₂)
    (hls : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ l₁)
    (hlo : D.orientation.Preserves (cylinder S).orientation l₁)
    (hl1 : ∀ w, ((cylinderDiffeomorph S (l₁ w)).1 : ℝ) < 1) {X : BordismB E T}
    {j₁ : H.carrier → X.carrier} {j₂ : D.carrier → X.carrier}
    (hj : BordismB.IsGluing H D X j₁ j₂) :
    ∃ ν : X.carrier → W, ContMDiff (𝓡∂ (m + 1)) I ∞ ν ∧ Injective ν ∧
      X.orientation.Preserves o ν ∧ range ν = range κ ∪ μ '' range l₁ ∧
      (∀ w, ν (j₁ w) = κ w) ∧ ∀ w, ν (j₂ w) = μ (l₁ w) := by
  obtain ⟨ε, hε, hin⟩ := hl.exists_inCollar
  have hin0 : ∀ y, l₁ (D.inCollar (Manifold.halfLineMk 0, y)) =
      (cylinder S).inCollar (Manifold.halfLineMk 0, y) := fun y =>
    hin _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)
  have hf : ∀ y, κ (H.outCollar (Manifold.halfLineMk 0, y)) =
      (μ ∘ l₁) (D.inCollar (Manifold.halfLineMk 0, y)) := fun y => by
    rw [comp_apply, hin0]
    exact (hμ.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hbic : ∀ y, bicollar H D κ (μ ∘ l₁) =ᶠ[𝓝 ((0 : ℝ), y)] bicollar H (cylinder S) κ μ :=
    fun y => by
    filter_upwards [(continuous_fst.continuousAt (x := ((0 : ℝ), y))).eventually_lt
      continuousAt_const hε] with p hp
    unfold bicollar
    split_ifs with h0
    · rfl
    · rw [comp_apply, hin]
      exact (Manifold.halfLineCoord_mk_of_nonneg (not_le.1 h0).le).trans_lt hp
  have hb : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ (bicollar H D κ (μ ∘ l₁)) (0, y) :=
    fun y => Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hμ.isLocalDiffeomorphAt_bicollar y) (hbic y).symm
  have hμl : ContMDiff (𝓡∂ (m + 1)) I ∞ (μ ∘ l₁) := hμ.contMDiff.comp hls
  have hs := hj.contMDiff_desc hf hκ hμl fun y => (hb y).contMDiffAt
  refine ⟨hj.desc κ (μ ∘ l₁), hs, hj.injective_desc hf hκi
    (hμ.injective.comp hl.injective_left) fun w₁ w₂ h => ?_,
    hj.preserves_desc hf (fun x => (hs x).mdifferentiableAt (by simp)) hκo (fun w => ?_) hb,
    (hj.range_desc hf).trans (by rw [range_comp]), hj.desc_left _ _, hj.desc_right hf⟩
  · obtain ⟨y, h1, h2⟩ := (hμ.eq_iff _ _).1 h
    exact ⟨y, h1, hl.injective_left (h2.trans (hin0 y).symm)⟩
  · exact (hμ.preservesAt _ (hl1 w)).comp (hlo w)
      ((hμ.contMDiff _).mdifferentiableAt (by simp)) ((hls w).mdifferentiableAt (by simp))

end IsOuterCylinder

/-- The cylinder sent along the lines of the continued collar `β`, with the depth `θ`. -/
def outerMap (β : ℝ × S.carrier → W) (θ : ℝ → ℝ) (z : (cylinder S).carrier) : W :=
  β (-θ (cylinderDiffeomorph S z).1, (cylinderDiffeomorph S z).2)

omit [TopologicalSpace W] in
/-- The incoming end has the first depth. -/
theorem outerMap_inEnd (β : ℝ × S.carrier → W) (θ : ℝ → ℝ) (y : S.carrier) :
    outerMap β θ ((cylinder S).inEnd y) = β (-θ 0, y) :=
  congrArg (fun q : S.carrier × Icc (0 : ℝ) 1 => β (-θ q.2, q.1))
    (cylinderDiffeomorphSwap_inEnd S y)

omit [TopologicalSpace W] in
/-- The outgoing end has the last depth. -/
theorem outerMap_outEnd (β : ℝ × S.carrier → W) (θ : ℝ → ℝ) (y : S.carrier) :
    outerMap β θ ((cylinder S).outEnd y) = β (-θ 1, y) :=
  congrArg (fun q : S.carrier × Icc (0 : ℝ) 1 => β (-θ q.2, q.1))
    (cylinderDiffeomorphSwap_outEnd S y)

/-- The reflection of the lines of a product with the line. -/
def reflectLines (S : ClosedOrientedManifold m) :
    (ℝ × S.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × S.carrier) :=
  (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr (Diffeomorph.refl (𝓡 m) _ ∞)

/-- The reflection reverses the orientation. -/
theorem preservesAt_reflectLines (p : ℝ × S.carrier) :
    (Manifold.lineOrientation.prod S.orientation).PreservesAt
      (-(Manifold.lineOrientation.prod S.orientation)) (reflectLines S) p := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) p.1 := (hasDerivAt_id _).neg
  rw [← Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.PreservesAt.prodMap
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hneg (by norm_num) _)
    (Manifold.Orientation.preservesAt_id S.orientation p.2)
    hneg.differentiableAt.mdifferentiableAt mdifferentiableAt_id

/-- **A continued collar gives an outer cylinder.** -/
theorem exists_isOuterCylinder {o : Manifold.Orientation I W} {κ : H.carrier → W}
    (hκ : Injective κ) {β : ℝ × S.carrier → W} {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ p : ℝ × S.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β p)
    (hβi : InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : ℝ × S.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod S.orientation).PreservesAt (-o) β p)
    (hβκ : ∀ s, 0 ≤ s → s < δ → ∀ y, β (s, y) = κ (H.outCollar (Manifold.halfLineMk s, y)))
    (hβr : ∀ p : ℝ × S.carrier, |p.1| < δ → (β p ∈ range κ ↔ 0 ≤ p.1)) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ u, 0 < deriv θ u) ∧ θ 0 = 0 ∧ (∀ u, |θ u| < δ) ∧
      IsOuterCylinder o κ (outerMap β θ) := by
  obtain ⟨b, hb⟩ := exists_isCylinderReparam
  obtain ⟨ψ, hψ, hψ', hψi, hψI⟩ := GilmerMasbaum.exists_squash (A := -δ) (a := -(δ / 2))
    (b := δ / 2) (B := δ) (by linarith) (by linarith) (by linarith)
  set θ : ℝ → ℝ := ψ ∘ b with hθ
  have hθs : ContDiff ℝ ∞ θ := hψ.comp hb.contDiff
  have hθ' : ∀ u, 0 < deriv θ u := fun u => by
    rw [hθ, deriv_comp u (hψ.differentiable (by simp) _) (hb.contDiff.differentiable (by simp) _)]
    exact mul_pos (hψ' _) (hb.deriv_pos u)
  have hθm : StrictMono θ := strictMono_of_deriv_pos hθ'
  have hθδ : ∀ u, |θ u| < δ := fun u => abs_lt.2 (hψI _)
  have hθ0 : θ 0 = 0 := by
    rw [hθ, comp_apply, hb.apply_zero, hψi 0 ⟨by linarith, by linarith⟩]
  have hθp : ∀ t, 0 ≤ t → t ≤ 1 / 14 → t ≤ δ / 2 → θ (collarProfile t) = t := fun t h0 h1 h2 => by
    rw [hθ, comp_apply, hb.apply_collarProfile h0 h1, hψi t ⟨by linarith, h2⟩]
  have hθn : ∀ u y, |((-θ u, y) : ℝ × S.carrier).1| < δ := fun u y => by
    rw [abs_neg]
    exact hθδ u
  set G : ℝ × S.carrier → W := β ∘ reflectLines S with hG
  have hGd : ∀ p : ℝ × S.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ G p := fun p hp =>
    IsLocalDiffeomorphAt.comp _ _ ((reflectLines S).isLocalDiffeomorph p)
      (hβ _ (show |(-p.1)| < δ by rwa [abs_neg]))
  have hGo : ∀ p : ℝ × S.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod S.orientation).PreservesAt o G p := fun p hp => by
    have h1 : |(reflectLines S p).1| < δ := show |(-p.1)| < δ by rwa [abs_neg]
    exact (Manifold.Orientation.preservesAt_neg_left_iff.2 (hβo _ h1)).comp
      (preservesAt_reflectLines p) ((hβ _ h1).mdifferentiableAt (by simp))
      (((reflectLines S).isLocalDiffeomorph p).mdifferentiableAt (by simp))
  have hfst : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞
      fun z => ((cylinderDiffeomorph S z).1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp (cylinderDiffeomorph S).contMDiff)
  have hcoord : ContMDiff (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      fun z => (θ (cylinderDiffeomorph S z).1, (cylinderDiffeomorph S z).2) :=
    (hθs.contMDiff.comp hfst).prodMk (contMDiff_snd.comp (cylinderDiffeomorph S).contMDiff)
  have hin1 : ∀ p, ((cylinderDiffeomorph S ((cylinder S).inCollar p)).1 : ℝ) =
      collarProfile (Manifold.halfLineCoord p.1) := cylinderInCollar_fst
  have hout : ∀ s, 0 ≤ s → ∀ y, outerMap β θ ((cylinder S).inCollar
      (Manifold.halfLineMk s, y)) = β (-θ (collarProfile s), y) := fun s h0 y => by
    rw [outerMap, hin1, Manifold.halfLineCoord_mk_of_nonneg h0]
    rfl
  have hzero : ∀ y, outerMap β θ ((cylinder S).inCollar (Manifold.halfLineMk 0, y)) =
      κ (H.outCollar (Manifold.halfLineMk 0, y)) := fun y => by
    rw [hout 0 le_rfl, collarProfile_zero, hθ0, neg_zero, hβκ 0 le_rfl hδ]
  refine ⟨θ, hθs, hθ', hθ0, hθδ, fun z => ?_, fun z z' h => ?_, fun z hz => ?_, fun w z => ?_,
    fun y => ?_⟩
  · exact (hGd _ (hθδ _)).contMDiffAt.comp z (hcoord z)
  · have h1 := hβi (hθn _ _) (hθn _ _) h
    exact (cylinderDiffeomorph S).injective (Prod.ext (Subtype.ext
      (hθm.injective (neg_injective (Prod.mk.inj h1).1))) (Prod.mk.inj h1).2)
  · exact (hGo _ (hθδ _)).comp ((preservesAt_heightMap hθs hθ' hz).comp
      (preserves_cylinderDiffeomorph S z)
      ((hθs.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)).prodMk
        contMDiff_snd _ |>.mdifferentiableAt (by simp))
      (((cylinderDiffeomorph S).contMDiff z).mdifferentiableAt (by simp)))
      ((hGd _ (hθδ _)).mdifferentiableAt (by simp)) ((hcoord z).mdifferentiableAt (by simp))
  · refine ⟨fun h => ?_, ?_⟩
    · have h1 : 0 ≤ -θ (cylinderDiffeomorph S z).1 := (hβr _ (hθn _ _)).1 ⟨w, h⟩
      have h2 : ((cylinderDiffeomorph S z).1 : ℝ) = 0 :=
        le_antisymm (hθm.le_iff_le.1 (by rw [hθ0]; linarith)) (cylinderDiffeomorph S z).1.2.1
      have h3 : z = (cylinder S).inCollar (Manifold.halfLineMk 0, (cylinderDiffeomorph S z).2) :=
        (cylinderDiffeomorph S).injective (Prod.ext (Subtype.ext (h2.trans
          ((hin1 _).trans (by simp [collarProfile])).symm)) rfl)
      refine ⟨_, hκ (h.trans ?_), h3⟩
      rw [← hzero, ← h3]
    · rintro ⟨y, rfl, rfl⟩
      exact (hzero y).symm
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hGd (0, y) (by simpa using hδ)) ?_
    have hε : 0 < min (1 / 14) (δ / 2) := lt_min (by norm_num) (by linarith)
    have hev : ∀ᶠ p : ℝ × S.carrier in 𝓝 (0, y), |p.1| < min (1 / 14) (δ / 2) :=
      continuous_fst.abs.continuousAt.eventually_lt continuousAt_const (by rwa [abs_zero])
    filter_upwards [hev] with p hp
    have h1 : |p.1| < δ := hp.trans_le ((min_le_right _ _).trans (by linarith))
    show β (-p.1, p.2) = _
    unfold bicollar
    split_ifs with h0
    · exact hβκ _ (neg_nonneg.2 h0) ((neg_le_abs _).trans_lt h1) _
    · rw [hout _ (not_le.1 h0).le, hθp _ (not_le.1 h0).le
        ((le_abs_self _).trans (hp.le.trans (min_le_left _ _)))
        ((le_abs_self _).trans (hp.le.trans (min_le_right _ _)))]

end FurtherTheorems.GraphLikeBasis
