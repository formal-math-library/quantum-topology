/-
Diffeomorphisms of the boundary of a 4-manifold that extend over it.
-/
import Canon.Lemmas.Manifold.CollarUniqueCorners
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy

/-!
# Extension of boundary diffeomorphisms

Let `j : M → W` be a smooth map of a 3-manifold onto the boundary of a compact 4-manifold, an
injective immersion. The diffeomorphisms of `M` which are restrictions of diffeomorphisms of `W`
form a group, contain the diffeomorphisms isotopic to the identity, and have extensions which are
products on a given collar.

## Main definitions

* `HandleCalculus.IsBoundaryMap j`: `j` is a smooth injective immersion onto the boundary.
* `HandleCalculus.Extends j φ`: the diffeomorphism `φ` of the boundary extends.

## Main results

* `HandleCalculus.IsBoundaryMap.extends_of_isotopic`
* `HandleCalculus.Extends.exists_product_extension`
* `HandleCalculus.IsBoundaryMap.extends_iff_of_diffeomorph`
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- `j` is a smooth injective immersion of the 3-manifold `M` onto the boundary of `W`. -/
structure IsBoundaryMap [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] (j : M → W) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j
  /-- The map is injective. -/
  injective : Injective j
  /-- The differential of the map is injective. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x)
  /-- The image is the boundary. -/
  range_eq : range j = (𝓡∂ 4).boundary W

/-- The diffeomorphism `φ` of the boundary extends to a diffeomorphism of `W`. -/
def Extends (j : M → W) (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop :=
  ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, ∀ x, Φ (j x) = j (φ x)

namespace Extends

variable {j : M → W} {φ ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The identity extends. -/
theorem refl (j : M → W) : Extends j (Diffeomorph.refl (𝓡 3) M ∞) :=
  ⟨Diffeomorph.refl (𝓡∂ 4) W ∞, fun _ => rfl⟩

/-- Composites of diffeomorphisms which extend do extend. -/
theorem trans (hφ : Extends j φ) (hψ : Extends j ψ) : Extends j (φ.trans ψ) := by
  obtain ⟨Φ, hΦ⟩ := hφ
  obtain ⟨Ψ, hΨ⟩ := hψ
  refine ⟨Φ.trans Ψ, fun x => ?_⟩
  change Ψ (Φ (j x)) = j (ψ (φ x))
  rw [hΦ, hΨ]

/-- The inverse of a diffeomorphism which extends does extend. -/
theorem symm (hφ : Extends j φ) : Extends j φ.symm := by
  obtain ⟨Φ, hΦ⟩ := hφ
  refine ⟨Φ.symm, fun x => ?_⟩
  have h : j x = Φ (j (φ.symm x)) := by rw [hΦ, φ.apply_symm_apply]
  rw [h, Φ.symm_apply_apply]

/-- A diffeomorphism with the same values extends as well. -/
theorem congr (hφ : Extends j φ) (h : ∀ x, φ x = ψ x) : Extends j ψ := by
  obtain ⟨Φ, hΦ⟩ := hφ
  exact ⟨Φ, fun x => by rw [hΦ, h]⟩

/-- If `φ` followed by a diffeomorphism which extends does extend, so does `φ`. -/
theorem of_trans_right (h : Extends j (φ.trans ψ)) (hψ : Extends j ψ) : Extends j φ :=
  (h.trans hψ.symm).congr fun x => ψ.symm_apply_apply (φ x)

/-- If a diffeomorphism which extends followed by `ψ` does extend, so does `ψ`. -/
theorem of_trans_left (h : Extends j (φ.trans ψ)) (hφ : Extends j φ) : Extends j ψ :=
  (hφ.symm.trans h).congr fun x => congrArg ψ (φ.apply_symm_apply x)

end Extends

variable [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [T2Space W] [CompactSpace W] {j : M → W}

namespace IsBoundaryMap

omit [T2Space W] [CompactSpace W] in
/-- The values are boundary points. -/
theorem isBoundaryPoint (hj : IsBoundaryMap j) (x : M) : (𝓡∂ 4).IsBoundaryPoint (j x) := by
  change j x ∈ (𝓡∂ 4).boundary W
  rw [← hj.range_eq]
  exact mem_range_self x

omit [CompactSpace W] in
/-- The source of the map is Hausdorff. -/
theorem t2Space (hj : IsBoundaryMap j) : T2Space M :=
  T2Space.of_injective_continuous hj.injective hj.contMDiff.continuous

/-- A collar on the boundary given by the map. -/
theorem exists_collar [CompactSpace M] (hj : IsBoundaryMap j) :
    ∃ c : EuclideanHalfSpace 1 × M → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c ∧ Injective c ∧
      ∀ x, c (halfLineMk 0, x) = j x :=
  Manifold.exists_collar_of_embedding (m := 3) hj.contMDiff hj.injective hj.isBoundaryPoint
    hj.injective_mfderiv

/-- A diffeomorphism of the boundary isotopic to the identity extends. -/
theorem extends_of_isotopic [CompactSpace M] (hj : IsBoundaryMap j) {U : Set M}
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hφ : Canon.IsIsotopicToIdIn (𝓡 3) U φ) : Extends j φ := by
  obtain ⟨F, hF, hF', hF0, hF1, -⟩ := hφ
  obtain ⟨c, hc, hci, hc0⟩ := hj.exists_collar
  let θ : ℝ → ℝ := fun t => 1 - Real.smoothTransition t
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.sub Real.smoothTransition.contDiff
  have hco : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × M => θ (halfLineCoord q.1)) :=
    (hθ.contMDiff.comp contMDiff_halfLineCoord).comp contMDiff_fst
  let Θ : EuclideanHalfSpace 1 × M → EuclideanHalfSpace 1 × M := fun q =>
    (q.1, F (θ (halfLineCoord q.1)) q.2)
  let Θ' : EuclideanHalfSpace 1 × M → EuclideanHalfSpace 1 × M := fun q =>
    (q.1, (F (θ (halfLineCoord q.1))).symm q.2)
  have hfar : ∀ t : ℝ, 1 ≤ t → θ t = 0 := fun t ht => by
    simp [θ, Real.smoothTransition.one_of_one_le ht]
  have hΘR : ∀ q : EuclideanHalfSpace 1 × M, 1 ≤ halfLineCoord q.1 → Θ q = q := fun q hq => by
    simp [Θ, hfar _ hq, hF0]
  have hΘ'R : ∀ q : EuclideanHalfSpace 1 × M, 1 ≤ halfLineCoord q.1 → Θ' q = q := fun q hq => by
    refine Prod.ext rfl ?_
    change (F (θ (halfLineCoord q.1))).symm q.2 = q.2
    rw [hfar _ hq]
    conv_lhs => rw [← hF0 q.2]
    exact (F 0).symm_apply_apply q.2
  refine ⟨collarConjDiffeomorph hc hci (Θ := Θ) (Θ' := Θ')
    (contMDiff_fst.prodMk (hF.comp (hco.prodMk contMDiff_snd)))
    (contMDiff_fst.prodMk (hF'.comp (hco.prodMk contMDiff_snd))) hΘR hΘ'R
    (fun q => by simp [Θ, Θ']) (fun q => by simp [Θ, Θ']), fun x => ?_⟩
  rw [collarConjDiffeomorph_apply, ← hc0, collarConj_apply hci, ← hc0]
  simp [Θ, θ, hF1]

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ M] [T2Space W] [CompactSpace W] in
/-- The extension property is invariant under a diffeomorphism `D` of 4-manifolds carrying one
boundary map to the other through the diffeomorphism `d`. -/
theorem extends_iff_of_diffeomorph {W' : Type} [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 4) W'] {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {j' : M' → W'}
    (D : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (d : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hd : ∀ x, D (j x) = j' (d x))
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Extends j φ ↔ Extends j' ((d.symm.trans φ).trans d) := by
  have hd' : ∀ y, D.symm (j' y) = j (d.symm y) := fun y => by
    rw [show j' y = D (j (d.symm y)) by rw [hd, d.apply_symm_apply], D.symm_apply_apply]
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨(D.symm.trans Φ).trans D, fun y => ?_⟩
    change D (Φ (D.symm (j' y))) = j' (d (φ (d.symm y)))
    rw [hd', hΦ, hd]
  · rintro ⟨Φ, hΦ⟩
    refine ⟨(D.trans Φ).trans D.symm, fun x => ?_⟩
    change D.symm (Φ (D (j x))) = j (φ x)
    rw [hd, hΦ, hd']
    simp

/-- A diffeomorphism of 4-manifolds restricts to a diffeomorphism of their boundaries. -/
theorem exists_boundary_diffeomorph [CompactSpace M] {W' : Type} [TopologicalSpace W']
    [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W'] [T2Space W']
    [CompactSpace W'] {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [CompactSpace M']
    {j' : M' → W'} (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j')
    (D : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W') :
    ∃ d : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', ∀ x, D (j x) = j' (d x) := by
  have key : ∀ {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace 4) V]
      {V' : Type} [TopologicalSpace V'] [ChartedSpace (EuclideanHalfSpace 4) V']
      [IsManifold (𝓡∂ 4) ∞ V'] [T2Space V'] [CompactSpace V']
      {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      {N' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
      [IsManifold (𝓡 3) ∞ N'] [CompactSpace N'] {i : N → V} {i' : N' → V'}
      (E : V ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ V') (hi : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ i) (hi' : IsBoundaryMap i')
      (h : ∀ x, ∃ y, i' y = E (i x)),
      ∃ e : N → N', ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧ ∀ x, i' (e x) = E (i x) := by
    intro V _ _ V' _ _ _ _ _ N _ _ N' _ _ _ _ i i' E hi hi' h
    obtain ⟨c, hc, hci, hc0⟩ := hi'.exists_collar
    choose e he using h
    refine ⟨e, fun x => ?_, he⟩
    have hp : c (halfLineMk 0, e x) = E (i x) := (hc0 _).trans (he x)
    have hloc := hc (halfLineMk 0, e x)
    have hinv : ContMDiffAt (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡 3)) ∞ hloc.localInverse (E (i x)) := by
      rw [← hp]
      exact hloc.localInverse_contMDiffAt
    refine (contMDiffAt_snd.comp x
      (hinv.comp x (E.contMDiff.comp hi).contMDiffAt)).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ z in 𝓝 x, E (i z) ∈ hloc.localInverse.source :=
      (E.continuous.comp hi.continuous).continuousAt.eventually_mem
        (hloc.localInverse.open_source.mem_nhds (by
          change E (i x) ∈ hloc.localInverse.source
          rw [← hp]
          exact hloc.localInverse_mem_source))
    filter_upwards [hev] with z hz
    have h1 : c (hloc.localInverse (E (i z))) = E (i z) := hloc.localInverse_right_inv hz
    have h2 : hloc.localInverse (E (i z)) = (halfLineMk 0, e z) :=
      hci (h1.trans ((hc0 _).trans (he z)).symm)
    simp only [comp_apply, h2]
  have hb : ∀ x, D (j x) ∈ range j' := fun x => by
    rw [hj'.range_eq, ← D.image_boundary (by simp)]
    exact mem_image_of_mem _ (hj.isBoundaryPoint x)
  have hb' : ∀ y, D.symm (j' y) ∈ range j := fun y => by
    rw [hj.range_eq, ← D.symm.image_boundary (by simp)]
    exact mem_image_of_mem _ (hj'.isBoundaryPoint y)
  obtain ⟨e, he, hje⟩ := key D hj.contMDiff hj' hb
  obtain ⟨e', he', hje'⟩ := key D.symm hj'.contMDiff hj hb'
  refine ⟨⟨⟨e, e', fun x => hj.injective ?_, fun y => hj'.injective ?_⟩, he, he'⟩,
    fun x => (hje x).symm⟩
  · rw [hje', hje, D.symm_apply_apply]
  · rw [hje, hje', D.apply_symm_apply]

end IsBoundaryMap

omit [CompactSpace W] in
/-- An extension can be made a product on a given collar. -/
theorem Extends.exists_product_extension [CompactSpace M] (hj : IsBoundaryMap j)
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hφ : Extends j φ) {c : EuclideanHalfSpace 1 × M → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) (hci : Injective c)
    (hc0 : ∀ x, c (halfLineMk 0, x) = j x) :
    ∃ (Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (ε : ℝ), 0 < ε ∧
      ∀ p : EuclideanHalfSpace 1 × M, halfLineCoord p.1 < ε → Φ (c p) = c (p.1, φ p.2) := by
  have : T2Space M := hj.t2Space
  obtain ⟨Φ₀, hΦ₀⟩ := hφ
  let P := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr φ.symm
  let c₂ : EuclideanHalfSpace 1 × M → W := Φ₀ ∘ c ∘ P
  have hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c₂ := fun p =>
    IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (P.isLocalDiffeomorph p) (hc _))
      (Φ₀.isLocalDiffeomorph _)
  have hc₂i : Injective c₂ := Φ₀.injective.comp (hci.comp P.injective)
  have h0 : ∀ x, c₂ (halfLineMk 0, x) = c (halfLineMk 0, x) := fun x => by
    change Φ₀ (c (halfLineMk 0, φ.symm x)) = c (halfLineMk 0, x)
    rw [hc0, hc0, hΦ₀, φ.apply_symm_apply]
  obtain ⟨Θ, ε, hε, hΘ, -, -⟩ := Manifold.exists_diffeomorph_comp_collar_eq_of_boundary hc₂ hc₂i hc
    hci h0 one_pos (fun p hp => absurd hp (by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact notMem_empty _))
  refine ⟨Φ₀.trans Θ, ε, hε, fun p hp => ?_⟩
  have h1 := hΘ (p.1, φ p.2) hp
  have h2 : c₂ (p.1, φ p.2) = Φ₀ (c p) := by
    change Φ₀ (c (p.1, φ.symm (φ p.2))) = Φ₀ (c p)
    rw [φ.symm_apply_apply]
  rw [h2] at h1
  exact h1

end HandleCalculus
