import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Skein.InwardSurjection
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Lemmas.Skein.InteriorModule
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components

/-!
# The skein algebra of a surface with boundary

A framed link in a thickened surface is a family of curves with a vector field along them for
`Canon.SkeinAlgebra`, and a family of annuli for `Skein.SkeinAlgebra`. The curves may touch the
boundary of the surface, the annuli may not. Both algebras are the same as for the interior of the
surface, so thickening the curves that lie in the interior gives an isomorphism between them.

## Main results

* `Published.Links.BoundarySkein.skeinAlgebraEquiv`: the isomorphism.
* `Published.Links.BoundarySkein.skeinAlgebraEquiv_mk`: it thickens links in the interior.
* `Published.Links.BoundarySkein.skeinAlgebraEquiv_skein`: it takes the skein of a simple closed
  curve to the class of the curve.
-/

noncomputable section

open Set Function Skein Skein.OtherBridge
open scoped Manifold ContDiff

namespace Published.Links.BoundarySkein

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Module

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- Thickening links in the interior along their framings extends to a linear map between the skein
modules of a manifold with boundary. -/
theorem exists_linearMap_thickens (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃ Φ : Canon.SkeinModule o.toOther R A →ₗ[R] SkeinModule o R A, ∀ L U, IsInterior L →
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U →
        Φ (Canon.SkeinModule.mk o.toOther R A L) = SkeinModule.mk o R A U := by
  let q : LinkClass I M → SkeinModule o R A := fun c =>
    (skeinSubmodule o R A).mkQ (Finsupp.single c 1)
  have hinv : Canon.FramedLink.IsInteriorInvariant fun L : Canon.FramedLink I M =>
      q (linkClass L) := fun L L' e r Φ hΦ hint h0 h1 =>
    congrArg q (linkClass_eq_of_family e r Φ hΦ.1 (fun u _ => hΦ.2 u)
      (fun i u _ t => hint i (u, t)) h0 h1)
  obtain ⟨f, hf, hfint⟩ := hinv.exists_extension
  have hfi : ∀ L U, IsInterior L → linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U →
      f L = SkeinModule.mk o R A U := fun L U hL h =>
    (hfint L fun i t => hL _ (L.proj_band_mem_image i t)).trans (congrArg q h)
  have hpush : ∀ {K : Set M}, IsCompact K → ∃ g : ℝ → M → M, ∃ hg : Canon.IsInwardFamily I g,
      ∀ L : Canon.FramedLink I M, L.image ⊆ K → IsInterior (pushedLink hg L) := fun hK => by
    obtain ⟨g, hg, hgK⟩ := Canon.exists_inward_family (I := I) hK
    refine ⟨g, hg, fun L hL x hx => ?_⟩
    rw [pushedLink, Canon.FramedLink.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hgK 1 one_ne_zero y (hL hy)
  have hsupp : ∀ {g : ℝ → M → M} (hg : Canon.IsInwardFamily I g) (L : Canon.FramedLink I M),
      (pushedLink hg L).support = tangentMap I I (g 1) '' L.support ∪ ∅ := fun hg L => by
    rw [pushedLink, Canon.FramedLink.support_map, union_empty]
  refine ⟨Canon.SkeinModule.lift f (fun L L' h => hf L L' (.rel _ _ h)) (fun L LA LB h => ?_)
    fun L L' h => ?_, fun L U hL h => (Canon.SkeinModule.lift_mk ..).trans (hfi L U hL h)⟩
  · obtain ⟨g, hg, hint⟩ := hpush
      (L.isCompact_image.union (LA.isCompact_image.union LB.isCompact_image))
    have hL := hint L subset_union_left
    have hA := hint LA (subset_union_left.trans subset_union_right)
    have hB := hint LB (subset_union_right.trans subset_union_right)
    obtain ⟨P, P₀, P₁, e, e₀, e₁, hP⟩ := exists_isSkeinTriple_of_isKauffmanTriple o hL hA hB
      (h.map_union (hg.contMDiff_apply 1) (hg.injective 1) (hg.isOrientationPreserving 1)
        (by simp) (hsupp hg L) (hsupp hg LA) (hsupp hg LB))
    rw [hf _ _ (hg.isIsotopic_map L), hf _ _ (hg.isIsotopic_map LA), hf _ _ (hg.isIsotopic_map LB)]
    exact (hfi _ P hL e).trans ((SkeinModule.mk_skeinTriple o R A hP).trans
      (congrArg₂ (fun x y => (A : R) • x + (↑A⁻¹ : R) • y) (hfi _ P₀ hA e₀) (hfi _ P₁ hB e₁)).symm)
  · obtain ⟨g, hg, hint⟩ := hpush (L.isCompact_image.union L'.isCompact_image)
    have hL := hint L subset_union_left
    obtain ⟨P, P', e, e', hP⟩ := exists_isTrivialUnion hL
      (h.map_union (hg.contMDiff_apply 1) (hg.injective 1) (hg.isOrientationPreserving 1)
        (by simp) (hsupp hg L) (hsupp hg L'))
    rw [hf _ _ (hg.isIsotopic_map L), hf _ _ (hg.isIsotopic_map L'), neg_smul, sq, sq]
    exact (hfi _ P' (hint L' subset_union_right) e').trans
      ((SkeinModule.mk_trivialUnion o R A hP).trans
        (congrArg (fun x => -(((A : R) * A + (↑A⁻¹ : R) * ↑A⁻¹) • x)) (hfi _ P hL e)).symm)

end Module

section Algebra

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The inclusion of the interior of a surface, on the skein algebras of curves with vector
fields. -/
def interiorMap : Canon.SkeinAlgebra (o.restrictOpens (interiorSubset I F)).toOther R A →ₐ[R]
    Canon.SkeinAlgebra o.toOther R A :=
  Canon.SkeinAlgebra.inducedMap R A contMDiff_subtype_val Subtype.val_injective
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 (o.restrictOpens_preserves _))

/-- The inclusion of the interior of a surface, on the skein algebras of annuli. -/
def interiorHom : SkeinAlgebra (o.restrictOpens (interiorSubset I F)) R A →ₐ[R]
    SkeinAlgebra o R A :=
  SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective (o.restrictOpens_preserves _)

/-- Every skein comes from the interior, since a link can be pushed off the boundary. -/
theorem surjective_interiorMap : Surjective (interiorMap o R A) := by
  have key : ∀ (o' : Canon.ManifoldOrientation I (interiorSubset I F)),
      o' = o.toOther.restrict (interiorSubset I F) →
      ∀ h : Canon.IsOrientationPreserving o' o.toOther Subtype.val, Surjective
        (Canon.SkeinAlgebra.inducedMap R A (contMDiff_subtype_val (I := I) (n := ∞))
          Subtype.val_injective h) := by
    rintro _ rfl h x
    induction x using Canon.SkeinAlgebra.induction_on with
    | h0 => exact ⟨0, map_zero _⟩
    | hadd x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ x y⟩
    | hmk r L =>
      obtain ⟨L', hL, hint⟩ := L.exists_isIsotopic_interior
      obtain ⟨x, hx⟩ := Canon.SkeinAlgebra.mk_mem_range_map R A (interiorSubset I F) L'
        (o := o.toOther) fun p hp => by
          obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hp
          have h' : L'.curve i t ∈ (I.prod 𝓘(ℝ)).interior (F × Canon.openUnitInterval) := hint i t
          rw [ModelWithCorners.interior_prod] at h'
          exact h'.1
      refine ⟨r • x, ?_⟩
      rw [map_smul, Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ R A hL]
      exact congrArg (r • ·) hx
  exact key _ (o.toOther_restrictOpens _) _

variable {o R A}

/-- On links of a surface without boundary embedded in another surface, thickening commutes with the
maps that the embedding induces on skein algebras. -/
theorem algebraLinearMap_inducedMap {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F']
    [IsManifold I ∞ F'] [T2Space F'] [BoundarylessManifold I F'] {o' : Manifold.Orientation I F'}
    {f : F' → F} (hf : ContMDiff I I ∞ f) (hfi : Injective f) (hfo : o'.Preserves o f)
    {Φ : Canon.SkeinModule (thickenedOrientation o).toOther R A →ₗ[R]
      SkeinModule (thickenedOrientation o) R A}
    (hΦ : ∀ L U, IsInterior L → linkClass L = Quotient.mk _ U →
      Φ (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk (thickenedOrientation o) R A U)
    {K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F' × Canon.openUnitInterval)}
    {V : FramedLink (I.prod 𝓘(ℝ)) (F' × ℝ)} (hV : thickeningClass K = Quotient.mk _ V) :
    algebraLinearMap o Φ (Canon.SkeinAlgebra.inducedMap R A hf hfi
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hfo)
        (Canon.SkeinAlgebra.mk _ R A K)) =
      SkeinAlgebra.mapAlgHom hf hfi hfo (SkeinModule.mk (thickenedOrientation o') R A V) := by
  have hv : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (Prod.map f id : F' × ℝ → F × ℝ) :=
    contMDiff_prodMap_id hf
  have hvi : Injective (Prod.map f id : F' × ℝ → F × ℝ) := hfi.prodMap injective_id
  have hvo := preserves_prodMap_id_of_contMDiff hf hfo
  have hvo' := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hvo
  have hk := contMDiff_fromThickening (I := I) (F := F')
  have hto := Canon.Skein.isOrientationPreserving_thicken hf
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hfo)
  have hks := contMDiff_fromThickening.comp (Canon.Skein.contMDiff_thicken hf)
  have hki := fromThickening_injective.comp
    (hfi.prodMap (injective_id (α := Canon.openUnitInterval)))
  have hko : Canon.IsOrientationPreserving (Canon.Skein.thickeningOrientation o'.toOther)
      (thickenedOrientation o).toOther (fromThickening ∘ Prod.map f id) :=
    (isOrientationPreserving_fromThickening o).comp hto
      (contMDiff_fromThickening.mdifferentiable (by simp))
      ((Canon.Skein.contMDiff_thicken hf).mdifferentiable (by simp))
  have e₁ := Canon.SkeinModule.map_map_apply (R := R) (A := A) rfl
    (Canon.Skein.contMDiff_thicken hf) (hfi.prodMap injective_id) hto contMDiff_fromThickening
    fromThickening_injective (isOrientationPreserving_fromThickening o) hks hki hko
    (Canon.SkeinModule.mk _ R A K)
  have e₂ := Canon.SkeinModule.map_map_apply (R := R) (A := A)
    (k := fromThickening ∘ Prod.map f id) (f := fromThickening) (g := Prod.map f id)
    (funext fun p => rfl) hk fromThickening_injective
    (isOrientationPreserving_fromThickening o') hv hvi hvo' hks hki hko
    (Canon.SkeinModule.mk _ R A K)
  rw [Canon.SkeinModule.map_mk, Canon.SkeinModule.map_mk] at e₂
  refine (congrArg Φ (e₁.trans e₂.symm)).trans ((hΦ _ (V.map (Prod.map f id)) ?_
    (linkClass_map hv hvi hvo _ (fun _ _ => BoundarylessManifold.isInteriorPoint) hV)).trans
      (SkeinModule.map_prodMap_id_mk hf hfi hfo V).symm)
  rintro x hx
  rw [Canon.FramedLink.image_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact isInteriorPoint_of_preserves hv hvo BoundarylessManifold.isInteriorPoint

variable [SecondCountableTopology F] (hF : Module.finrank ℝ E = 2)

local instance : BoundarylessManifold I (interiorSubset I F) :=
  boundarylessManifold_interiorSubset

/-- A linear map that thickens the links in the interior agrees with the isomorphism for the
interior. -/
theorem algebraLinearMap_interiorMap
    {Φ : Canon.SkeinModule (thickenedOrientation o).toOther R A →ₗ[R]
      SkeinModule (thickenedOrientation o) R A}
    (hΦ : ∀ L U, IsInterior L → linkClass L = Quotient.mk _ U →
      Φ (Canon.SkeinModule.mk _ R A L) = SkeinModule.mk (thickenedOrientation o) R A U)
    (x : Canon.SkeinAlgebra (o.restrictOpens (interiorSubset I F)).toOther R A) :
    algebraLinearMap o Φ (interiorMap o R A x) =
      interiorHom o R A (OtherBridge.skeinAlgebraEquiv R A _ hF x) := by
  refine LinearMap.congr_fun (Canon.SkeinModule.hom_ext
    (g := (algebraLinearMap o Φ).comp (interiorMap o R A).toLinearMap)
    (h := ((interiorHom o R A).comp
      (OtherBridge.skeinAlgebraEquiv R A _ hF).toAlgHom).toLinearMap) fun K => ?_) x
  obtain ⟨V, hV⟩ := Quotient.mk_surjective (thickeningClass K)
  exact (algebraLinearMap_inducedMap contMDiff_subtype_val Subtype.val_injective
    (o.restrictOpens_preserves _) hΦ hV.symm).trans
      (congrArg (interiorHom o R A) (skeinAlgebraEquiv_mk R A _ hF K V hV.symm)).symm

include hF in
/-- Inclusion of the interior is an isomorphism of skein algebras. -/
theorem bijective_interiorMap : Bijective (interiorMap o R A) := by
  refine ⟨fun x y h => ?_, surjective_interiorMap o R A⟩
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_thickens (thickenedOrientation o) R A
  have h' := congrArg (algebraLinearMap o Φ) h
  rw [algebraLinearMap_interiorMap hF hΦ, algebraLinearMap_interiorMap hF hΦ] at h'
  exact (OtherBridge.skeinAlgebraEquiv R A _ hF).injective
    ((SkeinAlgebra.bijective_mapAlgHom_interiorSubset o R A).1 h')

variable (o R A)

/-- **The skein algebra of an oriented surface with boundary.** `Canon.SkeinAlgebra` and
`Skein.SkeinAlgebra` are isomorphic for every oriented surface, with or without boundary. -/
def skeinAlgebraEquiv : Canon.SkeinAlgebra o.toOther R A ≃ₐ[R] SkeinAlgebra o R A :=
  (AlgEquiv.ofBijective (interiorMap o R A) (bijective_interiorMap hF)).symm.trans
    ((OtherBridge.skeinAlgebraEquiv R A _ hF).trans
      (AlgEquiv.ofBijective (interiorHom o R A)
        (SkeinAlgebra.bijective_mapAlgHom_interiorSubset o R A)))

/-- On the skeins of the interior it is the isomorphism for the interior. -/
theorem skeinAlgebraEquiv_interiorMap
    (x : Canon.SkeinAlgebra (o.restrictOpens (interiorSubset I F)).toOther R A) :
    skeinAlgebraEquiv o R A hF (interiorMap o R A x) =
      interiorHom o R A (OtherBridge.skeinAlgebraEquiv R A _ hF x) := by
  rw [skeinAlgebraEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  exact congrArg (fun y => interiorHom o R A (OtherBridge.skeinAlgebraEquiv R A _ hF y))
    ((AlgEquiv.ofBijective (interiorMap o R A) (bijective_interiorMap hF)).symm_apply_apply x)

/-- The isomorphism thickens links in the interior along their framings. -/
theorem skeinAlgebraEquiv_mk {K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    (hK : IsInterior K) {U : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)}
    (h : thickeningClass K = Quotient.mk _ U) :
    skeinAlgebraEquiv o R A hF (Canon.SkeinAlgebra.mk o.toOther R A K) =
      SkeinModule.mk (thickenedOrientation o) R A U := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_thickens (thickenedOrientation o) R A
  obtain ⟨x, hx⟩ := surjective_interiorMap o R A (Canon.SkeinAlgebra.mk o.toOther R A K)
  rw [← hx, skeinAlgebraEquiv_interiorMap, ← algebraLinearMap_interiorMap hF hΦ, hx]
  show Φ (Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
    (isOrientationPreserving_fromThickening o) (Canon.SkeinModule.mk _ R A K)) = _
  rw [Canon.SkeinModule.map_mk]
  refine hΦ _ U (fun x hx => ?_) h
  rw [Canon.FramedLink.image_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : y ∈ (I.prod 𝓘(ℝ)).interior (F × Canon.openUnitInterval) := hK y hy
  rw [ModelWithCorners.interior_prod] at hy'
  show fromThickening y ∈ (I.prod 𝓘(ℝ)).interior (F × ℝ)
  rw [ModelWithCorners.interior_prod]
  exact ⟨hy'.1, BoundarylessManifold.isInteriorPoint⟩

/-- The isomorphism carries the skein of a simple closed curve in the interior of the surface to the
class of the curve. -/
theorem skeinAlgebraEquiv_skein (γ : Canon.SimpleClosedCurve I F)
    (hγ : ∀ t, I.IsInteriorPoint (γ t)) :
    skeinAlgebraEquiv o R A hF (γ.skein o.toOther R A) = curveClass o R A γ.range := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (⟨γ t, hγ t⟩ : interiorSubset I F) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 γ.contMDiff_toFun
  let δ : Canon.SimpleClosedCurve I (interiorSubset I F) :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      contMDiff_toFun := hsm
      periodic := fun t => Subtype.ext (γ.periodic t)
      injective_mod := fun s t h => γ.injective_mod s t (congrArg Subtype.val h)
      immersion := fun t h => γ.immersion t ((DFunLike.congr_fun (mfderiv_comp t
        ((contMDiff_subtype_val (U := interiorSubset I F) (I := I) (n := ∞)).mdifferentiableAt
          (by simp)) (hsm.mdifferentiableAt (by simp))) (1 : ℝ)).trans
            ((congrArg (mfderiv I I (Subtype.val : interiorSubset I F → F) ⟨γ t, hγ t⟩) h).trans
              (ContinuousLinearMap.map_zero _))) }
  have hδ : interiorMap o R A (δ.skein _ R A) = γ.skein o.toOther R A :=
    Canon.SkeinAlgebra.map_mk_flatLift R A _ _ _ δ γ fun _ => rfl
  obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc (I := I) (γ := fun _ : Fin 1 => δ.toFun)
    (fun _ => hsm) (fun _ => δ.periodic) (fun _ t h => δ.immersion t (by rw [h]; rfl))
    (fun j j' t t' e => ⟨Subsingleton.elim j j', δ.injective_mod t t' e⟩)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  rw [iUnion_const] at hL
  rw [← hδ, skeinAlgebraEquiv_interiorMap, OtherBridge.skeinAlgebraEquiv, algEquivOfThickens_skein]
  refine (SkeinAlgebra.mapAlgHom_curveClass _ _ _ hL).trans (congrArg _ ?_)
  exact (range_comp _ _).symm

end Algebra

end Published.Links.BoundarySkein
