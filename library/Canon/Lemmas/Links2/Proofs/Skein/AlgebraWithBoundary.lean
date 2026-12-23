/-
The Kauffman bracket skein algebras of surfaces with boundary.
-/
import Canon.Bridge.Proofs.Skein.SkeinAlgebra
import Canon.Bridge.Proofs.Skein.Union
import Canon.Lemmas.Links2.Proofs.Skein.WithBoundary
import Canon.Lemmas.Skein.CurveLink

/-!
# Skein algebras of surfaces with boundary

In the proofs the skein algebra of an oriented surface `F` is spanned by closed curves with vector
fields in `F × (0, 1)`, officially by annuli in the interior of `F × ℝ`.  For every oriented
surface, with or without boundary and corners, the two algebras are isomorphic: a link in the
interior is carried over by a change of height and thickened along its vector fields.

## Main definitions and results

* `Published2.Links.SkeinBoundary.algebraEquiv`: the skein algebras are isomorphic.
* `Published2.Links.SkeinBoundary.algebraEquiv_mk`: the isomorphism thickens links.
-/

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace Published2.Links.SkeinBoundary

open Skein Skein.OtherBridge LinkClass

section Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- An orientation-preserving embedding carries links in the interior to links in the interior. -/
theorem isInterior_map {o : Canon.ManifoldOrientation I M} {o' : Canon.ManifoldOrientation J N}
    {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : Canon.IsOrientationPreserving o o' f) (himm : ∀ x, Injective (mfderiv I J f x))
    {L : Canon.FramedLink I M} (hL : IsInterior L) : IsInterior (L.map hf hinj himm) := by
  intro x hx
  rw [Canon.FramedLink.image_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ((hf y).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (ho y).bijective.2 (hL y hy)

end Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] (o : Manifold.Orientation I F) (hF : Module.finrank ℝ E = 2)
  (R : Type*) [CommRing R] (A : Rˣ)

include hF in
omit [FiniteDimensional ℝ E] in
/-- The thickening of a surface is three-dimensional. -/
theorem finrank_thickening [FiniteDimensional ℝ E] : Module.finrank ℝ (E × ℝ) = 3 := by
  rw [Module.finrank_prod, Module.finrank_self, hF]

/-- The comparison of the skein algebras, as a linear map. -/
def algebraLinearEquiv : Canon.SkeinAlgebra o.toOther R A ≃ₗ[R] SkeinAlgebra o R A :=
  (thickeningModuleEquiv o R A).trans
    (moduleEquiv (thickenedOrientation o) (finrank_thickening hF) R A)

/-- It thickens the links in the interior. -/
theorem algebraLinearEquiv_mk {K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    (hK : IsInterior K) {U : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)}
    (h : thickeningClass K = Quotient.mk _ U) :
    algebraLinearEquiv o hF R A (Canon.SkeinAlgebra.mk o.toOther R A K) =
      SkeinModule.mk (thickenedOrientation o) R A U := by
  show moduleEquiv _ _ R A (Canon.SkeinModule.map R A contMDiff_fromThickening
    fromThickening_injective (isOrientationPreserving_fromThickening o)
    (Canon.SkeinModule.mk _ R A K)) = _
  rw [Canon.SkeinModule.map_mk]
  exact moduleEquiv_mk _ _ R A (isInterior_map contMDiff_fromThickening fromThickening_injective
    (isOrientationPreserving_fromThickening o) _ hK) h

omit [SecondCountableTopology F] in
/-- Every framed link of the thickened surface is, in the skein algebra, one in the interior. -/
theorem exists_mk_eq (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    ∃ K', IsInterior K' ∧
      Canon.SkeinAlgebra.mk o.toOther R A K = Canon.SkeinAlgebra.mk o.toOther R A K' :=
  let ⟨K', h, hK'⟩ := exists_isIsotopic_isInterior K
  ⟨K', hK', Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ R A h⟩

/-- The comparison respects stacking links in the interior. -/
theorem algebraLinearEquiv_mk_stack
    {K K' : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)} (hK : IsInterior K)
    (hK' : IsInterior K') :
    algebraLinearEquiv o hF R A (Canon.SkeinAlgebra.mk o.toOther R A (K.stack K')) =
      algebraLinearEquiv o hF R A (Canon.SkeinAlgebra.mk o.toOther R A K) *
        algebraLinearEquiv o hF R A (Canon.SkeinAlgebra.mk o.toOther R A K') := by
  let Kr := K.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
    (Canon.Skein.injective_mfderiv_raise (I := I))
  let Kl := K'.map Canon.Skein.contMDiff_lower Canon.Skein.lower_injective
    (Canon.Skein.injective_mfderiv_lower (I := I))
  have hr : IsInterior Kr := isInterior_map _ _
    (Canon.Skein.isOrientationPreserving_raise o.toOther) _ hK
  have hl : IsInterior Kl := isInterior_map _ _
    (Canon.Skein.isOrientationPreserving_lower o.toOther) _ hK'
  have er : Canon.SkeinAlgebra.mk o.toOther R A K = Canon.SkeinAlgebra.mk o.toOther R A Kr := by
    refine Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ R A (Relation.EqvGen.symm _ _
      (Relation.EqvGen.trans _ _ _ (Canon.FramedLink.isIsotopic_of_support_eq ?_)
        (Canon.FramedLink.isIsotopic_map_vmap Canon.Skein.upperHalf K)))
    rw [Canon.FramedLink.support_map, Canon.FramedLink.support_map, Canon.Skein.raise_eq_vmap]
  have el : Canon.SkeinAlgebra.mk o.toOther R A K' = Canon.SkeinAlgebra.mk o.toOther R A Kl := by
    refine Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ R A (Relation.EqvGen.symm _ _
      (Relation.EqvGen.trans _ _ _ (Canon.FramedLink.isIsotopic_of_support_eq ?_)
        (Canon.FramedLink.isIsotopic_map_vmap Canon.Skein.lowerHalf K')))
    rw [Canon.FramedLink.support_map, Canon.FramedLink.support_map, Canon.Skein.lower_eq_vmap]
  let L₁ := Kr.map contMDiff_fromThickening fromThickening_injective
    (injective_mfderiv_fromThickening (I := I))
  let L₂ := Kl.map contMDiff_fromThickening fromThickening_injective
    (injective_mfderiv_fromThickening (I := I))
  have h₁ : IsInterior L₁ := isInterior_map _ _ (isOrientationPreserving_fromThickening o) _ hr
  have h₂ : IsInterior L₂ := isInterior_map _ _ (isOrientationPreserving_fromThickening o) _ hl
  have s₁ : L₁.image ⊆ {p | 0 < p.2} := by
    rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map]
    rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
    rw [fromThickening_raise]
    exact halfUp_pos _
  have s₂ : L₂.image ⊆ {p | p.2 < 0} := by
    rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map]
    rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
    rw [fromThickening_lower]
    exact halfDown_neg _
  have hd : Disjoint L₁.image L₂.image :=
    Set.disjoint_left.2 fun p hp hp' =>
      lt_asymm (show 0 < p.2 from s₁ hp) (show p.2 < 0 from s₂ hp')
  obtain ⟨V₁, V₂, e₁, e₂, hV₁, hV₂, hV, e⟩ := linkClass_union hd h₁ h₂
    (isOpen_lt continuous_const continuous_snd) (isOpen_lt continuous_snd continuous_const) s₁ s₂
  rw [er, el, algebraLinearEquiv_mk o hF R A hr e₁, algebraLinearEquiv_mk o hF R A hl e₂,
    SkeinAlgebra.mk_mul_mk_of_above o R A (U := V₁.union V₂)
      (fun p hp q hq _ => lt_trans (show q.2 < 0 from hV₂ hq) (show 0 < p.2 from hV₁ hp))
      (FramedLink.coe_union hV)]
  show moduleEquiv _ _ R A (Canon.SkeinModule.map R A contMDiff_fromThickening
    fromThickening_injective (isOrientationPreserving_fromThickening o)
    (Canon.SkeinModule.mk _ R A (K.stack K'))) = _
  have hu : IsInterior (L₁.union L₂ hd) := by
    intro x hx
    rw [Canon.FramedLink.image_union] at hx
    exact hx.elim (h₁ x) (h₂ x)
  rw [Canon.SkeinModule.map_mk, ← moduleEquiv_mk _ (finrank_thickening hF) R A hu e]
  refine congrArg _ (Canon.SkeinModule.mk_eq_mk_of_isIsotopic
    (Canon.FramedLink.isIsotopic_of_support_eq ?_))
  rw [Canon.FramedLink.support_map, Canon.FramedLink.stack, Canon.FramedLink.support_union,
    Canon.FramedLink.support_union, image_union, ← Canon.FramedLink.support_map,
    ← Canon.FramedLink.support_map]

/-- The comparison respects the product. -/
theorem algebraLinearEquiv_mul (x y : Canon.SkeinAlgebra o.toOther R A) :
    algebraLinearEquiv o hF R A (x * y) =
      algebraLinearEquiv o hF R A x * algebraLinearEquiv o hF R A y := by
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hadd a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | hmk r K =>
  induction y using Canon.SkeinAlgebra.induction_on with
  | h0 => rw [mul_zero, map_zero, mul_zero]
  | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
  | hmk s K' =>
  obtain ⟨L, hL, e⟩ := exists_mk_eq o R A K
  obtain ⟨L', hL', e'⟩ := exists_mk_eq o R A K'
  rw [e, e', smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_smul_comm,
    Canon.SkeinAlgebra.mk_mul_mk, algebraLinearEquiv_mk_stack o hF R A hL hL']

/-- **The skein algebras are isomorphic**, for every oriented surface, with or without boundary and
corners. -/
def algebraEquiv : Canon.SkeinAlgebra o.toOther R A ≃ₐ[R] SkeinAlgebra o R A :=
  AlgEquiv.ofLinearEquiv (algebraLinearEquiv o hF R A)
    (by
      obtain ⟨x, hx⟩ := (algebraLinearEquiv o hF R A).surjective 1
      have h := algebraLinearEquiv_mul o hF R A 1 x
      rwa [one_mul, hx, mul_one, eq_comm] at h)
    (algebraLinearEquiv_mul o hF R A)

/-- The isomorphism sends the class of a framed link in the interior to the class of its thickening
along its vector fields, after the change of height from `(0, 1)` to the line. -/
theorem algebraEquiv_mk {K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    (hK : IsInterior K) {U : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)}
    (h : thickeningClass K = Quotient.mk _ U) :
    algebraEquiv o hF R A (Canon.SkeinAlgebra.mk o.toOther R A K) =
      SkeinModule.mk (thickenedOrientation o) R A U :=
  algebraLinearEquiv_mk o hF R A hK h

end Published2.Links.SkeinBoundary
