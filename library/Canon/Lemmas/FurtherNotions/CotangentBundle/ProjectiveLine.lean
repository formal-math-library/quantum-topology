import Canon.Lemmas.FurtherNotions.CotangentBundle.Sections
import Canon.Lemmas.SatakeTheory.DModuleFoundations.LineSymbols
import Mathlib.Algebra.Polynomial.Reverse

/-!
# One-forms on the projective line

The projective line over a field of characteristic zero has no one-form but zero, so its cotangent
bundle has one section only.

## Main results

* `FurtherNotions.CotangentBundle.section_projectiveLine_unique`.
-/

universe u

noncomputable section

namespace FurtherNotions.CotangentBundle

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Polynomial

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing

/-- If `u v = 1` and `u` satisfies no equation over `k`, then `G(v) = -u² F(u)` has only the
solution zero in polynomials. -/
theorem eq_zero_of_aeval_eq {k B : Type*} [Field k] [CommRing B] [Algebra k B] {u v : B}
    (huv : u * v = 1) (hu : ∀ F : k[X], aeval u F = 0 → F = 0) {F G : k[X]}
    (h : aeval v G = -u ^ 2 * aeval u F) : F = 0 := by
  let : Invertible v := ⟨u, huv, (mul_comm v u).trans huv⟩
  have hG : aeval u G.reverse * v ^ G.natDegree = aeval v G :=
    eval₂_reverse_mul_pow (algebraMap k B) v G
  have hr : G.reverse = -(X ^ (G.natDegree + 2) * F) := (injective_iff_map_eq_zero _).2 hu <| by
    have e : u ^ G.natDegree * v ^ G.natDegree = 1 := by rw [← mul_pow, huv, one_pow]
    calc aeval u G.reverse = u ^ G.natDegree * (aeval u G.reverse * v ^ G.natDegree) := by
          rw [mul_left_comm, e, mul_one]
      _ = aeval u (-(X ^ (G.natDegree + 2) * F)) := by
          rw [hG, h, map_neg, map_mul, map_pow, aeval_X]
          ring
  by_contra hF
  have hd := G.reverse_natDegree_le
  rw [hr, natDegree_neg, natDegree_X_pow_mul _ hF] at hd
  omega

section Restriction

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- Restriction of the section of a one-form restricts its values. -/
theorem formValue_restrictSymbols {U V : X.left.affineOpens} (h : V.1 ≤ U.1)
    {ω : Ω[Γ(X.left, U.1)⁄k]} {ω' : Ω[Γ(X.left, V.1)⁄k]}
    (e : X.left.homOfLE h ≫ formSection U ω = formSection V ω') (s : SymbolRing X U.1) :
    formValue V.2 ω' (restrictSymbols X h s) = restrictSections X h (formValue U.2 ω s) := by
  have := isOpenImmersion_cotangentChartHom U
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have hi : X.left.homOfLE h ≫ U.2.isoSpec.hom =
      V.2.isoSpec.hom ≫ Spec.map (X.left.presheaf.map (homOfLE h).op) := by
    rw [← cancel_mono U.2.fromSpec, Category.assoc, Category.assoc, U.2.isoSpec_hom_fromSpec,
      U.2.map_fromSpec V.2, V.2.isoSpec_hom_fromSpec, Scheme.homOfLE_ι]
  have key : Spec.map (CommRingCat.ofHom (restrictSymbols X h) ≫
      CommRingCat.ofHom (formValue V.2 ω')) = Spec.map (CommRingCat.ofHom (formValue U.2 ω) ≫
        X.left.presheaf.map (homOfLE h).op) := by
    rw [← cancel_mono (cotangentChartHom X U), Spec.map_comp, Spec.map_comp, Category.assoc,
      cotangentChartHom_restrict, ← cancel_epi V.2.isoSpec.hom]
    refine e.symm.trans ?_
    rw [formSection, reassoc_of% hi, Category.assoc]
  exact congrArg (fun f => f.hom s) (Spec.map_injective key)

theorem exists_formSection_eq {s : X.left ⟶ cotangentBundle X}
    (hs : s ≫ cotangentProjection X = 𝟙 _) (U : X.left.affineOpens) :
    ∃ ω, formSection U ω = U.1.ι ≫ s :=
  (existsUnique_formSection_eq U (by rw [Category.assoc, hs, Category.comp_id])).exists

/-- Symbols that are proportional on a smaller affine open have proportional values along a section
of the cotangent bundle. -/
theorem restrict_formValue_eq_mul {s : X.left ⟶ cotangentBundle X}
    (hs : s ≫ cotangentProjection X = 𝟙 _) {U V W : X.left.affineOpens} (hU : W.1 ≤ U.1)
    (hV : W.1 ≤ V.1) {ω : Ω[Γ(X.left, U.1)⁄k]} {η : Ω[Γ(X.left, V.1)⁄k]}
    (hω : formSection U ω = U.1.ι ≫ s) (hη : formSection V η = V.1.ι ≫ s)
    {x : SymbolRing X U.1} {y : SymbolRing X V.1} {a : Γ(X.left, W.1)}
    (e : restrictSymbols X hV y = functionSymbol X W.1 a * restrictSymbols X hU x) :
    restrictSections X hV (formValue V.2 η y) = a * restrictSections X hU (formValue U.2 ω x) := by
  obtain ⟨ω', hω'⟩ := exists_formSection_eq hs W
  rw [← formValue_restrictSymbols hU (ω := ω) (ω' := ω') (by rw [hω, hω', Scheme.homOfLE_ι_assoc]),
    ← formValue_restrictSymbols hV (ω := η) (ω' := ω') (by rw [hη, hω', Scheme.homOfLE_ι_assoc]),
    e, map_mul]
  exact congrArg (· * _) (formValue_functionSymbol W.2 ω' a)

omit [CharZero k] in
/-- A one-form on a curve with a coordinate is determined by its value on the derivation of the
coordinate. -/
theorem eq_of_formPairing_deriv_eq {U : X.left.affineOpens}
    (c : CoordinateSystem k Γ(X.left, U.1) (Fin 1)) {ω η : Ω[Γ(X.left, U.1)⁄k]}
    (h : formPairing ω (c.deriv 0) = formPairing η (c.deriv 0)) : ω = η := by
  have := SmoothCrystals.smooth_functions (k := k) U.2
  refine bijective_formPairing.injective (LinearMap.ext fun θ => ?_)
  rw [c.derivation_eq_sum θ]
  simp [h]

omit [CharZero k] [Smooth X.hom] in
/-- A polynomial in a coordinate which vanishes where the coordinate is invertible is zero. -/
theorem eq_zero_of_aeval_restrict_eq_zero {U W : X.left.Opens} (hU : IsAffineOpen U)
    {x : Γ(X.left, U)} (hx : Function.Injective (aeval (R := k) x)) (h : W ≤ U)
    (hW : W = X.left.basicOpen x) {F : k[X]} (hF : aeval (restrictSections X h x) F = 0) :
    F = 0 := by
  subst hW
  rw [aeval_algHom_apply] at hF
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact _ hU.isCompact _ _
    hF
  have e : aeval x (Polynomial.X ^ n * F) = 0 := by rwa [map_mul, map_pow, aeval_X]
  exact (mul_eq_zero.1 ((map_eq_zero_iff _ hx).1 e)).resolve_left (pow_ne_zero n X_ne_zero)

section Lines

variable {U V : X.left.affineOpens} {c : CoordinateSystem k Γ(X.left, U.1) (Fin 1)}
  {d : CoordinateSystem k Γ(X.left, V.1) (Fin 1)}
  (hcd : restrictSections X (inf_le_left : U.1 ⊓ V.1 ≤ _) (c.coord 0) *
    restrictSections X (inf_le_right : U.1 ⊓ V.1 ≤ _) (d.coord 0) = 1)
  (hU : U.1 ⊓ V.1 = X.left.basicOpen (c.coord 0))

include hcd hU

/-- Where `x y = 1` the one-forms `f dx` and `g dy` of a section of the cotangent bundle satisfy
`g = -x² f`. -/
theorem restrict_formPairing_deriv {s : X.left ⟶ cotangentBundle X}
    (hs : s ≫ cotangentProjection X = 𝟙 _) {ω : Ω[Γ(X.left, U.1)⁄k]} {η : Ω[Γ(X.left, V.1)⁄k]}
    (hω : formSection U ω = U.1.ι ≫ s) (hη : formSection V η = V.1.ι ≫ s) :
    restrictSections X (inf_le_right : U.1 ⊓ V.1 ≤ _) (formPairing η (d.deriv 0)) =
      -restrictSections X (inf_le_left : U.1 ⊓ V.1 ≤ _) (c.coord 0) ^ 2 *
        restrictSections X (inf_le_left : U.1 ⊓ V.1 ≤ _) (formPairing ω (c.deriv 0)) := by
  rw [← formValue_derivationSymbol V.2, ← formValue_derivationSymbol U.2]
  exact restrict_formValue_eq_mul hs (W := ⟨U.1 ⊓ V.1, hU ▸ U.2.basicOpen _⟩) inf_le_left
    inf_le_right hω hη (restrictSymbols_of_mul_eq_one U.2 c _ _ hU hcd
      (vectorFieldApply_deriv_coord U.2 c 0) (vectorFieldApply_deriv_coord V.2 d 0))

/-- On a curve covered by two lines with the coordinates `x` and `1 / x` the cotangent bundle has
one section only. -/
theorem section_unique_of_lines (hUV : U.1 ⊔ V.1 = ⊤)
    (hc : Function.Bijective (aeval (R := k) (c.coord 0)))
    (hd : Function.Bijective (aeval (R := k) (d.coord 0)))
    (hV : U.1 ⊓ V.1 = X.left.basicOpen (d.coord 0)) {s t : X.left ⟶ cotangentBundle X}
    (hs : s ≫ cotangentProjection X = 𝟙 _) (ht : t ≫ cotangentProjection X = 𝟙 _) : s = t := by
  obtain ⟨ω, hω⟩ := exists_formSection_eq hs U
  obtain ⟨η, hη⟩ := exists_formSection_eq hs V
  obtain ⟨ω', hω'⟩ := exists_formSection_eq ht U
  obtain ⟨η', hη'⟩ := exists_formSection_eq ht V
  obtain ⟨F, hF⟩ := hc.surjective (formPairing ω (c.deriv 0) - formPairing ω' (c.deriv 0))
  obtain ⟨G, hG⟩ := hd.surjective (formPairing η (d.deriv 0) - formPairing η' (d.deriv 0))
  have key : aeval (restrictSections X inf_le_right (d.coord 0)) G =
      -restrictSections X inf_le_left (c.coord 0) ^ 2 *
        aeval (restrictSections X inf_le_left (c.coord 0)) F := by
    rw [aeval_algHom_apply, aeval_algHom_apply, hF, hG, map_sub, map_sub,
      restrict_formPairing_deriv hcd hU hs hω hη, restrict_formPairing_deriv hcd hU ht hω' hη',
      mul_sub]
  obtain rfl : F = 0 := eq_zero_of_aeval_eq hcd
    (fun F => eq_zero_of_aeval_restrict_eq_zero U.2 hc.injective _ hU) key
  obtain rfl : G = 0 := eq_zero_of_aeval_restrict_eq_zero V.2 hd.injective _ hV
    (by rw [key, map_zero, mul_zero])
  rw [map_zero] at hF hG
  obtain rfl := eq_of_formPairing_deriv_eq c (sub_eq_zero.1 hF.symm)
  obtain rfl := eq_of_formPairing_deriv_eq d (sub_eq_zero.1 hG.symm)
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain hx | hx := hUV.ge (TopologicalSpace.Opens.mem_top x)
  · exact ⟨U.1, hx, hω.symm.trans hω'⟩
  · exact ⟨V.1, hx, hη.symm.trans hη'⟩

end Lines

end Restriction

section Line

variable (k : Type u) [Field k]

/-- The functions on a chart of the projective line are the polynomials in the coordinate. -/
theorem bijective_aeval_lineCoordinate (j : Fin 2) :
    Function.Bijective (aeval (R := k) ((lineCoordinate k j).coord 0)) := by
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.trans (lineChartFunctions k j)
  have he : e.toAlgHom = aeval ((lineCoordinate k j).coord 0) := Polynomial.algHom_ext <|
    (congrArg (lineChartFunctions k j) (eval₂_X _ _)).trans (aeval_X _).symm
  rw [← he]
  exact e.bijective

/-- The charts of the projective line meet where the coordinates are invertible. -/
theorem inf_lineChart_eq (j : Fin 2) : lineChart k 0 ⊓ lineChart k 1 =
    (projectiveLine k).left.basicOpen ((lineCoordinate k j).coord 0) := by
  rw [lineCoordinate_coord]
  refine Eq.trans ?_ (basicOpen_coordinateRatio 1 k j (j + 1)).symm
  fin_cases j
  · rfl
  · exact inf_comm _ _

theorem sup_lineChart_eq_top : lineChart k 0 ⊔ lineChart k 1 = ⊤ :=
  eq_top_iff.2 <| (projectiveSpaceChartData 1 k).iSup_chart.ge.trans <| iSup_le fun j : Fin 2 => by
    fin_cases j
    exacts [le_sup_left, le_sup_right]

/-- **The projective line has no one-form but zero**: its cotangent bundle has one section only. -/
theorem section_projectiveLine_unique [CharZero k]
    {s t : (projectiveLine k).left ⟶ cotangentBundle (projectiveLine k)}
    (hs : s ≫ cotangentProjection (projectiveLine k) = 𝟙 _)
    (ht : t ≫ cotangentProjection (projectiveLine k) = 𝟙 _) : s = t :=
  have : Smooth (projectiveLine k).hom := SmoothOfRelativeDimension.smooth 1 _
  section_unique_of_lines (U := ⟨lineChart k 0, isAffineOpen_lineChart k 0⟩)
    (V := ⟨lineChart k 1, isAffineOpen_lineChart k 1⟩) (c := lineCoordinate k 0)
    (d := lineCoordinate k 1) (restrict_lineCoordinate_mul k) (inf_lineChart_eq k 0)
    (sup_lineChart_eq_top k) (bijective_aeval_lineCoordinate k 0)
    (bijective_aeval_lineCoordinate k 1) (inf_lineChart_eq k 1) hs ht

end Line

end FurtherNotions.CotangentBundle
