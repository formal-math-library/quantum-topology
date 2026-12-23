/-
Seifert matrices of knots of the 3-sphere, read off the first homology of Seifert surfaces.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Checks.Knot.SphereRotation
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixOfCurves
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass
import Canon.Lemmas.StandardForms.Blanchfield.PushOff
import Canon.StandardForms.Blanchfield

/-!
# Seifert matrices of knots of the 3-sphere and the homology of Seifert surfaces

The Seifert matrices of a knot `K` of the 3-sphere are usually read off a Seifert surface `F` of
`K` in the sphere itself: in a basis `d` of `H₁(F; ℤ)` the entry `(i, j)` is the linking number of
`d i` with the class of `S³ ∖ F` to which the positive push-off `F → S³ ∖ F` takes `d j`.
`Knot.IsSphereSeifertMatrix` takes the surface in `ℝ³`, with boundary any knot whose image in the
sphere is isotopic to `K`, and describes the basis by closed curves.  Both give the same matrices.

A Seifert surface in the sphere misses a point, and a rotation moves this point to the pole; so
the surface is the image of a surface of `ℝ³`, with the same linking numbers, and the knot is
isotopic to its rotated copy.  Conversely, knots of `ℝ³` that are isotopic in the sphere are
isotopic in `ℝ³`, and the isotopy carries the surface along.

## Main results

* `Knot.isSphereSeifertMatrix_iff_exists_homology_basis`,
  `Knot.isSeifertMatrix_iff_exists_homology_basis`: for knots of the sphere and of `ℝ³`.
-/

open CategoryTheory AlgebraicTopology Metric Set Topology
open scoped Manifold ContDiff
open StandardForms.Blanchfield

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- If a rotation shows the surface as an oriented surface of `ℝ³`, the linking numbers of its
curves with their push-offs along the normal are those of the classes of the curves with their
images under any positive push-off. -/
theorem isLinkingNumber_curveClass_pushOff
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1))
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : ∀ s, (K 0 s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k 0 s)))
    {S : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface k S ν) (χ : S ≃ₜ F)
    (hχ : ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      R (stereoInv (x : EuclideanSpace ℝ (Fin 3))))
    {f : C(F, ↥Fᶜ)} (hf : IsPositivePushOff K F f) {r : ℕ} (a : Fin r → C(Circle, S))
    (ha : ∀ i, ContDiff ℝ ∞ fun s : ℝ => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix.OfCurves ν
      (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) A) (i j : Fin r) :
    IsLinkingNumber (curveClass ((χ : C(S, F)).comp (a i)))
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom (curveClass ((χ : C(S, F)).comp (a j)))) (A i j) := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hχΦ : ∀ x : S, (χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Manifold.sphereDiffeomorph (n := 3) R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) :=
    fun x => Subtype.ext ((hχ x).trans (Manifold.coe_sphereDiffeomorph (n := 3) R _).symm)
  have hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F := by
    refine fun x => ⟨fun hx => hχΦ ⟨x, hx⟩ ▸ (χ ⟨x, hx⟩).2, fun hx => ?_⟩
    have e := hχΦ (χ.symm ⟨_, hx⟩)
    rw [χ.apply_symm_apply] at e
    rw [stereoInv_injective ((Manifold.sphereDiffeomorph (n := 3) R).injective e)]
    exact (χ.symm ⟨_, hx⟩).2
  obtain ⟨ε, ⟨φ, hφ, hφf⟩, hAε⟩ := ((eventually_pushOff_homotopic R hdet hR
    (fun s => Subtype.ext ((Manifold.coe_sphereDiffeomorph (n := 3) R _).trans (hk s).symm)) hS h
    hf (χ : C(S, F)) hχΦ).and hA).exists
  refine .of_curves disjoint_compl_right R
    (fun s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
    (IsSeifertMatrix.pushOff ν ε (fun s => (a j (Circle.exp s) : EuclideanSpace ℝ (Fin 3))))
    ((χ : C(S, F)).comp (a i)) (φ.comp (a j)) hdet (ha i)
    ((ha j).add ((h.2.2.2.1.comp (ha j)).const_smul ε)) (fun s => hχ _)
    (fun s => (congrArg Subtype.val (hφ _)).trans (Manifold.coe_sphereDiffeomorph (n := 3) R _))
    rfl ?_ (hAε i j)
  rw [homologyMap_curveClass]
  exact curveClass_eq_of_homotopic (hφf.comp (ContinuousMap.Homotopic.refl (a j)))

/-- A Seifert surface in the sphere misses some point, so a rotation shows it in `ℝ³`. -/
theorem IsSeifertSurface.exists_rotation (hF : IsSeifertSurface K F) :
    ∃ (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (S : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (χ : S ≃ₜ F),
      LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        = 1 ∧
      (∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1)) ∧
      (∀ s, (K 0 s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k 0 s))) ∧
      IsSeifertMatrix.IsOrientedSurface k S ν ∧
      ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem F).1 hF.ne_univ
  obtain ⟨R, hdet, hRq⟩ := exists_rotation_pole q
  have hR : ∀ y ∈ F,
      (y : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single (3 : Fin 4) 1) :=
    fun y hy hyq => hq (Subtype.ext (hyq.trans hRq) ▸ hy)
  obtain ⟨k, ν, hk, hS, -⟩ := exists_orientedSurface_preimage hF hg R hR
  let Φ := Manifold.sphereDiffeomorph (n := 3) R
  let S : Set (EuclideanSpace ℝ (Fin 3)) := (fun y => Φ (stereoInv y)) ⁻¹' F
  have hemb : IsEmbedding fun x : S => (⟨_, x.2⟩ : F) :=
    ((Φ.toHomeomorph.isEmbedding.comp isEmbedding_stereoInv).comp
      IsEmbedding.subtypeVal).codRestrict F _
  have hsurj : Function.Surjective fun x : S => (⟨_, x.2⟩ : F) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ : Φ.symm y ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      intro hpole
      refine hR y hy ?_
      rw [← Φ.apply_symm_apply y, mem_singleton_iff.1 hpole, Manifold.coe_sphereDiffeomorph]
      rfl
    have e : Φ (stereoInv x) = y := by rw [hx, Φ.apply_symm_apply]
    exact ⟨⟨x, show Φ (stereoInv x) ∈ F from e.symm ▸ hy⟩, Subtype.ext e⟩
  exact ⟨R, k, S, ν, hemb.toHomeomorphOfSurjective hsurj, hdet, hR,
    fun s => (congrArg Subtype.val (hk s)).symm.trans (Manifold.coe_sphereDiffeomorph (n := 3) R _),
    hS, fun x => Manifold.coe_sphereDiffeomorph (n := 3) R _⟩

/-- A knot of the sphere that a rotation shows as a knot of `ℝ³` is isotopic to the image of this
knot in the sphere. -/
theorem isotopicB_toSphere_of_rotation
    {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : ∀ s, (K 0 s : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k 0 s))) :
    K.IsotopicB k.toSphere := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have e : K = k.toSphere.rotate R := by
    refine Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hk]
    rfl
  rw [e]
  exact Checks.SphereRotation.isotopic_rotate_of_det_eq_one (n := 3) k.toSphere R hdet

/-- The matrix of linking numbers `lk (d i, f d j)` in a basis `d` of `H₁(F; ℤ)`, for a Seifert
surface `F` of `K` in the sphere with positive push-off `f`, is a Seifert matrix of a knot of `ℝ³`
that is isotopic to `K` in the sphere. -/
theorem exists_isSeifertMatrix_of_homology_basis {f : C(F, ↥Fᶜ)} (hf : IsPositivePushOff K F f)
    {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (d : Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F)))
    (hA : ∀ i j, IsLinkingNumber (d i)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom (d j)) (A i j)) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB k.toSphere ∧ IsSeifertMatrix k A := by
  obtain ⟨R, k, S, ν, χ, hdet, hR, hk, hS, hχ⟩ := hf.1.exists_rotation
  obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := id hS
  have hplanar : ∀ q : S, Surface.IsPlanarAt q → (q : EuclideanSpace ℝ (Fin 3)) ∉ k.carrier :=
    fun q hpl hq => (hedge q hq).not_isPlanarAt hq hpl
  obtain ⟨x₀, a, b, hsm, hb, had⟩ :=
    exists_basis_curves k.isClosed_carrier hint hType hplanar χ d
  obtain ⟨B, hB⟩ := exists_isSeifertMatrixOfCurves
    (isCompact_iff_compactSpace.2 hType.compactSpace) hint hedge hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1)
    (fun i s => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) hsm (fun i s => by simp)
    (fun i s => (a i (Circle.exp s)).2)
  obtain rfl : A = B := Matrix.ext fun i j => by
    have h := isLinkingNumber_curveClass_pushOff R hdet hR hk hS χ hχ hf a hsm hB i j
    rw [had, had] at h
    exact (hA i j).unique h
  exact ⟨k, isotopicB_toSphere_of_rotation hdet hk, S, ν, hS, x₀, a, b, hsm, hb, hB⟩

/-- **Seifert matrices are read off the first homology.**  The Seifert matrices of a knot `K` of
the 3-sphere are the matrices `(lk (d i, f d j))`, where `F` runs through the Seifert surfaces of
`K` in the sphere itself, `f : F → S³ ∖ F` is a positive push-off and `d` is a basis of
`H₁(F; ℤ)`. -/
theorem isSphereSeifertMatrix_iff_exists_homology_basis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix K A ↔
      ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : C(F, ↥Fᶜ))
        (d : Module.Basis (Fin r) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of F))),
        IsPositivePushOff K F f ∧ ∀ i j, IsLinkingNumber (d i)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom f)).hom (d j)) (A i j) := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  constructor
  · rintro ⟨k, F₀, ν₀, hKk, ⟨hF₀, hν₀, hunit₀, ho₀⟩, a₀, S₀, P, hsm₀, hb₀, hS₀, hP, rfl⟩
    -- the matrix in the basis of curves is a Seifert matrix of a knot isotopic to `k`
    obtain ⟨F₁, ν₁, ⟨⟨g₁, hType₁⟩, hint₁, hedge₁, hν₁, hunit₁, ho₁⟩, hOn₁⟩ :=
      isSeifertMatrix_of_curves hF₀ hν₀ hunit₀ ho₀ hsm₀ hb₀ hS₀
    have hK₁ : IsSeifertSurface k F₁ := ⟨⟨g₁, hType₁⟩, hint₁, hedge₁⟩
    obtain ⟨Φ, -, hΦ, -⟩ := exists_diffeomorph_isSeifertSurface_iff_sphere hKk.symm
    obtain ⟨R, k', -, -, -, hdet, -, hk', -, -⟩ := ((hΦ _).2 hK₁.toSphere).exists_rotation
    have hkk' : k.IsotopicB k' :=
      Link.isotopic_of_isotopic_toSphere_both hKk (isotopicB_toSphere_of_rotation hdet hk')
    obtain ⟨S, ν, hS, x₀, a, b, hsm, hb, hOf⟩ :=
      exists_seifertSurface_of_isotopic hkk' ⟨g₁, hType₁⟩ hint₁ hedge₁ hν₁ hunit₁ ho₁ hOn₁
    obtain ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩ := id hS
    -- the surface in the sphere
    let Ψ := Manifold.sphereDiffeomorph (n := 3) R
    have hKΨ : ∀ s, K 0 s = Ψ (stereoInv (k' 0 s)) := fun s =>
      Subtype.ext ((hk' s).trans (Manifold.coe_sphereDiffeomorph (n := 3) R _).symm)
    have hF : IsSeifertSurface K (Ψ '' (stereoInv '' S)) := by
      refine (IsSeifertSurface.toSphere (K := k') ⟨⟨g, hType⟩, hint, hedge⟩).image Ψ le_top ?_
      rw [Link.carrier, Link.carrier, image_iUnion]
      refine iUnion_congr fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [← range_comp]
      exact congrArg range (funext hKΨ)
    let χ : S ≃ₜ Ψ '' (stereoInv '' S) :=
      (isEmbedding_stereoInv.homeomorphImage S).trans (Ψ.toHomeomorph.image (stereoInv '' S))
    have hχ : ∀ x, ((χ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        R (stereoInv (x : EuclideanSpace ℝ (Fin 3))) :=
      fun x => Manifold.coe_sphereDiffeomorph (n := 3) R _
    have hR : ∀ x ∈ Ψ '' (stereoInv '' S),
        (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1) := by
      rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩ h
      exact stereoInv_ne_pole y
        (R.injective ((Manifold.coe_sphereDiffeomorph (n := 3) R _).symm.trans h))
    obtain ⟨f, hf⟩ := exists_isPositivePushOff hF
    -- the basis of its first homology
    have hpath : PathConnectedSpace S := hType.pathConnectedSpace
    let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
    let η : Additive (Abelianization (FundamentalGroup S x₀)) ≃+
        H.obj (TopCat.of ↥(Ψ '' (stereoInv '' S))) :=
      (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀).trans
        (H.mapIso (TopCat.isoOfHomeo χ)).toLinearEquiv.toAddEquiv
    have hη : ∀ {γ : FundamentalGroup S x₀} {c : C(Circle, S)},
        FundamentalGroup.RepresentsLoop γ c →
          η (Additive.ofMul (Abelianization.of γ)) = curveClass ((χ : C(S, _)).comp c) := by
      intro γ c hc
      rw [← homologyMap_curveClass, curveClass_eq_hurewicz hc]
      rfl
    let d₀ := b.map η.toIntLinearEquiv
    let d := d₀.map (Matrix.toLinearEquiv d₀ P hP)
    have hd : ∀ i, d i = ∑ j, P j i • d₀ j := fun i => by
      rw [Module.Basis.map_apply]
      exact (Matrix.toLin_self d₀ d₀ P i).trans
        (Finset.sum_congr rfl fun j _ => int_smul_eq_zsmul _ _ _)
    have hplanar : ∀ q : S, Surface.IsPlanarAt q → (q : EuclideanSpace ℝ (Fin 3)) ∉ k'.carrier :=
      fun q hpl hq => (hedge q hq).not_isPlanarAt hq hpl
    obtain ⟨-, a', -, hsm', -, had'⟩ :=
      exists_basis_curves k'.isClosed_carrier hint hType hplanar χ d
    choose γ hγ hbγ using hb
    choose γ' hγ' using fun i => FundamentalGroup.exists_representsLoop x₀ (a' i)
    have hOf' : IsSeifertMatrix.OfCurves ν
        (fun i s => (a' i (Circle.exp s) : EuclideanSpace ℝ (Fin 3)))
        (P.transpose * S₀ * P) := by
      have hc : CompactSpace S := hType.compactSpace
      filter_upwards [eventually_curveLinkingNumber_eq_sum (isCompact_iff_compactSpace.2 hc) hint
        hedge hν hunit (fun γ w hγ hw => (ho γ w hγ hw).1) a γ hγ hsm a' γ' hγ' hsm' P
        (fun i => by
          refine η.injective ?_
          rw [hη (hγ' i), had', hd, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_zsmul, ← hbγ]
          rfl), hOf] with ε h1 h2 i j
      refine Eq.trans ?_ (h1 i j).symm
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [h2]
    refine ⟨_, f, d, hf, fun i j => ?_⟩
    have h := isLinkingNumber_curveClass_pushOff R hdet hR hk' hS χ hχ hf a' hsm' hOf' i j
    rwa [had', had'] at h
  · rintro ⟨F, f, d, hf, hA⟩
    obtain ⟨k, hKk, hk⟩ := exists_isSeifertMatrix_of_homology_basis hf d hA
    obtain ⟨G, μ, c, hG, hμ, hunit, ho, hsm, hb, hOf⟩ := hk.exists_curves one_pos
    exact ⟨k, G, μ, hKk, ⟨hG, hμ, hunit, ho⟩, c, A, 1, hsm, hb, hOf,
      by rw [Matrix.det_one]; exact isUnit_one, by simp⟩

/-- **Seifert matrices of knots of `ℝ³` are read off the first homology.**  The Seifert matrices of
a knot `k` are the matrices `(lk (d i, f d j))`, where `F` runs through the Seifert surfaces of `k`
in the 3-sphere, `f : F → S³ ∖ F` is a positive push-off and `d` is a basis of `H₁(F; ℤ)`. -/
theorem isSeifertMatrix_iff_exists_homology_basis {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    IsSeifertMatrix k A ↔
      ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : C(F, ↥Fᶜ))
        (d : Module.Basis (Fin r) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of F))),
        IsPositivePushOff k.toSphere F f ∧ ∀ i j, IsLinkingNumber (d i)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom f)).hom (d j)) (A i j) := by
  refine ⟨fun h => (isSphereSeifertMatrix_iff_exists_homology_basis A).1 ?_, ?_⟩
  · obtain ⟨G, μ, c, hG, hμ, hunit, ho, hsm, hb, hOf⟩ := h.exists_curves one_pos
    exact ⟨k, G, μ, .refl _, ⟨hG, hμ, hunit, ho⟩, c, A, 1, hsm, hb, hOf,
      by rw [Matrix.det_one]; exact isUnit_one, by simp⟩
  · rintro ⟨F, f, d, hf, hA⟩
    obtain ⟨k', hkk', S, ν, ⟨hType, hint, hedge, hν, hunit, ho⟩, hS⟩ :=
      exists_isSeifertMatrix_of_homology_basis hf d hA
    exact exists_seifertSurface_of_isotopic (Link.isotopic_of_isotopic_toSphere hkk'.symm) hType
      hint hedge hν hunit ho hS

end Knot
