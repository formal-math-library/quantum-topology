/-
Seifert matrices of links of the 3-sphere, read off the first homology of Seifert surfaces.
-/
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixOfCurves
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SphereSeifertForm.PushOff
import Canon.Lemmas.Knot.SphereSeifertForm.Surface
import Canon.Lemmas.Knot.SphereSeifertForm.SurfaceCurves
import Canon.Lemmas.StandardForms.Blanchfield.CurveBasis

/-!
# Seifert matrices of links of the 3-sphere and the homology of Seifert surfaces

The Seifert matrices of a link `L` of the 3-sphere are usually read off a Seifert surface `F` of `L`
in the sphere itself, connected or not: in a basis `d` of `H₁(F; ℤ)` the entry `(i, j)` is the
linking number of `d i` with the class of `S³ ∖ F` to which the positive push-off `F → S³ ∖ F` takes
`d j`.  `Knot.IsSphereSeifertMatrix` takes the surface in `ℝ³`, with boundary any link whose image
in the sphere is isotopic to `L`, and describes the basis by closed curves, component by component.
Both give the same matrices.

## Main results

* `Knot.isSphereSeifertMatrix_iff_exists_surface_basis`: the Seifert matrices of links.
-/

open AlgebraicTopology CategoryTheory Metric Set Topology
open scoped Manifold ContDiff
open StandardForms.Blanchfield

noncomputable section

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A link isotopic to the image of a link of `ℝ³` misses some point of the sphere. -/
theorem Link.exists_notMem_carrier_of_isotopic {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB k.toSphere) : ∃ q, q ∉ L.carrier := by
  obtain ⟨Φ, rfl⟩ := h.symm.exists_mapDiffeo_sphere
  refine ⟨Φ spherePole, fun hq => ?_⟩
  rw [Link.carrier_mapDiffeo, Link.carrier_toSphere] at hq
  obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := hq
  exact stereoInv_ne_pole x (congrArg Subtype.val (Φ.injective hx))

/-- The entries of `Pᵀ A P`. -/
private theorem transpose_mul_mul_apply {r : ℕ} (P A : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) :
    (P.transpose * A * P) i j = ∑ l, ∑ m, P l i * P m j * A l m := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

/-- **Seifert matrices of links are read off the first homology.**  The Seifert matrices of a link
`L` of the 3-sphere are the matrices `(lk (d i, f d j))`, where `F` runs through the Seifert
surfaces of `L` in the sphere itself, `f : F → S³ ∖ F` is a positive push-off, which moves the
points of `F` a little along the positive unit normal field `μ`, and `d` is a basis of
`H₁(F; ℤ)`. -/
theorem isSphereSeifertMatrix_iff_exists_surface_basis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    IsSphereSeifertMatrix L A ↔
      ∃ (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : C(F, ↥Fᶜ))
        (d : Module.Basis (Fin r) ℤ
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of F))),
        L.IsSeifertSurface F ∧
        (∃ (μ : C(F, EuclideanSpace ℝ (Fin 4))) (ε : ℝ), 0 < ε ∧ L.IsPositiveNormal F μ ∧
          (∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ x y : F, (√(1 + δ ^ 2))⁻¹ •
            (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + δ • μ x) ≠
              ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) ∧
          ∀ x : F, ((f x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
            (√(1 + ε ^ 2))⁻¹ • (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
              EuclideanSpace ℝ (Fin 4)) + ε • μ x)) ∧
        ∀ i j, IsLinkingNumber (d i)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom f)).hom (d j)) (A i j) := by
  constructor
  · rintro ⟨k, F₀, ν₀, hLk, ⟨⟨hcpt₀, hint₀, hedge₀, hT₀⟩, hν₀, hunit₀, ho₀⟩, a, A₀, P, ha, hb, hA₀,
      hP, rfl⟩
    -- a link of a rotated chart and its surface
    obtain ⟨q, hq⟩ := Link.exists_notMem_carrier_of_isotopic hLk
    obtain ⟨R, k', hdet, -, hk'⟩ := Link.exists_rotated_chart hq
    have hkk' : k.IsotopicB k' := Link.isotopic_of_isotopic_toSphere_both hLk
      (Link.isotopicB_toSphere_of_rotated_chart hdet hk')
    obtain ⟨Ψ, ν, ⟨hint, hedge, hν⟩, hlk⟩ :=
      exists_image_surface_of_isotopic hkk' hcpt₀ hint₀ hedge₀ hν₀ hunit₀ ho₀
    have hS : IsSphereSeifertMatrix.IsOrientedSurface k' (Ψ '' F₀) ν := by
      refine ⟨⟨hcpt₀.image Ψ.continuous, hint, hedge, ?_⟩, hν⟩
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨g, b, hb, hT⟩ := hT₀ p hp
      refine ⟨g, b, hb, ?_⟩
      rw [← show _ = connectedComponentIn (Ψ '' F₀) (Ψ p) from
        Ψ.toHomeomorph.image_connectedComponentIn hp]
      exact hT.of_homeomorph (Ψ.toHomeomorph.image _)
    let e : F₀ ≃ₜ Ψ '' F₀ := Ψ.toHomeomorph.image F₀
    -- the surface of the sphere, its push-off and the basis of its first homology
    obtain ⟨F, χ, hF, hχ⟩ := hS.1.exists_sphere hk'
    obtain ⟨μ, hμ, hμν⟩ := exists_normal_of_space hdet χ hχ hk' hS
    obtain ⟨f, ε, hε, hoff, hf⟩ := exists_pushOff_of_chart χ hχ hS hμ.1 hμν
    obtain ⟨d₀, hd₀⟩ := exists_basis_curveClass (isOpen_pathComponent_of_surface hint₀ hedge₀) a hb
    obtain ⟨d₁, hd₁⟩ := exists_basis_curveClass_comp (e.trans χ) hd₀
    let d := d₁.map (Matrix.toLinearEquiv d₁ P hP)
    have hd : ∀ i, d i = ∑ j, P j i • curveClass
        ((χ : C(↥(Ψ '' F₀), F)).comp ((e : C(F₀, ↥(Ψ '' F₀))).comp (a j))) := fun i => by
      rw [Module.Basis.map_apply]
      refine (Matrix.toLin_self d₁ d₁ P i).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [hd₁]
      exact int_smul_eq_zsmul _ _ _
    refine ⟨F, f, d, hF, ⟨μ, ε, hε, hμ, hoff, hf⟩, fun i j => ?_⟩
    rw [hd, hd, transpose_mul_mul_apply]
    exact isLinkingNumber_of_chart χ hdet hχ hS hμ.1 hμν hε hoff hf
      (fun l => (e : C(F₀, ↥(Ψ '' F₀))).comp (a l)) (fun l => (contDiff_diffeo Ψ).comp (ha l))
      (hlk (fun l t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ha
        (fun l t => by simp only [Circle.periodic_exp t]) (fun l t => (a l (Circle.exp t)).2) hA₀)
      (fun l => P l i) (fun l => P l j)
  · rintro ⟨F, f, d, hF, ⟨μ, ε, hε, hμ, hoff, hf⟩, hA⟩
    -- the surface of a rotated chart and curves for a basis of its first homology
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨spherePole⟩
    obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem F).1 hF.ne_univ
    obtain ⟨R, k, hdet, hRq, hk⟩ := Link.exists_rotated_chart (L := L) (q := q)
      fun h => hq ((hF.2.2.1 q h).mem h)
    obtain ⟨S, χ, hS, hχ⟩ := hF.exists_space hk fun x hx h =>
      hq (Subtype.ext (h.trans hRq) ▸ hx)
    obtain ⟨ν, hν, hμν⟩ := exists_normal_of_sphere hdet χ hχ hk hS hμ
    obtain ⟨ι, a, ha, hb⟩ := exists_curves_of_components k.isClosed_carrier hS.2.1 hS.2.2.1
      fun p hp => (hS.2.2.2 p hp).imp fun g => Exists.imp fun b => And.right
    obtain ⟨d₀, hd₀⟩ :=
      exists_basis_curveClass (isOpen_pathComponent_of_surface hS.2.1 hS.2.2.1) a hb
    obtain ⟨d₁, hd₁⟩ := exists_basis_curveClass_comp χ hd₀
    let E : Fin r ≃ ι := d.indexEquiv d₁
    obtain ⟨A₀, hA₀⟩ := exists_isSeifertMatrixOfCurves hS.1 hS.2.1 hS.2.2.1 hν.2.1 hν.2.2.1
      (fun γ w h1 h2 => (hν.2.2.2 γ w h1 h2).1)
      (fun i t => (a (E i) (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (fun i => ha _)
      (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a (E i) (Circle.exp t)).2)
    let d₂ := d₁.reindex E.symm
    have hd₂ : ∀ i, d₂ i = curveClass ((χ : C(S, F)).comp (a (E i))) := fun i => by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, hd₁]
    have hd : ∀ i, d i = ∑ l, d₂.toMatrix d l i • curveClass ((χ : C(S, F)).comp (a (E l))) :=
      fun i => by
        refine (d₂.sum_toMatrix_smul_self d i).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
        rw [hd₂]
        exact int_smul_eq_zsmul _ _ _
    refine ⟨k, S, ν, Link.isotopicB_toSphere_of_rotated_chart hdet hk, hν, fun i => a (E i), A₀,
      d₂.toMatrix d, fun i => ha _, fun x₀ => ?_, hA₀, d₂.isUnit_det d, Matrix.ext fun i j => ?_⟩
    · obtain ⟨b, hb⟩ := hb x₀
      exact ⟨b.reindex (E.subtypeEquiv fun _ => Iff.rfl).symm, fun i => by
        simpa using hb ⟨E i, i.2⟩⟩
    · refine (hA i j).unique ?_
      rw [hd i, hd j, transpose_mul_mul_apply]
      exact isLinkingNumber_of_chart χ hdet hχ hν hμ.1 hμν hε hoff hf (fun l => a (E l))
        (fun l => ha _) hA₀ (fun l => d₂.toMatrix d l i) (fun l => d₂.toMatrix d l j)

end Knot
