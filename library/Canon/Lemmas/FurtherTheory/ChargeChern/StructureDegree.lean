/-
The degree of the Euler structures of the surgery framed by zero on the unknot.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.UnknotValue
import Canon.Lemmas.FurtherTheory.ChargeChern.WindingKnot

/-!
# Euler structures of the surgery framed by zero are integers

On the manifold obtained by surgery along the great circle framed by `0` the structures are told
apart by an integer `D σ`, the degree of a field on the sphere.  The degree of `-u` is minus that
of `u`, a twist along a knot adds the winding of the angle along the knot, and the structure of
the charge `k` has the degree `(k - 1) / 2`.

## Main results

* `FurtherTheory.ChargeChern.exists_meridian`: the meridian as a singular simplex.
* `FurtherTheory.ChargeChern.exists_structureDegree`: the degree and its laws.
* `FurtherTheory.ChargeChern.exists_knot_of_winding`: knots with any winding of the angle.
* `FurtherTheory.ChargeChern.exists_twist_between`: a twist from any structure to any other.
* `FurtherTheory.ChargeChern.eq_of_reflTransGen`: invariants of chains of steps.
-/

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

open Knot.SphereTube Manifold3.UnknotSurgery Manifold3.ZeroSurgery
  Manifold3.IsChargeStructure

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M}
  {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ}

/-- A meridian circle of the great circle, in the manifold obtained by surgery. -/
theorem exists_meridian
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ) :
    ∃ μ : C(stdSimplex ℝ (Fin 2), M), ∀ s, μ s = φ (tube 0 0
      (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I))) := by
  obtain ⟨-, -, -, -, -, he, -⟩ := id hφ
  exact ⟨⟨fun s => φ (tube 0 0
      (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I))),
    he.continuous.comp (f := fun s : stdSimplex ℝ (Fin 2) =>
      (⟨_, (tube 0).mem_complement 0 0 (Complex.exp_ne_zero
        (2 * Real.pi * ((s : Fin 2 → ℝ) 1 : ℂ) * Complex.I))⟩ :
        greatCircle.complement))
      ((((tube 0).contMDiff 0).continuous.comp (continuous_const.prodMk
        (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_apply 1).comp continuous_subtype_val))).mul continuous_const)))).subtype_mk
            _)⟩, fun _ => rfl⟩

/-- **The degree of the structures of the surgery framed by `0`.** -/
theorem exists_structureDegree
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    {f : C(M, Circle)}
    (hf : ∀ y ∈ greatCircle.complement,
      (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4))))
    (hα : IsWindingHom (fun x => (f x : ℂ)) α) :
    ∃ D : SmoothEulerStructure (𝓡 3) M → ℤ, Function.Injective D ∧
      (∀ (u : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
        (hu' : IsRelativeVectorField (𝓡 3) fun x => -u x),
        D (SmoothEulerStructure.mk (fun x => -u x) hu') = -D (SmoothEulerStructure.mk u hu)) ∧
      (∀ (l : Knot.Link (𝓡 3) M 1) (V : Knot.Tube l) (γ : C(stdSimplex ℝ (Fin 2), M))
        (u v : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
        (hv : IsRelativeVectorField (𝓡 3) v),
        (∀ s, γ s = l 0 (2 * Real.pi * (s : Fin 2 → ℝ) 1)) → IsTwistOn univ V u v →
        D (SmoothEulerStructure.mk v hv) = D (SmoothEulerStructure.mk u hu) +
          α (cycleClass ℤ (singularChainComplexB ℤ M) 1
            (singularChainComplexB.ofSimplex ℤ 1 γ))) ∧
      ∀ (k : Fin 1 → ℤ) (σ : SmoothEulerStructure (𝓡 3) M),
        Manifold3.IsChargeStructure o (tube 0) φ k σ → k 0 = 2 * D σ + 1 := by
  have := hφ.1
  obtain ⟨K, T', hT', -⟩ := Manifold3.UnknotCharge.exists_directedTube_zero hφ
  have hex : ∀ σ : SmoothEulerStructure (𝓡 3) M, ∃ d : ℤ,
      ∀ (G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
        SmoothEulerStructure.mk G hG = σ → HasSphereDegree φ T' 1 G d := by
    intro σ
    obtain ⟨⟨G, hG⟩, rfl⟩ := Quotient.exists_rep σ
    obtain ⟨d, hd⟩ := exists_hasSphereDegree hφ hT' hG (le_refl (1 : ℝ))
    exact ⟨d, fun G' hG' h => hd.congr hφ hT' le_rfl (Quotient.exact h.symm) hG⟩
  choose D hD using hex
  refine ⟨D, fun σ τ h => ?_, fun u hu hu' => ?_, fun l V γ u v hu hv hγ htw => ?_,
    fun k σ h => ?_⟩
  · obtain ⟨⟨G, hG⟩, rfl⟩ := Quotient.exists_rep σ
    obtain ⟨⟨G', hG'⟩, rfl⟩ := Quotient.exists_rep τ
    exact Quotient.sound (homologous_of_hasSphereDegree hφ hT' hG hG' (h ▸ hD _ G hG rfl)
      (hD _ G' hG' rfl))
  · exact (hD _ _ hu' rfl).unique hφ hT' hu'.2.1 le_rfl
      ((hD _ u hu rfl).neg hφ hT' hu.2.1 le_rfl)
  · exact (hD _ v hv rfl).unique hφ hT' hv.2.1 le_rfl
      (hasSphereDegree_add_winding hφ hT' hf hα hγ hu hv htw (hD _ u hu rfl))
  · obtain ⟨G, hG, d, rfl, hk, hd⟩ := exists_degree_of_isChargeStructure hφ hT' h
    rw [hk, hd.unique hφ hT' hG.2.1 le_rfl (hD _ G hG rfl)]

/-- On the surgery framed by `0` the angle winds any number of times along some knot. -/
theorem exists_knot_of_winding
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    {f : C(M, Circle)}
    (hf : ∀ y ∈ greatCircle.complement,
      (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4))))
    (hα : IsWindingHom (fun x => (f x : ℂ)) α) (m : ℤ) :
    ∃ (l : Knot.Link (𝓡 3) M 1) (_ : Knot.Tube l) (γ : C(stdSimplex ℝ (Fin 2), M)),
      (∀ s, γ s = l 0 (2 * Real.pi * (s : Fin 2 → ℝ) 1)) ∧
      α (cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 γ)) = m := by
  have := hφ.1
  obtain ⟨K, T', hT', -⟩ := Manifold3.UnknotCharge.exists_directedTube_zero hφ
  obtain ⟨μ, hμ⟩ := exists_meridian hφ
  obtain ⟨l, V, γ, hγ, hclass⟩ := exists_windingKnot hT' hμ m
  have hm := windingHom_meridian hf hα 1 (μ := μ) fun s => by rw [hμ, Int.cast_one, mul_one]
  refine ⟨l, V, γ, hγ, ?_⟩
  rw [hclass]
  exact (map_zsmul α m _).trans ((congrArg _ hm).trans (mul_one _))

/-- On the surgery framed by `0` a twist along some knot leads from any structure to any other. -/
theorem exists_twist_between
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (s t : SmoothEulerStructure (𝓡 3) M) :
    ∃ (l : Knot.Link (𝓡 3) M 1) (V : Knot.Tube l) (γ : C(stdSimplex ℝ (Fin 2), M))
      (u v : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
      (hv : IsRelativeVectorField (𝓡 3) v),
      (∀ x, γ x = l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) ∧ SmoothEulerStructure.mk u hu = s ∧
      IsTwistOn univ V u v ∧ SmoothEulerStructure.mk v hv = t := by
  have := hφ.1
  obtain ⟨f, α, hf, hα⟩ := exists_angle hφ
  obtain ⟨D, hinj, -, htwist, -⟩ := exists_structureDegree hφ hf hα
  obtain ⟨l, V, γ, hγ, hval⟩ := exists_knot_of_winding hφ hf hα (D t - D s)
  obtain ⟨u, v, hu, hv, rfl, huv⟩ := Manifold3.ZeroSurgery.exists_twist V s
  have h1 := htwist l V γ u v hu hv hγ huv
  exact ⟨l, V, γ, u, v, hu, hv, hγ, rfl, huv, hinj (by omega)⟩

/-- A function which the steps do not change is not changed by chains of steps. -/
theorem eq_of_reflTransGen {X Y : Type*} {R : X → X → Prop} {F : X → Y}
    (hF : ∀ a b, R a b → F a = F b) {a b : X} (h : Relation.ReflTransGen R a b) : F a = F b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hF _ _ hbc)

end FurtherTheory.ChargeChern
