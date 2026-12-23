/-
Product cobordisms of links with arcs and their bundles.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry

/-!
# Products of the line with a link

The geometry of a cobordism from a link with an arc to itself may be the same at all times.  Then
its orbifold is the product of the line with the orbifold of the link, and its bundle is that of the
product.

## Main result

* `FurtherProofs.Orbifold.IsGeometry.exists_product`: the bundle of a product.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {S P : Set (ℝ × ℍ[ℝ])} {G : Gram4} {A : PairPath} {ζ : SimpleFunction} {g : ConeMetric ζ}
  {T₁ : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F₁ : QuaternionBundle T₁}

/-- **The bundle of a product** of the line with a link is the cylinder over that of the link. -/
theorem IsGeometry.exists_product (h : IsGeometry Γ Γ g.gram g.gram M M S P G A)
    (hζ : IsDefiningFunction Γ ζ.toFun)
    (hS : ∀ t, Prod.mk t ⁻¹' S = {x | ∃ i θ, x = toQuaternion (Γ.link i θ)})
    (hP : ∀ t, Prod.mk t ⁻¹' P = {x | ∃ r ∈ Icc (0 : ℝ) 1, x = toQuaternion (Γ.arcCoe r)})
    (hG : ∀ t x, ‖x‖ = 1 → (∀ i θ, x ≠ toQuaternion (Γ.link i θ)) → G t x = productGram (g.gram x))
    (hA : ∀ t, ∀ x ∈ Γ.complement, (A t).1 x = 0 ∧ ∀ k, (A t).2 k x = M k x)
    (hM : IsSingularModel Γ M) (h₁ : IsSphere Γ.complement g.gram M g.frameMatrix F₁ fun x => x.1)
    (N : letI := borel (ConeSphere ζ); haveI : BorelSpace (ConeSphere ζ) := ⟨rfl⟩; SliceTerm F₁) :
    ∃ (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle T) (R : Gram4)
      (Z : F.Cobordism (fun _ : Fin 1 => sliceDatum N) fun _ : Fin 1 => sliceDatum N)
      (j : OpenPartialHomeomorph (ℝ × ConeSphere ζ) (ConeManifold D)),
      IsStructureOf D S G ∧ IsCobordism (sliceComplement S P) G A R F
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      j.source = univ ∧ j.target = univ ∧ (∀ p, j p = (p.1, (toConeSphere ζ).symm p.2)) ∧
      F₁.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j ∧
      (∀ p : ℝ × ConeSphere ζ, p.1 < 0 → (Z.endAt (.inl 0)).map p = j p) ∧
      ∀ p : ℝ × ConeSphere ζ, 0 < p.1 → (Z.endAt (.inr 0)).map p = j (1 + p.1, p.2) := by
  obtain ⟨D, hD⟩ := h.isOrbifoldMetricAlong.exists_isStructureOf
  obtain ⟨T, F, hF⟩ := hD.exists_quaternionBundle h.isSheet h.isSingularModelAlong
    h.isOrbifoldMetricAlong.isCobordismFrame
  have hc : IsCollar univ S (sliceComplement S P) G A (fun t x => orthonormalMatrix (G t x)) g
      Γ.complement M g.frameMatrix :=
    .of_slices hζ (fun t _ => hS t) (fun t _ => hP t) (fun t _ => hG t) fun t _ => hA t
  have hm (s : Set ℝ) : IsProductOver s S G g :=
    ⟨fun _ => hc.mem_iff trivial, fun _ => hc.gram_eq trivial⟩
  obtain ⟨j, hjs, hjt, hja, hjl⟩ := hD.exists_collarMap isOpen_univ hc.toIsProductOver 0
  obtain ⟨j₁, hs₁, ht₁, ha₁, -⟩ := hD.exists_collarMap isOpen_Iio (hm _) 0
  obtain ⟨j₀, hs₀, ht₀, ha₀, -⟩ := hD.exists_collarMap isOpen_Ioi (hm _) 1
  obtain ⟨U, hU, hUm, V, hV, hVm, hi, h2⟩ :=
    hc.exists_regauge_isIdentification (r := .refl _) hF hζ hM
      (fun x => ⟨_, OrbifoldSpace.isLift_refl x⟩) h₁ hjs hja hjl
  have hF' := hF.regauge (hS := hU) (hm := hUm) (hU := hV) (hmul := hVm)
    fun y hy => h2 y fun _ => hy
  have hj (p : ℝ × ConeSphere ζ) : j p = (p.1, (toConeSphere ζ).symm p.2) :=
    (hja p).trans (by rw [zero_add])
  have hs (p : ℝ × ConeSphere ζ) : p ∈ j.source := hjs ▸ trivial
  -- the ends are parts of the product, one of them later
  have hi₁ := hi.restrOpen (j₁.open_source)
  have h3 : j₀.source ⊆ ((InstantonKnot.translate (ConeSphere ζ) 1).trans j).source :=
    fun p _ => ⟨mem_univ p, hs _⟩
  have hi₀ := ((F₁.toMetricBundle.isIdentification_translate 1).trans hi).restrOpen j₀.open_source
  obtain ⟨Z, hZ₁, hZ₀⟩ := exists_cobordism_of_isIdentification (N₁ := sliceDatum N)
    (N₀ := sliceDatum N) zero_lt_one
    (contDiff_fst.contMDiff.comp (g := Prod.fst (α := ℝ) (β := ℍ[ℝ])) hF'.isReading.contMDiff)
    hs₁ hs₀ ht₁ ht₀ (fun p => congrArg Prod.fst (ha₁ p)) (fun p => congrArg Prod.fst (ha₀ p))
    (hi₁.of_eqOnSource
      ⟨(inter_eq_right.2 fun p _ => hs p).symm, fun p _ => (ha₁ p).trans (hja p).symm⟩)
    (hi₀.of_eqOnSource ⟨(inter_eq_right.2 h3).symm, fun p _ =>
      (ha₀ p).trans ((congrArg (·, _) (add_comm 1 p.1)).trans (hj (p.1 + 1, p.2)).symm)⟩)
  exact ⟨D, _, _, _, Z, j, hD, hF', eq_univ_of_forall hs,
    hjt.trans (eq_univ_of_forall fun _ => trivial), hj, hi,
    fun p _ => (hZ₁ p).trans ((ha₁ p).trans (hja p).symm),
    fun p _ => (hZ₀ p).trans ((ha₀ p).trans (hj (1 + p.1, p.2)).symm)⟩

end FurtherProofs.Orbifold
