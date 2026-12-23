/-
The quotient of the sum of a cylinder and the projective plane as the orbifold of three changes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.OrbitMap
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.OrbitMetric
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutFold
import Canon.Lemmas.FurtherProofs.SkeinTriangle.FoldedSum
import Canon.Lemmas.FurtherProofs.SkeinTriangle.StepEquivalence
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleStep

/-!
# The triple step of the example as a quotient

The closed four-manifold of the triangle, less one level, is the sum of the cylinder over the flat
three-torus and the projective plane.  Its quotient by the involution is the product of the line, a
circle and a sphere, with the surface of three changes.  For all radii of the circles of latitude
the quotient of the sum has a bundle which is isomorphic to the bundle of three changes.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleCover.exists_quotient`
-/

open scoped Manifold ContDiff ComplexConjugate Quaternion
open Set Function Manifold Metric
open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (ConeStructure ConeManifold)
open FurtherProofs.Orbifold.OrbifoldSpace (Move move proj IsSharp)
open FurtherProofs.SingularCube (SaddleEquations)

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- **The manifold less one level** is connected. -/
private theorem preconnectedSpace_cutCircuit {σ : Circle × ℂ → FlatTorus 3} (hσ : IsTube σ)
    (hι : ∀ z w, torusInvolution.toFun (σ (z, w)) = σ (z⁻¹, conj w))
    {oC : Manifold.Orientation (𝓡 4) (Circuit hσ)}
    (hoP : ((-Kirby.ProjectivePlane.orientation).restrictOpens planePart).Preserves oC (plane hσ))
    (hoC : (Surface.circleOrientation.prod
      ((FlatTorus.orientation 3).restrictOpens hσ.exterior)).Preserves oC (outer hσ))
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ)}
    (ho' : o'.Preserves oC fun x => x.1)
    {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) (FlatTorus 3) (FlatTorus 3) ∞}
    (hχ : IsFilling 0 σ χ σ) (hχ' : ∀ y, χ y = y)
    {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} (hc : c.source = univ)
    (hc' : c.target = {-1}ᶜ) (hco : Manifold3.realLine.Preserves Surface.circleOrientation c) :
    PreconnectedSpace (CutCircuit hσ) := by
  obtain ⟨S, hS, hSρ, -, hSl, -⟩ := exists_cutSum hσ hι hoP hoC ho' hχ hχ' hc hc' hco
    (ρ := ![1 / 128, 1 / 64, 1 / 32]) (by simp) (by norm_num) (by simp; norm_num)
      (by simp; norm_num) one_pos
  have hK := exists_isCompact_circleSum S (by rw [hSρ]; norm_num)
  have : ConnectedSpace (FlatTorus 3) :=
    FlatTorus.proj_surjective.connectedSpace FlatTorus.continuous_proj
  have h1 : IsPreconnected (S.outer '' (Ioi (S.size 2) ×ˢ univ)) := by
    refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (S.outer.continuousOn.mono ?_)
    rintro q ⟨hq, -⟩
    rw [S.source_outer]
    exact fun h => ((hq.trans_le (le_abs_self _)).trans_le h.1).not_ge
      (S.strictMono_size.monotone (Fin.zero_le _))
  refine ⟨isPreconnected_of_forall (S.outer (S.size 2 + 1, FlatTorus.proj 0)) fun x _ => ?_⟩
  obtain ⟨C, hC, hx, ⟨q, -, hq, hqC⟩, -⟩ :=
    exists_isPreconnected_late hσ hι hχ hc hc' hSl hS hK (S.size 2) x
  exact ⟨C ∪ S.outer '' (Ioi (S.size 2) ×ˢ univ), subset_univ _,
    .inr (mem_image_of_mem _ ⟨mem_Ioi.2 (lt_add_one _), trivial⟩), .inl hx,
    hC.union (S.outer q) hqC (mem_image_of_mem _ ⟨hq, trivial⟩) h1⟩

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {κ : Type}
  {U : κ → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : κ → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations} {τ : Fin 3 → ℝ} {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}
  {Θ : ProjectivePlane → ℝ × ProjectivePlane} {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} {σ : Circle × ℂ → FlatTorus 3}
  {S₀ : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : Orbifold.MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {G : Orbifold.QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}

/-- **The triple step of the example** is a quotient by an involution.  The double cover is the sum
of a cylinder and the projective plane, with any radii.  Its bundle is isomorphic to the given one,
and on the side of the plane the isomorphism is the identity where the cylinder does not reach. -/
theorem IsTripleCover.exists_quotient (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c)
    (hco : Manifold3.realLine.Preserves Surface.circleOrientation c)
    (hQ : IsAngular h U f Q) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) (hB : IsTorusBall B)
    (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hσ : IsTube σ) (hσB : ∀ x, torusFold (σ x) = B (β x))
    (hι : ∀ z w, torusInvolution.toFun (σ (z, w)) = σ (z⁻¹, conj w))
    (hσo : windOrientation.Preserves (FlatTorus.orientation 3) (σ ∘ torusWind))
    {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) (FlatTorus 3) (FlatTorus 3) ∞}
    (hχ : IsFilling 0 σ χ σ) (hχ' : ∀ y, χ y = y)
    (hG : IsTripleStep Q B S₀ τ G j) (hS₀ : S₀.IsOriented torusOrientation) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : Orbifold.OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) X)
      (s : Finset (Move (𝓘(ℝ, ℝ).prod (𝓡 3)) X)) (m : Move (𝓘(ℝ, ℝ).prod (𝓡 3)) X)
      (a : OpenPartialHomeomorph (Orbifold.OrbifoldSpace.Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X)
        (Circuit hσ)) (q : X ≃ₜ ℝ × CircleSphere),
      PreconnectedSpace (Orbifold.OrbifoldSpace.Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X) ∧
      IsSharp (𝓘(ℝ, ℝ).prod (𝓡 3)) X ∧ Orbifold.OrbifoldSpace.IsInvolution s m ∧
      a.source = univ ∧ a.target = {x | height hσ x ≠ -1} ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ a a.source ∧
      ContMDiffOn (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ a.symm a.target ∧
      (∀ x (p : planePart), a x = plane hσ p →
        q (proj x) = ((tripleProj c Θ p).1, B (tripleProj c Θ p).2)) ∧
      ∀ {ρ : Fin 3 → ℝ}, 0 < ρ 0 → ρ 0 < ρ 1 → 2 * ρ 1 ≤ ρ 2 → ρ 2 < 1 / 16 → ∃ b : ℝ,
        ∀ {X' : Type} [TopologicalSpace X'] [Orbifold.OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) X']
          {R' : Orbifold.MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X' 4}
          {G' : Orbifold.QuaternionBundle R'} {e : OpenPartialHomeomorph (ConeManifold D) X'}
          {V' : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K' : Set (ConeManifold D)},
          G.IsEquivalence G' e V' K' →
          ∃ P : Orbifold.ConjugateStep torusSlice m, P.sum.tube = σ ∧ P.sum.radius = ρ ∧
            (∀ t y, b ≤ |t| → q (proj (P.sum.outer (t, y))) = (t, torusFold y)) ∧
            IsLevelSum hσ χ 0 c a P.sum ∧
            ∃ V K, P.bundle.IsEquivalence G' ((D.part q isOpen_univ).trans e) V K ∧
              (∀ x ∈ K, |(q x).1| ≤ b ∨ q x ∈ K') ∧
              ∀ p, p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ P.sum.radius 2} →
                proj (P.sum.inner p) ∉ K := by
  let ι' := cutInvolution hσ hι
  let X := ι'.OrbitSpace
  obtain ⟨oC, hoP, hoC⟩ := Circuit.exists_orientation hσ hσo
  obtain ⟨o', ho'⟩ := exists_preserves_cutCircuit hσ oC
  obtain ⟨F, hFc, hFs, hF, hFp, hFl, hFo⟩ := hΘ.exists_fold hc hQ h₁ h₀ hB hσ hσB hι hBQ
    (fun _ _ _ => hG.isConformalAt) (fun _ _ _ _ => hG.isConformalAt_moving) hχ hχ' hoP hoC ho' hco
  obtain ⟨q, hqF, hq⟩ := ι'.exists_homeomorph (by simp) hFc hFs hF
  obtain rfl : (fun y => q (ι'.orbit y)) = F := funext hqF
  obtain ⟨s, m, hs, hm⟩ := ι'.exists_isInvolution
  obtain ⟨s', m', hs', hm'⟩ := exists_isInvolution_torusSlice
  obtain ⟨T₀, hT₀⟩ := Orbifold.SmoothInvolution.exists_isOriented (n := 4)
    (preserves_cutInvolution ho' (preserves_circuitInvolution hσ hι preserves_torusInvolution hoP
      hoC)) (by simp) (by simp)
  have hFm (y : CutCircuit hσ) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => q (ι'.orbit y)) y := by
    obtain ⟨k, w, -, hw⟩ := hFc y
    exact hw.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)
  have : Nonempty (offLevel hσ) := ⟨outer hσ (c 0, ⟨σ (1, 1), fun ⟨a, ha⟩ => one_ne_zero
    (congrArg Prod.snd (hσ.injective ha)).symm⟩), (height_outer hσ _).trans_ne
      (hc.target_eq.le (c.map_source (hc.source_eq ▸ mem_univ _)))⟩
  let a : OpenPartialHomeomorph (CutCircuit hσ) (Circuit hσ) :=
    (offLevel hσ).openPartialHomeomorphSubtypeCoe this
  have ha : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ a a.source :=
    (isLocalDiffeomorph_cutCircuit hσ).contMDiff.contMDiffOn
  have ha' : ContMDiffOn (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ a.symm a.target :=
    contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ => isLocalDiffeomorph_cutCircuit hσ x
  have ha1 : a.target = {x | height hσ x ≠ -1} :=
    (offLevel hσ).openPartialHomeomorphSubtypeCoe_target this
  refine ⟨X, inferInstance, inferInstance, inferInstance, s, m, a, q,
    preconnectedSpace_cutCircuit hσ hι hoP hoC ho' hχ hχ' hc.source_eq hc.target_eq hco, ι'.isSharp,
    hs, rfl, ha1, ha, ha', hFp, ?_⟩
  intro ρ hρ₀ hρ₁ hρ₂ hρ
  obtain ⟨S, hS, hSρ, hSε, hSl, ho, hi, hSi, hSo, hK, hC, ⟨C, hC', hC1, hC2, hC3⟩, hqi, hqo⟩ :=
    exists_foldedSum hc hco hB hσ hσB hι hχ hχ' hoP hoC ho' hT₀ hFp hFl hρ₀ hρ₁ hρ₂ hρ
  have h1 : Orbifold.IsSymmetricSum (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (X := X) m' m S := by
    refine ⟨fun z w => ?_, fun {p} hp => (hm _).trans (hSi p hp), fun {q} hq =>
      (hm _).trans ((hSo q hq).trans (congrArg (fun y => S.outer (q.1, y)) (hm' q.2).symm))⟩
    show (move m' : FlatTorus 3 → FlatTorus 3) (S.tube (z, w)) = S.tube (z⁻¹, conj w)
    rw [hS]
    exact (hm' _).trans (hι z w)
  have h2 (r : ℝ) (x : CutCircuit hσ) : ∃ C : Set (CutCircuit hσ), IsPreconnected C ∧ x ∈ C ∧
      (∃ q ∈ S.outer.source, r < q.1 ∧ S.outer q ∈ C) ∧ ∀ y ∈ C,
        (move m : CutCircuit hσ → CutCircuit hσ) y = y ↔
          (move m : CutCircuit hσ → CutCircuit hσ) x = x := by
    simp only [hm]
    exact hC r x
  obtain ⟨b, hb⟩ := hC'.exists_bound_of_continuousOn (f := Prod.fst) continuous_fst.continuousOn
  refine ⟨b + 1, fun {X'} _ _ {R' G' e V' K'} hG' => ?_⟩
  have h0 := exists_conjugateStep_isEquivalence
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (X := X) (S := S) (T₀ := T₀)
    (a := a) h1 hSl hs hs' hm' ι'.isSharp ho hi hSε hK h2 hG.isPositiveOver hG.apply_eq
      hG.isIdentification hG.agreesAlong hG' q hq hFm
      (fun y hy => InstantonKnot.MetricFrame.IsOriented.det_derivMatrix_pos (T' := T₀.cover) hT₀
        hS₀.cylinder (hFo y fun h => hs.move_ne hy ((hm y).trans h))) hC' hC1
          (fun p hp => hG.source_eq ▸ hC2 p hp) hC3 hqi hqo
  obtain ⟨P, h3, h4, h5, h6, V, K, h7, h8, h9⟩ := h0
  refine ⟨P, h3.trans hS, h4.trans hSρ, fun t y ht => ?_, h6, V, K, h7, fun x hx =>
    (h8 x hx).imp_left fun h => (hb _ h).trans (lt_add_one b).le, h9⟩
  rw [h5]
  exact (hC3 (t, y) fun h => (ht.trans (hb _ h)).not_gt (lt_add_one b)).2

end FurtherProofs.SkeinTriangle
