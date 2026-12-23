/-
The sum of a cylinder and the projective plane over the product of the line and the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Angles
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutStrata
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutSum
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusBallEquation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSliceForms
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleOrientation

/-!
# The sum of a cylinder and the projective plane in the example

The closed four-manifold of the triangle, less one level, is the sum of the cylinder over the flat
three-torus and the projective plane.  The half turn of the torus and the conjugation of the plane
give an involution of this sum.  Off a compact set a map to the product of the line, a circle and a
sphere is that of the cylinder.

## Main results

* `FurtherProofs.SkeinTriangle.exists_isPreconnected_late`: the strata of the involution reach
  the late part of the cylinder.
* `FurtherProofs.SkeinTriangle.preserves_cutInvolution`,
  `FurtherProofs.SkeinTriangle.preserves_torusInvolution`: the orientations.
* `FurtherProofs.SkeinTriangle.exists_foldedSum`: the sum.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Function Manifold Metric
open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (SmoothInvolution)

noncomputable section

namespace FurtherProofs.SkeinTriangle

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] {σ : Circle × ℂ → Y} (hσ : IsTube σ)
  {ι : SmoothInvolution (𝓡 3) Y} (hι : ∀ z w, ι.toFun (σ (z, w)) = σ (z⁻¹, conj w))

/-- Each point is joined to the late part of the cylinder inside its stratum. -/
theorem exists_isPreconnected_late {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y ∞}
    (h : IsFilling 0 σ χ σ) {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}
    (hc : c.source = univ) (hc' : c.target = {-1}ᶜ)
    {S : CircleSum Y ProjectivePlane (CutCircuit hσ) (latitudeMap (1 / 2)) Real.pi}
    (hS : IsLevelSum hσ χ 0 c (fun x => x.1) S) (hSσ : S.tube = σ)
    (hK : ∀ r, ∃ K, IsCompact K ∧ (S.outer '' {q | r < |q.1|})ᶜ ⊆ K) (r : ℝ) (x : CutCircuit hσ) :
    ∃ C : Set (CutCircuit hσ), IsPreconnected C ∧ x ∈ C ∧
      (∃ q ∈ S.outer.source, r < q.1 ∧ S.outer q ∈ C) ∧
      ∀ y ∈ C, (cutInvolution hσ hι).toFun y = y ↔ (cutInvolution hσ hι).toFun x = x := by
  obtain ⟨m, hm⟩ := hS.exists_apply_outer_eq
  obtain ⟨K, hK, hSK⟩ := hK (max (max m |r|) (S.size 0))
  have h1 : Continuous fun y : CutCircuit hσ => |c.symm (height hσ y.1)| := by
    refine continuous_abs.comp (continuousOn_univ.1 (c.contMDiffOn_invFun.continuousOn.comp
      ((contMDiff_height hσ).continuous.comp
        (isLocalDiffeomorph_cutCircuit hσ).contMDiff.continuous).continuousOn fun y _ => ?_))
    exact hc' ▸ y.2
  obtain ⟨R, hR⟩ := hK.bddAbove_image h1.continuousOn
  obtain ⟨C, hC, hxC, ⟨y, hy, t, ht, hyt⟩, hCx⟩ :=
    exists_isPreconnected_cutCircuit hσ hι hc hc' x (max R 0)
  refine ⟨C, hC, hxC, ?_, hCx⟩
  have hct : c.symm (c t) = t := c.left_inv (hc ▸ mem_univ t)
  have h2 : y ∉ K := fun hyK => by
    have h2 := hR (mem_image_of_mem _ hyK)
    simp only [hyt, hct] at h2
    exact (((le_max_left _ _).trans_lt ht).trans_le (le_abs_self t)).not_ge h2
  obtain ⟨q, hq, rfl⟩ := not_not.1 fun h => h2 (hSK h)
  simp only [mem_ofPred_eq, max_lt_iff] at hq
  have h3 : q ∈ S.outer.source := by
    rw [S.source_outer]
    exact fun h => h.1.not_gt hq.2
  have h4 := congrArg Prod.fst (hm q h3 (.inr (.inl hq.1.1.le)))
  rw [hSσ, levelMap_fst hσ h, hyt] at h4
  have h5 : t = q.1 := c.injOn (hc ▸ mem_univ t) (hc ▸ mem_univ q.1) h4
  refine ⟨q, h3, ?_, hy⟩
  have h6 : 0 < q.1 := h5 ▸ (le_max_right _ _).trans_lt ht
  rw [← abs_of_pos h6]
  exact (le_abs_self r).trans_lt hq.1.2

variable {hσ hι} {oC : Manifold.Orientation (𝓡 4) (Circuit hσ)}
  {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ)}

/-- The orientation of the manifold less one level. -/
theorem preserves_cutInvolution (ho' : o'.Preserves oC fun x => x.1)
    (h : oC.Preserves oC (circuitInvolution hσ hι).toFun) :
    o'.Preserves o' (cutInvolution hσ hι).toFun := fun x => by
  have h1 := (isLocalDiffeomorph_cutCircuit hσ).contMDiff.mdifferentiable (by simp)
  exact (ho' _).of_comp_left ((h _).comp (ho' x)
    ((circuitInvolution hσ hι).contMDiff.mdifferentiable (by simp) _) (h1 x)) (h1 _)
    ((cutInvolution hσ hι).contMDiff.mdifferentiable (by simp) _)

end

variable {τ : Fin 3 → ℝ} {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}
  {Θ : ProjectivePlane → ℝ × ProjectivePlane} {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} {σ : Circle × ℂ → FlatTorus 3}

/-- The half turn of the torus keeps the orientation. -/
theorem preserves_torusInvolution : (FlatTorus.orientation 3).Preserves (FlatTorus.orientation 3)
    torusInvolution.toFun := fun x => by
  let e : FlatTorus 3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FlatTorus 3 := ⟨⟨torusInvolution.toFun, torusInvolution.toFun,
    torusInvolution.involutive, torusInvolution.involutive⟩, torusInvolution.contMDiff,
      torusInvolution.contMDiff⟩
  obtain ⟨y, hy⟩ := torusInvolution.dense.nonempty
  have h1 : torusTurn (torusTurn y) ≠ torusTurn y := fun h =>
    hy (torusInvolution.involutive.injective h)
  have h2 : torusFold ∘ torusInvolution.toFun = torusFold :=
    funext fun z => torusFold_eq_iff.2 (.inr rfl)
  have h3 : (FlatTorus.orientation 3).PreservesAt (FlatTorus.orientation 3)
      torusInvolution.toFun y :=
    (preservesAt_torusFold h1).of_comp_left (f := torusInvolution.toFun)
      (h2.symm ▸ preservesAt_torusFold hy) (contMDiff_torusFold.mdifferentiable (by simp) _)
        (torusInvolution.contMDiff.mdifferentiable (by simp) _)
  have : ConnectedSpace (FlatTorus 3) :=
    FlatTorus.proj_surjective.connectedSpace FlatTorus.continuous_proj
  exact h3.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun z _ => e.isLocalDiffeomorph z) (mem_univ y) (mem_univ x)

/-- The sum in the manifold less one level, over the map to the product. -/
theorem exists_foldedSum (hc : IsClock τ c)
    (hco : Manifold3.realLine.Preserves Surface.circleOrientation c) (hB : IsTorusBall B)
    (hσ : IsTube σ) (hσB : ∀ x, torusFold (σ x) = B (β x))
    (hι : ∀ z w, torusInvolution.toFun (σ (z, w)) = σ (z⁻¹, conj w))
    {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) (FlatTorus 3) (FlatTorus 3) ∞}
    (hχ : IsFilling 0 σ χ σ) (hχ' : ∀ y, χ y = y) {oC : Manifold.Orientation (𝓡 4) (Circuit hσ)}
    (hoP : ((-Kirby.ProjectivePlane.orientation).restrictOpens planePart).Preserves oC (plane hσ))
    (hoC : (Surface.circleOrientation.prod
      ((FlatTorus.orientation 3).restrictOpens hσ.exterior)).Preserves oC (outer hσ))
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ)}
    (ho' : o'.Preserves oC fun x => x.1)
    {T : InstantonKnot.MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ) 4} (hT : T.IsOriented o')
    {F : CutCircuit hσ → ℝ × CircleSphere}
    (hFp : ∀ (x) (p : planePart), x.1 = plane hσ p →
      F x = ((tripleProj c Θ p).1, B (tripleProj c Θ p).2))
    (hFl : ∀ x q, levelMap hσ χ σ 0 x.1 = q →
      c.symm q.1 ∉ Icc (τ 2) (τ 0 + 1) ∨ torusFold q.2 ∉ B '' closedBall 0 1 →
        F x = (c.symm q.1, torusFold q.2))
    {ρ : Fin 3 → ℝ} (hρ₀ : 0 < ρ 0) (hρ₁ : ρ 0 < ρ 1) (hρ₂ : 2 * ρ 1 ≤ ρ 2) (hρ : ρ 2 < 1 / 16) :
    ∃ S : CircleSum (FlatTorus 3) ProjectivePlane (CutCircuit hσ) (latitudeMap (1 / 2)) Real.pi,
      S.tube = σ ∧ S.radius = ρ ∧ S.size 2 < 1 ∧ IsLevelSum hσ χ 0 c (fun x => x.1) S ∧
      torusSlice.frame.cover.cylinder.IsPositive T S.outer ∧ latitudeFrame.IsPositive T S.inner ∧
      (∀ p ∈ S.inner.source, (cutInvolution hσ hι).toFun (S.inner p) = S.inner (conjugate p)) ∧
      (∀ q ∈ S.outer.source,
        (cutInvolution hσ hι).toFun (S.outer q) = S.outer (q.1, torusTurn q.2)) ∧
      (∀ r, ∃ K, IsCompact K ∧ (S.outer '' {q | r < |q.1|})ᶜ ⊆ K) ∧
      (∀ (r : ℝ) (x : CutCircuit hσ), ∃ C, IsPreconnected C ∧ x ∈ C ∧
        (∃ q ∈ S.outer.source, r < q.1 ∧ S.outer q ∈ C) ∧
          ∀ y ∈ C, (cutInvolution hσ hι).toFun y = y ↔ (cutInvolution hσ hι).toFun x = x) ∧
      (∃ C : Set (ℝ × CircleSphere), IsCompact C ∧ (∀ p ∈ C, p.2.1 ≠ -1) ∧
        (∀ p ∉ C, p.1 ∈ Icc (τ 2) (τ 0 + 1) → p.2 ∉ B '' closedBall 0 1) ∧
        ∀ p : ℝ × FlatTorus 3, (p.1, torusFold p.2) ∉ C → p ∉ tubeBox S.tube (S.size 1) ∧
          F (S.outer p) = (p.1, torusFold p.2)) ∧
      (∀ p ∈ S.inner.source, (F (S.inner p)).2.1 ≠ -1) ∧
      ∀ p ∈ S.outer.source, (F (S.outer p)).2.1 ≠ -1 → (torusFold p.2).1 ≠ -1 := by
  obtain ⟨S, hS, hSρ, hSε, hSl, hSo, hSi, hSo'⟩ := exists_cutSum hσ hι hoP hoC ho' hχ hχ'
    hc.source_eq hc.target_eq hco hρ₀ hρ₁ hρ₂ hρ (ε := 1 / 2) (by norm_num)
  have hK := exists_isCompact_circleSum S (by rw [hSρ]; linarith)
  obtain ⟨M₀, hM₀⟩ := hSl.exists_apply_outer_eq
  rw [hS] at hM₀
  refine ⟨S, hS, hSρ, by rw [hSε]; norm_num, hSl, (hSo hT).2 isOriented_torusSlice, (hSo hT).1,
    hSi, hSo', hK, fun r x =>
    exists_isPreconnected_late hσ hι hχ hc.source_eq hc.target_eq hSl hS hK r x, ?_, ?_, ?_⟩
  · have hs1 := S.size_pos.trans (S.strictMono_size (by decide : (0 : Fin 3) < 1))
    set M := |M₀| + S.size 1 + |τ 2| + |τ 0 + 1| with hM
    have hτM {t : ℝ} (ht : t ∈ Icc (τ 2) (τ 0 + 1)) : |t| ≤ M := by
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [ht.1, neg_abs_le (τ 2), abs_nonneg M₀, abs_nonneg (τ 0 + 1)]
      · linarith [ht.2, le_abs_self (τ 0 + 1), abs_nonneg M₀, abs_nonneg (τ 2)]
    have hM1 : S.size 1 ≤ M := by
      linarith [abs_nonneg M₀, abs_nonneg (τ 2), abs_nonneg (τ 0 + 1)]
    have hMM : M₀ ≤ M := by
      linarith [le_abs_self M₀, abs_nonneg (τ 2), abs_nonneg (τ 0 + 1)]
    let C : Set CircleSphere :=
      torusFold '' (σ '' (univ ×ˢ closedBall 0 M)) ∪ B '' closedBall 0 1
    have hC : IsCompact C := (((isCompact_univ.prod (isCompact_closedBall 0 M)).image
      hσ.isLocalDiffeomorph.contMDiff.continuous).image contMDiff_torusFold.continuous).union
        ((isCompact_closedBall 0 1).image hB.isLocalDiffeomorph.contMDiff.continuous)
    refine ⟨Icc (-M) M ×ˢ C, isCompact_Icc.prod hC, ?_, fun p hp hp1 hp2 => hp
      ⟨abs_le.1 (hτM hp1), .inr hp2⟩, fun p hp => ?_⟩
    · rintro p ⟨-, ⟨_, ⟨v, -, rfl⟩, hv⟩ | ⟨v, -, hv⟩⟩
      · rw [← hv, hσB]
        exact hB.fst_ne _
      · rw [← hv]
        exact hB.fst_ne _
    have h1 : p ∉ tubeBox S.tube (S.size 1) := by
      rintro ⟨h1, v, h2, h3⟩
      rw [hS] at h3
      exact hp ⟨abs_le.1 (h1.trans hM1), .inl ⟨_, ⟨v, ⟨mem_univ _,
        mem_closedBall_zero_iff.2 (h2.trans hM1)⟩, h3⟩, rfl⟩⟩
    have h2 : p ∈ S.outer.source := by
      rw [S.source_outer]
      exact fun h => h1 (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le _)) h)
    have h3 : levelMap hσ χ σ 0 (S.outer p).1 = (c p.1, p.2) := by
      refine hM₀ p h2 ?_
      by_cases h3 : |p.1| ≤ M
      · by_cases h4 : p.2 ∈ range σ
        · obtain ⟨v, hv⟩ := h4
          refine .inr (.inr ⟨v.1, v.2, hMM.trans (not_lt.1 fun h5 => hp ⟨abs_le.1 h3,
            .inl ⟨_, ⟨v, ⟨mem_univ _, mem_closedBall_zero_iff.2 h5.le⟩, hv⟩, rfl⟩⟩), hv.symm⟩)
        · exact .inl h4
      · exact .inr (.inl (hMM.trans (not_le.1 h3).le))
    have h4 : c.symm (c p.1) = p.1 := c.left_inv (hc.source_eq ▸ mem_univ _)
    refine ⟨h1, (hFl _ _ h3 ?_).trans (Prod.ext h4 rfl)⟩
    show c.symm (c p.1) ∉ _ ∨ _
    rw [h4]
    by_cases h5 : |p.1| ≤ M
    · exact .inr fun h6 => hp ⟨abs_le.1 h5, .inr h6⟩
    · exact .inl fun h6 => h5 (hτM h6)
  · intro p hp
    obtain ⟨l, hl⟩ := hSl.exists_apply_inner
    obtain ⟨p', hp', -⟩ := hl p hp
    rw [hFp _ p' hp']
    exact hB.fst_ne _
  · intro p hp h
    by_cases h1 : p.2 ∈ range σ
    · obtain ⟨v, hv⟩ := h1
      rw [← hv, hσB]
      exact hB.fst_ne _
    by_cases h2 : torusFold p.2 ∈ B '' closedBall 0 1
    · obtain ⟨v, -, hv⟩ := h2
      rw [← hv]
      exact hB.fst_ne _
    have h3 := hM₀ p hp (.inl h1)
    rw [hFl _ _ h3 (.inr h2)] at h
    exact h

end FurtherProofs.SkeinTriangle
