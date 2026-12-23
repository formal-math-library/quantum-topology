/-
The quotient map of the closed four-manifold of a triangle of surgeries, less one level.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeCylinder
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Angles
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutStrata
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutSum
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSlice
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusTube

/-!
# The quotient map

Complex conjugation acts on the closed four-manifold of a triangle of surgeries on the three-torus,
less one level.  The quotient is the product of the line with a circle and a sphere, and the real
points lie over the surface of the three changes of a crossing.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleCover.exists_fold`: the quotient map.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (ConeStructure IsRootAt exists_isRootAt_of_ne_zero)
open FurtherProofs.SingularCube (SaddleEquations)
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Manifold Metric

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {κ : Type}
  {U : κ → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : κ → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
  {Q : SaddleEquations} {τ : Fin 3 → ℝ} {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}
  {Θ : ProjectivePlane → ℝ × ProjectivePlane} {β : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} {σ : Circle × ℂ → FlatTorus 3}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}

/-! ### The places in the ball -/

private theorem isLocalDiffeomorph_prodMap_ball (hB : IsTorusBall B) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id B : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × CircleSphere) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap hB.isLocalDiffeomorph

/-- The other changes are over, or have not begun. -/
private theorem change_spec (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) (t : ℝ) (l : Fin 3) :
    (change τ t < l → τ l + 1 < t) ∧ (l < change τ t → t < τ l) := by
  unfold change
  split_ifs <;> fin_cases l <;> simp <;> linarith

/-- **The equations of the surface in the ball** are those of the matrices of rank one, up to
factors and conjugation. -/
private theorem equation_ball (hQ : IsAngular h U f Q) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    (hB : IsTorusBall B)
    (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hD : ∀ (t : ℝ) (y : CircleSphere) (k : D.Index), y ∉ B '' closedBall 0 1 →
      (t, y) ∈ D.source k → IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k)
        (torusEquation ∘ Prod.snd) (t, y))
    (hD' : ∀ (i : Fin 3) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (k : D.Index),
      (∀ l, (i < l → τ l + 1 < t) ∧ (l < i → t < τ l)) → ‖q‖ < 3 / 2 → (t, B q) ∈ D.source k →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (fun x => D.equation k (x.1, B x.2))
          (fun x => Q.moving (i : ℕ) (x.1 - τ i, x.2)) (t, q))
    {x : ℝ × EuclideanSpace ℝ (Fin 3)} {k : D.Index} (hk : Prod.map id B x ∈ D.source k) :
    (D.equation k (Prod.map id B x) = 0 ↔ tripleMap h τ x ∈ cone) ∧
      ∀ i, tripleMap h τ x ∈ U i → IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (D.equation k ∘ Prod.map id B) (f i ∘ tripleMap h τ) x := by
  have hh := hQ.isSaddleRadius
  have h2 := eventually_tripleMap_eq h₁.le h₀.le hh x
  rcases lt_or_ge ‖x.2‖ (3 / 2) with hx | hx
  · have h3 := hD' _ x.1 x.2 k (change_spec h₁ h₀ x.1) hx hk
    have h4 (j : Fin 3) : ((j : ℕ) : ZMod 3) = j := by fin_cases j <;> rfl
    rw [h4] at h3
    set j := change τ x.1
    have h5 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
        fun y : ℝ × EuclideanSpace ℝ (Fin 3) => (y.1 - τ j, y.2) :=
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
    refine ⟨h3.eq_zero_iff.trans (((Q.isEquation_moving j).eq_zero_iff _).trans
      (hh.turnEquation_eq_zero_iff j _)), fun i hi => h3.trans ?_⟩
    exact (IsConformalAt.comp h5 (hQ.isConformalAt_moving (j := j) hi)).congr .rfl
      (h2.fun_comp (f i))
  · have h3 : tripleMap h τ =ᶠ[𝓝 x] fun y => saddleMap h 2 (0, y.2) := by
      filter_upwards [continuousAt_snd.norm.eventually
        (lt_mem_nhds (show 1 < ‖x.2‖ by linarith))] with y hy
      exact hh.saddleMap_of_far _ 2 0 (by dsimp only; nlinarith)
    have h4 : B x.2 ∉ B '' closedBall 0 1 := by
      rw [hB.injective.mem_set_image, mem_closedBall_zero_iff]
      linarith
    have h5 : IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (D.equation k ∘ Prod.map id B)
        (Q.still 2 ∘ Prod.snd) x :=
      (IsConformalAt.comp (isLocalDiffeomorph_prodMap_ball hB).contMDiff
        (hD x.1 (B x.2) k h4 hk)).trans (IsConformalAt.comp contDiff_snd.contMDiff (hBQ x.2))
    refine ⟨h5.eq_zero_iff.trans (((Q.isEquation_still 2).eq_zero_iff _).trans ?_), fun i hi => ?_⟩
    · rw [h3.self_of_nhds]
      exact hh.turnEquation_eq_zero_iff 2 _
    · rw [h3.self_of_nhds] at hi
      exact h5.trans ((IsConformalAt.comp contDiff_snd.contMDiff
        (hQ.isConformalAt_still hi)).congr .rfl (h3.fun_comp (f i)))

/-! ### Maps on the closed four-manifold -/

section

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W] {hσ : IsTube σ}
  {b : W → Circuit hσ} {w : W} {x : CutCircuit hσ} {F : CutCircuit hσ → ℝ × CircleSphere}
  {g : W → ℝ × CircleSphere}

/-- A map of the four-manifold which is known on another manifold over it. -/
private theorem exists_eventuallyEq (hb : IsLocalDiffeomorphAt J (𝓡 4) ∞ b w) (hx : x.1 = b w)
    (hF : ∀ᶠ v in 𝓝 w, ∀ y : CutCircuit hσ, y.1 = b v → F y = g v) :
    ∃ φ : CutCircuit hσ → W, φ x = w ∧ IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) J ∞ φ x ∧
      b ∘ φ =ᶠ[𝓝 x] (fun y => y.1) ∧ F =ᶠ[𝓝 x] g ∘ φ := by
  have h1 := isLocalDiffeomorph_cutCircuit hσ x
  have h2 : hb.localInverse x.1 = w := hx ▸ hb.localInverse_left_inv hb.localInverse_mem_target
  have h3 := hb.localInverse_isLocalDiffeomorphAt
  rw [← hx] at h3
  have h4 := h1.comp _ _ h3
  have h5 : ∀ᶠ y in 𝓝 x, b (hb.localInverse y.1) = y.1 := by
    have h5 : hb.localInverse.source ∈ 𝓝 x.1 :=
      hb.localInverse.open_source.mem_nhds (hx ▸ hb.localInverse_mem_source)
    filter_upwards [h1.contMDiffAt.continuousAt h5] with y hy using hb.localInverse_right_inv hy
  refine ⟨_, h2, h4, h5, ?_⟩
  have h6 := h4.contMDiffAt.continuousAt
  rw [ContinuousAt, comp_apply, h2] at h6
  filter_upwards [h5, h6.eventually hF] with y hy hy' using hy' y hy.symm

private theorem isCoverAt_of_eventually (hb : IsLocalDiffeomorphAt J (𝓡 4) ∞ b w) (hx : x.1 = b w)
    (hF : ∀ᶠ v in 𝓝 w, ∀ y : CutCircuit hσ, y.1 = b v → F y = g v) (hg : D.IsCoverAt J g w) :
    D.IsCoverAt (𝓘(ℝ, ℝ).prod (𝓡 3)) F x := by
  obtain ⟨φ, rfl, h2, -, h4⟩ := exists_eventuallyEq hb hx hF
  exact (hg.comp h2).congr h4

private theorem preservesAt_of_eventually (hb : IsLocalDiffeomorphAt J (𝓡 4) ∞ b w)
    (hx : x.1 = b w) (hF : ∀ᶠ v in 𝓝 w, ∀ y : CutCircuit hσ, y.1 = b v → F y = g v)
    [IsManifold J 1 W] {oC : Manifold.Orientation (𝓡 4) (Circuit hσ)}
    {oW : Manifold.Orientation J W}
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ)}
    {o : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
    (ho' : o'.Preserves oC fun x => x.1) (ho : oW.PreservesAt oC b w)
    (hg : oW.PreservesAt o g w) (hg' : MDifferentiableAt J (𝓘(ℝ, ℝ).prod (𝓡 3)) g w) :
    o'.PreservesAt o F x := by
  obtain ⟨φ, rfl, h2, h3, h4⟩ := exists_eventuallyEq hb hx hF
  have h5 := h2.contMDiffAt.mdifferentiableAt (by simp)
  exact (hg.comp (ho.of_comp_left (f := φ) ((ho' x).congr_of_eventuallyEq h3.symm)
    (hb.contMDiffAt.mdifferentiableAt (by simp)) h5) hg' h5).congr_of_eventuallyEq h4.symm

end

/-! ### The two parts -/

/-- The quotient map on the plane. -/
private theorem isCoverAt_tripleProj (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c)
    (hQ : IsAngular h U f Q) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) (hB : IsTorusBall B)
    (hE : ∀ (x : ℝ × EuclideanSpace ℝ (Fin 3)) (k : D.Index), Prod.map id B x ∈ D.source k →
      (D.equation k (Prod.map id B x) = 0 ↔ tripleMap h τ x ∈ cone) ∧
        ∀ i, tripleMap h τ x ∈ U i → IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (D.equation k ∘ Prod.map id B) (f i ∘ tripleMap h τ) x) {p : ProjectivePlane}
    (hp : p ∈ cutPlane) : D.IsCoverAt (𝓡 4) (Prod.map id B ∘ tripleProj c Θ) p := by
  obtain ⟨k, hk⟩ := D.exists_mem_source (Prod.map id B (tripleProj c Θ p))
  obtain ⟨h2, h3⟩ := hE _ k hk
  have hG := isLocalDiffeomorph_prodMap_ball hB
  by_cases h4 : tripleMap h τ (tripleProj c Θ p) ∈ cone
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ.subset_iUnion h4)
    obtain ⟨w, hw⟩ := hQ.exists_isRootAt i (Θ p) (hΘ.pos hp) (by rwa [hΘ.coneMap_eq hp])
    obtain ⟨w, hw⟩ :=
      (hΘ.exists_isRootAt hc hQ.isSaddleRadius h₁ h₀ hp hw).exists_of_isConformalAt (h3 i hi)
    exact ⟨k, w, hk, hw.postcomp (hG _)⟩
  · have h5 := hΘ.isLocalDiffeomorphAt_tripleProj hc hQ.isSaddleRadius h₁ h₀ hp
      ((hΘ.tripleMap_mem_cone_iff hp).not.1 h4)
    have h6 := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap hB.isLocalDiffeomorph
    obtain ⟨w, hw⟩ := exists_isRootAt_of_ne_zero (h5.comp _ _ (h6 _)) (D.eventually_contMDiffAt hk)
      (h2.not.2 h4)
    exact ⟨k, w, hk, hw⟩

/-- The quotient map outside. -/
private theorem isCoverAt_torusFold
    (hD : ∀ (t : ℝ) (y : CircleSphere) (k : D.Index), y ∉ B '' closedBall 0 1 →
      (t, y) ∈ D.source k → IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k)
        (torusEquation ∘ Prod.snd) (t, y)) (t : ℝ) {y : FlatTorus 3}
    (hy : torusFold y ∉ B '' closedBall 0 1) :
    D.IsCoverAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id torusFold) (t, y) := by
  obtain ⟨k, hk⟩ := D.exists_mem_source (t, torusFold y)
  obtain ⟨w, hw⟩ := ((isRootAt_torusFold y).prod t).exists_of_isConformalAt
    (hD t (torusFold y) k hy hk)
  exact ⟨k, w, hk, hw⟩

/-- The times keep the orientation of the levels. -/
private theorem IsClock.preservesAt_symm (hc : IsClock τ c)
    (hco : Manifold3.realLine.Preserves Surface.circleOrientation c) {z : Circle}
    (hz : z ∈ c.target) : Surface.circleOrientation.PreservesAt Manifold3.realLine c.symm z := by
  have h1 (t : ℝ) : t ∈ c.source := hc.source_eq ▸ mem_univ t
  have h2 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) c.symm z :=
    (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  obtain ⟨t, rfl⟩ : ∃ t, c t = z := ⟨c.symm z, c.right_inv hz⟩
  have h3 := c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds (h1 t))
  exact (hco t).of_comp_right ((Manifold3.realLine.preservesAt_id t).congr_of_eventuallyEq
    (.of_forall fun t => (c.left_inv (h1 t)).symm)) h2 (h3.mdifferentiableAt (by simp))

/-- **The quotient map** of the closed four-manifold of the triangle, less one level, to the product
of the line and the slice with the surface of the three changes. -/
theorem IsTripleCover.exists_fold (hΘ : IsTripleCover h τ c Θ β) (hc : IsClock τ c)
    (hQ : IsAngular h U f Q) (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0) (hB : IsTorusBall B)
    (hσ : IsTube σ) (hσB : ∀ x, torusFold (σ x) = B (β x))
    (hι : ∀ z w, torusInvolution.toFun (σ (z, w)) = σ (z⁻¹, conj w))
    (hBQ : ∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (Q.still 2) q)
    (hD : ∀ (t : ℝ) (y : CircleSphere) (k : D.Index), y ∉ B '' closedBall 0 1 →
      (t, y) ∈ D.source k → IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k)
        (torusEquation ∘ Prod.snd) (t, y))
    (hD' : ∀ (i : Fin 3) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (k : D.Index),
      (∀ l, (i < l → τ l + 1 < t) ∧ (l < i → t < τ l)) → ‖q‖ < 3 / 2 → (t, B q) ∈ D.source k →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (fun x => D.equation k (x.1, B x.2))
          (fun x => Q.moving (i : ℕ) (x.1 - τ i, x.2)) (t, q))
    {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) (FlatTorus 3) (FlatTorus 3) ∞}
    (hχ : IsFilling 0 σ χ σ) (hχ' : ∀ y, χ y = y) {oC : Manifold.Orientation (𝓡 4) (Circuit hσ)}
    (hP : ((-Kirby.ProjectivePlane.orientation).restrictOpens planePart).Preserves oC (plane hσ))
    (hC : (Surface.circleOrientation.prod
      ((FlatTorus.orientation 3).restrictOpens hσ.exterior)).Preserves oC (outer hσ))
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ)}
    (ho' : o'.Preserves oC fun x => x.1)
    (hco : Manifold3.realLine.Preserves Surface.circleOrientation c) :
    ∃ F : CutCircuit hσ → ℝ × CircleSphere,
      (∀ x, D.IsCoverAt (𝓘(ℝ, ℝ).prod (𝓡 3)) F x) ∧ Surjective F ∧
      (∀ {x x'}, F x = F x' ↔ x' = x ∨ x' = (cutInvolution hσ hι).toFun x) ∧
      (∀ (x) (p : planePart), x.1 = plane hσ p →
        F x = ((tripleProj c Θ p).1, B (tripleProj c Θ p).2)) ∧
      (∀ x q, levelMap hσ χ σ 0 x.1 = q →
        c.symm q.1 ∉ Icc (τ 2) (τ 0 + 1) ∨ torusFold q.2 ∉ B '' closedBall 0 1 →
          F x = (c.symm q.1, torusFold q.2)) ∧
      ∀ x, (cutInvolution hσ hι).toFun x ≠ x →
        o'.PreservesAt (Manifold3.realLine.prod torusOrientation) F x := by
  classical
  have hh := hQ.isSaddleRadius
  have hcs (t : ℝ) : t ∈ c.source := hc.source_eq ▸ mem_univ t
  have hp {x : CutCircuit hσ} {p : planePart} (hx : x.1 = plane hσ p) :
      (p : ProjectivePlane) ∈ cutPlane :=
    ⟨p.2, fun h => x.2 (by rw [hx, height_plane, h])⟩
  have hy {x : CutCircuit hσ} {y : Circle × hσ.exterior} (hx : x.1 = outer hσ y) :
      y.1 ∈ c.target := hc.target_eq.ge fun h => x.2 (by rw [hx, height_outer, h])
  have hJ := isConjugation_cutInvolution hσ hι hχ'
  -- the quotient map
  let F (x : CutCircuit hσ) : ℝ × CircleSphere :=
    if H : ∃ p, plane hσ p = x.1 then Prod.map id B (tripleProj c Θ H.choose)
    else Prod.map c.symm torusFold (levelMap hσ χ σ 0 x.1)
  have hF {x : CutCircuit hσ} {p : planePart} (hx : x.1 = plane hσ p) :
      F x = Prod.map id B (tripleProj c Θ p) := by
    have H : ∃ p, plane hσ p = x.1 := ⟨p, hx.symm⟩
    rw [show F x = _ from dif_pos H, injective_plane hσ (H.choose_spec.trans hx)]
  have hF' {x : CutCircuit hσ} {q : Circle × FlatTorus 3} (hq : levelMap hσ χ σ 0 x.1 = q)
      (hx : c.symm q.1 ∉ Icc (τ 2) (τ 0 + 1) ∨ torusFold q.2 ∉ B '' closedBall 0 1) :
      F x = (c.symm q.1, torusFold q.2) := by
    by_cases H : ∃ p, plane hσ p = x.1
    · obtain ⟨p, hpx⟩ := H
      rw [← hpx, levelMap_plane] at hq
      subst hq
      have h2 := hΘ.eq_of_rest (hp hpx.symm) (hx.imp (fun h h' => h ⟨h'.1.le, h'.2.le⟩) fun h =>
        le_of_not_ge fun h' => h ⟨_, mem_closedBall_zero_iff.2 h', (hσB _).symm⟩)
      rw [hF hpx.symm]
      exact Prod.ext rfl ((congrArg B h2).trans (hσB _).symm)
    · rw [← hq]
      exact dif_neg H
  have hO {x : CutCircuit hσ} {y : Circle × hσ.exterior} (hx : x.1 = outer hσ y)
      (hyB : torusFold y.2 ∉ B '' closedBall 0 1) : F x = (c.symm y.1, torusFold y.2) :=
    hF' (q := (y.1, y.2)) (by rw [hx, levelMap_outer hσ hχ, hχ']) (.inr hyB)
  -- the points outside the plane do not lie over the ball
  have hx (x : CutCircuit hσ) : (∃ p, x.1 = plane hσ p) ∨
      ∃ y : Circle × hσ.exterior, x.1 = outer hσ y ∧ torusFold y.2 ∉ range B := by
    obtain ⟨p, hpx⟩ | ⟨y, hyx⟩ := exists_plane_or_outer hσ x.1
    · exact .inl ⟨p, hpx.symm⟩
    · by_cases h2 : torusFold y.2 ∈ range B
      · obtain ⟨q, h2⟩ := h2
        obtain ⟨z, rfl⟩ := hΘ.surjective_rest hc hh q
        obtain ⟨z, hz⟩ : ∃ z, σ z = y.2 := by
          rw [← hσB] at h2
          rcases torusFold_eq_iff.1 h2.symm with h3 | h3
          exacts [⟨z, h3.symm⟩, ⟨_, (h3.trans (hι z.1 z.2)).symm⟩]
        have h3 : z.2 ≠ 0 := hσ.tube_mem_exterior_iff.1 (hz ▸ y.2.2)
        refine .inl ⟨toPlane ⟨(y.1, z), h3⟩, hyx.symm.trans ((plane_eq_outer_iff hσ).2
          ⟨?_, angle_toPlane _, ?_⟩).symm⟩ <;> rw [tube_toPlane]
        exacts [h3, hz]
      · exact .inr ⟨y, hyx.symm, h2⟩
  have hyB {y : CircleSphere} (hy : y ∉ range B) : y ∉ B '' closedBall 0 1 :=
    fun h => hy (image_subset_range _ _ h)
  have hev {y : Circle × hσ.exterior} (hyB' : torusFold y.2 ∉ range B) :
      ∀ᶠ v in 𝓝 y, ∀ z : CutCircuit hσ, z.1 = outer hσ v →
        F z = (Prod.map id torusFold ∘ Prod.map c.symm Subtype.val) v := by
    have h2 : IsClosed (B '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image hB.isLocalDiffeomorph.contMDiff.continuous).isClosed
    filter_upwards [(h2.isOpen_compl.preimage (contMDiff_torusFold.continuous.comp
      (continuous_subtype_val.comp continuous_snd))).mem_nhds (hyB hyB')] with v hv z hz
      using hO hz hv
  refine ⟨F, fun x => ?_, ?_, fun {x x'} => ⟨fun h => ?_, ?_⟩, fun x p h => hF h,
    fun x q h h' => hF' h h', fun x h => ?_⟩
  · obtain ⟨p, h⟩ | ⟨y, h, h2⟩ := hx x
    · exact isCoverAt_of_eventually (isLocalDiffeomorph_plane hσ p) h
        (.of_forall fun v y hv => hF hv) ((isCoverAt_tripleProj hΘ hc hQ h₁.le h₀.le hB
          (fun _ _ hk => equation_ball hQ h₁ h₀ hB hBQ hD hD' hk) (hp h)).comp
            (isLocalDiffeomorph_subtype_val planePart p))
    · exact isCoverAt_of_eventually (isLocalDiffeomorph_outer hσ y) h (hev h2)
        (ConeStructure.IsCoverAt.comp (φ := Prod.map c.symm Subtype.val) (z := y)
          (isCoverAt_torusFold hD _ (hyB h2)) ((c.symm.isLocalDiffeomorphAt _ _ _ (hy h)).prodMap
            (isLocalDiffeomorph_subtype_val hσ.exterior y.2)))
  · rintro ⟨t, y⟩
    by_cases h : y ∈ range B
    · obtain ⟨q, rfl⟩ := h
      obtain ⟨p, hp', h⟩ := hΘ.exists_tripleProj_eq hc hh (t, q)
      exact ⟨⟨plane hσ ⟨p, hp'.1⟩, hp'.2⟩,
        (hF (p := ⟨p, hp'.1⟩) rfl).trans (congrArg (Prod.map id B) h)⟩
    · obtain ⟨z, rfl⟩ := surjective_torusFold y
      have hz : z ∈ hσ.exterior := fun ⟨a, ha⟩ =>
        h ⟨_, (hσB _).symm.trans (congrArg torusFold ha)⟩
      exact ⟨⟨outer hσ (c t, ⟨z, hz⟩), (height_outer hσ _).trans_ne
        (hc.target_eq.le (c.map_source (hcs t)))⟩, (hO (y := (c t, ⟨z, hz⟩)) rfl (hyB h)).trans
          (Prod.ext (c.left_inv (hcs t)) rfl)⟩
  · obtain ⟨p, hpx⟩ | ⟨y, hyx, h2⟩ := hx x <;> obtain ⟨p', hpx'⟩ | ⟨y', hyx', h2'⟩ := hx x'
    · rw [hF hpx, hF hpx'] at h
      exact ((hΘ.tripleProj_eq_iff hc (hp hpx') (hp hpx)).1
        ((injective_id.prodMap hB.injective) h).symm).imp
          (fun h4 => Subtype.ext (hpx'.trans ((congrArg _ (Subtype.ext h4)).trans hpx.symm)))
          fun h4 => Subtype.ext (hpx'.trans (hJ.apply_plane hpx h4).symm)
    · rw [hF hpx, hO hyx' (hyB h2')] at h
      exact absurd ⟨_, congrArg Prod.snd h⟩ h2'
    · rw [hF hpx', hO hyx (hyB h2)] at h
      exact absurd ⟨_, (congrArg Prod.snd h).symm⟩ h2
    · rw [hO hyx (hyB h2), hO hyx' (hyB h2')] at h
      have h3 : y'.1 = y.1 := c.symm.injOn (hy hyx') (hy hyx) (congrArg Prod.fst h).symm
      refine (torusFold_eq_iff.1 (congrArg Prod.snd h).symm).imp
        (fun h4 => Subtype.ext ?_) fun h4 => Subtype.ext ?_
      · rw [hyx, hyx', Prod.ext h3 (Subtype.ext h4)]
      · obtain ⟨y'', h5, h6⟩ := hJ.apply_exterior hyx
        rw [hχ', hχ'] at h6
        have h7 : y' = (y.1, y'') := Prod.ext h3 (Subtype.ext (h4.trans h6.symm))
        rw [hyx', h7, h5]
  · rintro (rfl | rfl)
    · rfl
    obtain ⟨p, hpx⟩ | ⟨y, hyx, h2⟩ := hx x
    · have h3 := hJ.apply_plane hpx (q := ⟨conjugate p, (imbalance_conjugate _).trans_ne p.2⟩) rfl
      rw [hF hpx, hF h3]
      exact congrArg _ ((hΘ.tripleProj_eq_iff hc (hp hpx) (hp h3)).2
        (.inr (conjugate_conjugate _).symm))
    · obtain ⟨y', h5, h6⟩ := hJ.apply_exterior hyx
      rw [hχ', hχ'] at h6
      have h7 : torusFold y' = torusFold y.2 := torusFold_eq_iff.2 (.inr h6)
      rw [hO hyx (hyB h2), hO h5 (hyB (h7 ▸ h2))]
      exact Prod.ext rfl h7.symm
  · obtain ⟨p, hpx⟩ | ⟨y, hyx, h2⟩ := hx x
    · have h3 := (cutInvolution_eq_iff_plane hσ hι hpx).not.1 h
      have h4 := (hΘ.isLocalDiffeomorphAt_tripleProj hc hh h₁.le h₀.le (hp hpx)
        h3).contMDiffAt.mdifferentiableAt (by simp)
      have h5 : MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : planePart → _) p :=
        contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
      have h6 := hB.isLocalDiffeomorph.mdifferentiable (by simp) (tripleProj c Θ p).2
      have h7 := (hΘ.preservesAt_tripleProj hc hh h₁.le h₀.le hco (hp hpx) h3).comp
        (Orientation.restrictOpens_preserves _ planePart p) h4 h5
      have h8 := Orientation.PreservesAt.prodMap (p := tripleProj c Θ p)
        (Manifold3.realLine.preservesAt_id _) (hB.isOrientedBall.2.1 _) mdifferentiableAt_id h6
      exact preservesAt_of_eventually (isLocalDiffeomorph_plane hσ p) hpx
        (.of_forall fun v y hv => hF hv) ho' (hP p)
          (Orientation.PreservesAt.comp (f := tripleProj c Θ ∘ Subtype.val) (x := p) h8 h7
            (mdifferentiableAt_id.prodMap' h6) (h4.comp p h5))
              ((mdifferentiableAt_id.prodMap' h6).comp p (h4.comp p h5))
    · have h3 := (cutInvolution_eq_iff_outer hσ hι hyx).not.1 h
      have h4 : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : hσ.exterior → _) y.2 :=
        contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
      have h5 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) c.symm y.1 := (c.contMDiffOn_invFun.contMDiffAt
        (c.open_target.mem_nhds (hy hyx))).mdifferentiableAt (by simp)
      have h6 := contMDiff_torusFold.mdifferentiableAt (n := ∞) (by simp) (x := (y.2 : FlatTorus 3))
      exact preservesAt_of_eventually (isLocalDiffeomorph_outer hσ y) hyx (hev h2) ho' (hC y)
        (Orientation.PreservesAt.prodMap (hc.preservesAt_symm hco (hy hyx))
          ((preservesAt_torusFold h3).comp (Orientation.restrictOpens_preserves _ hσ.exterior y.2)
            h6 h4) h5 (h6.comp _ h4)) (h5.prodMap' (h6.comp _ h4))

end FurtherProofs.SkeinTriangle
