/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.SimplexSection

/-!
# Cochains that restrict to a cocycle of the fibre

Let a path connected group `F` act simply transitively along the fibres of a map `E → B`, and let
the simplices of `B` have compatible lifts up to the degree of a cocycle of `F`.  Then a cochain of
`E` restricts to that cocycle on the fibres, up to coboundaries, and its coboundary is pulled back
from a cocycle of `B`: the cocycle of `F` transgresses to it.

## Main results

* `Supplements.IsSimplexTorsor.exists_fibreCochain`: the cochain.
-/

open AlgebraicTopology Topology

noncomputable section

namespace Supplements

/-- A cocycle has equal values on the boundaries of a simplex under homotopic maps. -/
theorem sum_boundaryFace_eq_of_homotopic {F : Type} [TopologicalSpace F] {n : ℕ}
    (w : singularCocyclesB ℤ F ℤ (n + 1)) {f g : C(SimplexBoundary (n + 2), F)}
    (H : f.Homotopic g) :
    ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • w.1 (SingularSimplex.ofMap (f.comp (boundaryFace i))) =
      ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
        w.1 (SingularSimplex.ofMap (g.comp (boundaryFace i))) := by
  obtain ⟨H⟩ := H
  obtain ⟨ψ, hψ⟩ := singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ (n + 1) H w
  have h := sum_boundaryFace_singularCoboundary ψ
  rw [hψ] at h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [← smul_sub]
  rfl

/-- A map of a simplex to a path connected group is homotopic to the constant map at the identity,
so multiplication by it does not change the homotopy class of a map of the boundary. -/
theorem homotopic_mul_boundary {F : Type*} [Group F] [TopologicalSpace F] [ContinuousMul F]
    [PathConnectedSpace F] {n : ℕ} (g : C(stdSimplex ℝ (Fin (n + 1)), F))
    (d : C(SimplexBoundary n, F)) :
    ContinuousMap.Homotopic (⟨fun x => g x.1 * d x, by fun_prop⟩ : C(SimplexBoundary n, F)) d := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic (stdSimplex ℝ (Fin (n + 1)))
  obtain ⟨H⟩ := (ContinuousMap.Homotopic.refl g).comp hy
  let γ := PathConnectedSpace.somePath (g y) 1
  have h₁ : ContinuousMap.Homotopic (⟨fun x => g x.1 * d x, by fun_prop⟩ : C(SimplexBoundary n, F))
      ⟨fun x => g y * d x, by fun_prop⟩ :=
    ⟨{  toFun p := H (p.1, p.2.1) * d p.2
        continuous_toFun := by fun_prop
        map_zero_left x := congrArg (· * d x) (H.map_zero_left x.1)
        map_one_left x := congrArg (· * d x) (H.map_one_left x.1) }⟩
  refine h₁.trans ⟨{ toFun p := γ p.1 * d p.2
                     continuous_toFun := by fun_prop
                     map_zero_left x := congrArg (· * d x) γ.source
                     map_one_left x := (congrArg (· * d x) γ.target).trans (one_mul _) }⟩

variable {E B F : Type} [TopologicalSpace E] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [MulAction F E] [ContinuousSMul F E] {p : C(E, B)}

/-- The orbit of a point. -/
def orbitOf (F : Type*) {E : Type*} [TopologicalSpace E] [Group F] [TopologicalSpace F]
    [MulAction F E] [ContinuousSMul F E] (e : E) : C(F, E) :=
  ⟨fun g => g • e, by fun_prop⟩

/-- **A cocycle of the fibre transgresses** when simplices have compatible lifts up to its degree:
it is the restriction of a cochain whose coboundary is pulled back from the base. -/
theorem IsSimplexTorsor.exists_fibreCochain [ContinuousMul F] [PathConnectedSpace F]
    (h : IsSimplexTorsor F p) {n : ℕ} (S : SimplexSection p (n + 1))
    (w : singularCocyclesB ℤ F ℤ (n + 1)) :
    ∃ (β : singularCochain E ℤ (n + 1)) (ω : singularCocyclesB ℤ B ℤ (n + 2)),
      singularCoboundary ℤ E ℤ (n + 1) β = singularCochainMap ℤ ℤ (n + 2) p ω.1 ∧
      ∀ e : E, singularCochainMap ℤ ℤ (n + 1) (orbitOf F e) β - w.1 ∈
        singularCoboundariesB ℤ F ℤ (n + 1) := by
  -- the difference of a simplex and the lift of its image
  have hd : ∀ τ : C(stdSimplex ℝ (Fin (n + 2)), E), ∃ f : C(stdSimplex ℝ (Fin (n + 2)), F),
      ∀ y, f y • S.lift (n + 1) (p.comp τ) y = τ y := fun τ =>
    h.exists_smul_eq _ _ (S.comp_lift (n + 1) le_rfl (p.comp τ))
  choose f hf using hd
  have huniq : ∀ {a b : F} {e : E}, a • e = b • e → a = b := fun {a b e} hab =>
    (inv_mul_eq_one.1 (h.free (b⁻¹ * a) e (by rw [mul_smul, hab, inv_smul_smul]))).symm
  let β : singularCochain E ℤ (n + 1) := fun σ =>
    w.1 (SingularSimplex.ofMap (f (SingularSimplex.toMap σ)))
  -- the coboundary through the map of the boundary to the group
  have hb : ∀ t : C(stdSimplex ℝ (Fin (n + 3)), E), ∃ d : C(SimplexBoundary (n + 2), F),
      ∀ i, d.comp (boundaryFace i) = f (t.comp (simplexFace i)) := fun t => by
    refine exists_glue_faces (fun i => f (t.comp (simplexFace i))) fun i j y y' hy => ?_
    have h₁ := hf (t.comp (simplexFace i)) y
    have h₂ := hf (t.comp (simplexFace j)) y'
    have h₃ := S.lift_eq_of_face_eq (p.comp t) i j y y' hy
    have h₄ : t (simplexFace i y) = t (simplexFace j y') := congrArg t hy
    refine huniq (e := S.lift (n + 1) (p.comp (t.comp (simplexFace j))) y') ?_
    rw [h₂]
    refine Eq.trans ?_ (h₁.trans h₄)
    exact congrArg (f (t.comp (simplexFace i)) y • ·) h₃.symm
  have hsum : ∀ t : C(stdSimplex ℝ (Fin (n + 3)), E),
      singularCoboundary ℤ E ℤ (n + 1) β (SingularSimplex.ofMap t) =
        ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
          w.1 (SingularSimplex.ofMap (f (t.comp (simplexFace i)))) := fun t => rfl
  -- the coboundary depends on the image only
  have hinv : ∀ t t' : C(stdSimplex ℝ (Fin (n + 3)), E), p.comp t = p.comp t' →
      singularCoboundary ℤ E ℤ (n + 1) β (SingularSimplex.ofMap t) =
        singularCoboundary ℤ E ℤ (n + 1) β (SingularSimplex.ofMap t') := fun t t' htt => by
    obtain ⟨g, hg⟩ := h.exists_smul_eq t' t htt.symm
    obtain ⟨d, hd⟩ := hb t
    obtain ⟨d', hd'⟩ := hb t'
    have e : d = ⟨fun x => g x.1 * d' x, by fun_prop⟩ := ContinuousMap.ext fun x => by
      obtain ⟨i, y, rfl⟩ := exists_boundaryFace_eq x
      refine (congrArg (fun k => k y) (hd i)).trans (Eq.trans ?_
        (congrArg (g (simplexFace i y) * ·) (congrArg (fun k => k y) (hd' i)).symm))
      refine huniq (e := S.lift (n + 1) (p.comp (t.comp (simplexFace i))) y) ?_
      rw [hf, mul_smul]
      have e₁ : p.comp (t.comp (simplexFace i)) = p.comp (t'.comp (simplexFace i)) :=
        congrArg (fun k => k.comp (simplexFace i)) htt
      rw [e₁, hf]
      exact (hg _).symm
    rw [hsum, hsum]
    simp only [← hd, ← hd']
    rw [e]
    exact sum_boundaryFace_eq_of_homotopic w (homotopic_mul_boundary g d')
  choose t ht using h.exists_lift (n + 2)
  let ω : singularCochain B ℤ (n + 2) := fun σ =>
    singularCoboundary ℤ E ℤ (n + 1) β (SingularSimplex.ofMap (t (SingularSimplex.toMap σ)))
  have hω : singularCoboundary ℤ E ℤ (n + 1) β = singularCochainMap ℤ ℤ (n + 2) p ω := by
    funext σ
    obtain ⟨σ, rfl⟩ : ∃ σ', SingularSimplex.ofMap σ' = σ := ⟨_, SingularSimplex.ofMap_toMap σ⟩
    exact hinv _ _ (ht (p.comp σ)).symm
  have hω' : ω ∈ singularCocyclesB ℤ B ℤ (n + 2) := by
    rw [mem_singularCocycles_iff]
    funext σ
    obtain ⟨τ, hτ⟩ := h.exists_lift (n + 3) (SingularSimplex.toMap σ)
    have h₁ := congrFun (singularCoboundary_sq_apply ℤ E ℤ (n + 1) β) (SingularSimplex.ofMap τ)
    rw [hω, ← singularCochainMap_singularCoboundary] at h₁
    refine Eq.trans ?_ h₁
    have h₂ : SingularSimplex.ofMap (p.comp τ) = σ := by rw [hτ, SingularSimplex.ofMap_toMap]
    exact congrArg (singularCoboundary ℤ B ℤ (n + 2) ω) h₂.symm
  refine ⟨β, ⟨ω, hω'⟩, hω, fun e => ?_⟩
  -- on a fibre the cochain is the cocycle, translated
  have he : p (S.point (p e)) = p e := by
    have := congrArg (fun k => k (stdSimplex.vertex 0))
      (S.comp_lift (n + 1) le_rfl (ContinuousMap.const _ (p e)))
    rwa [S.lift_const (n + 1) le_rfl] at this
  obtain ⟨a, ha⟩ := h.exists_smul_eq (ContinuousMap.const Unit (S.point (p e)))
    (ContinuousMap.const Unit e) (ContinuousMap.ext fun _ => he)
  let R : C(F, F) := ⟨fun g => g * a (), by fun_prop⟩
  have hR : singularCochainMap ℤ ℤ (n + 1) (orbitOf F e) β =
      singularCochainMap ℤ ℤ (n + 1) R w.1 := by
    funext σ
    obtain ⟨σ, rfl⟩ : ∃ σ', SingularSimplex.ofMap σ' = σ := ⟨_, SingularSimplex.ofMap_toMap σ⟩
    change w.1 (SingularSimplex.ofMap (f ((orbitOf F e).comp σ))) =
      w.1 (SingularSimplex.ofMap (R.comp σ))
    refine congrArg (fun k => w.1 (SingularSimplex.ofMap k)) (ContinuousMap.ext fun y => ?_)
    change f ((orbitOf F e).comp σ) y = σ y * a ()
    have e₁ : p.comp ((orbitOf F e).comp σ) = ContinuousMap.const _ (p e) :=
      ContinuousMap.ext fun y => h.proj_smul _ _
    have h₁ := hf ((orbitOf F e).comp σ) y
    rw [e₁, S.lift_const (n + 1) le_rfl] at h₁
    refine huniq (e := S.point (p e)) (h₁.trans ?_)
    rw [mul_smul]
    exact congrArg (σ y • ·) (ha ()).symm
  let γ := PathConnectedSpace.somePath (a ()) 1
  have H : R.Homotopy (ContinuousMap.id F) :=
    { toFun q := q.2 * γ q.1
      continuous_toFun := by fun_prop
      map_zero_left x := congrArg (x * ·) γ.source
      map_one_left x := (congrArg (x * ·) γ.target).trans (mul_one _) }
  have h₁ := singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ (n + 1) H w
  rwa [singularCochainMap_id, ← hR] at h₁

end Supplements
