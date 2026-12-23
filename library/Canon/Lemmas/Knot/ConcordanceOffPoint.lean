/-
Concordant knots of the 3-sphere are the images of concordant knots of Euclidean 3-space.
-/
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Analysis.SphereGeneralPosition

/-!
# Concordances in the 3-sphere miss a point

A concordance between two knots of the 3-sphere is a surface in `S³ × ℝ`; its projection to the
sphere is the image of a smooth map of a surface, which does not cover the sphere.  After a
rotation the concordance avoids the line over the pole of the stereographic projection, and it
projects to a concordance in `ℝ³ × ℝ`.

## Main results

* `Knot.IsConcordance.comp_of_forall_ne`: a concordance in a sphere whose points stay off a point
  `N` is carried to a concordance in a normed space by a map that is smooth, injective and of
  injective differential away from `N`.
* `Knot.IsConcordance.exists_isConcordance_toSphere`: the same surface, with unchanged heights,
  between knots of `ℝ³`.
* `Knot.Concordant.exists_concordant_toSphere`: concordant knots of the 3-sphere are isotopic to
  the images, under the inverse stereographic projection, of concordant knots of `ℝ³`.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric Module Set

namespace Knot

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A concordance in the unit sphere all of whose points stay off a point `N` is carried, level by
level, to a concordance in a normed space `V` by any map `σ` to `V` that is smooth, injective and
of injective differential away from `N`. -/
theorem IsConcordance.comp_of_forall_ne {K₀ K₁ : Link (𝓡 n) (sphere (0 : E) 1) 1}
    {F : ℝ × ℝ → sphere (0 : E) 1 × ℝ} (h : IsConcordance K₀ K₁ F) {N : sphere (0 : E) 1}
    {σ : sphere (0 : E) 1 → V} (hσ : ContMDiffOn (𝓡 n) 𝓘(ℝ, V) ∞ σ {N}ᶜ)
    (hσinj : InjOn σ {N}ᶜ)
    (hσd : ∀ x, x ≠ N → Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, V) σ x))
    (hN : ∀ p, (F p).1 ≠ N) {k₀ k₁ : Link 𝓘(ℝ, V) V 1} (h₀ : ∀ t, k₀ 0 t = σ (K₀ 0 t))
    (h₁ : ∀ t, k₁ 0 t = σ (K₁ 0 t)) :
    IsConcordance k₀ k₁ fun p => (σ (F p).1, (F p).2) := by
  obtain ⟨hs, hp, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hm, hi, hdF⟩ := h
  refine ⟨?_, fun t u => ?_, ⟨ε₀, hε₀, fun t u hu => ?_⟩, ⟨ε₁, hε₁, fun t u hu => ?_⟩,
    fun t u hu0 hu1 => hm t u hu0 hu1, fun s t u v he => ?_, fun p => ?_⟩
  · exact (hσ.comp_contMDiff (contMDiff_fst.comp hs) fun p => hN p).prodMk
      (contMDiff_snd.comp hs)
  · beta_reduce
    rw [hp]
  · beta_reduce
    rw [h0 t u hu, h₀]
  · beta_reduce
    rw [h1 t u hu, h₁]
  · have e1 : σ (F (s, u)).1 = σ (F (t, v)).1 := congrArg (fun q : V × ℝ => q.1) he
    have e2 : (F (s, u)).2 = (F (t, v)).2 := congrArg (fun q : V × ℝ => q.2) he
    exact hi s t u v (Prod.ext (hσinj (hN _) (hN _) e1) e2)
  · have hσx : MDifferentiableAt (𝓡 n) 𝓘(ℝ, V) σ (F p).1 :=
      (hσ.contMDiffAt (isOpen_compl_singleton.mem_nhds (hN p))).mdifferentiableAt (by simp)
    have hg : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ))
        (Prod.map σ (id : ℝ → ℝ)) (F p) := hσx.prodMap mdifferentiableAt_id
    refine Annulus.injective_mfderiv_comp (g := Prod.map σ (id : ℝ → ℝ))
      (hs.mdifferentiableAt (by simp)) hg (hdF p) ?_
    rw [mfderiv_prodMap hσx mdifferentiableAt_id, mfderiv_id]
    intro v w hvw
    have e1 : mfderiv (𝓡 n) 𝓘(ℝ, V) σ (F p).1 (v : EuclideanSpace ℝ (Fin n) × ℝ).1 =
        mfderiv (𝓡 n) 𝓘(ℝ, V) σ (F p).1 (w : EuclideanSpace ℝ (Fin n) × ℝ).1 :=
      congrArg (fun q : V × ℝ => q.1) hvw
    have e2 : (v : EuclideanSpace ℝ (Fin n) × ℝ).2 = (w : EuclideanSpace ℝ (Fin n) × ℝ).2 :=
      congrArg (fun q : V × ℝ => q.2) hvw
    exact Prod.ext (hσd _ (hN p) e1) e2

end Projection

/-- **A concordance in the 3-sphere moves off the pole.**  A concordance between two knots of
the 3-sphere gives knots of `ℝ³` with isotopic images under the inverse stereographic projection,
and a concordance between them in `ℝ³` with the same height at every parameter. -/
theorem IsConcordance.exists_isConcordance_toSphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ} (hF : IsConcordance K K' F) :
    ∃ (k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      K.IsotopicB k.toSphere ∧ K'.IsotopicB k'.toSphere ∧ IsConcordance k k' G ∧
        ∀ p, (G p).2 = (F p).2 := by
  have hs := hF.1
  obtain ⟨ε₀, hε₀, h0⟩ := hF.2.2.1
  obtain ⟨ε₁, hε₁, h1⟩ := hF.2.2.2.1
  -- the projection of the surface to the sphere, as a map to `ℝ⁴`
  have hG : ContDiff ℝ 1 fun q : ℝ × ℝ => ((F q).1 : EuclideanSpace ℝ (Fin 4)) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        fun q : ℝ × ℝ => ((F q).1 : EuclideanSpace ℝ (Fin 4)) :=
      (contMDiff_coe_sphere (n := 3)).comp (contMDiff_fst.comp hs)
    exact (Link.contMDiff_prod_iff_contDiff.1 h1).of_le (by simp)
  -- a point `p` of the sphere off the surface, not antipodal to the pole
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ)
    (G := fun (_ : Unit) q => ((F q).1 : EuclideanSpace ℝ (Fin 4))) (fun _ => hG)
    (by simp [Module.finrank_prod]) (x := (spherePole : EuclideanSpace ℝ (Fin 4))) (by simp)
    one_pos
  have hpN' : p ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg,
      ← two_smul ℝ (spherePole : EuclideanSpace ℝ (Fin 4)), norm_smul] at hpN
    simp at hpN
  -- rotate `p` to the pole
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ := InnerProductGeometry.exists_rotation_path
    (N := (spherePole : EuclideanSpace ℝ (Fin 4))) (p := p) (by simp) hp1 hpN'
  have hFA : IsConcordance (K.rotate (R 1)) (K'.rotate (R 1))
      (Prod.map (Manifold.sphereEquiv (R 1)) (id : ℝ → ℝ) ∘ F) :=
    hF.map ((Manifold.contMDiff_sphereEquiv (R 1)).of_le le_top)
      (Manifold.sphereEquiv (R 1)).injective (Link.injective_mfderiv_sphereEquiv (R 1))
  have hmiss : ∀ q, ((Prod.map (Manifold.sphereEquiv (R 1)) (id : ℝ → ℝ) ∘ F) q).1 ≠
      spherePole := by
    intro q hq
    apply hp ()
    refine ⟨q, ?_⟩
    have h' : (R 1) ((F q).1 : EuclideanSpace ℝ (Fin 4)) =
        (spherePole : EuclideanSpace ℝ (Fin 4)) := congrArg Subtype.val hq
    rw [← hR1] at h'
    exact (R 1).injective h'
  have hKmiss : ∀ i t, K.rotate (R 1) i t ≠ spherePole := by
    intro i t
    have h2 := hmiss (t, 0)
    rw [Function.comp_apply, h0 t 0 hε₀] at h2
    rw [Subsingleton.elim i 0]
    exact h2
  have hKmiss' : ∀ i t, K'.rotate (R 1) i t ≠ spherePole := by
    intro i t
    have h2 := hmiss (t, 1)
    rw [Function.comp_apply, h1 t 1 (by linarith)] at h2
    rw [Subsingleton.elim i 0]
    exact h2
  -- project to `ℝ³`
  have hσ := contMDiffOn_stereoProj_coe
  have hισ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ≠ spherePole →
      stereoInv (stereoProj x) = x := fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx
  have hσinj : InjOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
      {spherePole}ᶜ := fun x hx y hy hxy => by
    rw [← hισ x hx, ← hισ y hy]
    exact congrArg stereoInv hxy
  have hσd := Link.injective_mfderiv_of_rightInverse (n := 3) contMDiff_stereoInv hσ hισ
  obtain ⟨k, -, hk⟩ := Link.exists_isSmoothFamily_comp hσ hσinj hσd
    (Link.isSmoothFamily_const (K.rotate (R 1))) fun _ => hKmiss
  obtain ⟨k', -, hk'⟩ := Link.exists_isSmoothFamily_comp hσ hσinj hσd
    (Link.isSmoothFamily_const (K'.rotate (R 1))) fun _ => hKmiss'
  refine ⟨k 0, k' 0, _, ?_, ?_, hFA.comp_of_forall_ne hσ hσinj hσd hmiss (fun t => hk 0 0 t)
    (fun t => hk' 0 0 t), fun _ => rfl⟩
  · have h2 : K.rotate (R 1) = (k 0).toSphere := by
      ext i t
      rw [Link.toSphere_apply, hk, hισ _ (hKmiss i t)]
    rw [← h2]
    exact K.isotopic_rotate_of_path hR0 hRs
  · have h2 : K'.rotate (R 1) = (k' 0).toSphere := by
      ext i t
      rw [Link.toSphere_apply, hk', hισ _ (hKmiss' i t)]
    rw [← h2]
    exact K'.isotopic_rotate_of_path hR0 hRs

/-- **Concordant knots of the 3-sphere come from concordant knots of `ℝ³`.**  If two knots of the
3-sphere are concordant, then they are isotopic to the images, under the inverse stereographic
projection, of two knots of `ℝ³` that are concordant in `ℝ³`. -/
theorem Concordant.exists_concordant_toSphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : Concordant K K') :
    ∃ k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB k.toSphere ∧ K'.IsotopicB k'.toSphere ∧ Concordant k k' := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨k, k', G, hk, hk', hG, -⟩ := hF.exists_isConcordance_toSphere
  exact ⟨k, k', hk, hk', G, hG⟩

end Knot
