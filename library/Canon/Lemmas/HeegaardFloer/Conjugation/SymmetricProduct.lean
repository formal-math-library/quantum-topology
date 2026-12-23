/-
The map of symmetric products induced by an antiholomorphic homeomorphism of surfaces.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.Conjugation.Surface
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Symmetric products of conjugate surfaces

An antiholomorphic homeomorphism `h` of Riemann surfaces induces a diffeomorphism of their
symmetric products which is complex conjugation in suitable charts, so its differentials are
antilinear; the quotient maps intertwine it with the product of the copies of `h`.

## Main results

* `HeegaardFloer.Conjugation.symDiffeomorph`: the diffeomorphism of symmetric products.
* `HeegaardFloer.Conjugation.symDeriv_smul_I`: its differentials are antilinear.
* `HeegaardFloer.Conjugation.mfderiv_mk_comp`: it commutes with the quotient maps to first order.
* `HeegaardFloer.Conjugation.image_torus`: it carries tori to tori.
-/

open Set Topology SymmetricProductSpace
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

section Topological

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d : ℕ}

/-- The homeomorphism of symmetric products induced by a homeomorphism. -/
noncomputable def symHomeomorph (h : S ≃ₜ S') (d : ℕ) :
    SymmetricProductSpace S d ≃ₜ SymmetricProductSpace S' d where
  toFun := SymmetricProductSpace.map h
  invFun := SymmetricProductSpace.map h.symm
  left_inv s := by
    rw [SymmetricProductSpace.map_map]
    exact (map_congr fun x _ => h.symm_apply_apply x).trans (map_id' s)
  right_inv s := by
    rw [SymmetricProductSpace.map_map]
    exact (map_congr fun x _ => h.apply_symm_apply x).trans (map_id' s)
  continuous_toFun := by
    simpa using continuousOn_map (d := d) isOpen_univ h.continuous.continuousOn
  continuous_invFun := by
    simpa using continuousOn_map (d := d) isOpen_univ h.symm.continuous.continuousOn

/-- The map of symmetric products as a continuous map. -/
noncomputable abbrev symMap (h : S ≃ₜ S') (d : ℕ) :
    C(SymmetricProductSpace S d, SymmetricProductSpace S' d) :=
  (symHomeomorph h d : C(SymmetricProductSpace S d, SymmetricProductSpace S' d))

/-- The homeomorphism of symmetric products is the induced map. -/
theorem symHomeomorph_apply (h : S ≃ₜ S') (s : SymmetricProductSpace S d) :
    symHomeomorph h d s = SymmetricProductSpace.map h s := rfl

/-- The homeomorphism of symmetric products on the image of a tuple. -/
theorem symHomeomorph_mk (h : S ≃ₜ S') (p : Fin d → S) :
    symHomeomorph h d (mk p) = mk (h ∘ p) :=
  map_mk h p

/-- The inverse of the homeomorphism of symmetric products. -/
theorem symHomeomorph_symm (h : S ≃ₜ S') :
    (symHomeomorph h d).symm = symHomeomorph h.symm d := rfl

/-- Tuples that agree up to order have the same image. -/
theorem mk_comp_perm (p : Fin d → S) (σ : Equiv.Perm (Fin d)) :
    (mk (p ∘ σ) : SymmetricProductSpace S d) = mk p :=
  ((mk_eq_mk_iff p (p ∘ σ)).2 ⟨σ, rfl⟩).symm

/-- A homeomorphism carries an unordered tuple to exactly one tuple of the same length. -/
theorem carries_iff_eq (h : S ≃ₜ S') (x : SymmetricProductSpace S d)
    (y : SymmetricProductSpace S' d) :
    FloerAnalysis.Carries h x y ↔ symHomeomorph h d x = y := by
  constructor
  · rintro ⟨p, σ, rfl, rfl⟩
    rw [symHomeomorph_mk]
    exact (mk_comp_perm (h ∘ p) σ).symm
  · rintro rfl
    obtain ⟨p, rfl⟩ := mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (symHomeomorph_mk h p).symm⟩

/-- The image of the torus of a family is the torus of the images, in any order. -/
theorem image_torus (h : S ≃ₜ S') {b : Fin d → Set S} {a' : Fin d → Set S'}
    {σ : Equiv.Perm (Fin d)} (hσ : ∀ k, a' k = h '' b (σ k)) :
    symHomeomorph h d '' torus b = torus a' := by
  apply subset_antisymm
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨h ∘ p ∘ σ, fun k => hσ k ▸ ⟨_, hp (σ k), rfl⟩, ?_⟩
    rw [symHomeomorph_mk]
    exact mk_comp_perm (h ∘ p) σ
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨mk (h.symm ∘ p ∘ σ.symm), ⟨_, fun j => ?_, rfl⟩, ?_⟩
    · have hj : p (σ.symm j) ∈ a' (σ.symm j) := hp (σ.symm j)
      rw [hσ, σ.apply_symm_apply] at hj
      obtain ⟨x, hx, hxp⟩ := hj
      simp [← hxp, hx]
    · rw [symHomeomorph_mk]
      rw [show (h : S → S') ∘ h.symm ∘ p ∘ σ.symm = p ∘ σ.symm from
        funext fun j => h.apply_symm_apply _]
      exact mk_comp_perm p σ.symm

/-- The coordinates for the conjugate of a function are the conjugates of the coordinates. -/
theorem coefficients_conj (f : S → ℂ) (s : SymmetricProductSpace S d) (i : Fin d) :
    coefficients (fun x => conj (f x)) s i = conj (coefficients f s i) := by
  unfold coefficients
  rw [← Polynomial.coeff_map, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun x _ => by simp

end Topological

/-- Complex conjugation of every coordinate of `ℂ^d`. -/
noncomputable def conjPi (d : ℕ) : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ => Complex.conjCLE

/-- The values of coordinatewise conjugation. -/
@[simp] theorem conjPi_apply {d : ℕ} (v : Fin d → ℂ) (i : Fin d) :
    conjPi d v i = conj (v i) := rfl

/-- Coordinatewise conjugation is antilinear. -/
theorem conjPi_smul_I {d : ℕ} (v : Fin d → ℂ) :
    conjPi d (Complex.I • v) = -(Complex.I • conjPi d v) :=
  funext fun i => by simp

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'}

/-- In suitable charts the map of symmetric products is coordinatewise conjugation. -/
theorem exists_chart_symHomeomorph (hh : IsAntiBiholomorphic h) (s : SymmetricProductSpace S d) :
    ∃ c ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S d),
    ∃ c' ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S' d),
      s ∈ c.source ∧ conjPi d (c s) ∈ c'.target ∧
        symHomeomorph h d =ᶠ[𝓝 s] c'.symm ∘ conjPi d ∘ c := by
  obtain ⟨ψ, hψ, hsrc⟩ := exists_mem_maximalAtlas_forall_mem_source (symHomeomorph h d s)
  have hcomp : ∀ t : SymmetricProductSpace S d,
      conjPi d (chart (antiChart h ψ) t) = chart ψ (symHomeomorph h d t) := fun t => by
    funext i
    show conj (coefficients (fun x => conj (ψ (h x))) t i) = _
    rw [coefficients_conj, Complex.conj_conj]
    exact (congrFun (coefficients_map ψ h t) i).symm
  have hmem : s ∈ (chart (d := d) (antiChart h ψ)).source := fun x hx => by
    rw [antiChart_source]
    exact hsrc _ (by
      show h x ∈ points (SymmetricProductSpace.map h s)
      rw [points_map]; exact Multiset.mem_map_of_mem _ hx)
  refine ⟨chart (antiChart h ψ), ⟨_, antiChart_mem_maximalAtlas hh hψ, rfl⟩, chart ψ,
    ⟨ψ, hψ, rfl⟩, hmem, ?_, ?_⟩
  · rw [hcomp]
    exact (chart ψ).map_source hsrc
  · filter_upwards [(symHomeomorph h d).continuous.continuousAt.preimage_mem_nhds
      ((chart (d := d) ψ).open_source.mem_nhds hsrc)] with t ht
    rw [Function.comp_apply, Function.comp_apply, hcomp, (chart ψ).left_inv ht]

/-- The map of symmetric products is smooth. -/
theorem contMDiff_symHomeomorph (hh : IsAntiBiholomorphic h) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (symHomeomorph h d) := by
  intro s
  obtain ⟨c, hc, c', hc', hs, ht, heq⟩ := exists_chart_symHomeomorph hh s
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  exact (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
    (c'.open_target.mem_nhds ht)).comp _ (conjPi d).contDiff.contMDiff.contMDiffAt).comp s
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt
      (c.open_source.mem_nhds hs))

/-- The diffeomorphism of symmetric products induced by an antiholomorphic homeomorphism. -/
noncomputable def symDiffeomorph (hh : IsAntiBiholomorphic h) (d : ℕ) :
    SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d where
  toEquiv := (symHomeomorph h d).toEquiv
  contMDiff_toFun := contMDiff_symHomeomorph hh
  contMDiff_invFun := contMDiff_symHomeomorph hh.symm

/-- The diffeomorphism of symmetric products is the induced map. -/
@[simp] theorem symDiffeomorph_apply (hh : IsAntiBiholomorphic h)
    (s : SymmetricProductSpace S d) : symDiffeomorph hh d s = symHomeomorph h d s := rfl

/-- The inverse diffeomorphism is induced by the inverse. -/
@[simp] theorem symDiffeomorph_symm_apply (hh : IsAntiBiholomorphic h)
    (s : SymmetricProductSpace S' d) :
    (symDiffeomorph hh d).symm s = symHomeomorph h.symm d s := rfl

/-- The differential of the map of symmetric products, as an endomorphism of `ℂ^d`. -/
noncomputable def symDeriv (h : S ≃ₜ S') (s : SymmetricProductSpace S d) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (symHomeomorph h d) s

/-- The differentials of the map of symmetric products are antilinear. -/
theorem symDeriv_smul_I (hh : IsAntiBiholomorphic h) (s : SymmetricProductSpace S d)
    (v : Fin d → ℂ) : symDeriv h s (Complex.I • v) = -(Complex.I • symDeriv h s v) := by
  obtain ⟨c, hc, c', hc', hs, ht, heq⟩ := exists_chart_symHomeomorph hh s
  have hd1 := hasMFDerivAt_real (mdifferentiableAt_atlas (I := 𝓘(ℂ, Fin d → ℂ)) hc hs)
  have hd2 := hasMFDerivAt_real (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Fin d → ℂ)) hc' ht)
  have hd := (hd2.comp s (((conjPi d : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).hasMFDerivAt
    (x := c s)).comp s hd1)).congr_of_eventuallyEq heq
  have key : ∀ (A B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (w : Fin d → ℂ),
      B (conjPi d (A (Complex.I • w))) = -(Complex.I • B (conjPi d (A w))) := fun A B w => by
    rw [map_smul, conjPi_smul_I, map_neg, map_smul]
  rw [symDeriv, hd.mfderiv]
  exact key _ _ v

/-- The differentials of the maps induced by `h` and by its inverse undo each other. -/
theorem symDeriv_symm_symDeriv (hh : IsAntiBiholomorphic h) (s : SymmetricProductSpace S d)
    (v : Fin d → ℂ) :
    symDeriv h.symm (symHomeomorph h d s) (symDeriv h s v) = v := by
  have h1 := mfderiv_comp_apply (f := symHomeomorph h d) (g := symHomeomorph h.symm d) s
    ((contMDiff_symHomeomorph hh.symm _).mdifferentiableAt (by simp))
    ((contMDiff_symHomeomorph hh s).mdifferentiableAt (by simp)) v
  rw [show ((symHomeomorph h.symm d) ∘ (symHomeomorph h d)) = id from
    funext (symHomeomorph h d).symm_apply_apply, mfderiv_id] at h1
  exact h1.symm

/-- The complex differential of the quotient map, as an endomorphism of `ℂ^d`. -/
noncomputable def mkDeriv (p : Fin d → S) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
    (mk : (Fin d → S) → SymmetricProductSpace S d) p

/-- The quotient map in the coordinates at a tuple and at its image has the complex differential
of the quotient map as its derivative. -/
theorem hasFDerivAt_chart_mk (p : Fin d → S) :
    HasFDerivAt
      (fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (mk p : SymmetricProductSpace S d)
        (mk fun k => (chartAt ℂ (p k)).symm (z k)))
      (mkDeriv p) (fun k => chartAt ℂ (p k) (p k)) := by
  have h1 := (mdifferentiable_mk (d := d) p).hasMFDerivAt
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  have h2 : HasFDerivWithinAt
      (fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (mk p : SymmetricProductSpace S d)
        (mk fun k => (chartAt ℂ (p k)).symm (z k)))
      (mkDeriv p) (Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)))
      (fun k => chartAt ℂ (p k) (p k)) := h1.2
  rw [hrange] at h2
  exact hasFDerivWithinAt_univ.1 h2

/-- **The map of symmetric products commutes with the quotient maps to first order**, the
entries being taken in any order. -/
theorem mfderiv_mk_comp (hh : IsAntiBiholomorphic h) (p : Fin d → S) (σ : Equiv.Perm (Fin d))
    (v : Fin d → ℂ) :
    mkDeriv (h ∘ p ∘ σ) (fun k => surfaceDeriv h (p (σ k)) (v (σ k))) =
      symDeriv h (mk p) (mkDeriv p v) := by
  set z₀ : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with hz₀
  set g : Fin d → ℂ → ℂ := fun j => chartAt ℂ (h (p j)) ∘ h ∘ (chartAt ℂ (p j)).symm with hg
  set H : (Fin d → ℂ) → Fin d → ℂ := fun z k => g (σ k) (z (σ k)) with hH
  have hgd : ∀ j, HasFDerivAt (g j) (surfaceDeriv h (p j)) (z₀ j) := fun j => by
    have h1 : HasFDerivWithinAt (g j) (surfaceDeriv h (p j)) (Set.range 𝓘(ℝ, ℂ)) (z₀ j) :=
      ((hh.apply.1 (p j)).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [ModelWithCorners.Boundaryless.range_eq_univ] at h1
    exact hasFDerivWithinAt_univ.1 h1
  have hHd : HasFDerivAt H (ContinuousLinearMap.pi fun k =>
      (surfaceDeriv h (p (σ k))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) (σ k))) z₀ :=
    hasFDerivAt_pi.2 fun k => (hgd (σ k)).comp (f := fun z : Fin d → ℂ => z (σ k)) z₀
      (hasFDerivAt_apply (σ k) z₀)
  have hx : symHomeomorph h d (mk p) = mk (h ∘ p ∘ σ) := by
    rw [symHomeomorph_mk]
    exact (mk_comp_perm (h ∘ p) σ).symm
  set c := chartAt (Fin d → ℂ) (mk p : SymmetricProductSpace S d)
  set c' := chartAt (Fin d → ℂ) (mk (h ∘ p ∘ σ) : SymmetricProductSpace S' d)
  have hW : HasFDerivAt (c' ∘ symHomeomorph h d ∘ c.symm) (symDeriv h (mk p)) (c (mk p)) := by
    have h1 : HasFDerivWithinAt
        (chartAt (Fin d → ℂ) (symHomeomorph h d (mk p)) ∘ symHomeomorph h d ∘ c.symm)
        (symDeriv h (mk p)) (Set.range 𝓘(ℝ, Fin d → ℂ)) (c (mk p)) :=
      ((contMDiff_symHomeomorph hh (mk p)).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, hx] at h1
    exact hasFDerivWithinAt_univ.1 h1
  have hG : HasFDerivAt (fun z : Fin d → ℂ => c (mk fun k => (chartAt ℂ (p k)).symm (z k)))
      ((mkDeriv p).restrictScalars ℝ) z₀ := (hasFDerivAt_chart_mk p).restrictScalars ℝ
  have hH₀ : H z₀ = fun k => chartAt ℂ ((h ∘ p ∘ σ) k) ((h ∘ p ∘ σ) k) := funext fun k => by
    simp [hH, hg, hz₀, (chartAt ℂ (p (σ k))).left_inv (mem_chart_source ℂ (p (σ k)))]
  have hG' : HasFDerivAt
      (fun z : Fin d → ℂ => c' (mk fun k => (chartAt ℂ ((h ∘ p ∘ σ) k)).symm (z k)))
      ((mkDeriv (h ∘ p ∘ σ)).restrictScalars ℝ) (H z₀) := by
    rw [hH₀]
    exact (hasFDerivAt_chart_mk (h ∘ p ∘ σ)).restrictScalars ℝ
  have hG₀ : c (mk fun k => (chartAt ℂ (p k)).symm (z₀ k)) = c (mk p) := by
    simp only [hz₀, fun k => (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
  have hL := hG'.comp z₀ hHd
  have hR := (hG₀.symm ▸ hW).comp z₀ hG
  have hsym : ∀ k, ContinuousAt (fun z : Fin d → ℂ => (chartAt ℂ (p k)).symm (z k)) z₀ := fun k =>
    ContinuousAt.comp (f := fun z : Fin d → ℂ => z k)
      ((chartAt ℂ (p k)).continuousAt_symm ((chartAt ℂ (p k)).map_source (mem_chart_source ℂ _)))
      (continuous_apply k).continuousAt
  have he1 : ∀ᶠ z in 𝓝 z₀, ∀ k,
      h ((chartAt ℂ (p (σ k))).symm (z (σ k))) ∈ (chartAt ℂ (h (p (σ k)))).source := by
    rw [Filter.eventually_all]
    intro k
    refine (h.continuous.continuousAt.comp (hsym (σ k))).preimage_mem_nhds
      ((chartAt ℂ (h (p (σ k)))).open_source.mem_nhds ?_)
    simp [hz₀, (chartAt ℂ (p (σ k))).left_inv (mem_chart_source ℂ (p (σ k)))]
  have he2 : ∀ᶠ z in 𝓝 z₀,
      (mk fun k => (chartAt ℂ (p k)).symm (z k) : SymmetricProductSpace S d) ∈ c.source := by
    refine (mk.continuous.continuousAt.comp (continuousAt_pi.2 hsym)).preimage_mem_nhds
      (c.open_source.mem_nhds ?_)
    simp only [Function.comp_apply, hz₀,
      fun k => (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
    exact mem_chart_source _ _
  have heq : ((fun z : Fin d → ℂ => c' (mk fun k => (chartAt ℂ ((h ∘ p ∘ σ) k)).symm (z k))) ∘ H)
      =ᶠ[𝓝 z₀] ((c' ∘ symHomeomorph h d ∘ c.symm) ∘
        fun z => c (mk fun k => (chartAt ℂ (p k)).symm (z k))) := by
    filter_upwards [he1, he2] with z hz1 hz2
    simp only [Function.comp_apply, c.left_inv hz2, symHomeomorph_mk]
    refine congrArg c' ?_
    rw [show (fun k => (chartAt ℂ (h (p (σ k)))).symm (H z k)) =
      (fun j => h ((chartAt ℂ (p j)).symm (z j))) ∘ σ from
        funext fun k => (chartAt ℂ (h (p (σ k)))).left_inv (hz1 k)]
    exact mk_comp_perm _ σ
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v)
    ((hL.congr_of_eventuallyEq heq.symm).unique hR)

end Conjugation
end HeegaardFloer
