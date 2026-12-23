/-
Links with an arc: equality, and images under embeddings of 3-manifolds.
-/
import Canon.InstantonFloer.ArcLink
import Canon.Lemmas.InstantonFloer.Meridian

/-!
# Links with an arc and embeddings

* `SingularInstanton.ArcLink.ext`: two links with an arc are equal when their links and their
  arcs are.
* `SingularInstanton.ArcLink.map`: the image of a link with an arc under a smooth injective
  immersion of 3-manifolds.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SingularInstanton

namespace ArcLink

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}

/-- Two links with an arc are equal when they have the same link and the same arc. -/
theorem ext {Γ Γ' : ArcLink M n} (hl : Γ.link = Γ'.link) (ha : ∀ s, Γ.arc s = Γ'.arc s) :
    Γ = Γ' := by
  cases Γ
  cases Γ'
  have ha' := funext ha
  simp only at hl ha'
  subst hl
  subst ha'
  rfl

/-- The velocity of the image of a curve under a map of 3-manifolds. -/
theorem mfderiv_comp_curve_apply_one {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (s : ℝ)
    {f : M → M'} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => f (γ s)) s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      (mfderiv (𝓡 3) (𝓡 3) f (γ s) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) := by
  have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ γ) s =
      (mfderiv (𝓡 3) (𝓡 3) f (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s) :=
    mfderiv_comp s ((hf.mdifferentiable (by simp)) _) ((hγ.mdifferentiable (by simp)) s)
  exact congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ (1 : ℝ)) h

variable [IsManifold (𝓡 3) ∞ M'] [T2Space M']

/-- The image of a link with an arc under a smooth injective immersion of 3-manifolds: the image
of the link with the image of the arc. -/
def map (Γ : ArcLink M n) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    ArcLink M' n where
  link := Γ.link.map f hf hinj hd
  arc s := f (Γ.arc s)
  contMDiff_arc := hf.comp Γ.contMDiff_arc
  mfderiv_arc_ne_zero s hs := by
    intro h0
    have h1 := mfderiv_comp_curve_apply_one Γ.contMDiff_arc s hf
    have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => f (Γ.arc s)) s :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = 0 := by
      rw [h0]
      rfl
    have h3 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = 0 :=
      hd (Γ.arc s) ((h1.symm.trans h2).trans (map_zero _).symm)
    have h4 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = 0 :=
      ContinuousLinearMap.ext_ring h3
    exact Γ.mfderiv_arc_ne_zero s hs h4
  injOn_arc s hs s' hs' e := Γ.injOn_arc hs hs' (hinj e)
  arc_ne_link s hs i t e := Γ.arc_ne_link s hs i t (hinj e)
  exists_ends := by
    obtain ⟨i, j, s, t, hij, h0, h1, ht0, ht1⟩ := Γ.exists_ends
    refine ⟨i, j, s, t, hij, congrArg f h0, congrArg f h1, fun c e => ht0 c ?_, fun c e => ht1 c ?_⟩
    · have e1 := (mfderiv_comp_curve_apply_one Γ.contMDiff_arc 0 hf).symm.trans
        (e.trans (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => c • u)
          (mfderiv_comp_curve_apply_one (Γ.link.contMDiff i) s hf)))
      have e2 := e1.trans ((map_smul _ c _).symm.trans
        (Knot.Link.mfderiv_apply_congr_point f h0.symm _))
      exact hd (Γ.arc 0) e2
    · have e1 := (mfderiv_comp_curve_apply_one Γ.contMDiff_arc 1 hf).symm.trans
        (e.trans (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => c • u)
          (mfderiv_comp_curve_apply_one (Γ.link.contMDiff j) t hf)))
      have e2 := e1.trans ((map_smul _ c _).symm.trans
        (Knot.Link.mfderiv_apply_congr_point f h1.symm _))
      exact hd (Γ.arc 1) e2

/-- The link of the image of a link with an arc. -/
@[simp] theorem map_link (Γ : ArcLink M n) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    (Γ.map f hf hinj hd).link = Γ.link.map f hf hinj hd := rfl

/-- The arc of the image of a link with an arc. -/
@[simp] theorem map_arc (Γ : ArcLink M n) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (s : ℝ) : (Γ.map f hf hinj hd).arc s = f (Γ.arc s) := rfl

end ArcLink

end SingularInstanton
