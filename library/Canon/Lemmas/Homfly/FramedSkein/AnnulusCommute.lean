/-
The skein algebra of a product of a manifold with the line is commutative.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Surface.Annulus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Two links in a thickened annulus can be exchanged in the stack

In `(N × ℝ) × ℝ` the last two coordinates make a plane: of two stacked links the upper is moved
to positive values of the first plane coordinate and the lower to negative ones, the heights are
exchanged and the first coordinates are moved back.

## Main results

* `Homfly.FramedSkeinAlgebra.mul_comm_annulus`: the skein algebra of the annulus is commutative.
-/

noncomputable section

namespace Homfly.FramedSkeinAlgebra

open scoped Manifold ContDiff
open Skein Set Function

variable {n m : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
  {c : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ}

/-- The change `f` of the coordinate across the annulus and `g` of the height. -/
def planeChange (f g : ℝ → ℝ) (p : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((p.1.1, f p.1.2), g p.2)

/-- A family of bands moved by a change of both coordinates is a family of bands. -/
theorem isBandFamily_planeChange (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => planeChange f g (b i p) := by
  have hF : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map (id : Circle → Circle) f) := Height.contMDiff_prodMap_id hf
  have h1 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => Prod.map (Prod.map (id : Circle → Circle) f) id (b i p) :=
    hb.comp_of_injOn (hF.prodMap contMDiff_id)
      ((injective_id.prodMap (Height.injective_of_deriv_pos hf')).prodMap injective_id).injOn
      (fun x _ => by
        rw [mfderiv_prodMap (hF.mdifferentiableAt (by simp)) mdifferentiableAt_id]
        exact (Height.injective_mfderiv_prodMap_id (hf.differentiable (by simp)).differentiableAt
          (hf' _).ne').prodMap (by rw [mfderiv_id]; exact injective_id))
      fun x _ => BoundarylessManifold.isInteriorPoint
  exact h1.prodMap_id hg hg'

/-- Two families moved so that one of the two coordinates separates them form a family. -/
theorem isBandFamily_append_planeChange (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c)
    {f g f' g' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ t, 0 < deriv f t) (hg : ContDiff ℝ ∞ g)
    (hgd : ∀ t, 0 < deriv g t) (hf' : ContDiff ℝ ∞ f') (hfd' : ∀ t, 0 < deriv f' t)
    (hg' : ContDiff ℝ ∞ g') (hgd' : ∀ t, 0 < deriv g' t)
    (h : (∀ s t, f s ≠ f' t) ∨ ∀ s t, g s ≠ g' t) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i p => planeChange f g (b i p)) fun i p => planeChange f' g' (c i p)) := by
  refine (isBandFamily_planeChange hb hf hfd hg hgd).append
    (isBandFamily_planeChange hc hf' hfd' hg' hgd') (Set.disjoint_left.2 ?_)
  rintro x ⟨i, s, t, -, rfl⟩ ⟨j, s', t', -, he⟩
  rcases h with h | h
  · exact h _ _ (congrArg (fun q => q.1.2) he).symm
  · exact h _ _ (congrArg Prod.snd he).symm

/-- A smooth family of changes of both coordinates moves bands smoothly. -/
theorem contMDiff_planeChange (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ =>
      planeChange (fun t => F (p.1, t)) (fun t => G (p.1, t)) (b i p.2) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ => (b i p.2).1 :=
    contMDiff_fst.comp ((hb.1 i).comp contDiff_snd.contMDiff)
  exact (Height.contMDiff_family_of_time hF h1 contDiff_fst.contMDiff).prodMk
    (hG.contMDiff.comp (contDiff_fst.contMDiff.prodMk_space
      (contMDiff_snd.comp ((hb.1 i).comp contDiff_snd.contMDiff))))

/-- The class of two families moved by such changes does not change along a separated path. -/
theorem mk_planeChange_eq (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c)
    {f₀ f₁ g₀ g₁ f₀' f₁' g₀' g₁' : ℝ → ℝ}
    (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁) (hg₀ : ContDiff ℝ ∞ g₀)
    (hg₁ : ContDiff ℝ ∞ g₁) (hf₀' : ContDiff ℝ ∞ f₀') (hf₁' : ContDiff ℝ ∞ f₁')
    (hg₀' : ContDiff ℝ ∞ g₀') (hg₁' : ContDiff ℝ ∞ g₁')
    (df₀ : ∀ t, 0 < deriv f₀ t) (df₁ : ∀ t, 0 < deriv f₁ t) (dg₀ : ∀ t, 0 < deriv g₀ t)
    (dg₁ : ∀ t, 0 < deriv g₁ t) (df₀' : ∀ t, 0 < deriv f₀' t) (df₁' : ∀ t, 0 < deriv f₁' t)
    (dg₀' : ∀ t, 0 < deriv g₀' t) (dg₁' : ∀ t, 0 < deriv g₁' t)
    (h : ∀ u, (∀ s t, Height.mix f₀ f₁ u s ≠ Height.mix f₀' f₁' u t) ∨
      ∀ s t, Height.mix g₀ g₁ u s ≠ Height.mix g₀' g₁' u t)
    (h0 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i p => planeChange f₀ g₀ (b i p)) fun i p => planeChange f₀' g₀' (c i p)))
    (h1 : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i p => planeChange f₁ g₁ (b i p)) fun i p => planeChange f₁' g₁' (c i p))) :
    OrientedLinkClass.mk _ h0 = OrientedLinkClass.mk _ h1 := by
  have hd : ∀ {k k' : ℝ → ℝ}, ContDiff ℝ ∞ k → ContDiff ℝ ∞ k' → (∀ t, 0 < deriv k t) →
      (∀ t, 0 < deriv k' t) → ∀ u t, 0 < deriv (Height.mix k k' u) t := fun hk hk' dk dk' u =>
    Height.deriv_mix_pos (hk.differentiable (by simp)) (hk'.differentiable (by simp)) dk dk' u
  refine Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u => Fin.append (fun i p => planeChange (Height.mix f₀ f₁ u) (Height.mix g₀ g₁ u) (b i p))
        fun i p => planeChange (Height.mix f₀' f₁' u) (Height.mix g₀' g₁' u) (c i p),
      Equiv.refl _, fun _ => 1,
      contMDiff_append_family
        (G := fun u i p => planeChange (Height.mix f₀ f₁ u) (Height.mix g₀ g₁ u) (b i p))
        (G' := fun u i p => planeChange (Height.mix f₀' f₁' u) (Height.mix g₀' g₁' u) (c i p))
        (contMDiff_planeChange hb (Height.contDiff_mix hf₀ hf₁) (Height.contDiff_mix hg₀ hg₁))
        (contMDiff_planeChange hc (Height.contDiff_mix hf₀' hf₁') (Height.contDiff_mix hg₀' hg₁')),
      fun u _ => isBandFamily_append_planeChange hb hc
        (Height.contDiff_mix_apply hf₀ hf₁ u) (hd hf₀ hf₁ df₀ df₁ u)
        (Height.contDiff_mix_apply hg₀ hg₁ u) (hd hg₀ hg₁ dg₀ dg₁ u)
        (Height.contDiff_mix_apply hf₀' hf₁' u) (hd hf₀' hf₁' df₀' df₁' u)
        (Height.contDiff_mix_apply hg₀' hg₁' u) (hd hg₀' hg₁' dg₀' dg₁' u) (h u),
      fun _ => abs_one, ?_, fun i s t => ?_⟩)
  · funext i p
    induction i using Fin.addCases <;> simp [planeChange, Height.mix_zero]
  · induction i using Fin.addCases <;> simp [planeChange, Height.mix_one]

/-- Along the constant paths the upper and lower value changes stay apart. -/
theorem mix_up_ne_mix_down (u s t : ℝ) :
    Height.mix Height.up Height.up u s ≠ Height.mix Height.down Height.down u t :=
  ((Height.mix_lt (Height.down_neg t) (Height.down_neg t) u).trans
    (Height.lt_mix (Height.up_pos s) (Height.up_pos s) u)).ne'

/-- Two families stacked in either order have one isotopy class. -/
theorem mk_stack_comm_annulus (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c) :
    OrientedLinkClass.mk _ (hb.stack hc) = OrientedLinkClass.mk _ (hc.stack hb) := by
  have hid : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
  have du := Height.deriv_up_pos
  have dd := Height.deriv_down_pos
  have di := Height.deriv_id_pos
  have cu := Height.contDiff_up
  have cd := Height.contDiff_down
  have hud := mix_up_ne_mix_down
  have a1 := isBandFamily_append_planeChange hb hc cu du cu du cd dd cd dd (Or.inl Height.up_ne_down)
  have a2 := isBandFamily_append_planeChange hb hc cu du cd dd cd dd cu du (Or.inl Height.up_ne_down)
  have a3 := isBandFamily_append_planeChange hb hc hid di cd dd hid di cu du
    (Or.inr fun s t => (Height.up_ne_down t s).symm)
  calc OrientedLinkClass.mk _ (hb.stack hc) = OrientedLinkClass.mk _ a1 :=
        mk_planeChange_eq hb hc hid cu cu cu hid cd cd cd di du du du di dd dd dd
          (fun u => Or.inr (hud u)) (hb.stack hc) a1
    _ = OrientedLinkClass.mk _ a2 :=
        mk_planeChange_eq hb hc cu cu cu cd cd cd cd cu du du du dd dd dd dd du
          (fun u => Or.inl (hud u)) a1 a2
    _ = OrientedLinkClass.mk _ a3 :=
        mk_planeChange_eq hb hc cu hid cd cd cd hid cu cu du di dd dd dd di du du
          (fun u => Or.inr fun s t => (hud u t s).symm) a2 a3
    _ = OrientedLinkClass.mk _ (hc.stack hb) := OrientedLinkClass.mk_append_comm a3 (hc.stack hb)

/-- The skein algebra of the annulus is commutative. -/
theorem mul_comm_annulus {R : Type*} [CommRing R] (a z δ : R)
    (x y : FramedSkeinAlgebra Skein.annulusOrientation a z δ) : x * y = y * x := by
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (?_ : mul Skein.annulusOrientation a z δ = (mul Skein.annulusOrientation a z δ).flip) x) y
  refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m c hc => ?_
  rw [LinearMap.flip_apply, mul_mk, mul_mk]
  exact FramedSkein.mk_congr _ a z δ (mk_stack_comm_annulus hb hc)

end Homfly.FramedSkeinAlgebra
