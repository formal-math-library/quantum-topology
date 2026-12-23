/-
The action of an ambient isotopy on frames.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Maps
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Isotopy

/-!
# Frames moved by an isotopy

The differentials of the maps of an ambient isotopy supported in a set move the frames over the
set continuously in the time, so a class takes equal values on a closed curve of frames and on
the curves it is moved to.

## Main definitions

* `HandleCalculus.Wall.IsAmbientIsotopy.moveFrames`: the moving of frames.

## Main results

* `HandleCalculus.Wall.IsAmbientIsotopy.apply_moveFrames`: classes do not change.
-/

open Set Function Module Canon
open scoped Manifold Topology ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z : ClosedFour} {U B : Set Z.carrier} {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier}

/-- The differentials of an ambient isotopy depend continuously on the time and the vector. -/
theorem IsAmbientIsotopy.continuous_tangentMap (h : IsAmbientIsotopy Z U Φ) :
    Continuous fun p : ℝ × TangentBundle (𝓡∂ 4) Z.carrier =>
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ p.1) p.2 := by
  let f : ℝ × Z.carrier → Z.carrier := fun p => Φ p.1 p.2
  refine ((h.contMDiff.continuous_tangentMap (by simp)).comp
    (((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := 𝓡∂ 4) (M' := Z.carrier)
      (n := 0)).continuous).comp (f := fun p : ℝ × TangentBundle (𝓡∂ 4) Z.carrier =>
        ((⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ) ℝ), p.2)) ?_)).congr fun p => ?_
  · exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) (M := ℝ)) (IB := 𝓘(ℝ))
      (n := 0)).continuous.comp continuous_fst).prodMk continuous_snd
  · refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓘(ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) f (p.1, p.2.proj) (0, p.2.2) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) (Φ p.1) p.2.proj p.2.2
    refine (mfderiv_prod_eq_add_apply (h.contMDiff.mdifferentiableAt (by simp))).trans ?_
    refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
    rfl

/-- An ambient isotopy supported in a set carries it to itself. -/
theorem IsAmbientIsotopy.mapsTo (h : IsAmbientIsotopy Z U Φ) (hUB : U ⊆ B) (t : ℝ) :
    MapsTo (Φ t) B B := fun x hx => by
  by_contra hn
  have h' := (h.mono hUB).apply_of_notMem t hn
  exact hn (by rwa [(Φ t).injective h'])

/-- The frames over a set moved by an ambient isotopy supported in it. -/
def IsAmbientIsotopy.moveFrames (h : IsAmbientIsotopy Z U Φ) (hB : IsOpen B) (hUB : U ⊆ B) :
    C(ℝ × ↥(framesOn Z.orientation B), ↥(framesOn Z.orientation B)) where
  toFun p := pushOn (Φ p.1) hB ((Φ p.1).contMDiff.of_le (by simp)).contMDiffOn
    (fun x _ => h.preserves p.1 x) (h.mapsTo hUB p.1) p.2
  continuous_toFun := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
    exact h.continuous_tangentMap.comp (continuous_fst.prodMk ((continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))

/-- The vectors of a moved frame. -/
theorem IsAmbientIsotopy.moveFrames_apply (h : IsAmbientIsotopy Z U Φ) (hB : IsOpen B)
    (hUB : U ⊆ B) (t : ℝ) (e : ↥(framesOn Z.orientation B)) (i : Fin 4) :
    (h.moveFrames hB hUB (t, e)).1.1 i = tangentMap (𝓡∂ 4) (𝓡∂ 4) (Φ t) (e.1.1 i) :=
  rfl

/-- At the time zero the frames are not moved. -/
theorem IsAmbientIsotopy.moveFrames_zero (h : IsAmbientIsotopy Z U Φ) (hB : IsOpen B)
    (hUB : U ⊆ B) (e : ↥(framesOn Z.orientation B)) : h.moveFrames hB hUB (0, e) = e := by
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  rw [h.moveFrames_apply, show (Φ 0 : Z.carrier → Z.carrier) = id from funext h.zero,
    tangentMap_id]
  rfl

/-- **Classes are unchanged** by an isotopy supported in the set. -/
theorem IsAmbientIsotopy.apply_moveFrames (h : IsAmbientIsotopy Z U Φ) (hB : IsOpen B)
    (hUB : U ⊆ B) (u : singularHomology 1 ↥(framesOn Z.orientation B) →+ ZMod 2) (t : ℝ)
    {γ γ' : C(Circle, ↥(framesOn Z.orientation B))}
    (hγ : ∀ θ, γ' θ = h.moveFrames hB hUB (t, γ θ)) :
    u (closedCurveClass γ') = u (closedCurveClass γ) := by
  refine congrArg u (closedCurveClass_eq_of_homotopic ?_).symm
  exact ⟨⟨⟨fun p => h.moveFrames hB hUB ((p.1 : ℝ) * t, γ p.2),
    (h.moveFrames hB hUB).continuous.comp (f := fun p : unitInterval × Circle =>
      ((p.1 : ℝ) * t, γ p.2)) (by fun_prop)⟩,
    fun θ => by simp [h.moveFrames_zero], fun θ => by simp [hγ θ]⟩⟩

end HandleCalculus.Wall
