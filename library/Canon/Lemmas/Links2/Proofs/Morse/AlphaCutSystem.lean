import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Lemmas.Links2.Proofs.Morse.ComingFrom
import Canon.Lemmas.Links2.Proofs.Morse.HeegaardFlow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Published2.Morse.AlphaCutSystem

/-!
# The cores of the saddles as the cut system of a Morse function

The proofs on surgery presentations put a band about the feet of every saddle of index one on the
middle surface of a Heegaard flow, and take the cores of the bands as a maximal cut system. At every
height of the surface this is the cut system of the `α`-curves.

## Main result

* `Published2.Links.Morse.isAlphaCutSystem_iff_toCutSystem_cutVertex_eq`
-/

open Set Surface Canon.HeegaardFlow.MiddleSurface
open scoped Manifold

namespace Published2.Links.Morse

variable {M : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow M} {m : H.MiddleSurface}

/-- Let the field of a Heegaard flow be gradient-like for a function `f`. Then the cores of the
saddles, for all bands `B` and every numbering `e` of the saddles, are the only cut system of the
`α`-curves of `f` on the copy of the middle surface at the height `s`. -/
theorem isAlphaCutSystem_iff_toCutSystem_cutVertex_eq (B : m.SaddleBands) {n : ℕ}
    (e : Fin n ≃ H.zeros 1) {f : M.carrier → ℝ}
    (hf : Published2.Morse.IsGradientLike (𝓡 3) f H.field) (s : ℝ)
    {v : CutSystem m.surface.carrier n} : haveI := m.connectedSpace
    Published2.Morse.IsAlphaCutSystem f H.field (fun z => m.collar (z, s)) v ↔
      (B.cutVertex e).toCutSystem m.surface.orientation = v := by
  have := m.connectedSpace
  -- the `α`-curves are the cores
  have hcore (q : H.zeros 1) : (fun z => m.collar (z, s)) ⁻¹'
      Published2.Morse.alphaCurve (I := 𝓡 3) H.field (range fun z => m.collar (z, s)) q =
      (B.core q).range := by
    rw [← image_comingFrom, preimage_image_eq _ fun z z' h =>
      congrArg Prod.fst (m.injective h), B.range_core]
  -- the saddles are the critical points of index one
  have hcrit (q : M.carrier) : q ∈ H.zeros 1 ↔ Manifold.IsCriticalPoint (𝓡 3) f q ∧
      Manifold.morseIndexB (𝓡 3) f q = 1 := by
    rw [mem_zeros_iff, ← isLinearZero_iff, isLinearZero_iff_isCriticalPoint hf]
  let p := Equiv.subtypeEquivRight hcrit
  have key (q : Fin n ≃ {q : M.carrier // Manifold.IsCriticalPoint (𝓡 3) f q ∧
      Manifold.morseIndexB (𝓡 3) f q = 1}) (h : ∀ i, IsSimpleClosedCurve
        ((fun z => m.collar (z, s)) ⁻¹' Published2.Morse.alphaCurve (I := 𝓡 3) H.field
          (range fun z => m.collar (z, s)) (q i))) :
      (range fun i => CurveClass.mk _ (h i)) =
        ((B.cutVertex e).toCutSystem m.surface.orientation).curves :=
    calc
      _ = range ((fun z => (B.core z).curveClass) ∘ q.trans p.symm) :=
        congrArg range (funext fun i =>
          CurveClass.mk_eq_mk_iff.2 (hcore (p.symm (q i)) ▸ .refl _))
      _ = range ((fun z => (B.core z).curveClass) ∘ e) := by
        rw [(q.trans p.symm).surjective.range_comp, e.surjective.range_comp]
  constructor
  · rintro ⟨q, h, hv⟩
    exact CutSystem.ext ((key q h).symm.trans hv.symm)
  · rintro rfl
    exact ⟨e.trans p, fun i => hcore (e i) ▸ (B.core (e i)).isSimpleClosedCurve_range,
      (key _ _).symm⟩

end Published2.Links.Morse
