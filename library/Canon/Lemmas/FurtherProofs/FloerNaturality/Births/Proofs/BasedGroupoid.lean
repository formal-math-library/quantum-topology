/-
The groupoid of based surfaces and of circles on them.
-/
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface

/-!
# The groupoid of based surfaces

Based diffeomorphisms are determined by their values, conjugates of trivial ones are trivial, and
based surfaces of one genus are diffeomorphic. Composites and inverses of diffeomorphisms that carry
circles along induce composites and inverses after surgery.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.nonempty_diffeo`: surfaces of one genus.
* `FurtherProofs.FloerNaturality.Cut.Induces.trans`, `Cut.Induces.symm`.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

namespace BasedSurface

variable {F F' F'' : BasedSurface}

/-- Diffeomorphisms with the same values are equal. -/
theorem Diffeo.ext {g g' : Diffeo F F'} (h : ∀ x, g x = g' x) : g = g' := by
  obtain ⟨g, _, _⟩ := g
  obtain ⟨g', _, _⟩ := g'
  obtain rfl : g = g' := Diffeomorph.ext h
  rfl

/-- The identity is trivial. -/
theorem Diffeo.isTrivial_of_apply_eq (g : Diffeo F F) (h : ∀ x, g x = x) : g.IsTrivial := by
  have h1 : ⇑g = id := funext h
  unfold Diffeo.IsTrivial
  rw [h1]
  exact .id _

/-- Conjugates of trivial diffeomorphisms are trivial. -/
theorem Diffeo.IsTrivial.conj {g : Diffeo F F} (hg : g.IsTrivial) (f : Diffeo F F') :
    (f.symm.trans (g.trans f)).IsTrivial := by
  obtain ⟨A, B, hA, hB, hBA, hAB, hP, h0, h1⟩ := hg
  have hf := f.toDiffeomorph.contMDiff
  have hf' := f.toDiffeomorph.symm.contMDiff
  refine ⟨fun p => f (A (p.1, f.symm p.2)), fun p => f (B (p.1, f.symm p.2)),
    hf.comp (hA.comp (contMDiff_fst.prodMk (hf'.comp contMDiff_snd))),
    hf.comp (hB.comp (contMDiff_fst.prodMk (hf'.comp contMDiff_snd))), fun t x => ?_, fun t x => ?_,
    ?_, fun x => ?_, fun x => congrArg f (h1 _)⟩
  · show f (B (t, f.toDiffeomorph.symm (f.toDiffeomorph _))) = x
    rw [f.toDiffeomorph.symm_apply_apply, hBA]
    exact f.toDiffeomorph.apply_symm_apply x
  · show f (A (t, f.toDiffeomorph.symm (f.toDiffeomorph _))) = x
    rw [f.toDiffeomorph.symm_apply_apply, hAB]
    exact f.toDiffeomorph.apply_symm_apply x
  · rintro t _ rfl
    show f (A (t, f.symm F'.point)) = _
    rw [show f.symm F'.point = F.point from f.symm.map_point, hP t _ rfl]
    exact f.map_point
  · show f (A (0, f.symm x)) = x
    rw [h0]
    exact f.toDiffeomorph.apply_symm_apply x

/-- Based surfaces of one genus are diffeomorphic. -/
theorem nonempty_diffeo {g : ℕ} (hF : IsSurfaceOfType g 0 F) (hF' : IsSurfaceOfType g 0 F') :
    Nonempty (Diffeo F F') := by
  obtain ⟨e, he⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType F.surface hF
  obtain ⟨e', he'⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType F'.surface hF'
  obtain ⟨φ, hφ, -, hφo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 2) (W := (univ : Set F')) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_univ (e'.symm (e F.point)))
    (mem_univ F'.point)
  have h1 := (Manifold.Orientation.preserves_ofOther_iff _ _ _).1
    (hφo (.ofOther F'.surface.orientation))
  have hd : ∀ {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
      [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
      (ψ : A ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B), MDifferentiable (𝓡 2) (𝓡 2) ψ := fun ψ =>
    ψ.contMDiff.mdifferentiable (by simp)
  exact ⟨(e.trans e'.symm).trans φ,
    h1.comp (he'.symm_diffeomorph.comp he (hd _) (hd _)) (hd _) (hd _), hφ⟩

/-- A diffeomorphism and its inverse. -/
theorem Diffeo.self_trans_symm (g : Diffeo F F') : g.trans g.symm = .refl F :=
  Diffeo.ext g.toDiffeomorph.symm_apply_apply

end BasedSurface

open BasedSurface

variable {F F' F'' : BasedSurface} {K : Cut F} {K' : Cut F'} {K'' : Cut F''}

/-- Inverse diffeomorphisms induce inverse ones. -/
theorem Cut.Induces.symm {g : Diffeo F F'} {h : Diffeo K.base K'.base} (hK : K.Induces K' g h) :
    K'.Induces K g.symm h.symm := by
  have h1 : g.symm '' K'.curve.range = K.curve.range := by
    rw [← hK.image_curve, image_image]
    exact (image_congr fun x _ => g.toDiffeomorph.symm_apply_apply x).trans (image_id' _)
  refine ⟨h1, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := g.toDiffeomorph.surjective x
  have hy : y ∉ K.curve.range := fun h => hx (hK.image_curve ▸ mem_image_of_mem g h)
  exact (congrArg h.symm (hK.apply_toFun y hy).symm).trans
    ((h.toDiffeomorph.symm_apply_apply _).trans
      (congrArg K.cap.toFun (g.toDiffeomorph.symm_apply_apply y).symm))

/-- Composites of diffeomorphisms induce composites. -/
theorem Cut.Induces.trans {g : Diffeo F F'} {h : Diffeo K.base K'.base} (hK : K.Induces K' g h)
    {g' : Diffeo F' F''} {h' : Diffeo K'.base K''.base} (hK' : K'.Induces K'' g' h') :
    K.Induces K'' (g.trans g') (h.trans h') := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← hK'.image_curve, ← hK.image_curve, image_image]
    rfl
  · have hx' : g x ∉ K'.curve.range := fun h => by
      rw [← hK.image_curve] at h
      obtain ⟨y, hy, hyx⟩ := h
      exact hx (g.toDiffeomorph.injective hyx ▸ hy)
    exact (congrArg h' (hK.apply_toFun x hx)).trans (hK'.apply_toFun _ hx')

end FurtherProofs.FloerNaturality

end
