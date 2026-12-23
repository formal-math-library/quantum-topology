/-
Images and edges of diffeomorphisms read backwards.
-/
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FloerTheory.Naturality.System.InducedMaps

/-!
# Tautological edges backwards

The inverse of a based diffeomorphism carries an image of a vertex back to the vertex, and the
inverse of one isotopic to the identity is isotopic to the identity.  So a tautological edge has
an opposite one, whose map is the inverse of its map.

## Main results

* `FurtherTheory.Naturality.isImage_inv`: images backwards.
* `FurtherTheory.Naturality.isIsotopicToId_inv`: inverses of diffeomorphisms isotopic to the
  identity.
* `FurtherTheory.Naturality.exists_opposite_tautological`: the opposite edge and its map.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FloerTheory.NaturalitySystem

noncomputable section

namespace FurtherTheory.Naturality

variable {X X' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}

/-- The inverse diffeomorphism carries an image back. -/
theorem isImageDiagram_inv {d : BasedDiffeomorphism X X'} {D : AnalyticDiagram X.orientation}
    {D' : AnalyticDiagram X'.orientation} {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram d.toDiffeomorph D D' h) :
    IsImageDiagram d.inv.toDiffeomorph D' D h.symm := by
  obtain ⟨g, l, u, c, a, b, z⟩ := hh
  have hback : ∀ A : Set X.carrier, d.inv.toDiffeomorph '' (d.toDiffeomorph '' A) = A := fun A => by
    rw [image_image]
    simp only [d.inv_apply_apply, image_id']
  have key : ∀ {α : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {α' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface},
      (range fun i => d.toDiffeomorph '' range (D.inclusion ∘ α i)) =
          (range fun i => range (D'.inclusion ∘ α' i)) →
      (range fun i => d.inv.toDiffeomorph '' range (D'.inclusion ∘ α' i)) =
        range fun i => range (D.inclusion ∘ α i) := fun {α α'} e => by
    have e' := congrArg (fun T => (d.inv.toDiffeomorph '' ·) '' T) e
    simp only [← range_comp, Function.comp_def] at e'
    simpa only [← range_comp, Function.comp_def, d.inv_apply_apply] using e'.symm
  refine ⟨g.symm, l ▸ hback _, u ▸ hback _, funext fun q => ?_, key a, key b, ?_⟩
  · have e := congrFun c (h.symm q)
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at e
    show D.inclusion (h.symm q) = d.inv (D'.inclusion q)
    rw [e]
    exact (d.inv_apply_apply _).symm
  · rw [← z, h.symm_apply_apply]

/-- The inverse diffeomorphism carries an image of a vertex back to the vertex. -/
theorem isImage_inv {d : BasedDiffeomorphism X X'} {n : FloerVertex X f s}
    {n' : FloerVertex X' f s'} (h : n.IsImage d n') : n'.IsImage d.inv n := by
  obtain ⟨k, hI, h1, h2, hJ⟩ := h
  refine ⟨k.symm, isImageDiagram_inv hI, h2, h1, hJ.symm ?_⟩
  exact exists_diffeomorph_carries_of_mdifferentiable h1 h2 (by rw [hI.1])

/-- The inverse of a diffeomorphism isotopic to the identity is isotopic to the identity. -/
theorem isIsotopicToId_inv {φ : BasedDiffeomorphism X X} (hφ : φ.IsIsotopicToId) :
    φ.inv.IsIsotopicToId := by
  obtain ⟨i, hi, Ψ, hΨ, h0, h1⟩ := hφ
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  have hback : φ.AreIsotopic (BasedDiffeomorphism.id X) :=
    ⟨fun t => Ψ (1 - t), hΨ.comp ((ContDiff.contMDiff
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 - t)).comp contMDiff_fst |>.prodMk contMDiff_snd),
      fun x => by simpa using h1 x, fun x => by simpa using h0 x⟩
  have h := BasedDiffeomorphism.isIsotopicToId_comp_inv hback
  rwa [BasedDiffeomorphism.id_comp] at h

/-- **A tautological edge has an opposite one**, whose map is the inverse of its map. -/
theorem exists_opposite_tautological {φ : BasedDiffeomorphism X X} (hφ : φ.IsIsotopicToId)
    {n n' : FloerVertex X f s} (h : n.IsImage φ n')
    {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : (ElementaryMove.tautological n n' φ hφ h).IsMap m.toLinearMap) :
    (ElementaryMove.tautological n' n φ.inv (isIsotopicToId_inv hφ) (isImage_inv h)).IsMap
      m.symm.toLinearMap := by
  obtain ⟨e, he, -⟩ := exists_composite_of_isImage (isIsotopicToId_inv hφ) (isImage_inv h)
  suffices m.symm = e by rw [this]; exact he
  obtain ⟨hs, k, hk, hi⟩ := id hm
  obtain ⟨hs', k', hk', hi'⟩ := id he
  obtain ⟨a, ha⟩ := Naturality.exists_equiv_spinGenerators hs hk.1 hk.2.1
  obtain ⟨b, hb⟩ := Naturality.exists_equiv_spinGenerators hs' hk'.1 hk'.2.1
  have hkk : ∀ q, k' (k q) = q := fun q =>
    n.diagram.isDiagram.complexStructure.isEmbedding.injective <| by
      refine (congrFun hk'.1.2.2.2.1 (k q)).trans ?_
      show φ.inv (n'.diagram.inclusion (k q)) = _
      rw [show n'.diagram.inclusion (k q) = φ (n.diagram.inclusion q) from
        congrFun hk.1.2.2.2.1 q, φ.inv_apply_apply]
  have hba : ∀ x, b (a x) = x := fun x => by
    refine Subtype.ext (Subtype.ext (Carries.unique ((ha x).comp (hb (a x))) ?_))
    rw [show (k' ∘ k : n.diagram.Surface → n.diagram.Surface) = id from funext hkk]
    exact (carries_id_iff _ _).2 rfl
  have hc : InducesOnHomology
      (levelMap (pointCoefficient fun (x : n'.diagram.spinGenerators s)
        (y : n.diagram.spinGenerators s) => Carries k' x.1.1 y.1.1) f.levels ∘ₗ
      levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s)
        (y : n'.diagram.spinGenerators s) => Carries k x.1.1 y.1.1) f.levels)
      (e.toLinearMap ∘ₗ m.toLinearMap) := hi'.comp hi
  rw [levelMap_pointCoefficient_equiv a (fun x y => ⟨fun hy => Subtype.ext (Subtype.ext
      (Carries.unique hy (ha x))), fun hy => hy ▸ ha x⟩),
    levelMap_pointCoefficient_equiv b (fun x y => ⟨fun hy => Subtype.ext (Subtype.ext
      (Carries.unique hy (hb x))), fun hy => hy ▸ hb x⟩),
    ← Finsupp.lmapDomain_comp, Prod.map_comp_map, Function.comp_id,
    show (b ∘ a : n.diagram.spinGenerators s → n.diagram.spinGenerators s) = id from funext hba,
    Prod.map_id, Finsupp.lmapDomain_id] at hc
  have hem : e.toLinearMap ∘ₗ m.toLinearMap = LinearMap.id :=
    hc.unique InducesOnHomology.id
  refine LinearEquiv.ext fun y => ?_
  conv_rhs => rw [← m.apply_symm_apply y]
  exact (LinearMap.congr_fun hem (m.symm y)).symm

end FurtherTheory.Naturality

end
