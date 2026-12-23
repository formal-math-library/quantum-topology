import Canon.Lemmas.FurtherTheory.StolzTeichner.Axis
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry
import Canon.Lemmas.FurtherTheory.StolzTeichner.SameDimension

/-!
# Morphisms to the core of a collar

## Main results

* `FurtherTheory.Collar.existsUnique_comp_eq`: the morphisms to the core of a collar are the
  morphisms to its surfaces with values in the core that pull the functions `z - z̄` back to zero.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory

open CSManifold

/-- The morphisms to the core of a collar are those with values in it that pull `z - z̄` back to
zero in one chart near each point. -/
theorem Collar.existsUnique_comp_eq {S T : CSManifold.{0}} (Y : Collar S) {f : Hom T Y.total}
    (hf : ∀ t, f t ∈ range Y.incl) (h0 : ∀ t, ∃ c ∈ Y.atlas, f t ∈ c.domain ∧
      f.pullback c.domain (c.coords.z - c.coords.zbar) = 0) : ∃! g, Y.incl.comp g = f := by
  refine Y.isEmbedding_incl.existsUnique_comp_eq hf fun W a ha => Hom.pullback_eq_zero
    fun t ht => ?_
  obtain ⟨c, hc, hy, h0⟩ := h0 t
  obtain ⟨W₁, hyW₁, hW₁⟩ := Y.exists_mem_core_iff hc (hf t) hy
  obtain ⟨U, hU, O, j, hj, hyU, hUW, hjE, hr, -, hu⟩ :=
    (Y.isOpenEmbedding c hc).exists_axis hy (W := W ⊓ W₁) ⟨ht, hyW₁⟩
  obtain ⟨k, hk⟩ := hu _ (f.comp (T.incl (Opens.comap f.toContinuousMap U))) (fun t => t.2)
    ((Hom.onOpen_eq_zero_iff _ _).2 ((congrArg (((T.incl _).pullback _).toAlgHom) h0).trans
      (map_zero ((T.incl _).pullback _).toAlgHom)))
  refine ⟨_, _, j, k, hyU, hk, ?_⟩
  have h0' : Y.toEuclideanFamily.IsAxial Y.incl := fun c hc => by
    rw [map_sub, Y.z_eq_zbar c hc, sub_self]
  let Q := Opens.comap Y.incl.toContinuousMap U
  have hQ : (Y.incl.comp (Y.core.incl Q)).IsEmbedding :=
    Y.isEmbedding_incl.comp (isIsoOnto_incl Y.core Q).isEmbedding
  obtain ⟨l, hl⟩ := hu _ (Y.incl.comp (Y.core.incl Q)) (fun y => y.2)
    ((Hom.onOpen_eq_zero_iff _ _).2 (h0'.comp _ c hc))
  have hlE : l.IsEmbedding := .of_comp (hl ▸ hQ)
  refine hlE.injective_pullback Y.evenDim_core Y.oddDim_core (fun x _ => ?_) ?_
  · obtain ⟨hxU, hx⟩ := hr.subset (mem_range_self x)
    obtain ⟨y, hy⟩ := (hW₁ _ (hUW hxU).2).2 hx
    let y' : (Y.core.sub Q).space := ⟨y, (hy ▸ hxU : Y.incl y ∈ U)⟩
    exact ⟨y', hjE.isEmbedding.injective
      ((congrArg (fun h : Hom (Y.core.sub Q) Y.total => h y') hl).trans hy)⟩
  · have h : (j.comp l).pullback W a = 0 := by
      rw [Hom.pullback_congr hl]
      exact (congrArg _ ((congrArg ((Y.core.incl Q).pullback _) ha).trans (map_zero _))).trans
        (map_zero _)
    exact h.trans (map_zero _).symm

end FurtherTheory

end
