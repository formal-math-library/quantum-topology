/-
The Hecke algebra onto the endomorphisms of upward points in a skein category.
-/
import Canon.Lemmas.Homfly.SkeinCategory.HeckeEnd
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor

/-!
# The endomorphisms of upward points are images of the Hecke algebra

* `Homfly.SkeinCategory.crossing_point`: the crossing relation for the braiding of an upward
  point with itself.
* `Homfly.SkeinCategory.heckeEnd_surjective`: the Hecke algebra maps onto the endomorphisms of
  `n` upward points.
-/

open CategoryTheory MonoidalCategory BraidRep TangleB

universe w

noncomputable section

namespace Homfly.SkeinCategory

variable {k : Type w} [Field k] (x v : kˣ) (z δ : k)

/-- The crossing relation for the braiding of an upward point with itself. -/
theorem crossing_point :
    (↑x⁻¹ : k) • (β_ (obj x v z δ [false]) (obj x v z δ [false])).hom -
      (x : k) • (β_ (obj x v z δ [false]) (obj x v z δ [false])).inv =
        z • 𝟙 (obj x v z δ [false] ⊗ obj x v z δ [false]) :=
  map_crossing x v z δ

/-- **The Hecke algebra maps onto the endomorphisms of upward points.** -/
theorem heckeEnd_surjective (n : ℕ) :
    Function.Surjective
      (heckeEnd x z (obj x v z δ [false]) (crossing_point x v z δ) n) := by
  set F := tangleFunctor x v z δ
  suffices h : ∀ f : tensorPow (F.obj (FT.of [false])) n ⟶ tensorPow (F.obj (FT.of [false])) n,
      f ∈ Submodule.span k (Set.range fun b => (rep (F.obj (FT.of [false])) n b).hom) by
    intro f
    have h' : Submodule.span k
        (Set.range fun b => End.of (rep (obj x v z δ [false]) n b).hom) ≤
          (heckeEnd x z (obj x v z δ [false]) (crossing_point x v z δ) n).toLinearMap.range := by
      rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact ⟨crossingHom x z n b, heckeEnd_crossingHom x z _ (crossing_point x v z δ) n b⟩
    exact h' (h f)
  intro f
  let e := tensorPowIso F (FT.of [false]) n
  have hspan : e.inv ≫ f ≫ e.hom ∈
      Submodule.span k (Set.range fun b => F.map (rep (FT.of [false]) n b).hom) := by
    refine (Submodule.span_le.2 ?_) (mem_span_map x v z δ (e.inv ≫ f ≫ e.hom))
    rintro _ ⟨T, rfl⟩
    exact Homfly.map_mem_span_braid F (map_crossing x v z δ) (map_kink x v z δ)
      (map_circle x v z δ) n T
  let L : (F.obj (tensorPow (FT.of [false]) n) ⟶ F.obj (tensorPow (FT.of [false]) n)) →ₗ[k]
      (tensorPow (F.obj (FT.of [false])) n ⟶ tensorPow (F.obj (FT.of [false])) n) :=
    (Linear.rightComp k _ e.inv).comp (Linear.leftComp k _ e.hom)
  have h3 := Submodule.apply_mem_span_image_of_mem_span L hspan
  rw [← Set.range_comp] at h3
  convert h3 using 3
  · funext b
    rw [Function.comp_apply, ← mapAutTensorPow_rep F, mapAutTensorPow_hom]
    simp [L, e]
  · simp [L, e]

end Homfly.SkeinCategory

end
