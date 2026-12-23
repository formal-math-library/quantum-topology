/-
The empty word of the skein category has only scalar endomorphisms.
-/
import Canon.Lemmas.Homfly.BraidQuot
import Canon.Lemmas.Homfly.SkeinCategory.HeckeSurjective

/-!
# Endomorphisms of the empty word

The Hecke algebra on no strands maps onto the endomorphisms of the unit object of the skein
category, so these are the scalars (`Homfly.SkeinCategory.exists_smul_id_unit`).
-/

open CategoryTheory MonoidalCategory BraidRep TangleB

noncomputable section

universe w

namespace Homfly.SkeinCategory

variable {k : Type w} [Field k] (x v : kˣ) (z δ : k)

/-- **Every endomorphism of the empty word is a scalar.** -/
theorem exists_smul_id_unit
    (a : 𝟙_ (SkeinCategory k x v z δ) ⟶ 𝟙_ (SkeinCategory k x v z δ)) :
    ∃ c : k, a = c • 𝟙 _ := by
  let a' : (tangleFunctor x v z δ).obj (tensorPow (FT.of [false]) 0) ⟶
      (tangleFunctor x v z δ).obj (tensorPow (FT.of [false]) 0) := a
  have hspan : a' ∈ Submodule.span k
      (Set.range fun b => (tangleFunctor x v z δ).map (rep (FT.of [false]) 0 b).hom) := by
    refine (Submodule.span_le.2 ?_) (mem_span_map x v z δ a')
    rintro _ ⟨T, rfl⟩
    exact Homfly.map_mem_span_braid (tangleFunctor x v z δ) (map_crossing x v z δ)
      (map_kink x v z δ) (map_circle x v z δ) 0 T
  have hone : ∀ b : Braid.BraidGroup 0, b = 1 := fun b =>
    DFunLike.congr_fun (Braid.BraidGroup.monoidHom_ext (φ := MonoidHom.id _) (ψ := 1)
      (fun i => i.elim0)) b
  have hs : Submodule.span k
      (Set.range fun b => (tangleFunctor x v z δ).map (rep (FT.of [false]) 0 b).hom) ≤
        Submodule.span k {𝟙 ((tangleFunctor x v z δ).obj (tensorPow (FT.of [false]) 0))} := by
    refine Submodule.span_mono ?_
    rintro _ ⟨b, rfl⟩
    obtain rfl := hone b
    rw [Set.mem_singleton_iff]
    exact (congrArg (tangleFunctor x v z δ).map
      (congrArg Iso.hom (map_one (rep (FT.of [false]) 0)))).trans
          (CategoryTheory.Functor.map_id _ _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hs hspan)
  exact ⟨c, hc.symm⟩

end Homfly.SkeinCategory

end
