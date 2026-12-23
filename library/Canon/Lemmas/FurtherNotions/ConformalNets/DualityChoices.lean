/-
Tensor products of defects are unique, and duality of nets is symmetric.
-/
import Canon.Lemmas.ConformalNet.Dual.Swap
import Canon.Lemmas.ConformalNet.Duality.Factors
import Canon.Lemmas.FurtherNotions.ConformalNets.DualityWitnesses

/-!
# Choices and factors in a duality of nets

Tensor products of defects are unique up to a unique isomorphism compatible with the
identifications. The factors of all tensor products can be exchanged, which exchanges the two nets
of a duality.

## Main results

* `FurtherNotions.ConformalNets.exists_iso_of_tensorProduct`: tensor products of defects are unique.
* `FurtherNotions.ConformalNets.isDuality_swap`: a duality read with the factors exchanged.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A A' B B' P Q T T' : Net}

/-- Exchanging the factors twice changes nothing. -/
theorem swap_swap (τ : Net.TensorProduct A B T) : τ.swap.swap = τ :=
  DualityWitnesses.tensorProduct_ext fun I => LinearMap.congr_fun (τ.hom_ext
    (IsOrientedHom.of_hom (M := T.alg I) (N := tensorAlg (A.alg I) (B.alg I)) (τ.swap.swap.iso I))
    (IsOrientedHom.of_hom (M := T.alg I) (N := tensorAlg (A.alg I) (B.alg I)) (τ.iso I))
    (fun _ _ h => (τ.swap.swap_iso_eq_leftFactor_iff.2
      (τ.swap_iso_eq_rightFactor_iff.2 h)).trans h.symm)
    fun _ _ h => (τ.swap.swap_iso_eq_rightFactor_iff.2
      (τ.swap_iso_eq_leftFactor_iff.2 h)).trans h.symm)

section Defects

variable {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q} {D : BicolouredNet A B}
  {E : BicolouredNet A' B'} {F F' : BicolouredNet P Q}

/-- **Tensor products of defects are unique up to a unique isomorphism** compatible with the
identifications. -/
theorem exists_iso_of_tensorProduct (t : BicolouredNet.TensorProduct τ σ D E F)
    (t' : BicolouredNet.TensorProduct τ σ D E F') :
    ∃ α : DefectIso F F', (∀ I z, t'.iso I (α.hom I z) = t.iso I z) ∧
      ∀ β : DefectIso F F', (∀ I z, t'.iso I (β.hom I z) = t.iso I z) →
        ∀ I, β.hom I = α.hom I := by
  have hex : ∀ I, ∃ φ : NormalStarAlgHom (F.alg I).alg (F'.alg I).alg,
      ∀ z, t'.iso I (φ z) = t.iso I z := fun I => by
    obtain ⟨ι, -, hι⟩ := (t'.iso I).exists_inverse (t'.bijective I)
    exact ⟨ι.comp (t.iso I), fun z => congrArg (fun f => f (t.iso I z)) hι⟩
  choose φ hφ using hex
  have hb : ∀ I, Function.Bijective (φ I).toStarAlgHom := fun I =>
    ⟨fun z w h => (t.bijective I).1 ((hφ I z).symm.trans ((congrArg (t'.iso I) h).trans (hφ I w))),
      fun w => by
        obtain ⟨z, hz⟩ := (t.bijective I).2 (t'.iso I w)
        exact ⟨z, (t'.bijective I).1 ((hφ I z).trans hz)⟩⟩
  have hφo := fun I => IsOrientedHom.of_hom (M := F.alg I) (N := F'.alg I) (φ I)
  refine ⟨⟨φ, hb, fun {I J} f => LinearMap.congr_fun (((hφo J).comp (F.map_oriented f)
      (r := f.IsPreserving)
        ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩).ext_of_tensor
      ((F'.map_oriented f).comp (hφo I) (r := f.IsPreserving)
        ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩) (t.iso I) (t.bijective I)
      (fun w x hw => (t'.bijective J).1 (((hφ J _).trans (t.map_left f w x hw)).trans
        (t'.map_left f _ x ((hφ I _).trans hw)).symm))
      fun w y hw => (t'.bijective J).1 (((hφ J _).trans (t.map_right f w y hw)).trans
        (t'.map_right f _ y ((hφ I _).trans hw)).symm)),
    fun {K I} g => LinearMap.congr_fun (τ.hom_ext ((hφo I).comp (F.white_oriented g)
      (r := g.IsPreserving) ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩)
      (F'.white_oriented g)
      (fun w x hw => (t'.bijective I).1 (((hφ I _).trans (t.white_left g w x hw)).trans
        (t'.white_left g w x hw).symm))
      fun w y hw => (t'.bijective I).1 (((hφ I _).trans (t.white_right g w y hw)).trans
        (t'.white_right g w y hw).symm)),
    fun {K I} g => LinearMap.congr_fun (σ.hom_ext ((hφo I).comp (F.black_oriented g)
      (r := g.IsPreserving) ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩)
      (F'.black_oriented g)
      (fun w x hw => (t'.bijective I).1 (((hφ I _).trans (t.black_left g w x hw)).trans
        (t'.black_left g w x hw).symm))
      fun w y hw => (t'.bijective I).1 (((hφ I _).trans (t.black_right g w y hw)).trans
        (t'.black_right g w y hw).symm))⟩, hφ, fun β hβ I => NormalStarAlgHom.ext fun z =>
          (t'.bijective I).1 ((hβ I z).trans (hφ I z).symm)⟩

end Defects

section Zigzag

variable {τ : Net.TensorProduct A B T} {τ' : Net.TensorProduct B A T'}
  {r : BicolouredNet T Net.trivial} {s : BicolouredNet Net.trivial T'}

/-- **A first zigzag is a second one with the factors exchanged.** -/
theorem satisfiesZigzag'_swap (h : Net.SatisfiesZigzag τ τ' r s) :
    Net.SatisfiesZigzag' τ.swap τ'.swap r s :=
  Net.SatisfiesZigzag.of_swap (by rwa [swap_swap, swap_swap])

/-- **A second zigzag is a first one with the factors exchanged.** -/
theorem satisfiesZigzag_swap (h : Net.SatisfiesZigzag' τ τ' r s) :
    Net.SatisfiesZigzag τ.swap τ'.swap r s := by
  obtain ⟨P, κ, ρ, π, π', X, Y, tX, tY, F, φ, H, hκ, hρ, hass, hF, hH⟩ := h
  refine ⟨P, κ.swap, ρ.swap, π'.swap, π.swap, X, Y, tX.swap, tY.swap, F, φ, H,
    fun I x => κ.swap_iso_eq_leftFactor_iff.2 (hκ I x),
    fun I x => ρ.swap_iso_eq_rightFactor_iff.2 (hρ I x), ?_, hF, hH⟩
  exact Net.TensorProduct.IsAssociated.of_swap (by rwa [swap_swap, swap_swap])

/-- **Duality is symmetric**: with the factors of all products exchanged, the same two defects make
`A` a dual of `B`. -/
theorem isDuality_swap (h : Net.IsDuality τ τ' r s) : Net.IsDuality τ.swap τ'.swap r s :=
  ⟨satisfiesZigzag_swap h.2.1, satisfiesZigzag'_swap h.1, h.2.2⟩

end Zigzag

end FurtherNotions.ConformalNets
