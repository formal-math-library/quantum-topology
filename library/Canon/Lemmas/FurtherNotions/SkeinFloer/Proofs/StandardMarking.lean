/-
Markings of Heegaard splittings in which half of the generators die in the first handlebody.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.SphereMarking.Generators
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.SurfaceGenerates
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Walker.Proofs.Marking.Standard

/-!
# Standard markings of Heegaard splittings

At every point of its surface a Heegaard splitting has a marking in which the generators `aᵢ` die in
the first handlebody and the generators `bᵢ` are themselves a free basis of its group.  An
automorphism of the group of the surface takes them to elements which do the same in the second
handlebody.

## Main results

* `FurtherNotions.exists_mulEquiv_presentedGroup`: standard generators identify the presented group of
  the surface with the group they generate.
* `FurtherNotions.exists_handlebody_generators`: generators adapted to one handlebody.
* `FurtherNotions.exists_standard_marking`: the marking.
-/

open Set FundamentalGroup FarTopology.SkeinFloer
open Canon.CharacterVariety (IsStandardSurfaceGenerators)
open scoped commutatorElement

namespace FurtherNotions

variable {g : ℕ}

/-- Standard generators identify the presented group of the surface with the group they
generate. -/
theorem exists_mulEquiv_presentedGroup {π : Type*} [Group π] {a b : Fin g → π}
    (h : IsStandardSurfaceGenerators a b) :
    ∃ σ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃* π,
      (∀ i, σ (.of (.inl i)) = a i) ∧ ∀ i, σ (.of (.inr i)) = b i := by
  let em : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
    { toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
      invFun := fun z => if z.2 = 0 then Sum.inl z.1 else Sum.inr z.1
      left_inv := by rintro (i | i) <;> simp
      right_inv := fun z => by
        obtain ⟨i, b⟩ := z
        fin_cases b <;> simp }
  have hrel : FreeGroup.freeGroupCongr em (Surface.surfaceRelator g) =
      Canon.SurfaceWord.orientableWord g := by
    rw [Surface.surfaceRelator, Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
    refine congrArg (fun l => (List.ofFn l).prod) (funext fun i => ?_)
    simp [em, commutatorElement_def]
  exact ⟨((PresentedGroup.equivPresentedGroup _ em).trans
    (QuotientGroup.quotientMulEquivOfEq (by rw [Set.image_singleton, hrel, h.ker_eq]))).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ h.surjective),
    fun i => FreeGroup.lift_apply_of, fun i => FreeGroup.lift_apply_of⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U V S : Set Y}

/-- At every point of the surface `S` of a Heegaard splitting the group of `S` has standard
generators of which the first ones die in the handlebody `V`, while the second ones are a free basis
of its group. -/
theorem exists_handlebody_generators (h : Manifold3.IsHeegaardSplitting g U V) (hS : S = U ∩ V)
    (hV : S ⊆ V) (x : S) :
    ∃ σ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
        FundamentalGroup S x,
      (∀ i, inclusionMap hV x (σ (.of (.inl i))) = 1) ∧
      Function.Bijective (FreeGroup.lift fun i => inclusionMap hV x (σ (.of (.inr i)))) := by
  subst hS
  obtain ⟨z, a, b, e, hab, he⟩ := ComparisonTheorems.Walker.exists_standardGenerators h
  obtain ⟨σ, hσa, hσb⟩ := exists_mulEquiv_presentedGroup
    (ConjectureProofs.Semiclassical.isStandardSurfaceGenerators_exchange hab)
  have := isPathConnected_iff_pathConnectedSpace.1 (Splitting.isPathConnected_surface h)
  let γ := PathConnectedSpace.somePath z x
  let δ : Path (⟨z, z.2.2⟩ : V) ⟨x, x.2.2⟩ := γ.map (continuous_inclusion hV)
  have hm : ∀ u, inclusionMap hV x (fundamentalGroupMulEquivOfPath γ u) =
      fundamentalGroupMulEquivOfPath δ (inclusionMap hV z u) :=
    map_fundamentalGroupMulEquivOfPath _ γ
  refine ⟨σ.trans (fundamentalGroupMulEquivOfPath γ), fun i => (hm _).trans
    ((congrArg _ ((congrArg _ (hσa i)).trans (he _).2)).trans (map_one _)), ?_⟩
  convert (((FreeGroup.freeGroupCongr Fin.revPerm).trans e).trans
    (fundamentalGroupMulEquivOfPath δ)).bijective using 1
  exact congrArg DFunLike.coe (a₂ := MulEquiv.toMonoidHom _) (FreeGroup.ext_hom _ _ fun j =>
    FreeGroup.lift_apply_of.trans ((hm _).trans
      (congrArg _ ((congrArg _ (hσb j)).trans (he _).1))))

/-- **Standard markings exist.**  At every point of its surface a Heegaard splitting has a marking
of which the first generators die in the first handlebody, while the second ones are a free basis of
its group.  An automorphism of the group of the surface takes them to elements of which the first
ones die in the second handlebody, while the others are the second words. -/
theorem exists_standard_marking (h : Manifold3.IsHeegaardSplitting g U V) (x : ↥(U ∩ V)) :
    ∃ (μ : SplittingMarking g U V)
      (φ : MulAut (PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))))),
      μ.base = x ∧
      (∀ i, inclusionMap inter_subset_left μ.base (μ.surfaceGroup (.of (.inl i))) = 1) ∧
      (∀ i, μ.fstWord i = .of (.inr i)) ∧
      (∀ i, inclusionMap inter_subset_right μ.base (μ.surfaceGroup (φ (.of (.inl i)))) = 1) ∧
      ∀ i, surfaceClass g (μ.sndWord i) = φ (.of (.inr i)) := by
  obtain ⟨σ, ha, hb⟩ := exists_handlebody_generators h.symm (inter_comm _ _) inter_subset_left x
  obtain ⟨τ, ha', hb'⟩ := exists_handlebody_generators h rfl inter_subset_right x
  choose w hw using fun i => PresentedGroup.mk_surjective _ ((τ.trans σ.symm) (.of (.inr i)))
  have hτ : ∀ u, σ ((τ.trans σ.symm) u) = τ u := fun u => σ.apply_symm_apply _
  exact ⟨⟨x, σ, fun i => .of (.inr i), w, hb, by simpa only [surfaceClass, hw, hτ] using hb'⟩,
    τ.trans σ.symm, rfl, ha, fun i => rfl, fun i => (congrArg _ (hτ _)).trans (ha' i), hw⟩

end FurtherNotions
