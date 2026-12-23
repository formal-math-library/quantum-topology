/-
Relative classes modulo a prime of a four-dimensional filling without classes of degree two.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleOverEuclidean
import Canon.Lemmas.RelativeCohomology.GluedSpace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.EndsBoundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Square
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.Forget
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.ModPrimeDuality
import Mathlib

/-!
# The ends of a bordism without classes modulo a prime

A class of a filling relative to its boundary extends by zero to the double.  If the filling has no
classes of degree two modulo a prime, the extension is orthogonal to all classes of degree two, so
it vanishes by duality modulo the prime, and with it the relative class.  So the ends of a
four-dimensional bordism without classes of degree one and two modulo a prime have none of degree
one.

## Main results

* `FurtherProofs.InvolutiveCobordism.subsingleton_relativeCohomology_two`
* `FurtherProofs.InvolutiveCobordism.subsingleton_singularCohomologyB_outEnd`
-/

open scoped Manifold ContDiff
open Set Function AlgebraicTopology
open FurtherProofs.DInvariant.AlgebraicTopology FurtherProofs.DInvariant.FloerAnalysis
open FurtherProofs.DInvariant

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

/-- A class is zero when its space retracts onto the subspace which it is relative to and its
image is zero. -/
private theorem eq_zero_of_forget_eq_zero_of_retraction (R : Type) [CommRing R] {D U : Type}
    [TopologicalSpace D] [TopologicalSpace U] {n : ℕ} (f : C(U, D)) (r : C(D, U))
    (hr : ∀ u, r (f u) = u) (e : relativeCohomology R D R (range f) (n + 1))
    (he : relativeCohomology.forget R D R (range f) (n + 1) e = 0) : e = 0 := by
  have hid : MapsTo (ContinuousMap.id D) (∅ : Set D) (range f) := mapsTo_empty _ _
  obtain ⟨b, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R R n hid e
    ((relativeCohomology.forget_empty_bijective R R rfl _).1
      (by rw [relativeCohomology.forget_map_id, he, map_zero]))
  let s : C(U, ↥(range f)) := ⟨fun u => ⟨f u, mem_range_self u⟩, f.continuous.subtype_mk _⟩
  have hι : MapsTo ((ContinuousMap.id D).restrict (range f))
    (Subtype.val ⁻¹' (∅ : Set D) : Set ↥(range f)) (∅ : Set D) := fun _ hy => hy
  suffices h : relativeCohomology.map R R n ((ContinuousMap.id D).restrict (range f)) hι
      (relativeCohomology.map R R n r (mapsTo_empty _ (∅ : Set U))
        (relativeCohomology.map R R n s (mapsTo_empty _ _) b)) = b by
    rw [← h]
    exact relativeCohomology.connecting_map_restrict R R n hι _
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  show singularCochainMap R R n _ (singularCochainMap R R n r (singularCochainMap R R n s β.1)) = _
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
    ← singularCochainMap_comp, show s.comp (r.comp ((ContinuousMap.id D).restrict (range f))) =
      ContinuousMap.id ↥(range f) by
        ext ⟨_, u, rfl⟩
        exact congrArg f (hr u), singularCochainMap_id, LinearMap.id_apply]

variable {ℓ : ℕ} [Fact ℓ.Prime] {L : BordismB.ClosedOrientedManifold 3}

/-- A filling without classes of degree two modulo a prime has no relative ones. -/
theorem subsingleton_relativeCohomology_two
    (Z : BordismB (BordismB.ClosedOrientedManifold.empty 3) L)
    [hZ : Subsingleton (singularCohomologyB (ZMod ℓ) Z.carrier (ZMod ℓ) 2)] :
    Subsingleton (relativeCohomology (ZMod ℓ) Z.carrier (ZMod ℓ)
      ((𝓡∂ 4).boundary Z.carrier) 2) := by
  refine subsingleton_of_forall_eq 0 fun a => ?_
  let D := BordismB.glue Z Z.reverse
  have hG : BordismB.IsGluing Z Z.reverse D _ _ := BordismB.isGluing_glue Z Z.reverse
  let f₁ : C(Z.carrier, D.carrier) := ⟨_, hG.continuous_left⟩
  let f₂ : C(Z.carrier, D.carrier) := ⟨BordismB.glueInr Z Z.reverse, hG.continuous_right⟩
  have hb : (𝓡∂ 4).boundary Z.carrier = range Z.outEnd := by
    rw [boundary_eq_range_ends, range_eq_empty Z.inEnd, empty_union]
  let e₀ := (Manifold.halfLineHomeomorph.prodCongr (Homeomorph.refl L.carrier))
  have hm : MapsTo f₁ ((𝓡∂ 4).boundary Z.carrier) (range f₂) := by
    rw [hb]
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (DFunLike.congr_fun hG.comp_outEnd_eq_comp_inEnd y).symm⟩
  have hexc : ∀ {S : Set Z.carrier}, S = range Z.outEnd → ∀ h : MapsTo f₁ S (range f₂),
      Surjective (relativeCohomology.map (ZMod ℓ) (ZMod ℓ) 2 f₁ h) := by
    rintro S rfl h
    exact (GluedSpace.bijective_relativeCohomology_inl (R := ZMod ℓ) (K := ZMod ℓ)
      (a := Z.outEnd) (b := Z.reverse.inEnd) Z.isClosedEmbedding_outCollar_zero
      Z.reverse.isClosedEmbedding_inCollar_zero
      (c₁ := ⟨_, Z.continuous_outCollar.comp e₀.continuous⟩)
      (c₂ := ⟨_, Z.reverse.continuous_inCollar.comp e₀.continuous⟩)
      (Z.isOpenEmbedding_outCollar.comp e₀.isOpenEmbedding)
      (Z.reverse.isOpenEmbedding_inCollar.comp e₀.isOpenEmbedding) (fun _ => rfl) (fun _ => rfl)
      2 h).2
  obtain ⟨e, rfl⟩ := hexc hb hm a
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  suffices h0 : φ.1 ∈ singularCoboundariesB (ZMod ℓ) D.carrier (ZMod ℓ) 2 by
    rw [eq_zero_of_forget_eq_zero_of_retraction (ZMod ℓ) f₂
      ⟨GluedSpace.desc (id : Z.carrier → Z.carrier) (id : Z.reverse.carrier → Z.carrier)
        (fun _ => rfl), GluedSpace.continuous_desc _ continuous_id continuous_id⟩
      (fun _ => rfl) (Submodule.Quotient.mk φ) (singularCohomologyB.mk_eq_zero_iff.2 h0), map_zero]
  obtain ⟨w₁, w₂, hw₁, -, hz⟩ := exists_isFundamentalCycle_pieces hG
  have hbD : (𝓡∂ 4).boundary D.carrier = ∅ := by
    rw [boundary_eq_range_ends, range_eq_empty D.inEnd, range_eq_empty D.outEnd, empty_union]
  have : BoundarylessManifold (𝓡∂ 4) D.carrier := ⟨fun x =>
    ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hbD.le h⟩
  have : IsManifold (𝓡∂ 4) 1 D.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space (Manifold.OverEuclidean 4 D.carrier) := inferInstanceAs (T2Space D.carrier)
  have : CompactSpace (Manifold.OverEuclidean 4 D.carrier) :=
    inferInstanceAs (CompactSpace D.carrier)
  suffices h : ∀ ψ ∈ singularCocyclesB (ZMod ℓ) D.carrier (ZMod ℓ) 2, Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod ℓ) (ZMod ℓ)) 2 2 φ.1 ψ)
        (singularChainPush (2 + 2) f₁ w₁ + singularChainPush (2 + 2) f₂ w₂) = 0 from
    mem_singularCoboundariesB_of_forall_cup_eq_zero
      ((Manifold.OverEuclidean.isFundamentalCycle_iff (m := 4) D.orientation _).2 hz) (p := 1)
      (q := 0) rfl φ.2.2 h
  intro ψ hψ
  have h₂ : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod ℓ) (ZMod ℓ)) 2 2 φ.1 ψ)
      (singularChainPush (2 + 2) f₂ w₂) = 0 :=
    linearCombination_eq_zero_of_mem_relativeCochains
      (cochainCup_mem_relativeCochains_left _ 2 φ.2.1 ψ)
      (singularChainPush_mem_singularChainsIn_of_forall (2 + 2) f₂ mem_range_self w₂)
  have h₁ : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul (ZMod ℓ) (ZMod ℓ)) 2 2 φ.1 ψ)
      (singularChainPush (2 + 2) f₁ w₁) = 0 := by
    rw [← linearCombination_singularCochainMap_eq (R := ZMod ℓ), singularCochainMap_cochainCup]
    have hψ₁ : singularCochainMap (ZMod ℓ) (ZMod ℓ) 2 f₁ ψ ∈
        singularCocyclesB (ZMod ℓ) Z.carrier (ZMod ℓ) 2 := mem_singularCocycles_iff.2 (by
      rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 hψ, map_zero])
    obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
      (Subsingleton.elim (α := singularCohomologyB (ZMod ℓ) Z.carrier (ZMod ℓ) 2)
        (Submodule.Quotient.mk ⟨_, hψ₁⟩) 0))
    obtain ⟨θ, hθ, e⟩ := exists_coboundaryTo_eq_cochainCup_right
      (LinearMap.mul (ZMod ℓ) (ZMod ℓ)) (T := (∅ : Set Z.carrier))
      (relativeCocycleMap (ZMod ℓ) (ZMod ℓ) 2 f₁ hm φ).2
      (ψ := singularCochainMap (ZMod ℓ) (ZMod ℓ) 2 f₁ ψ) (q := 2) ⟨η,
        mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, hη⟩
    refine (congrArg (fun f => Finsupp.linearCombination ℤ f w₁) e).symm.trans ?_
    change Finsupp.linearCombination ℤ
      (singularCoboundaryTo (ZMod ℓ) Z.carrier (ZMod ℓ) (2 + 2) θ) w₁ = 0
    rw [linearCombination_singularCoboundaryTo]
    exact linearCombination_eq_zero_of_mem_relativeCochains hθ.1 hw₁.2.1
  rw [map_add, h₁, h₂, add_zero]

/-- The outgoing end of a four-dimensional bordism without classes of degree one and two modulo a
prime has no classes of degree one. -/
theorem subsingleton_singularCohomologyB_outEnd {A B : BordismB.ClosedOrientedManifold 3}
    (W : BordismB A B) [Nonempty B.carrier]
    [Subsingleton (singularCohomologyB (ZMod ℓ) W.carrier (ZMod ℓ) 1)]
    [Subsingleton (singularCohomologyB (ZMod ℓ) W.carrier (ZMod ℓ) 2)] :
    Subsingleton (singularCohomologyB (ZMod ℓ) B.carrier (ZMod ℓ) 1) := by
  have hb := W.isBoundary_sumElim_ends
  obtain ⟨c, hc, hci, hc0, hrev⟩ := hb.exists_collar_reverses W.contMDiff_sumElim_ends
  let Z := Manifold.bordismOfCollar hc hci hc0 hb.2.2.1 hrev
  have : Subsingleton (singularCohomologyB (ZMod ℓ) Z.carrier (ZMod ℓ) 2) :=
    ‹Subsingleton (singularCohomologyB (ZMod ℓ) W.carrier (ZMod ℓ) 2)›
  have h := subsingleton_relativeCohomology_two (ℓ := ℓ) Z
  have := relativeCohomology.subsingleton_of_forget_injective (ZMod ℓ) (ZMod ℓ) (n := 1)
    (X := W.carrier) (S := (𝓡∂ 4).boundary W.carrier) fun x y _ => h.elim x y
  have : Subsingleton (singularCohomologyB (ZMod ℓ) (A.carrier ⊕ B.carrier) (ZMod ℓ) 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv (ZMod ℓ) (ZMod ℓ) 1
      W.boundaryHomeomorph.symm.toHomotopyEquiv).toEquiv.subsingleton
  obtain ⟨b⟩ := ‹Nonempty B.carrier›
  let r : C(A.carrier ⊕ B.carrier, B.carrier) :=
    ⟨Sum.elim (fun _ => b) id, continuous_const.sumElim continuous_id⟩
  refine subsingleton_of_forall_eq 0 fun u => ?_
  rw [← LinearMap.id_apply (R := ZMod ℓ) u, ← singularCohomologyB.map_id,
    show ContinuousMap.id B.carrier = r.comp ⟨Sum.inr, continuous_inr⟩ from rfl,
    singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map (ZMod ℓ) (ZMod ℓ) 1 r u) 0, map_zero]

end FurtherProofs.InvolutiveCobordism

end
