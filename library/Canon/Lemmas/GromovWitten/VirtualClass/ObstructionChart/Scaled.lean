/-
Multiples of the section of an obstruction theory.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Unweighted
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Basic

/-!
# Multiples of the section of a chart

A chart of an obstruction theory describes objects as the zeros of a section of a bundle.  Every
complex multiple of the section, except by zero, has the same zeros, and the chart with this section
has the same virtual class.

## Main definitions

* `GromovWitten.ObstructionChart.scaled`: the chart with a multiple of the section.

## Main results

* `GromovWitten.Orbibundle.LinearAction.borelScale_thomCochain_sub_mem`: the Thom class does not
  change when vectors are multiplied by a number.
* `GromovWitten.ObstructionChart.hasClass_scaled_iff`: the virtual class of the chart.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {B : Type} [TopologicalSpace B] {D : ℕ} {chart : B → OrbifoldChart D B}

namespace Orbibundle

variable {v : ℕ} {w : Fin v → ℕ} {E : Orbibundle chart w}

/-- A non-zero multiple of a vector is zero only if the vector is. -/
theorem unweighted_scale_mem_range_zero_iff {c : ℂ} (hc : c ≠ 0) {x : E.Total} :
    E.unweighted.scale c x ∈ range E.zero ↔ x ∈ range E.zero := by
  have h (t : ℂ) {y : E.Total} : y ∈ range E.zero → E.unweighted.scale t y ∈ range E.zero := by
    rintro ⟨b, rfl⟩
    exact ⟨b, (E.unweighted.scale_zero t b).symm⟩
  refine ⟨fun hx => mem_of_eq_of_mem ?_ (h c⁻¹ hx), h c⟩
  exact (E.unweighted.one_scale x).symm.trans ((congrArg (E.unweighted.scale · x)
    (inv_mul_cancel₀ hc)).symm.trans (E.unweighted.mul_scale ..))

namespace LinearAction

variable (ρ : LinearAction E)

/-- The multiplication of vectors by a number, on the homotopy quotient. -/
def borelScale (c : ℂ) : C(HomotopyQuotient Unit ρ.Space, HomotopyQuotient Unit ρ.Space) :=
  homotopyQuotientMap (P := ρ.Space) (P' := ρ.Space) id
    ⟨E.unweighted.scale c, E.unweighted.continuous_scale.comp (.prodMk_right c)⟩
    fun t x => (ρ.act_unweighted_scale (t ()) c x).symm

/-- A multiple of a vector is not zero. -/
theorem mapsTo_borelScale {c : ℂ} (hc : c ≠ 0) :
    MapsTo (ρ.borelScale c) (range ρ.borelZero)ᶜ (range ρ.borelZero)ᶜ := by
  intro z hz h
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  exact hz ((ρ.toHomotopyQuotient_mem_range p).2 ((unweighted_scale_mem_range_zero_iff hc).1
    ((ρ.toHomotopyQuotient_mem_range (E.unweighted.scale c p.1, p.2)).1 h)))

/-- **The Thom class does not change when vectors are multiplied by a number.** -/
theorem borelScale_thomCochain_sub_mem [CompactSpace B] [Nonempty B] {c : ℂ} (hc : c ≠ 0) :
    singularCochainMap ℂ ℂ (2 * v) (ρ.borelScale c) ρ.thomCochain - ρ.thomCochain ∈
      relativeCoboundaries ℂ (HomotopyQuotient Unit ρ.Space) ℂ (range ρ.borelZero)ᶜ (2 * v) := by
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval)
      (toHomotopyQuotient (ι := Unit) (P := ρ.Space))) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_toOrbitSpace _)
  let γ (t : unitInterval) : ℂ := Complex.exp ((t : ℝ) * Complex.log c)
  let H : C(unitInterval × HomotopyQuotient Unit ρ.Space, HomotopyQuotient Unit ρ.Space) :=
    ⟨fun p => ρ.borelScale (γ p.1) p.2, hq.isQuotientMap.continuous_iff.2
      (toHomotopyQuotient.continuous.comp ((E.unweighted.continuous_scale.comp
        (f := fun p : unitInterval × ρ.Space × (Unit → NonzeroSeq) => (γ p.1, p.2.1))
          (by fun_prop)).prodMk (by fun_prop)))⟩
  have h := relativeCohomology.map_eq_of_homotopy ℂ ℂ (2 * v) (mapsTo_id _)
    (ρ.mapsTo_borelScale hc) (f := .id _) H (fun z => ?_) (fun z => ?_)
      fun t _ hz => ρ.mapsTo_borelScale (Complex.exp_ne_zero _) hz
  · have h1 := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨_, ρ.thomCochain_mem⟩)
    exact (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap ℂ ℂ (2 * v) (ρ.borelScale c)
      (ρ.mapsTo_borelScale hc) ⟨_, ρ.thomCochain_mem⟩) ⟨_, ρ.thomCochain_mem⟩).1
        ((relativeCohomology.map_mk ..).symm.trans (h1.symm.trans
          (LinearMap.congr_fun (relativeCohomology.map_id ..) _)))
  · obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    refine congrArg (fun y => toHomotopyQuotient (ι := Unit) (P := ρ.Space) (y, p.2)) ?_
    exact (congrArg (E.unweighted.scale · p.1) (by simp [γ])).trans (E.unweighted.one_scale p.1)
  · refine congrArg (ρ.borelScale · z) ?_
    simp [γ, Complex.exp_log hc]

end LinearAction

end Orbibundle

namespace ObstructionChart

variable {M : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] {aut : M → ℕ} {i : C(B, M)}
  (K : ObstructionChart aut chart i)

/-- The chart whose section is a multiple of that of `K`. -/
def scaled {c : ℂ} (hc : c ≠ 0) : ObstructionChart aut chart i where
  __ := K
  toFun := ⟨fun x => K.obstructions.unweighted.scale c (K.toFun x),
    K.obstructions.unweighted.continuous_scale.comp (.prodMk continuous_const K.toFun.continuous)⟩
  proj_toFun x := (K.obstructions.unweighted.proj_scale c (K.toFun x)).trans (K.proj_toFun x)
  toFun_act t x := (congrArg _ (K.toFun_act t x)).trans
    (K.obstructionAction.act_unweighted_scale t c _).symm
  exists_isOpen := by
    obtain ⟨U, hU, h⟩ := K.exists_isOpen
    exact ⟨U, hU, fun x => (h x).trans
      (and_congr_right' (Orbibundle.unweighted_scale_mem_range_zero_iff hc).symm)⟩

variable [CompactSpace B] [T2Space B] [Nonempty B] {weight : B → ℕ}

/-- **A multiple of the section has the same virtual class.** -/
theorem hasClass_scaled_iff {c : ℂ} (hc : c ≠ 0) (hB : IsOrbifoldAtlas weight chart)
    {φ : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]} :
    (K.scaled hc).HasClass hB φ ↔ K.HasClass hB φ := by
  have hN : (K.scaled hc).nonzeros = K.nonzeros := by
    refine Set.ext fun z => not_congr ?_
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    exact (K.obstructionAction.toHomotopyQuotient_mem_range (_, p.2)).trans
      ((Orbibundle.unweighted_scale_mem_range_zero_iff hc).trans
        (K.obstructionAction.toHomotopyQuotient_mem_range (_, p.2)).symm)
  let β : C(HomotopyQuotient Unit K.action.Space,
    HomotopyQuotient Unit K.obstructionAction.Space) := (K.scaled hc).borelMap
  have hβ : (K.obstructionAction.borelScale c).comp K.borelMap = β :=
    homotopyQuotient_ext fun _ => rfl
  have hτ := singularCochainMap_mem_relativeCoboundaries (mapsTo_preimage K.borelMap _)
    (K.obstructionAction.borelScale_thomCochain_sub_mem hc)
  rw [map_sub, ← LinearMap.comp_apply, ← singularCochainMap_comp, hβ] at hτ
  have hw := map_mem_relativeCocycles (mapsTo_preimage K.borelMap _)
    K.obstructionAction.thomCochain_mem
  have hw' := map_mem_relativeCocycles (mapsTo_preimage β _) K.obstructionAction.thomCochain_mem
  constructor
  · intro h k l x w b U S h1 h2 h3 h4 h5 h6 h7 h8 hcup
    refine h x w b U S h1 h2 h3 h4 h5 ((congrArg (fun N => (S ∪ N)ᶜ) hN).trans h6) h7 h8 ?_
    exact (congrArg (fun N => IsCup S N w _ _) hN).mpr (hcup.congr
      (by rw [sub_self]; exact Submodule.zero_mem _) (sub_mem_comm_iff.1 hτ) h7 hw rfl)
  · intro h k l x w b U S h1 h2 h3 h4 h5 h6 h7 h8 hcup
    refine h x w b U S h1 h2 h3 h4 h5 ((congrArg (fun N => (S ∪ N)ᶜ) hN).symm.trans h6) h7 h8 ?_
    exact ((congrArg (fun N => IsCup S N w _ _) hN).mp hcup).congr
      (by rw [sub_self]; exact Submodule.zero_mem _) hτ h7 (hN ▸ hw') rfl

end ObstructionChart

end GromovWitten
