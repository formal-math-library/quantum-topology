/-
The lasagna machine over a commutative ring: unit (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Unit
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Ball.Natural
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Ball.Unit

/-!
# Over a commutative ring: unit

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Unit`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.ballProd_kunneth`: **Künneth**: injective, and bijective when one factor is flat.
* `SphereTheory.ballProd_one`: **The class of the empty link is a unit.**
-/

open Set Filter
open scoped Manifold ContDiff Topology TensorProduct DirectSum

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

namespace SphereTheory

open Lasagna.GlTwo.SphereTheory

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)
  {L K : SpaceLink}

variable {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ)

/-- **Künneth**: injective, and bijective when one factor is flat. -/
theorem ballProd_kunneth (c : ℤ) :
    let F : (⨁ a : ℤ, A.space L a ⊗[k] A.space K (c - a)) →ₗ[k] A.space (L.insert K hs) c :=
      DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
        TensorProduct.lift (SphereTheory.ballProd B P hs (add_sub_cancel a c))
    Function.Injective F ∧
      (((∀ a, Module.Flat k (A.space L a)) ∨ ∀ a, Module.Flat k (A.space K a)) →
        Function.Surjective F) := by
  intro F'
  show Function.Injective (DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
      TensorProduct.lift (SphereTheory.ballProd B P hs (add_sub_cancel a c))) ∧
    (_ → Function.Surjective (DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
      TensorProduct.lift (SphereTheory.ballProd B P hs (add_sub_cancel a c))))
  have h := hs.straightens
  have hφ := preserves_ballMap o hs.pos
  have sep := h.isSeparated h.isImage_imageLeft h.isImage_imageRight
  set e := B.act (ballMap o ρ hs.pos) hφ (L.insert K hs) (h.imageLeft.join h.imageRight sep)
    (h.isImage_imageLeft.join hs.disjoint sep h.isImage_imageRight) c
  set f : ∀ a : ℤ, A.space L a ⊗[k] A.space K (c - a) →ₗ[k]
      A.space h.imageLeft a ⊗[k] A.space h.imageRight (c - a) := fun a =>
    (TensorProduct.congr (B.act _ hφ L _ h.isImage_imageLeft a)
      (B.act _ hφ K _ h.isImage_imageRight (c - a))).toLinearMap
  have hf : Function.Bijective (DirectSum.lmap f) :=
    ⟨(DirectSum.lmap_injective f).2 fun a => LinearEquiv.injective _,
      (DirectSum.lmap_surjective f).2 fun a => LinearEquiv.surjective _⟩
  have hcomp : (DirectSum.toModule k ℤ (A.space (L.insert K hs) c) fun a =>
        TensorProduct.lift (SphereTheory.ballProd B P hs (add_sub_cancel a c))) =
      e.symm.toLinearMap ∘ₗ (DirectSum.toModule k ℤ _ fun a =>
        TensorProduct.lift (P.mul sep (add_sub_cancel a c))) ∘ₗ DirectSum.lmap f := by
    refine DirectSum.linearMap_ext _ fun a => TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.lmap_lof,
      TensorProduct.lift.tmul, f, LinearEquiv.coe_coe, TensorProduct.congr_tmul]
    rfl
  rw [hcomp, LinearMap.coe_comp, LinearMap.coe_comp]
  refine ⟨e.symm.injective.comp ((P.mul_injective' sep c).comp hf.1), fun hflat =>
    e.symm.surjective.comp ((P.mul_surjective' sep c ?_).comp hf.2)⟩
  refine hflat.imp (fun hL a => ?_) fun hK a => ?_
  · have := hL a
    exact Module.Flat.of_linearEquiv (B.act _ hφ L _ h.isImage_imageLeft a).symm
  · have := hK a
    exact Module.Flat.of_linearEquiv (B.act _ hφ K _ h.isImage_imageRight a).symm

/-- **The class of the empty link is a unit.** -/
theorem ballProd_one (hL : L.1 = 0) {c : ℤ} (hc : 0 + c = c)
    (C : Knot.LinkCobordism K.2 (L.insert K hs).2) (hC : IsProductOver C) (y : A.space K c) :
    SphereTheory.ballProd B P hs hc (P.one L hL) y = A.map C c y := by
  have h := hs.straightens
  have hφ := preserves_ballMap o hs.pos
  obtain ⟨K', hK'⟩ : ∃ K' : SpaceLink, RoundLink.IsImage (ballMap o ρ hs.pos) K.round K'.round :=
    ⟨_, h.isImage_imageRight⟩
  have sep := h.isSeparated (isImage_of_empty hL _) hK'
  have hU := (isImage_of_empty hL _).join hs.disjoint sep hK'
  refine (B.act (ballMap o ρ hs.pos) hφ (L.insert K hs) (L.join K' sep) hU c).injective ?_
  refine (SphereTheory.act_prodAlong B P hφ h (isImage_of_empty hL _) hK' hc (P.one L hL) y).trans
      ?_
  rw [B.act_of_empty hφ hL _ 0 (P.one L hL)]
  have hne : ∀ p ∈ C.carrier, ballMap o ρ hs.pos (Knot.stereoInv p.1) ≠ Knot.spherePole := by
    intro p hp
    obtain ⟨z, hz, -⟩ := h.right p.1 ((hC p.2 p.1).1 hp)
    exact hz ▸ Knot.stereoInv_ne_spherePole z
  have hneK : ∀ w ∈ K.2.carrier, ballMap o ρ hs.pos (Knot.stereoInv w) ≠ Knot.spherePole :=
    fun w hw => hne (w, 0) ((hC 0 w).2 hw)
  obtain ⟨C', cC⟩ := exists_carried C (G := diffeoMotion (ballMap o ρ hs.pos)) contDiff_const
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ p hp => hne p hp)
    (fun _ p hp => Motion.spaceDet_ofDiffeos_pos hφ (hne p hp))
    (fun w hw => stereoInv_diffeoMotion (hneK w hw))
    (fun w hw => stereoInv_diffeoMotion (hneK w (by
      rcases (Set.ext_iff.1 (Knot.Link.carrier_append L.2 K.2 hs.disjoint) w).1 hw with hw | hw
      exacts [absurd hw (SpaceLink.not_mem_of_empty hL w), hw]))) hK' hU
  have iC := isImageCobordism_of_carried hne cC
  have hC' : IsProductOver C' := fun t x => by
    rw [iC.2.1]
    constructor
    · rintro ⟨w, hw, e⟩
      obtain ⟨x', hx', e'⟩ := hK'.exists_image_mem ((hC t w).1 hw)
      rwa [Knot.stereoInv_injective (e.trans e'.symm)]
    · intro hx
      obtain ⟨w, hw, e⟩ := hK'.exists_preimage hx
      exact ⟨w, (hC t w).2 hw, e⟩
  rw [P.one_mul' hL sep hc C' hC', B.act_natural _ hφ hK' hU iC]

end SphereTheory

end KhovanovStudies.RingMachine

end
