/-
Point pushes lifted to a surface with one boundary circle lie in the Torelli group.
-/
import Canon.Lemmas.StableMappingClass.BoundaryTwist.Powers
import Canon.Lemmas.StableMappingClass.Capping.StandardExact
import Canon.Lemmas.StableMappingClass.Examples.CappedPushLifts
import Canon.Surface.TorelliGroup

/-!
# Lifted point pushes of a surface with one boundary circle

Cap the boundary circle of a surface by a disc with a point in it. For every loop `u` of the
surface at a point of the circle there is a diffeomorphism fixing the boundary that becomes the
push of the point along `u`. It acts on the loops as the conjugation by `u` modulo the normal
closure of the circle, and such a diffeomorphism lies in the Torelli group.

## Main results

* `FurtherTheory.JohnsonPush.mem_torelliGroup_of_push`: it acts trivially on first homology.
* `FurtherTheory.JohnsonPush.exists_push`: in every genus there are such surfaces and pushes, and
  a left boundary twist that is not trivial and pushes along the constant loop.
-/

open Set Function Topology CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff
open FundamentalGroup (mapOfEq fundamentalGroupMulEquivOfPath circleClass)
open Surface (surfaceRelator)

noncomputable section

namespace FurtherTheory.JohnsonPush

/-- The class of a based loop in first homology. -/
abbrev loopCls {X : Type} [TopologicalSpace X] (x : X) :
    Additive (FundamentalGroup X x) →+ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The class of the image of a loop is the image of its class. -/
theorem loopCls_mapOfEq (F : C(S, S)) {y : S} (hy : F x₀ = y) (w : FundamentalGroup S x₀) :
    loopCls y (Additive.ofMul (mapOfEq F hy w)) =
      (Surface.torelliGroup.homology.map (TopCat.ofHom F)).hom (loopCls x₀ (Additive.ofMul w)) := by
  subst hy
  rw [FundamentalGroup.mapOfEq_rfl_apply]
  exact (Hurewicz.loopClass_map _ F x₀ (Additive.ofMul w)).symm

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The class is additive and so kills the normal closure of a loop of class zero. -/
theorem loopCls_eq_zero_of_mem_normalClosure {ζ a : FundamentalGroup S x₀}
    (hζ : loopCls x₀ (Additive.ofMul ζ) = 0) (ha : a ∈ Subgroup.normalClosure {ζ}) :
    loopCls x₀ (Additive.ofMul a) = 0 :=
  Subgroup.normalClosure_le_normal (N := (AddMonoidHom.toMultiplicativeRight (loopCls x₀)).ker)
    (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 (congrArg Multiplicative.ofAdd hζ))) ha

/-- A diffeomorphism that acts on the loops as a conjugation, modulo the normal closure of a loop of
class zero, fixes the class of every loop. -/
theorem loopCls_mapOfEq_of_push {hfx : ∀ f : Surface.diffeoGroup o (∅ : Set S),
      (f : S ≃ₜ S) x₀ = x₀} (f : Surface.diffeoGroup o (∅ : Set S))
    {ζ u : FundamentalGroup S x₀} (hζ : loopCls x₀ (Additive.ofMul ζ) = 0)
    (hpush : ∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (hfx f) w * (u * w * u⁻¹)⁻¹ ∈
      Subgroup.normalClosure {ζ}) (w : FundamentalGroup S x₀) :
    loopCls x₀ (Additive.ofMul (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (hfx f) w)) =
      loopCls x₀ (Additive.ofMul w) := by
  have h := loopCls_eq_zero_of_mem_normalClosure hζ (hpush w)
  simp only [ofMul_mul, ofMul_inv, map_add, map_neg] at h
  rw [add_neg_eq_zero] at h
  rw [h]
  abel

/-- A diffeomorphism that fixes the class of every loop at a boundary point is in the Torelli
group. -/
theorem mem_torelliGroup_of_loopCls_eq [PathConnectedSpace S] (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (f : Surface.diffeoGroup o (∅ : Set S))
    (h : ∀ w, loopCls x₀ (Additive.ofMul (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) w)) =
      loopCls x₀ (Additive.ofMul w)) :
    (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ∈ Surface.torelliGroup o := by
  change Surface.torelliGroup.diffeoAction o f = 1
  ext : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
  obtain ⟨w, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ b
  exact (loopCls_mapOfEq _ (f.2.1.2 x₀ hx₀) w.toMul).symm.trans (h w.toMul)

/-- **A push acts trivially on first homology**, so its class is in the Torelli group. -/
theorem mem_torelliGroup_of_push [PathConnectedSpace S] (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (f : Surface.diffeoGroup o (∅ : Set S))
    {ζ u : FundamentalGroup S x₀} (hζ : loopCls x₀ (Additive.ofMul ζ) = 0)
    (hpush : ∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) w * (u * w * u⁻¹)⁻¹ ∈
      Subgroup.normalClosure {ζ}) :
    (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ∈ Surface.torelliGroup o :=
  mem_torelliGroup_of_loopCls_eq hx₀ f
    (loopCls_mapOfEq_of_push (hfx := fun f => f.2.1.2 x₀ hx₀) f hζ hpush)

/-- A loop that a marking reads as the surface word has class zero. -/
theorem loopCls_eq_zero_of_relator {g : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    (μ : FundamentalGroup X x ≃* FreeGroup (Fin g ⊕ Fin g)) {ζ : FundamentalGroup X x}
    (h : μ ζ = surfaceRelator g) : loopCls x (Additive.ofMul ζ) = 0 := by
  let h' : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :=
    (AddMonoidHom.toMultiplicativeRight (loopCls x)).comp μ.symm.toMonoidHom
  have h1 : h' (surfaceRelator g) = 1 := by
    rw [surfaceRelator, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    rw [Function.comp_apply, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm (h' _) (h' _), mul_inv_cancel_right, mul_inv_cancel]
  rw [← h] at h1
  simpa [h'] using congrArg Multiplicative.toAdd h1

/-- **Pushes exist in every genus**: a surface with one boundary circle, with the circle read as
the surface word, on which every loop is pushed by a diffeomorphism fixing the boundary, and on
which a boundary twist, not trivial, pushes along the constant loop. -/
theorem exists_push (g : ℕ) (hg : 1 ≤ g) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (o : Manifold.Orientation (𝓡∂ 2) S) (γ : C(Circle, S))
      (hγ : γ 1 ∈ (𝓡∂ 2).boundary S)
      (μ : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g)),
      Surface.IsOfType S g 1 0 ∧ Injective γ ∧ range γ = (𝓡∂ 2).boundary S ∧
        μ (circleClass γ) = surfaceRelator g ∧
        (∀ u : FundamentalGroup S (γ 1), ∃ f : Surface.diffeoGroup o (∅ : Set S),
          ∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w * (u * w * u⁻¹)⁻¹ ∈
            Subgroup.normalClosure {circleClass γ}) ∧
        ∃ f : Surface.diffeoGroup o (∅ : Set S),
          StableMappingClass.IsLeftBoundaryTwist o (QuotientGroup.mk f) ∧
          (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ≠ 1 ∧
          ∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w * (1 * w * 1⁻¹)⁻¹ ∈
            Subgroup.normalClosure {circleClass γ} := by
  obtain ⟨S, _, _, _, o, Sg, e, x, cap, t, hS, hge, hx, hcap, hsurj, ht, -, hker⟩ :=
    StableMappingClass.exists_fixingHom_exact g
  have := hS.t2Space
  have := hS.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  obtain ⟨b, hb, μ, δ, ρ, -, -, -, hr, hμ, hδ, hρ, -, -, -, -, -⟩ :=
    StableMappingClass.CappedPushes.exists_pushes hS Sg.isOfType hg hge hx hcap ht hsurj hker
  set γ : C(Circle, S) := StableMappingClass.bottomCircle hb.continuous with hγdef
  have hγ : γ 1 ∈ (𝓡∂ 2).boundary S := hr ▸ mem_range_self 1
  have hγi : Injective γ := fun z w h => (Prod.ext_iff.1 (hb.injective h)).1
  let μ' : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g) := μ
  have hμ' : μ' (circleClass γ) = surfaceRelator g := hμ
  obtain ⟨μ₀, hμ₀⟩ :=
    StableMappingClass.CappedPushes.exists_marking hS Sg.isOfType hge.1 hge.isOfType hγi hr μ' hμ'
  let E : C(S, Surface.standard g) := ⟨e, hge.1.continuous⟩
  let δ' : Path x (E (γ 1)) := δ
  have hδ' : ∀ s, δ' s ∈ closure (range e)ᶜ := hδ
  -- a lift of the push along `u` conjugates by `u` modulo the circle
  have hlift : ∀ (φ : Surface.Mod o (∅ : Set S)) (u : FundamentalGroup S (γ 1)),
      cap φ = Surface.Mod.pointPush Sg.orientation x BoundarylessManifold.isInteriorPoint
        ((fundamentalGroupMulEquivOfPath δ').symm (FundamentalGroup.map E (γ 1) u)) →
      ∀ f : Surface.diffeoGroup o (∅ : Set S),
        (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ →
      ∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w * (u * w * u⁻¹)⁻¹ ∈
        Subgroup.normalClosure {circleClass γ} := by
    intro φ u hφu f₀ hf₀ w
    obtain ⟨f, f', hf, hf', hff', hoff⟩ := (hcap φ _).1 hφu
    obtain ⟨F, -, hFs, hF0, h1, q, hq, hφ, hγq⟩ := Surface.Mod.isPointPush_pointPush
      Sg.orientation x BoundarylessManifold.isInteriorPoint
      ((fundamentalGroupMulEquivOfPath δ').symm (FundamentalGroup.map E (γ 1) u))
    have hx1 : F 1 x = x := Surface.apply_eq_of_mem_diffeoGroup_singleton h1
    have hxf : (f' : Surface.standard g ≃ₜ Surface.standard g) x = x :=
      Surface.apply_eq_of_mem_diffeoGroup_singleton f'.2
    have hfix : ∀ q ∈ closure (range e)ᶜ,
        (f' : Surface.standard g ≃ₜ Surface.standard g) q = q := fun q hq =>
      closure_minimal hoff
        (isClosed_eq (f' : Surface.standard g ≃ₜ Surface.standard g).continuous continuous_id) hq
    have hfy : (f' : Surface.standard g ≃ₜ Surface.standard g) (E (γ 1)) = E (γ 1) :=
      hfix _ ((StableMappingClass.CappedPushes.mem_boundary_iff hge.1 _).1 hγ)
    -- the representative does not matter
    have hsame : mapOfEq ((f₀ : S ≃ₜ S) : C(S, S)) (f₀.2.1.2 (γ 1) hγ) w =
        mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w :=
      DFunLike.congr_fun (congrArg MulEquiv.toMonoidHom
        (congrArg (StableMappingClass.boundaryAction hγ) (hf₀.trans hf.symm))) w
    have hat : ∀ a, mapOfEq (↑(f' : Surface.standard g ≃ₜ Surface.standard g) :
        C(Surface.standard g, Surface.standard g)) hxf a =
        (fundamentalGroupMulEquivOfPath δ').symm (FundamentalGroup.map E (γ 1) u) * a *
          ((fundamentalGroupMulEquivOfPath δ').symm (FundamentalGroup.map E (γ 1) u))⁻¹ :=
      fun a => by
        have hiso := Surface.Mod.mk_eq_mk_iff.1 (hf'.trans hφ.symm)
        rw [Surface.PointPush.mapOfEq_eq_of_smoothIsotopicThrough Sg.orientation hiso hxf hx1,
          Surface.PointPush.mapOfEq_eq_conj_of_isotopy hFs.continuous hF0 hq hx1, hγq]
    have key : FundamentalGroup.map E (γ 1)
          (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w) =
        FundamentalGroup.map E (γ 1) (u * w * u⁻¹) := by
      have hsemi : FundamentalGroup.map E (γ 1)
            (mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w) =
          mapOfEq (↑(f' : Surface.standard g ≃ₜ Surface.standard g) :
            C(Surface.standard g, Surface.standard g)) hfy (FundamentalGroup.map E (γ 1) w) := by
        obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective w
        simp only [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply,
          ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        exact congrArg _ (Path.ext (funext fun s => (hff' (r s)).symm))
      rw [hsemi, ← (fundamentalGroupMulEquivOfPath δ').apply_symm_apply
          (FundamentalGroup.map E (γ 1) w),
        StableMappingClass.CappedPushes.transport_mapOfEq
          (F := (↑(f' : Surface.standard g ≃ₜ Surface.standard g) :
            C(Surface.standard g, Surface.standard g))) δ' hxf hfy (fun s => hfix _ (hδ' s)), hat]
      simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    rw [hsame]
    set z := mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w * (u * w * u⁻¹)⁻¹ with hz
    have h0 : FundamentalGroup.map E (γ 1) z = 1 := by
      rw [hz, map_mul, key, map_inv, mul_inv_cancel]
    have h2 := PresentedGroup.mk_eq_one_iff.1
      ((hμ₀ z).symm.trans ((congrArg μ₀ h0).trans (map_one μ₀)))
    rw [← hμ'] at h2
    have h3 := Subgroup.mem_map_of_mem μ'.symm.toMonoidHom h2
    rw [Subgroup.map_normalClosure _ _ μ'.symm.surjective] at h3
    simpa only [MulEquiv.coe_toMonoidHom, Set.image_singleton, MulEquiv.symm_apply_apply] using h3
  have hpush : ∀ u, ∃ f : Surface.diffeoGroup o (∅ : Set S),
      ∀ w, mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 (γ 1) hγ) w * (u * w * u⁻¹)⁻¹ ∈
        Subgroup.normalClosure {circleClass γ} := fun u => by
    obtain ⟨φ, hφ⟩ := hsurj (Surface.Mod.pointPush Sg.orientation x
      BoundarylessManifold.isInteriorPoint
      ((fundamentalGroupMulEquivOfPath δ').symm (FundamentalGroup.map E (γ 1) u)))
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective φ
    exact ⟨f, hlift φ u hφ f hf⟩
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective t
  have hcap1 : cap t = Surface.Mod.pointPush Sg.orientation x BoundarylessManifold.isInteriorPoint
      ((fundamentalGroupMulEquivOfPath δ').symm (FundamentalGroup.map E (γ 1) 1)) := by
    have h := hρ 1
    rw [map_one, map_one ρ, map_one μ.symm] at h
    exact (MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_zpowers t)).trans h
  refine ⟨S, _, hS.t2Space, _, _, o, γ, hγ, μ', hS, hγi, hr, hμ', hpush, f, hf ▸ ht, ?_,
    hlift t 1 hcap1 f hf⟩
  rw [hf]
  intro h
  have := ht.eq_one_of_zpow hS hg (m := 0) (by rwa [zpow_zero, ← h])
  omega

end FurtherTheory.JohnsonPush
