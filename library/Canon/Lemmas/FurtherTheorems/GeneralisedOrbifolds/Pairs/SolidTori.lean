/-
The two solid tori of a surgery have the same pairs.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Neck
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Solid tori

A surgery replaces a solid torus by another one with the same boundary.  In a system of pairs with
surgery the two solid tori have the same pairs, up to linear combinations.  Without strands on the
torus the first maps of both factor through the first map of a cylinder, and a third piece that
makes three-spheres of both separates such maps.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.hull_solid_eq`
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u u₁

namespace FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData

variable {k : Type v} [Field k]

/-- A vector that is not zero can be mapped to any vector. -/
theorem exists_hom_apply_eq {X Y : ModuleCat.{v} k} {x : X} (hx : x ≠ 0) (y : Y) :
    ∃ h : X ⟶ Y, h.hom x = y := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k hx
  exact ⟨ModuleCat.ofHom (((l x)⁻¹ • l).smulRight y), by simp [hl]⟩

variable {B : Type u} [Category.{w} B] [MonoidalCategory B]
  {𝒮 : PairSystem.{w, v, u, u₁} k B} (𝒟 : 𝒮.SurgeryData)

/-- A map from the line of the second theory is zero if it is zero at a generator. -/
theorem exists_generator : ∃ w : 𝒮.snd 𝒟.o, w ≠ 0 ∧
    ∀ {X : ModuleCat.{v} k} {f g : 𝒮.snd 𝒟.o ⟶ X}, f.hom w = g.hom w → f = g := by
  obtain ⟨w, hw, h⟩ := finrank_eq_one_iff'.1 𝒟.finrank_snd_o
  refine ⟨w, hw, fun hfg => ModuleCat.hom_ext <| LinearMap.ext fun y => ?_⟩
  obtain ⟨c, rfl⟩ := h y
  simp [hfg]

/-- In the solid torus the second map determines the first. -/
theorem faithful_solid (c : 𝒮.Ob 𝒟.T) : 𝒮.IsFaithfulOn 𝒟.solid c 𝒟.o :=
  let ⟨_, h⟩ := 𝒟.exists_faithful_solid
  .of_source _ h c

/-- In the solid torus of the surgery the second map determines the first. -/
theorem faithful_turned (c : 𝒮.Ob 𝒟.T) : 𝒮.IsFaithfulOn 𝒟.turned c 𝒟.o :=
  let ⟨_, h⟩ := 𝒟.exists_faithful_turned
  .of_source _ h c

variable {c : 𝒮.Ob 𝒟.T}

/-- Pairs of pieces with the boundary `T` whose first maps are equal have equal second maps, if the
exterior makes three-spheres of the pieces. -/
theorem snd_eq_of_exterior {f g : 𝒟.T ⟶ 𝟙_ B} (hf : 𝒟.exterior ≫ f = 𝒟.ball ≫ 𝒟.cap)
    (hg : 𝒟.exterior ≫ g = 𝒟.ball ≫ 𝒟.cap) {y : 𝒮.fst c ⟶ 𝒮.fst 𝒟.o}
    {z z' : 𝒮.snd c ⟶ 𝒮.snd 𝒟.o} (h : (y, z) ∈ 𝒮.hull f c 𝒟.o) (h' : (y, z') ∈ 𝒮.hull g c 𝒟.o) :
    z = z' := by
  obtain ⟨w, hw, -⟩ := 𝒟.exists_generator
  ext x
  obtain ⟨q, rfl⟩ := exists_hom_apply_eq hw x
  obtain ⟨u, hu⟩ := 𝒟.span 𝒟.connected_exterior 𝒟.o c q
  obtain ⟨d, hd⟩ := 𝒟.exists_eq_smul_id (by simpa only [hf] using hull_comp hu h)
  obtain ⟨d', hd'⟩ := 𝒟.exists_eq_smul_id (by simpa only [hg] using hull_comp hu h')
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hd
  obtain ⟨h1', h2'⟩ := Prod.ext_iff.1 hd'
  have hdd : d • 𝒟.one = d' • 𝒟.one :=
    congrArg (fun f : 𝒮.fst 𝒟.o ⟶ 𝒮.fst 𝒟.o => f.hom 𝒟.one) (h1.symm.trans h1')
  obtain rfl := smul_left_injective k 𝒟.one_ne_zero hdd
  exact congrArg (fun f : 𝒮.snd 𝒟.o ⟶ 𝒮.snd 𝒟.o => f.hom w) (h2.trans h2'.symm)

/-- Without strands on the torus the first maps of the two solid tori agree. -/
theorem fst_eq_of_torus {y y' : 𝒮.fst 𝒟.torus ⟶ 𝒮.fst 𝒟.o} {z : 𝒮.snd 𝒟.torus ⟶ 𝒮.snd 𝒟.o}
    (h : (y, z) ∈ 𝒮.hull 𝒟.solid 𝒟.torus 𝒟.o) (h' : (y', z) ∈ 𝒮.hull 𝒟.turned 𝒟.torus 𝒟.o) :
    y = y' := by
  have := 𝒟.finite_fst_torus
  have := Module.finite_of_finrank_pos 𝒟.finrank_snd_torus
  have h1 : Module.finrank k (𝒮.fst 𝒟.o) = 1 :=
    finrank_eq_one 𝒟.one 𝒟.one_ne_zero fun x => (𝒟.exists_smul_one x).imp fun _ => Eq.symm
  have := Module.finite_of_finrank_eq_succ h1
  have hfun := 𝒟.faithful_solid 𝒟.torus
  -- the first map as a function of the second
  choose s hs using fun z => 𝒟.span 𝒟.connected_solid 𝒟.torus 𝒟.o z
  let l : (𝒮.snd 𝒟.torus ⟶ 𝒮.snd 𝒟.o) →ₗ[k] (𝒮.fst 𝒟.torus ⟶ 𝒮.fst 𝒟.o) :=
    { toFun := s
      map_add' z z' := hfun.eq (hs _) (Submodule.add_mem _ (hs z) (hs z'))
      map_smul' c z := hfun.eq (hs _) (Submodule.smul_mem _ c (hs z)) }
  have hl : Function.Injective l := fun z z' (hz : s z = s z') =>
    𝒟.snd_eq_of_exterior 𝒟.exterior_solid 𝒟.exterior_solid (hs z) (hz ▸ hs z')
  obtain ⟨e, he, hrank⟩ := 𝒟.exists_thin_torus
  let m : (LinearMap.range e.hom →ₗ[k] 𝒮.fst 𝒟.o) →ₗ[k] (𝒮.fst 𝒟.torus ⟶ 𝒮.fst 𝒟.o) :=
    (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap ∘ₗ
      LinearMap.lcomp k (𝒮.fst 𝒟.o) e.hom.rangeRestrict
  have hm : ∀ y : 𝒮.fst 𝒟.torus ⟶ 𝒮.fst 𝒟.o, e ≫ y = y → y ∈ LinearMap.range m := fun y hy =>
    ⟨y.hom ∘ₗ Submodule.subtype _, hy⟩
  have : Module.Finite k (𝒮.fst 𝒟.torus ⟶ 𝒮.fst 𝒟.o) :=
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k)).symm
  have hR : LinearMap.range l = LinearMap.range m := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact hm (s z) (hfun.eq (by simpa using hull_comp he (hs z)) (hs z))
    · refine (LinearMap.finrank_range_le m).trans ?_
      rw [LinearMap.finrank_range_of_inj hl, (ModuleCat.homLinearEquiv (S := k)).finrank_eq,
        Module.finrank_linearMap, Module.finrank_linearMap, h1, 𝒟.finrank_snd_o]
      simpa using hrank
  obtain ⟨z', hz'⟩ : y' ∈ LinearMap.range l := by
    rw [hR]
    exact hm _ ((𝒟.faithful_turned 𝒟.torus).eq (by simpa using hull_comp he h') h')
  obtain rfl : s z' = y' := hz'
  obtain rfl := 𝒟.snd_eq_of_exterior 𝒟.exterior_solid 𝒟.exterior_turned (hs z') h'
  exact hfun.eq h (hs z')

/-- **The two solid tori of a surgery have the same pairs**, up to linear combinations. -/
theorem hull_solid_eq (c : 𝒮.Ob 𝒟.T) : 𝒮.hull 𝒟.solid c 𝒟.o = 𝒮.hull 𝒟.turned c 𝒟.o := by
  obtain ⟨w, hw, hext⟩ := 𝒟.exists_generator
  have := Module.finite_of_finrank_pos 𝒟.finrank_snd_torus
  obtain ⟨x₀, hx₀⟩ := Module.finrank_pos_iff_exists_ne_zero.1 𝒟.finrank_snd_torus
  obtain ⟨j, hj⟩ := exists_hom_apply_eq hw x₀
  obtain ⟨z₀, hz₀⟩ := exists_hom_apply_eq hx₀ w
  have hid : j ≫ z₀ = 𝟙 _ := hext (by simp [hj, hz₀])
  have key : ∀ z : 𝒮.snd c ⟶ 𝒮.snd 𝒟.o,
      ∃ y, (y, z) ∈ 𝒮.hull 𝒟.solid c 𝒟.o ∧ (y, z) ∈ 𝒮.hull 𝒟.turned c 𝒟.o := by
    intro z
    obtain ⟨y, hy⟩ := 𝒟.span 𝒟.connected_solid 𝒟.torus 𝒟.o z₀
    obtain ⟨y', hy'⟩ := 𝒟.span 𝒟.connected_turned 𝒟.torus 𝒟.o z₀
    obtain rfl := 𝒟.fst_eq_of_torus hy hy'
    obtain ⟨q, hq⟩ := 𝒟.span 𝒟.connected_id_torus c 𝒟.torus (z ≫ j)
    exact ⟨q ≫ y, by simpa [hid] using hull_comp hq hy, by simpa [hid] using hull_comp hq hy'⟩
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨y, hy, hy'⟩ := key x.2
    rwa [show x = (y, x.2) from Prod.ext ((𝒟.faithful_solid c).eq hx hy) rfl]
  · obtain ⟨y, hy, hy'⟩ := key x.2
    rwa [show x = (y, x.2) from Prod.ext ((𝒟.faithful_turned c).eq hx hy') rfl]

end FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData

end
