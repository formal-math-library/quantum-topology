/-
The three-sphere and the neck in a system of pairs with surgery.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Surgery
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# The neck

Every pair of the three-sphere is a multiple of the identities.  Over the sphere without strands a
composite of two balls is a cylinder.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.exists_eq_smul_id`
* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData.exists_neck`
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u u₁

namespace FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData

variable {k : Type v} [Field k] {B : Type u} [Category.{w} B] [MonoidalCategory B]
  {𝒮 : PairSystem.{w, v, u, u₁} k B} (𝒟 : 𝒮.SurgeryData)

/-- The endomorphisms of a line are multiples of the identity. -/
theorem exists_eq_smul_of_finrank {X : ModuleCat.{v} k} (hX : Module.finrank k X = 1) (f : X ⟶ X) :
    ∃ c : k, f = c • 𝟙 X := by
  obtain ⟨x, hx, h⟩ := finrank_eq_one_iff'.1 hX
  obtain ⟨c, hc⟩ := h (f.hom x)
  refine ⟨c, ModuleCat.hom_ext (LinearMap.ext fun y => ?_)⟩
  obtain ⟨d, rfl⟩ := h y
  simp [← hc]

theorem id_ne_zero_of_finrank {X : ModuleCat.{v} k} (hX : Module.finrank k X = 1) :
    𝟙 X ≠ 0 := by
  obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.1 hX
  exact fun h => hx (by simpa using congrArg (fun f : X ⟶ X => f.hom x) h)

/-- Two balls without strands and the pairs of the three-sphere. -/
theorem exists_balls : ∃ (y : 𝒮.fst 𝒟.o ⟶ 𝒮.fst 𝒟.sphere) (y' : 𝒮.fst 𝒟.sphere ⟶ 𝒮.fst 𝒟.o)
    (z : 𝒮.snd 𝒟.o ≅ 𝒮.snd 𝒟.sphere), (y, z.hom) ∈ 𝒮.hull 𝒟.ball 𝒟.o 𝒟.sphere ∧
      (y', z.inv) ∈ 𝒮.hull 𝒟.cap 𝒟.sphere 𝒟.o ∧ y ≫ y' = 𝟙 _ ∧
      ∀ p ∈ 𝒮.hull (𝒟.ball ≫ 𝒟.cap) 𝒟.o 𝒟.o, ∃ c : k, p = (c • 𝟙 _, c • 𝟙 _) := by
  have h1 := 𝒟.finrank_snd_o
  have h2 := 𝒟.finrank_snd_sphere
  have := Module.finite_of_finrank_eq_succ h1
  have := Module.finite_of_finrank_eq_succ h2
  let z : 𝒮.snd 𝒟.o ≅ 𝒮.snd 𝒟.sphere :=
    (LinearEquiv.ofFinrankEq _ _ (h1.trans h2.symm)).toModuleIso
  obtain ⟨y, hy⟩ := 𝒟.span 𝒟.connected_ball 𝒟.o 𝒟.sphere z.hom
  obtain ⟨y', hy'⟩ := 𝒟.span 𝒟.connected_cap 𝒟.sphere 𝒟.o z.inv
  have key : ∀ p ∈ 𝒮.hull (𝒟.ball ≫ 𝒟.cap) 𝒟.o 𝒟.o, ∃ c : k, p = (c • (y ≫ y'), c • 𝟙 _) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨b, hb, p₁, hp₁, p₂, hp₂, rfl⟩ := 𝒮.exists_cut (𝒮.tri 𝒟.sphere) p hp
      obtain ⟨c, hc⟩ := exists_eq_smul_of_finrank h1 (p₁.2 ≫ p₂.2)
      obtain ⟨q, hq⟩ := 𝒟.span 𝒟.connected_id_sphere 𝒟.sphere b (z.inv ≫ p₁.2)
      have e₁ : p₁.1 = y ≫ q := (𝒟.faithful_ball b hb).eq
        (Submodule.subset_span hp₁ : (p₁.1, p₁.2) ∈ _) (by simpa using hull_comp hy hq)
      have e₂ : q ≫ p₂.1 = c • y' := (𝒟.faithful_cap _ rfl).eq (z := c • z.inv)
        (by simpa [hc] using hull_comp hq (Submodule.subset_span hp₂ : p₂ ∈ 𝒮.hull _ _ _))
        (Submodule.smul_mem _ c hy')
      exact ⟨c, by simp [e₁, e₂, hc]⟩
    | zero => exact ⟨0, by simp [Prod.ext_iff]⟩
    | add p q _ _ hp hq =>
      obtain ⟨⟨c, rfl⟩, d, rfl⟩ := And.intro hp hq
      exact ⟨c + d, by simp [add_smul]⟩
    | smul r p _ hp =>
      obtain ⟨c, rfl⟩ := hp
      exact ⟨r * c, by simp [mul_smul]⟩
  have h3 : y ≫ y' = 𝟙 _ := by
    obtain ⟨c, hc, hs⟩ := 𝒟.exists_threeSphere
    obtain ⟨d, hd⟩ := key _ hs
    obtain ⟨hd₁, hd₂⟩ := Prod.ext_iff.1 hd
    have : c = d := by
      have : (c - d) • 𝟙 (𝒮.snd 𝒟.o) = 0 := by rw [sub_smul]; exact sub_eq_zero.2 hd₂
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (id_ne_zero_of_finrank h1))
    subst this
    exact (smul_right_injective _ hc hd₁).symm
  exact ⟨y, y', z, hy, hy', h3, by simpa only [h3] using key⟩

/-- The two maps of a pair of the three-sphere are the same multiple of the identity. -/
theorem exists_eq_smul_id {p} (hp : p ∈ 𝒮.hull (𝒟.ball ≫ 𝒟.cap) 𝒟.o 𝒟.o) :
    ∃ c : k, p = (c • 𝟙 _, c • 𝟙 _) :=
  let ⟨_, _, _, _, _, _, h⟩ := 𝒟.exists_balls
  h p hp

/-- **The neck**: over the sphere without strands a composite of two balls is a cylinder. -/
theorem exists_neck : ∃ p ∈ 𝒮.hull 𝒟.ball 𝒟.o 𝒟.sphere, ∃ q ∈ 𝒮.hull 𝒟.cap 𝒟.sphere 𝒟.o,
    p.1 ≫ q.1 = 𝟙 _ ∧ p.2 ≫ q.2 = 𝟙 _ ∧ (q.1 ≫ p.1, 𝟙 _) ∈ 𝒮.hull (𝟙 𝒟.S) 𝒟.sphere 𝒟.sphere := by
  obtain ⟨y, y', z, hy, hy', h, -⟩ := 𝒟.exists_balls
  refine ⟨_, hy, _, hy', h, z.hom_inv_id, ?_⟩
  have := 𝒟.finite_fst_sphere
  obtain ⟨e, he, hrank⟩ := 𝒟.exists_thin_sphere
  have h₁ : y ≫ e = y := (𝒟.faithful_ball _ rfl).eq (by simpa using hull_comp hy he) hy
  have h₂ : e ≫ y' = y' := (𝒟.faithful_cap _ rfl).eq (by simpa using hull_comp he hy') hy'
  let R := LinearMap.range e.hom
  have hv : y'.hom (y.hom 𝒟.one) = 𝒟.one :=
    congrArg (fun f : 𝒮.fst 𝒟.o ⟶ _ => f.hom 𝒟.one) h
  have hy0 : y.hom 𝒟.one ≠ 0 := fun h0 => 𝒟.one_ne_zero (by rw [← hv, h0, map_zero])
  have hR : y.hom 𝒟.one ∈ R :=
    ⟨y.hom 𝒟.one, congrArg (fun f : 𝒮.fst 𝒟.o ⟶ _ => f.hom 𝒟.one) h₁⟩
  convert he using 2
  ext x
  obtain ⟨c, hc⟩ : ∃ c : k, e.hom x = c • y.hom 𝒟.one := by
    have h1 : Module.finrank k R = 1 := le_antisymm hrank
      (Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hR⟩, fun h0 => hy0 (congrArg Subtype.val h0)⟩)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, hR⟩ : R)
      fun h0 => hy0 (congrArg Subtype.val h0)).1 h1 ⟨e.hom x, x, rfl⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hx : y'.hom x = c • 𝒟.one := by
    rw [← hv, ← map_smul, ← hc]
    exact (congrArg (fun f : 𝒮.fst 𝒟.sphere ⟶ _ => f.hom x) h₂).symm
  show y.hom (y'.hom x) = e.hom x
  rw [hx, hc, map_smul]

end FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData

end
