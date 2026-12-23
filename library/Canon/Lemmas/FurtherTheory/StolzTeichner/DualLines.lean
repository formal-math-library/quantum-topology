import Canon.FurtherTheory.StolzTeichner.FermionicTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.DenseFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.Partition
import Canon.Lemmas.FurtherTheory.StolzTeichner.Summand

/-!
# The lines of closed surfaces in the degrees one and minus one

An equivalence from the constant twist to a twist `T` identifies `T(B)`, for a family `B` of closed
surfaces, with the functions on the parameter space.  Hence the fermionic twist and the twist of
degree one give dual lines to closed surfaces.

## Main results

* `FurtherTheory.FermionicPowers.IsEquivalence.exists_inverse`: the first statement.
* `FurtherTheory.FermionicPowers.exists_isTensor`: the second one.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

namespace ModuleSheaf

variable {S : CSManifold.{u}} {V V' W W' : ModuleSheaf S}

theorem Bilinear.IsTensor.postcomp {m : Bilinear V V' W} (h : m.IsTensor) {L : Hom (.id S) W W'}
    {L' : Hom (.id S) W' W} (h₁ : L'.comp L = .id W) (h₂ : L.comp L' = .id W') :
    (m.postcomp L).IsTensor := by
  intro Z b
  obtain ⟨K, hK, hu⟩ := h Z b
  refine ⟨K.comp L', fun U x y => ?_, fun K' hK' => ?_⟩
  · exact (congrArg (fun L : Hom (.id S) W W => K.app U (L.app U (m.app U x y))) h₁).trans
      (hK U x y)
  · rw [← hu (K'.comp L) hK']
    exact (congrArg K'.comp h₂).symm

/-- If a section acts by zero on a generator, then it acts by zero. -/
theorem IsFreeOn.app_eq_zero {v : V'.sections ⊤} (hv : V'.IsFreeOn v) (hp : V'.parity ⊤ v = v)
    (b : Bilinear V V' W) {U} {x : V.sections U} (h : b.app U x (V'.restrict le_top v) = 0) :
    b.app U x = 0 := by
  refine LinearMap.ext fun y => ?_
  let := S.functionsTopology U
  obtain ⟨c, rfl⟩ := (hv U).surjective y
  obtain ⟨c₀, c₁, h₀, h₁, rfl⟩ := exists_even_add_odd _ c
  have e : V'.parity U (V'.restrict le_top v) = V'.restrict le_top v :=
    (V'.restrict_parity le_top v).symm.trans (congrArg _ hp)
  have h' : b.app U (V.parity U x) (V'.restrict le_top v) = 0 := by
    have := b.app_parity U x (V'.restrict le_top v)
    rwa [h, map_zero, e, eq_comm] at this
  change b.app U x ((c₀ + c₁) • V'.restrict le_top v) = 0
  rw [add_smul, map_add, b.app_smul_right_even U c₀ x _ h₀, b.app_smul_right_odd U c₁ x _ h₁, h, h',
    smul_zero, smul_zero, add_zero]

theorem IsFreeOn.coordinate_self {v : V.sections ⊤} (hv : V.IsFreeOn v) (hp : V.parity ⊤ v = v)
    (U : Opens S.space) : (hv.coordinate hp).app U (V.restrict le_top v) = (1 : S.functions U) :=
  (hv.bijective hp U).1 ((hv.coordinate_smul hp _).trans (one_smul (S.functions U) _).symm)

end ModuleSheaf

open ModuleSheaf

variable {T : Twist.{u} 𝓘(ℝ, Unit) Unit} {S : CSManifold.{u}} {A₀ A₁ : Collar.OverPoint S}

/-- An equivalence from the constant twist to `T` identifies the family of closed surfaces with the
functions. -/
theorem FermionicPowers.IsEquivalence.exists_inverse {Φ : FieldTheory T 𝓘(ℝ, Unit) Unit}
    (hΦ : IsEquivalence Φ) (B : Bordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space)
    (h₁ : IsEmpty A₁.1.core.space) :
    ∃ L : Hom (.id S) (functionsSheaf S) ((T.pullback (.const ())).obj B),
      L.comp (Φ.partition B h₀ h₁) = .id _ ∧ (Φ.partition B h₀ h₁).comp L = .id _ := by
  have hu := Φ.isFreeOn_unit A₀ h₀
  have hp := Φ.parity_unit A₀ h₀
  have hu' := Φ.isFreeOn_unit A₁ h₁
  have hp' := Φ.parity_unit A₁ h₁
  have e : ∀ U x, (show S.functions U from (Φ.partition B h₀ h₁).app U x) •
      (Φ.obj A₁).restrict le_top (Φ.unit A₁ h₁) =
        (Φ.act B).app U x ((Φ.obj A₀).restrict le_top (Φ.unit A₀ h₀)) := fun U x =>
    Φ.partition_smul B h₀ h₁ x
  refine exists_inverse_of_mem_closure _ (fun U => (injective_iff_map_eq_zero _).2
    fun (x : ((T.pullback (.const ())).obj B).sections U) hx => (hΦ.2 B U).1 ?_) ?_
  · refine (hu.app_eq_zero hp _ ?_).trans (map_zero _).symm
    exact (e U x).symm.trans ((congrArg (fun a : S.functions U => a • _) hx).trans (zero_smul _ _))
  · let b := ((mulBilinear S).precomp (.id _) (hu.coordinate hp)).postcomp (smulHom _ _ hp')
    let K := hu'.coordinate hp'
    have h := map_mem_closure ((K.continuous ⊤).comp (continuous_apply
      ((Φ.obj A₀).restrict (le_refl ⊤) (Φ.unit A₀ h₀)))) ((hΦ.2 B ⊤).2 b (1 : S.functions ⊤))
      (t := range ((Φ.partition B h₀ h₁).app ⊤)) (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    refine Eq.mp (congrArg (· ∈ @closure _ (S.functionsTopology ⊤) _) ?_) h
    have e₀ : b.app ⊤ (1 : S.functions ⊤) ((Φ.obj A₀).restrict (le_refl ⊤) (Φ.unit A₀ h₀)) =
        (Φ.obj A₁).restrict le_top (Φ.unit A₁ h₁) :=
      (congrArg (fun a : S.functions ⊤ => ((1 : S.functions ⊤) * a) • _)
        (hu.coordinate_self hp ⊤)).trans ((congrArg (· • _) (mul_one _)).trans (one_smul _ _))
    exact (congrArg (K.app ⊤) e₀).trans (hu'.coordinate_self hp' ⊤)

/-- The twists of degree one and minus one give dual lines to closed surfaces. -/
theorem FermionicPowers.exists_isTensor (P : FermionicPowers.{u}) (B : Bordism.Over A₀ A₁)
    (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space) :
    ∃ b : Bilinear ((P.twist 1).obj B) ((P.twist (-1)).obj B) (functionsSheaf S), b.IsTensor := by
  obtain ⟨Q, ⟨m, hm, -⟩, Φ, hΦ⟩ := P.exists_isEquivalence
  obtain ⟨L, hL, hL'⟩ := hΦ.exists_inverse B h₀ h₁
  exact ⟨_, (hm B).postcomp hL hL'⟩

end FurtherTheory

end
