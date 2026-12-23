/-
The shapes of the complete hyperbolic structure are those of the discrete faithful representation.
-/
import Canon.KnotResurgence.GeometricShape
import Canon.Lemmas.Covering.LiftConjugation
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Hyperbolic.StructureLift
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Interior
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Rigidity

/-!
# Geometric shapes and the discrete faithful representation

A hyperbolic manifold of finite volume has one discrete faithful representation of finite covolume,
up to isometries of hyperbolic space.  An ideal triangulation is regular for it when it is the
holonomy of the developing map of some shapes.  These are the shapes of the complete hyperbolic
structure: a holonomy of the structure is faithful and its image is the group of the structure, and
by Mostow–Prasad rigidity every other faithful representation onto the group of a hyperbolic
manifold of finite volume is the holonomy of the structure that an isometry moves.

## Main results

* `TuraevViro.GluedTetrahedra.isGeometricShape_iff_exists_injective`: the geometric shapes are the
  shapes of positive volume whose developing map has a discrete faithful holonomy.
-/

noncomputable section

open Hyperbolic Matrix
open TuraevViro.IdealDeveloping VolumeConjecture.Expansion

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {x : X} {q₀ : UpperHalfSpace}

/-- The fundamental group of the orbit space is the group of the structure: a lift of a loop ends at
the image of its first point under the inverse of the isometry of the loop. -/
theorem exists_deckEquiv (hq : S.proj q₀ = x) :
    ∃ e : FundamentalGroup X x ≃* S.Γ, ∀ (γ : Path x x) (L : C(unitInterval, UpperHalfSpace)),
      L 0 = q₀ → (∀ t, S.proj (L t) = γ t) →
        L 1 = (e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).1⁻¹ q₀ :=
  ⟨S.proj_isQuotientCoveringMap.deckEquiv ⟨q₀, hq⟩, fun γ L h0 hL =>
    (S.monodromy_loop hq γ L h0 hL).symm.trans
      (S.proj_isQuotientCoveringMap.deckEquiv_eq_iff.1 rfl)⟩

end Hyperbolic.CompleteStructure

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}

/-- The inclusion of the interior is an isomorphism on fundamental groups. -/
theorem map_inclusion_bijective (hI : ∀ t a, T.ideal t a) (x₀ : InteriorSpace T) :
    Function.Bijective (FundamentalGroup.map (inclusion T) x₀) := by
  let e : ContinuousMap.HomotopyEquiv (InteriorSpace T) M :=
    { toFun := inclusion T
      invFun := retract hI
      left_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun q => ⟨deform hI q.1 q.2.1, deform_mem_interior hI (Or.inr q.2.2)⟩
          continuous_toFun := ((continuous_deform hI).comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
          map_zero_left := fun y => Subtype.ext (deform_zero hI y.1)
          map_one_left := fun y => rfl }⟩
      right_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun q => deform hI q.1 q.2
          continuous_toFun := continuous_deform hI
          map_zero_left := fun y => deform_zero hI y
          map_one_left := fun y => rfl }⟩ }
  have h : ⇑(FundamentalGroup.map (inclusion T) x₀) =
      FundamentalGroup.mulEquivOfHomotopyEquiv e x₀ := funext fun g => by
    induction g using Quotient.inductionOn with
    | h γ => rfl
  exact h ▸ (FundamentalGroup.mulEquivOfHomotopyEquiv e x₀).bijective

/-- **The geometric shapes are those of the discrete faithful representation.**  Shapes are those of
the complete hyperbolic structure exactly when the manifold, which is the space without its cusp
tori, is hyperbolic of finite volume, the shapes solve the gluing and completeness equations and
have positive volume, and their developing map has as holonomy a faithful representation onto the
group of a hyperbolic manifold of finite volume. -/
theorem isGeometricShape_iff_exists_injective :
    T.IsGeometricShape z ↔
      (∃ S : CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ, S.volume < ⊤) ∧ T.IsCompleteShape z ∧
        0 < ∑ t, Complex.blochWigner (z t) ∧
        ∃ (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
          (ρ : FundamentalGroup M x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ),
          T.HasDevelopingHolonomy z ρ ∧ Function.Injective ρ ∧
            ∃ (Y : Type) (_ : TopologicalSpace Y) (S : CompleteStructure Y),
              S.volume < ⊤ ∧ S.Γ = (pslIsometry.comp ρ).range := by
  constructor
  · rintro ⟨hz, hpos, S, x₀, ρ, hvol, ⟨q₀, hq, h⟩, hdev⟩
    obtain ⟨e, he⟩ := S.exists_deckEquiv hq
    have hi := map_inclusion_bijective hz.1.1 x₀
    have key (g : FundamentalGroup ↥(⋃ h, T.cuspTorus h)ᶜ x₀) :
        pslIsometry (ρ (FundamentalGroup.map (inclusion T) x₀ g)) = (e g).1 := by
      induction g using Quotient.inductionOn with
      | h γ =>
        obtain ⟨L, h0, hL⟩ := S.exists_loop_lift hq γ
        refine (mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem (e _).2 (S.Γ.inv_mem (h γ).1)) q₀ ?_)).symm
        exact (congrArg _ (((h γ).2 L h0 hL).symm.trans (he γ L h0 hL))).trans
          (IsometryEquiv.apply_inv_self _ _)
    refine ⟨⟨S, hvol⟩, hz, hpos, x₀, ρ, hdev, fun a b hab => ?_, _, _,
      ⟨S.Γ, S.free, S.properlyDiscontinuous, .refl _⟩, hvol, ?_⟩
    · obtain ⟨a, rfl⟩ := hi.2 a
      obtain ⟨b, rfl⟩ := hi.2 b
      rw [e.injective (Subtype.ext ((key a).symm.trans ((congrArg pslIsometry hab).trans (key b))))]
    · ext g
      constructor
      · exact fun hg => ⟨FundamentalGroup.map (inclusion T) x₀ (e.symm ⟨g, hg⟩),
          (key _).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨a, rfl⟩ := hi.2 a
        exact (key a) ▸ (e a).2
  · rintro ⟨⟨S, hS⟩, hz, hpos, x₀, ρ, hdev, hinj, Y, _, S', hS', hΓ⟩
    obtain ⟨q₀, hq⟩ := S.proj_isQuotientCoveringMap.surjective x₀
    obtain ⟨e, he⟩ := S.exists_deckEquiv hq
    let i := MulEquiv.ofBijective _ (map_inclusion_bijective hz.1.1 x₀)
    let ψ := (MonoidHom.ofInjective (f := pslIsometry.comp ρ)
      (pslIsometry_injective_of_moebius.comp hinj)).trans (MulEquiv.subgroupCongr hΓ.symm)
    obtain ⟨K, hK⟩ := SmallKnots.exists_conj_of_mulEquiv S S' hS.ne hS'.ne
      ((e.symm.trans i).trans ψ)
    have key (g : FundamentalGroup ↥(⋃ h, T.cuspTorus h)ᶜ x₀) :
        pslIsometry (ρ (FundamentalGroup.map (inclusion T) x₀ g)) = K * (e g).1 * K⁻¹ := by
      refine Eq.trans ?_ (hK (e g))
      exact congrArg (fun a => (ψ (i a)).1) (e.symm_apply_apply g).symm
    refine ⟨hz, hpos, S.moved K, x₀, ρ, (moved_volume S K).trans_lt hS,
      ⟨K q₀, (proj_moved_apply S K q₀).trans hq, fun γ => ⟨?_, fun L h0 hL => ?_⟩⟩, hdev⟩
    · exact ⟨_, (e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).2, (key _).symm⟩
    · have h1 := he γ ⟨fun t => K⁻¹ (L t), (K⁻¹).continuous.comp L.continuous⟩
        (by simp [h0]) fun t => by
          rw [← hL, ← proj_moved_apply S K]
          simp
      refine Eq.trans ?_ (congrArg (fun f => f⁻¹ (K q₀)) (key _).symm)
      show _ = (K * _ * K⁻¹)⁻¹ (K q₀)
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, IsometryEquiv.mul_apply,
        IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self, ← h1]
      exact (IsometryEquiv.apply_inv_self K _).symm

end TuraevViro.GluedTetrahedra

end
