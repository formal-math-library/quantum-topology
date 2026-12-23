import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.ClassMoves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Separation.StandardTwists

/-!
# Classes of curves and loops

A homeomorphism that carries a smooth curve to an isotopic one takes the class of its loop to a
conjugate of it or of its inverse. So in a marking of the standard surface an automorphism whose
class fixes that of a rim takes the loop of the rim to a conjugate of itself or of its inverse.

## Main results

* `FurtherProofs.DInvariant.Surface.isConj_of_isotopic_image`
* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_rimLoop`: the loop of a rim.
* `FurtherProofs.DInvariant.Surface.Wajnryb.induces_of_mk_eq`: a representative of the class
  induces the automorphism.
* `FurtherProofs.DInvariant.Surface.Wajnryb.isConj_rim_of_smul_eq`
* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_twistMarking_isConj`: such a marking of the
  configuration. -/

noncomputable section

open Set Function

open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {π : Type*} [Group π] {x : S}

/-- A homeomorphism that carries a curve to an isotopic one takes the class of its loop to a
conjugate of it or of its inverse. -/
theorem isConj_of_isotopic_image {θ : π →* FundamentalGroup S x} (hθ : Bijective θ)
    {f : S ≃ₜ S} {φ : MulAut π} (hf : f.Induces θ φ) (b : Canon.SimpleClosedCurve (𝓡 2) S) {z : π}
    (hb : Canon.LoopRepresents b.toFun (θ z))
    (h : IsotopicWithCompactSupport (f '' b.range) b.range) :
    IsConj z (φ z) ∨ IsConj z⁻¹ (φ z) := by
  obtain ⟨p, hp⟩ := hf
  have hfb : Canon.LoopRepresents ((f : C(S, S)) ∘ b.toFun) (θ (φ z)) := by
    rw [hp z]
    have h1 := hb.mapOfEq (f : C(S, S)) rfl
    have e : FundamentalGroup.mapOfEq (f : C(S, S)) rfl (θ z) =
        FundamentalGroup.map (f : C(S, S)) x (θ z) := by
      rw [FundamentalGroup.mapOfEq_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    rw [e] at h1
    exact h1.mulEquivOfPath p
  have hc : Continuous fun t => f (b t) := f.continuous.comp b.contMDiff_toFun.continuous
  have hper : Periodic (fun t => f (b t)) 1 := fun t => congrArg f (b.periodic t)
  obtain ⟨G, hG, hG0, -, hG1⟩ := h
  have hr : (range fun t => G 1 (f (b t))) = b.range := by
    rw [← hG1, Canon.SimpleClosedCurve.range, ← range_comp, ← range_comp]
    rfl
  obtain ⟨ε, hε, hhom⟩ := exists_sign_loopHomotopic b.contMDiff_toFun.continuous b.periodic
    b.injective_mod (δ := fun t => G 1 (f (b t))) ((G 1).continuous.comp hc)
    (fun t => congrArg (G 1) (hper t))
    (fun s t hst => b.injective_mod s t (f.injective ((G 1).injective hst))) hr.le
  obtain ⟨H, hH, hH0, hH1, hHp⟩ := (LoopHomotopic.of_family hG hG0 hc hper).trans hhom
  have hend : Canon.LoopRepresents (fun t => b.toFun (ε * t)) (θ (φ z)) := by
    have h2 := Canon.LoopRepresents.of_homotopy (H := ⟨H, hH⟩) hHp
      (g := θ (φ z)) (by simp only [ContinuousMap.coe_mk, hH0]; exact hfb)
    simpa only [ContinuousMap.coe_mk, hH1] using h2
  set E := MulEquiv.ofBijective θ hθ with hE
  have back : ∀ {u v : π}, IsConj (θ u) (θ v) → IsConj u v := fun {u v} h => by
    have := E.symm.toMonoidHom.map_isConj h
    simp only [MulEquiv.coe_toMonoidHom] at this
    rwa [← MulEquiv.ofBijective_apply θ hθ, ← MulEquiv.ofBijective_apply θ hθ, ← hE,
      E.symm_apply_apply, E.symm_apply_apply] at this
  rcases hε with rfl | rfl
  · exact .inl (back (hb.isConj (by simpa using hend)))
  · refine .inr (back ?_)
    rw [map_inv]
    exact (hb.reverse b.periodic).isConj (by simpa using hend)

namespace Wajnryb

open _root_.Surface.Wajnryb

open Canon.HandlebodyProfile _root_.Canon.StandardSurface
  FurtherProofs.DInvariant.Canon.StandardSurface

open Canon.CharacterVariety.HandlebodyDensity

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

variable {g k : ℕ}

/-- The loop of a rim: a smooth curve isotopic to it represents the inverse of its loop. -/
theorem exists_rimLoop (hk : k < g) :
    ∃ b : Canon.SimpleClosedCurve (𝓡 2) (Canon.HandlebodyProfile.Surface g),
      IsotopicWithCompactSupport b.range (stdCurve g (2 * k + 1)) ∧
      Canon.LoopRepresents b.toFun (presentation g ((universalTuple g).x k)⁻¹) := by
  refine ⟨rangeCurve g (Nat.lt_succ_self k) (by omega), ?_, ?_⟩
  · rw [range_rangeCurve, stdCurve_odd]
    exact isotopic_roundCircle_rimCircle hk
  · have h := loopRepresents_rangeCurve (g := g) (Nat.lt_succ_self k) (by omega)
    rwa [prefixProd_succ, inv_mul_cancel_left, ← (map_presentation_tuple hk).1, ← map_inv] at h

variable {Γ : Subgroup (MulAut (SurfaceGroup g))}
  {Ψ : Γ →* HomeoMod (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g))}
  (hind : ∀ (f : homeoGroup (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g)))
    (ψ : MulAut (SurfaceGroup g)),
    (f : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g).Induces
      (presentation g) ψ → ∃ h : ψ ∈ Γ, Ψ ⟨ψ, h⟩ = QuotientGroup.mk f)
  (hker : ∀ ψ : Γ, Ψ ψ = 1 ↔
    (ψ : MulAut (SurfaceGroup g)) ∈ (MulAut.conj : _ →* MulAut (SurfaceGroup g)).range)

include hind hker

/-- In a marking of the standard surface every representative of the class of an automorphism
induces it. -/
theorem induces_of_mk_eq (γ : Γ)
    {f : homeoGroup (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g))}
    (hf : (QuotientGroup.mk f :
      HomeoMod (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g))) = Ψ γ) :
    (f : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g).Induces
      (presentation g) γ := by
  have := (closedOriented g).isOfType.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (Canon.HandlebodyProfile.Surface g)
  have : PathConnectedSpace (Canon.HandlebodyProfile.Surface g) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨ψ, hψ⟩ := Homeomorph.exists_induces
    (MulEquiv.ofBijective (presentation g) (bijective_presentation g))
    (f : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g)
  obtain ⟨hmem, hval⟩ := hind f ψ hψ
  obtain ⟨c, hc⟩ := (hker (γ * ⟨ψ, hmem⟩⁻¹)).1 (by
    rw [map_mul, map_inv, hval, hf, mul_inv_cancel])
  have e : (γ : MulAut (SurfaceGroup g)) = MulAut.conj c * ψ := by
    rw [hc]; simp
  rw [e]
  exact hψ.conj_mul c

/-- An automorphism whose class fixes that of a rim takes the loop of the rim to a conjugate of
itself or of its inverse. -/
theorem isConj_rim_of_smul_eq [CompactSpace (Canon.HandlebodyProfile.Surface g)] (hk : k < g)
    (γ : Γ) (hs : IsSimpleClosedCurve (stdCurve g (2 * k + 1)))
    (hfix : Ψ γ • CurveClass.mk (stdCurve g (2 * k + 1)) hs =
      CurveClass.mk (stdCurve g (2 * k + 1)) hs) :
    IsConj ((universalTuple g).x k) ((γ : MulAut (SurfaceGroup g)) ((universalTuple g).x k)) ∨
      IsConj ((universalTuple g).x k)⁻¹
        ((γ : MulAut (SurfaceGroup g)) ((universalTuple g).x k)) := by
  obtain ⟨b, hiso, hb⟩ := exists_rimLoop hk
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (Ψ γ)
  rw [← hf, CurveClass.mk_smul_mk, CurveClass.mk_eq_mk_iff] at hfix
  have h := isConj_of_isotopic_image (bijective_presentation g) (induces_of_mk_eq hind hker γ hf)
    b hb (((hiso.image _).trans hfix).trans hiso.symm)
  have inv : ∀ {u v : SurfaceGroup g}, IsConj u v → IsConj u⁻¹ v⁻¹ := fun {u v} h => by
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    exact isConj_iff.2 ⟨c, by rw [← hc]; simp [mul_assoc]⟩
  rw [map_inv, inv_inv] at h
  rcases h with h | h
  · exact .inl (by simpa using inv h)
  · exact .inr (by simpa using inv h)

omit hind hker in
/-- **A marking that reads the swapped curve.** In genus three and more the configuration has a
marking in which an automorphism whose class fixes that of the third curve, the image of the
first under the swap, takes the loop of the second rim to a conjugate of it or of its inverse. -/
theorem exists_twistMarking_isConj (hg : 3 ≤ g) {G : Type*} [Group G] {x : ℕ → G}
    (φ : G →* HomeoMod (leftOrientation g) (∅ : Set (Canon.HandlebodyProfile.Surface g)))
    (hφ : ∀ i ≤ 2 * g, IsLeftDehnTwist (leftOrientation g) (stdCurve g i) (φ (x i)))
    (h1 : IsSimpleClosedCurve (stdCurve g 1)) :
    ∃ Mk : TwistMarking g x φ, ∀ γ : Mk.Γ,
      Mk.Ψ γ • φ (swapWord x) • CurveClass.mk (stdCurve g 1) h1 =
          φ (swapWord x) • CurveClass.mk (stdCurve g 1) h1 →
        IsConj ((universalTuple g).x 1)
            ((γ : MulAut (SurfaceGroup g)) ((universalTuple g).x 1)) ∨
          IsConj ((universalTuple g).x 1)⁻¹
            ((γ : MulAut (SurfaceGroup g)) ((universalTuple g).x 1)) := by
  have := (closedOriented g).isOfType.compactSpace
  obtain ⟨Mk, hind⟩ := exists_twistMarking hg φ hφ
  refine ⟨Mk, fun γ hγ => ?_⟩
  have h3 : IsSimpleClosedCurve (stdCurve g 3) :=
    isSimpleClosedCurve_stdCurve (by omega) (by omega)
  have e : φ (swapWord x) • CurveClass.mk (stdCurve g 1) h1 = CurveClass.mk (stdCurve g 3) h3 := by
    rw [show φ (swapWord x) = swapWord fun i => φ (x i) by simp [swapWord, mul_assoc]]
    exact swapWord_smul_one (Sg := closedOriented g) (c := stdCurve g)
      (isCurveChain_stdCurve (by omega)) (fun i _ hi => hφ i hi)
      (by omega) h1 h3
  rw [e] at hγ
  exact isConj_rim_of_smul_eq hind Mk.map_eq_one_iff (show 1 < g by omega) γ h3 hγ

end Wajnryb

end FurtherProofs.DInvariant.Surface
