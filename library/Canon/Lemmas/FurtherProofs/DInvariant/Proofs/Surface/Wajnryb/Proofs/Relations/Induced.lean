import Canon.Bridge.Proofs.Surface.DiffeomorphIsotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.FreeHomotopy
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Surface.CutSystem.Action
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.Marking

/-!
# Classes and curves through induced automorphisms

Homeomorphisms paired with automorphisms they induce form a group. Two homeomorphisms inducing one
automorphism have one mapping class, and a homeomorphism carries a smooth curve, up to isotopy, to
any smooth curve of the image of its class.

## Main definitions

* `FurtherProofs.DInvariant.Surface.ClosedOriented.inducedPairs`: the pairs.

## Main results

* `FurtherProofs.DInvariant.Surface.ClosedOriented.mk_eq_mk_of_induces`
* `FurtherProofs.DInvariant.Surface.isotopic_image_of_induces`
-/

noncomputable section

open Set Function

open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} {π : Type*} [Group π] {x : S}

/-- The homeomorphisms paired with the automorphisms that they induce. -/
def ClosedOriented.inducedPairs (Sg : ClosedOriented S g) (θ : π →* FundamentalGroup S x)
    (hθ : Bijective θ) : Subgroup (homeoGroup Sg.orientation (∅ : Set S) × MulAut π) where
  carrier := {q | (q.1 : S ≃ₜ S).Induces θ q.2}
  one_mem' := Homeomorph.induces_one
  mul_mem' hq hq' := hq.mul hq'
  inv_mem' {q} hq := by
    have := Sg.isOfType.connectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨ψ, hψ⟩ := Homeomorph.exists_induces (MulEquiv.ofBijective θ hθ)
      ((q.1⁻¹ : homeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S)
    have h := hψ.mul hq
    simp only [Subgroup.coe_inv, inv_mul_cancel] at h
    obtain ⟨c, hc⟩ := Homeomorph.induces_one.exists_conj hθ h
    have hinv : q.2⁻¹ = MulAut.conj c⁻¹ * ψ := by
      rw [mul_one] at hc
      rw [map_inv, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul]
      exact hc.symm
    show (((q.1⁻¹ : homeoGroup Sg.orientation (∅ : Set S))) : S ≃ₜ S).Induces θ q.2⁻¹
    rw [hinv]
    exact hψ.conj_mul c⁻¹

/-- Homeomorphisms inducing one automorphism in a bijective marking have one class. -/
theorem ClosedOriented.mk_eq_mk_of_induces (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    {θ : π →* FundamentalGroup S x} (hθ : Bijective θ)
    {f f' : homeoGroup Sg.orientation (∅ : Set S)} {a : MulAut π}
    (hf : (f : S ≃ₜ S).Induces θ a) (hf' : (f' : S ≃ₜ S).Induces θ a) :
    (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) = QuotientGroup.mk f' := by
  have h : ((f, a) : homeoGroup Sg.orientation (∅ : Set S) × MulAut π)⁻¹ * (f', a) ∈
      Sg.inducedPairs θ hθ := mul_mem (inv_mem hf) hf'
  have h' : ((f⁻¹ * f' : homeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S).Induces θ (a⁻¹ * a) := h
  rw [inv_mul_cancel] at h'
  have h1 := Sg.mk_eq_one_of_induces_one hg hθ h'
  rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one] at h1

variable [T2Space S]

/-- Homeomorphisms of one class carry a curve to isotopic curves. -/
theorem isotopic_image_of_mk_eq [CompactSpace S] {o : Manifold.Orientation (𝓡 2) S}
    {f f' : homeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = QuotientGroup.mk f') (C : Set S) :
    IsotopicWithCompactSupport ((f : S ≃ₜ S) '' C) ((f' : S ≃ₜ S) '' C) := by
  have h1 := isotopicWithCompactSupport_image_of_isotopicThrough
    (Homeomorph.mem_isotopicToOne.1 (QuotientGroup.eq.1 h.symm)) C
  have h2 := h1.image_of_isOpenEmbedding (f' : S ≃ₜ S).isOpenEmbedding
  simpa [image_image] using h2.symm

/-- **Images of curves.** A homeomorphism that induces an automorphism carries a smooth curve, up
to isotopy, to any smooth curve that represents the image of its class or the inverse. -/
theorem isotopic_image_of_induces [CompactSpace S] (o : Manifold.Orientation (𝓡 2) S)
    {f : S ≃ₜ S} {φ : MulAut (FundamentalGroup S x)} (hf : f.Induces (MonoidHom.id _) φ)
    (a b : Canon.SimpleClosedCurve (𝓡 2) S) {u v : FundamentalGroup S x}
    (ha : Canon.LoopRepresents a.toFun u) (hb : Canon.LoopRepresents b.toFun v)
    (huv : IsConj (φ u) v ∨ IsConj (φ u) v⁻¹) (hu : u ≠ 1) :
    IsotopicWithCompactSupport (f '' a.range) b.range := by
  obtain ⟨Φ, G, hG, hG0, hG1⟩ := exists_diffeomorph_isotopy f
  have hhom : ContinuousMap.Homotopic (Φ.toHomeomorph : C(S, S)) (f : C(S, S)) :=
    ⟨{ toFun := fun q : I × S => G (unitInterval.symm q.1) (f q.2)
       continuous_toFun := hG.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
         (f.continuous.comp continuous_snd))
       map_zero_left := fun z => by simp [hG1]
       map_one_left := fun z => by simp [hG0] }⟩
  obtain ⟨p, hp⟩ := hf.of_homotopic hhom
  let a' := a.mapDiffeomorph Φ
  have ha' : Canon.LoopRepresents a'.toFun (φ u) := by
    rw [show φ u = FundamentalGroup.fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.map (Φ.toHomeomorph : C(S, S)) x u) from hp u]
    have h1 := ha.mapOfEq (Φ.toHomeomorph : C(S, S)) rfl
    have e : FundamentalGroup.mapOfEq (Φ.toHomeomorph : C(S, S)) rfl u =
        FundamentalGroup.map (Φ.toHomeomorph : C(S, S)) x u := by
      rw [FundamentalGroup.mapOfEq_apply]
      exact Path.Homotopic.Quotient.cast_rfl_rfl _
    rw [e] at h1
    exact h1.mulEquivOfPath p
  have hiso : IsotopicWithCompactSupport (f '' a.range) a'.range := by
    refine ⟨G, hG, hG0, ⟨univ, isCompact_univ, fun t y hy => (hy (mem_univ y)).elim⟩, ?_⟩
    rw [Canon.SimpleClosedCurve.range, Canon.SimpleClosedCurve.range, ← range_comp, ← range_comp]
    exact congrArg range (funext fun t => hG1 _)
  exact hiso.trans (isotopicWithCompactSupport_of_loopRepresents o a' b ha' hb huv
    fun h => hu (φ.injective (h.trans (map_one φ).symm)))

end FurtherProofs.DInvariant.Surface

end
