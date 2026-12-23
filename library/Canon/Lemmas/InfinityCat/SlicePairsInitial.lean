import Canon.Lemmas.DerivedGeometry.MappingPrestack.ArrowRetraction
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationLift

/-!
# Pairs of arrows with one end along a trivial fibration

For a vertex `s` the pairs of an arrow out of `s` and an arrow with the same end lie over the
simplicial set by the source of the second arrow.  A trivial fibration induces a map of them which
lifts extension problems, so it neither creates nor destroys initiality over the sources.

## Main definitions and results

* `InfinityCat.LeftLocalization.slicePairsMap`: the map of pairs.
* `InfinityCat.LeftLocalization.isInitialOver_slicePairsMap_iff`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.LeftLocalization

variable {W S : SSet.{u}}

/-- The pairs of an arrow out of `s` and an arrow with the same end, over the source of the
second. -/
abbrev slicePairsSource (s : S _⦋0⦌) : pullback (sliceEnd s) (arrowTarget S) ⟶ S :=
  pullback.snd _ _ ≫ arrowSource S

/-- The map of pairs of arrows of a map. -/
def slicePairsMap (r : W ⟶ S) (w : W _⦋0⦌) :
    pullback (sliceEnd w) (arrowTarget W) ⟶ pullback (sliceEnd (r.app _ w)) (arrowTarget S) :=
  pullback.map _ _ _ _ (sliceMap r w) ((ihom (Δ[1] : SSet.{u})).map r) r
    (sliceMap_sliceEnd r w).symm (mappingFibration.map_arrowTarget r).symm

/-- The map of pairs commutes with the sources. -/
theorem slicePairsMap_source (r : W ⟶ S) (w : W _⦋0⦌) :
    slicePairsMap r w ≫ slicePairsSource (r.app _ w) = slicePairsSource w ≫ r :=
  (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (pullback.snd _ _ ≫ ·) (mappingFibration.map_arrowSource r)).trans
      (Category.assoc _ _ _).symm))

variable {r : W ⟶ S} (hr : trivialFibrations r) (w : W _⦋0⦌)

include hr

/-- Pairs of arrows lift along a trivial fibration with prescribed sources. -/
theorem exists_slicePairs_lift {B : SSet.{u}} (A : B.Subcomplex)
    (σ : (A : SSet.{u}) ⟶ pullback (sliceEnd w) (arrowTarget W))
    (L : B ⟶ pullback (sliceEnd (r.app _ w)) (arrowTarget S)) (τ : B ⟶ W)
    (hσ : σ ≫ slicePairsMap r w = A.ι ≫ L) (hτ : σ ≫ slicePairsSource w = A.ι ≫ τ)
    (hL : L ≫ slicePairsSource (r.app _ w) = τ ≫ r) :
    ∃ l : B ⟶ pullback (sliceEnd w) (arrowTarget W), A.ι ≫ l = σ ∧ l ≫ slicePairsMap r w = L ∧
      l ≫ slicePairsSource w = τ := by
  have hrl : leftFibrations r := fun _ _ j hj =>
    hr j (leftAnodyne_le_monomorphisms _ (leftHornInclusions_le_leftAnodyne _ hj))
  have hσ₁ : (σ ≫ pullback.fst _ _) ≫ sliceMap r w = A.ι ≫ L ≫ pullback.fst _ _ := by
    have h := congrArg (· ≫ pullback.fst _ _) hσ
    simpa only [Category.assoc, slicePairsMap, pullback.map, pullback.lift_fst] using h
  have hσ₂ : (σ ≫ pullback.snd _ _) ≫ (ihom (Δ[1] : SSet.{u})).map r =
      A.ι ≫ L ≫ pullback.snd _ _ := by
    have h := congrArg (· ≫ pullback.snd _ _) hσ
    simpa only [Category.assoc, slicePairsMap, pullback.map, pullback.lift_snd] using h
  have := rlp_sliceMap hrl w A.ι (MorphismProperty.monomorphisms.infer_property _)
  have sqa : CommSq (σ ≫ pullback.fst _ _) A.ι (sliceMap r w) (L ≫ pullback.fst _ _) := ⟨hσ₁⟩
  let a := sqa.lift
  let g := toHomotopy (σ ≫ pullback.snd _ _)
  let H := toHomotopy (L ≫ pullback.snd _ _)
  have hmap : ∀ {M : SSet.{u}} (f : M ⟶ (ihom (Δ[1] : SSet.{u})).obj W),
      toHomotopy (f ≫ (ihom (Δ[1] : SSet.{u})).map r) = toHomotopy f ≫ r := fun f => by
    rw [toHomotopy, toHomotopy, MonoidalClosed.uncurry_natural_right, Category.assoc]
  obtain ⟨G, hG, hG₀, hG₁, hGA⟩ := exists_cylinder_lift_of_trivialFibrations hr A g τ
    (a ≫ sliceEnd w) H
    (by rw [← comp_source, ← hτ, Category.assoc])
    (by
      rw [← comp_target, Category.assoc, ← pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ sliceEnd w) sqa.fac_left).symm.trans (Category.assoc _ _ _))
    (by rw [← hmap, hσ₂, toHomotopy_comp])
    (by rw [← comp_source, Category.assoc, ← hL])
    ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (sliceMap_sliceEnd r w).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sliceEnd _) sqa.fac_right).trans
        ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·) pullback.condition).trans
          ((Category.assoc _ _ _).symm.trans (comp_target _))))))))
  refine ⟨pullback.lift a (toArrows G)
    (((comp_target _).trans ((congrArg (ι₁ ≫ ·) (toHomotopy_toArrows G)).trans hG₁)).symm),
    pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    exact sqa.fac_left
  · rw [Category.assoc, pullback.lift_snd]
    exact toHomotopy_injective (by rw [toHomotopy_comp, toHomotopy_toArrows, hGA])
  · simp only [slicePairsMap, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    exact sqa.fac_right
  · simp only [slicePairsMap, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    exact toHomotopy_injective (by rw [hmap, toHomotopy_toArrows, hG])
  · rw [slicePairsSource, pullback.lift_snd_assoc, comp_source, toHomotopy_toArrows, hG₀]

/-- **A trivial fibration keeps and reflects pairs that are initial over their sources.** -/
theorem isInitialOver_slicePairsMap_iff (z : (pullback (sliceEnd w) (arrowTarget W)) _⦋0⦌) :
    IsInitialOver (slicePairsSource (r.app _ w)) ((slicePairsMap r w).app _ z) ↔
      IsInitialOver (slicePairsSource w) z := by
  constructor
  · intro h n σ τ hστ hz
    obtain ⟨L, hL, hLτ⟩ := h n (σ ≫ slicePairsMap r w) (τ ≫ r)
      ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (slicePairsMap_source r w)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hστ).trans (Category.assoc _ _ _)))))
      (congrArg ((slicePairsMap r w).app _) hz)
    obtain ⟨l, hl, -, hlτ⟩ := exists_slicePairs_lift hr w _ σ L τ hL.symm hστ hLτ
    exact ⟨l, hl, hlτ⟩
  · intro h n σ τ hστ hz
    let v := boundaryVertex n 0
    let c : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := SSet.const v
    have : Mono c := stdSimplex.isTerminalObj₀.mono_from c
    -- lift the boundary from its vertex `0`
    let A := Subcomplex.range c
    let e : (Δ[0] : SSet.{u}) ≅ (A : SSet.{u}) := asIso (Subcomplex.toRange c)
    have hAv : A.ι = e.inv ≫ c := by
      rw [Iso.eq_inv_comp]
      exact Subcomplex.toRange_ι c
    have hzv : c ≫ σ = SSet.const z ≫ slicePairsMap r w := by
      rw [const_comp, const_comp, hz]
    let τ₀ := (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _) ≫ slicePairsSource w
    have := hr c (MorphismProperty.monomorphisms.infer_property _)
    have sq₀ : CommSq τ₀ c r (σ ≫ slicePairsSource (r.app _ w)) := ⟨by
      rw [reassoc_of% hzv, slicePairsMap_source, Category.assoc]⟩
    obtain ⟨σ', hσ'z, hσ'L, hσ'τ⟩ := exists_slicePairs_lift hr w A (e.inv ≫ SSet.const z) σ
      sq₀.lift (by rw [Category.assoc, hAv, Category.assoc, hzv])
      (by rw [Category.assoc, hAv, Category.assoc, sq₀.fac_left])
      sq₀.fac_right.symm
    have := hr (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      (MorphismProperty.monomorphisms.infer_property _)
    have sq₁ : CommSq (σ' ≫ slicePairsSource w) ∂Δ[n + 1].ι r τ := ⟨by
      rw [Category.assoc, ← slicePairsMap_source, reassoc_of% hσ'L, hστ]⟩
    have hσ'0 : σ'.app _ v = z := by
      have h₁ : c ≫ σ' = SSet.const z := by
        rw [← cancel_epi e.inv, ← Category.assoc, ← hAv, hσ'z]
      rw [const_comp] at h₁
      exact (SSet.yonedaEquiv_const _).symm.trans
        ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _))
    obtain ⟨l, hl, hlτ⟩ := h n σ' sq₁.lift sq₁.fac_left.symm hσ'0
    refine ⟨l ≫ slicePairsMap r w, by rw [reassoc_of% hl, hσ'L], ?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (slicePairsMap_source r w)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hlτ).trans sq₁.fac_right)))

end InfinityCat.LeftLocalization
