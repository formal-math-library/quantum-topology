/-
The two halves of the boundary of the trivial exterior, with their free and winding coordinates.
-/
import Canon.Lemmas.Braid.PlatExterior.FrontierLoops
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.HomologyCylinder.HalvesGeneration
import Canon.Lemmas.HomologyCylinder.TrivialHalves

/-!
# The boundary data of the realisation

The boundary `B` of the exterior of the trivial plat on `2 g` places is two copies of
`Σ = Σ_{g,1}` glued along the circle.  Carried to the base point at the bottom, the projection to
the slice is one bijection of fundamental groups on both copies, and the seams are killed by it
and wind once around their tubes.

## Main results

* `Braid.PlatExterior.bijective_map_solidToSlice`: the solid has the loops of the slice.
* `HomologyCylinder.exists_boundaryData`: the data.
-/

noncomputable section

open Set Topology TopManifold
open scoped unitInterval

namespace Braid.PlatExterior

variable {n : ℕ}

/-- The projection of the solid to the slice. -/
def solidToSlice (n : ℕ) : C(↥(solid n), ↥(slice n)) :=
  ⟨fun x => ⟨x.1.1, x.2.1⟩, by fun_prop⟩

/-- The solid has the fundamental group of the slice. -/
theorem bijective_map_solidToSlice (x : ↥(solid n)) :
    Function.Bijective (FundamentalGroup.map (solidToSlice n) x) := by
  let r : C(↥(slice n), ↥(solid n)) := ⟨fun q => ⟨((q : ℂ), x.1.2), q.2, x.2.2⟩, by fun_prop⟩
  have hr : r (solidToSlice n x) = x := Subtype.ext rfl
  have hmem : ∀ (s : I) (v : ↥(solid n)),
      (1 - (s : ℝ)) * x.1.2 + (s : ℝ) * v.1.2 ∈ Icc (-2 : ℝ) 2 := fun s v =>
    convex_Icc (-2 : ℝ) 2 x.2.2 v.2.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
  have h₁ : (r.comp (solidToSlice n)).HomotopicRel (ContinuousMap.id _) {x} := by
    refine ⟨{
      toFun := fun p => ⟨(p.2.1.1, (1 - (p.1 : ℝ)) * x.1.2 + (p.1 : ℝ) * p.2.1.2),
        p.2.2.1, hmem p.1 p.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun v => Subtype.ext (Prod.ext rfl (by simp [r]))
      map_one_left := fun v => Subtype.ext (Prod.ext rfl (by simp))
      prop' := fun s v hv => ?_ }⟩
    rw [mem_singleton_iff] at hv
    subst hv
    refine Subtype.ext (Prod.ext rfl ?_)
    show (1 - (s : ℝ)) * v.1.2 + (s : ℝ) * v.1.2 = v.1.2
    ring
  have h₂ : ((solidToSlice n).comp r).HomotopicRel (ContinuousMap.id _) {solidToSlice n x} := by
    rw [show (solidToSlice n).comp r = ContinuousMap.id _ from ContinuousMap.ext fun q => rfl]
    exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩
  have h := FundamentalGroup.bijective_mapOfEq_of_homotopicRel (solidToSlice n) r rfl hr h₁ h₂
  rwa [show ⇑(FundamentalGroup.mapOfEq (solidToSlice n) rfl) =
    FundamentalGroup.map (solidToSlice n) x from
      funext (FundamentalGroup.mapOfEq_rfl_apply _)] at h

end Braid.PlatExterior

namespace HomologyCylinder

open Braid.PlatExterior

variable {g : ℕ}

/-- **The boundary data of the realisation.** For a free structure `e` of the slice: two halves of
the boundary of the trivial exterior and a path to the base point at the bottom, such that the
value of `e` after the projection is one bijection `J` on both halves, every exponent vector is
the winding of a loop with trivial value, and the halves generate modulo commutators. -/
theorem exists_boundaryData (hg : 1 ≤ g) (S : Surface.OneBoundary g) (hm : 1 ≤ 2 * g)
    (e : FundamentalGroup ↥(slice (2 * g)) (sliceBase hm) ≃* FreeGroup (Fin (2 * g))) :
    ∃ (jp jm : C(S.carrier, ↥(frontier (solid (2 * g)))))
      (he : ∀ x ∈ S.boundary, jp x = jm x)
      (p : Path (jp S.basepoint) (bottomFace (2 * g) (sliceBase hm)))
      (J : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin (2 * g))),
      IsEmbedding jp ∧ IsEmbedding jm ∧ range jp ∪ range jm = univ ∧
      range jp ∩ range jm = jp '' S.boundary ∧
      (∀ x, e (FundamentalGroup.map (projSlice (2 * g)) _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map jp S.basepoint x))) = J x) ∧
      (∀ x, e (FundamentalGroup.map (projSlice (2 * g)) _
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm x))) = J x) ∧
      (∀ d, ∃ c, e (FundamentalGroup.map (projSlice (2 * g)) _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath p c)) = 1 ∧
        windingHom hm (FundamentalGroup.fundamentalGroupMulEquivOfPath p c) = d) ∧
      ∀ c, ∃ u v, c⁻¹ * (FundamentalGroup.map jp S.basepoint u *
          FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm v) ∈
        _root_.commutator (FundamentalGroup ↥(frontier (solid (2 * g))) (jp S.basepoint)) := by
  obtain ⟨jp', jm', hb, hjp', hjm', hcov, hint, he', hmap, hbij⟩ := S.exists_trivialHalves hg
  set B := ↥(frontier (solid (2 * g))) with hB
  have hp' : ∀ x, (jp' x : ℂ × ℝ) ∈ frontier (solid (2 * g)) := fun x =>
    hcov.subset (Or.inl ⟨x, rfl⟩)
  have hm' : ∀ x, (jm' x : ℂ × ℝ) ∈ frontier (solid (2 * g)) := fun x =>
    hcov.subset (Or.inr ⟨x, rfl⟩)
  let jp : C(S.carrier, B) := ⟨fun x => ⟨jp' x, hp' x⟩, by fun_prop⟩
  let jm : C(S.carrier, B) := ⟨fun x => ⟨jm' x, hm' x⟩, by fun_prop⟩
  let ι : C(B, ↥(solid (2 * g))) :=
    ⟨fun z => ⟨z.1, ⟨(mem_frontier_solid_iff.1 z.2).1, (mem_frontier_solid_iff.1 z.2).2.1⟩⟩,
      by fun_prop⟩
  have hιi : Function.Injective ι := fun z z' h =>
    Subtype.ext (congrArg (fun v : ↥(solid (2 * g)) => (v : ℂ × ℝ)) h)
  have he : ∀ x ∈ S.boundary, jp x = jm x := fun x hx => hιi (Subtype.ext (congrArg _ (he' x hx)))
  have hjp : IsEmbedding jp := IsEmbedding.of_comp jp.continuous ι.continuous hjp'
  have hjm : IsEmbedding jm := IsEmbedding.of_comp jm.continuous ι.continuous hjm'
  have hcover : range jp ∪ range jm = univ := eq_univ_of_forall fun z => by
    rcases hcov.symm.subset (show ι z ∈ Subtype.val ⁻¹' frontier (solid (2 * g)) from z.2) with
      ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨x, hιi hx⟩
    · exact Or.inr ⟨x, hιi hx⟩
  have hinter : range jp ∩ range jm = jp '' S.boundary := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      obtain ⟨z, hz, hzx⟩ := hint.subset ⟨⟨x, rfl⟩, y, congrArg ι hy⟩
      exact ⟨z, hz, hιi hzx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, x, (he x hx).symm⟩
  have hps : PathConnectedSpace B :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_frontier_solid hm)
  let p : Path (jp S.basepoint) (bottomFace (2 * g) (sliceBase hm)) :=
    PathConnectedSpace.somePath _ _
  -- the projection on the two halves
  have hsplit : ∀ c, FundamentalGroup.map (projSlice (2 * g)) (jp S.basepoint) c =
      FundamentalGroup.map (solidToSlice (2 * g)) (jp' S.basepoint)
        (FundamentalGroup.map ι (jp S.basepoint) c) := fun c =>
    FundamentalGroup.map_comp_apply (solidToSlice (2 * g)) ι _ c
  have hjpc : ∀ x, FundamentalGroup.map ι (jp S.basepoint) (FundamentalGroup.map jp S.basepoint x) =
      FundamentalGroup.map jp' S.basepoint x := fun x =>
    (FundamentalGroup.map_comp_apply ι jp S.basepoint x).symm
  have hjmc : ∀ x, FundamentalGroup.map ι (jp S.basepoint)
      (FundamentalGroup.mapOfEq jm (he _ S.basepoint_mem).symm x) =
        FundamentalGroup.map jp' S.basepoint x := fun x => by
    rw [← FundamentalGroup.mapOfEq_rfl_apply ι, ← MonoidHom.comp_apply,
      FundamentalGroup.mapOfEq_comp jm ι (he _ S.basepoint_mem).symm rfl hb]
    exact DFunLike.congr_fun hmap x
  let J₀ : FundamentalGroup S.carrier S.basepoint →* FreeGroup (Fin (2 * g)) :=
    e.toMonoidHom.comp ((FundamentalGroup.map (projSlice (2 * g)) _).comp
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
        (FundamentalGroup.map jp S.basepoint)))
  have hval : ∀ c, e (FundamentalGroup.map (projSlice (2 * g)) _
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p c)) =
        e (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map (projSlice (2 * g)).continuous)
          (FundamentalGroup.map (solidToSlice (2 * g)) (jp' S.basepoint)
            (FundamentalGroup.map ι (jp S.basepoint) c))) := fun c => by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hsplit]
  have hJ : Function.Bijective J₀ := by
    have h : ⇑J₀ = e ∘ FundamentalGroup.fundamentalGroupMulEquivOfPath
        (p.map (projSlice (2 * g)).continuous) ∘
          FundamentalGroup.map (solidToSlice (2 * g)) (jp' S.basepoint) ∘
            FundamentalGroup.map jp' S.basepoint := funext fun x => by
      refine (hval _).trans ?_
      rw [hjpc]
      rfl
    rw [h]
    exact e.bijective.comp ((MulEquiv.bijective _).comp
      ((bijective_map_solidToSlice _).comp hbij))
  refine ⟨jp, jm, he, p, MulEquiv.ofBijective J₀ hJ, hjp, hjm, hcover, hinter, fun x => rfl,
    fun x => ?_, fun d => ?_, fun c => ?_⟩
  · rw [hval, hjmc, ← hjpc, ← hval]
    rfl
  · -- the seams give all windings
    let K := (FundamentalGroup.map (projSlice (2 * g)) (bottomFace (2 * g) (sliceBase hm))).ker.map
      (windingHom hm)
    have hd : d ∈ K := by
      have hd' : d = ∏ a, Multiplicative.ofAdd (Pi.single a (1 : ℤ)) ^ d.toAdd a := by
        refine Multiplicative.toAdd.injective (funext fun b => ?_)
        simp [Pi.single_apply]
      rw [hd']
      exact Subgroup.prod_mem _ fun a _ => K.zpow_mem
        ⟨seamLoop hm a, MonoidHom.mem_ker.2 (projSlice_seamAt hm _ _), windingHom_seamLoop hm a⟩ _
    obtain ⟨c₀, hc₀, rfl⟩ := hd
    refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm c₀, ?_, ?_⟩
    · rw [MulEquiv.apply_symm_apply, MonoidHom.mem_ker.1 hc₀]
      exact map_one e
    · rw [MulEquiv.apply_symm_apply]
  · exact Surface.OneBoundary.exists_inv_mul_mem_commutator jp jm hjp hjm hcover hinter he c

end HomologyCylinder
