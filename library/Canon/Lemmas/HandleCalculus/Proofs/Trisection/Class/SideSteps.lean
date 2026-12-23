/-
Pieces built over sides of a copy of a level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.FlowsOff
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BuiltSide
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Side

/-!
# Pieces over sides in a copy of a level

A regular open side in a copy of a level, containing the points whose orbits end at zeros of index
two, has built pieces.  They depend only on the side and are carried when the side is moved by
flows off a set which contains these points.

## Main results

* `HandleCalculus.Trisect.exists_isBuiltOver`: existence.
* `HandleCalculus.Trisect.IsBuiltOver.isCarried`: they depend only on the side.
* `HandleCalculus.Trisect.IsBuiltOver.isCarried_of_flowsOff`: moving the side.
-/

noncomputable section

open Set Filter Function Canon Bridge.HeegaardStable HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
  {A : Corner M} {N : ClosedOrientedManifold 3} {κ : N.carrier → M} {U V D : Set N.carrier}
  {T T' : Fin 3 → Set M} [T2Space M] [CompactSpace M]

/-- Two transverse functions with the same negative sides in a level have the same zeros there. -/
theorem eq_zero_of_neg_iff (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {ν μ : M → ℝ}
    (hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν) (hμ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ μ)
    (hneg : ∀ y, h y = 0 → (μ y < 0 ↔ ν y < 0)) {x : M} (hx : h x = 0) (hνx : ν x = 0)
    (hi : LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) ν x]) : μ x = 0 := by
  obtain ⟨-, w, -, -, hw, hw1⟩ := exists_dual_of_linearIndependent_pair hi
  obtain ⟨γ, hγ0, hγc, hγh, hγd⟩ := exists_curve_in_level hh hφ hx hw
  have hνγ := hasDerivAt_iff_tendsto_slope.1 (hw1 ▸ hγd ν hν)
  refine le_antisymm ?_ (not_lt.1 fun hlt => hνx.not_lt ((hneg x hx).1 hlt))
  have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t (ht : t < (0 : ℝ)) => ht.ne
  have ht : Tendsto (fun t => μ (γ t)) (𝓝[<] 0) (𝓝 (μ x)) :=
    ((hμ.continuous.continuousAt.comp hγc).tendsto.mono_left nhdsWithin_le_nhds).congr' .rfl
      |>.trans (by simp [hγ0])
  refine le_of_tendsto ht ?_
  filter_upwards [(hνγ.mono_left hle).eventually (eventually_gt_nhds one_pos),
    hγh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hth (ht0 : t < 0)
  simp only [slope_def_field, hγ0, hνx, sub_zero] at ht
  exact ((hneg _ hth).2 (by
    by_contra hn
    exact ht.not_ge (div_nonpos_of_nonneg_of_nonpos (not_lt.1 hn) ht0.le))).le

/-- **Built pieces depend only on the open side.** -/
theorem IsBuilt.isCarried_of_neg_eq {ν μ v w : M → ℝ} (hT : IsBuilt X φ ⟨h, ν, v⟩ T)
    (hT' : IsBuilt X φ ⟨h, μ, w⟩ T') (hneg : ∀ x, h x = 0 → (μ x < 0 ↔ ν x < 0))
    (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  have hh : IsFlowCut X h := hT.1.cut_level.isFlowCut ()
  have hφ := (hT.1.flow ()).isFlow
  have hν : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν := hT.1.rated_side.contMDiff ()
  have hμ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ μ := hT'.1.rated_side.contMDiff ()
  exact IsBuilt.isCarried_of_sign_eq hT hT' (fun x hx => ⟨hneg x hx,
    fun h0 => eq_zero_of_neg_iff hh hφ hμ hν (fun y hy => (hneg y hy).symm) hx h0
      (hT'.1.indep () x hx h0),
    fun h0 => eq_zero_of_neg_iff hh hφ hν hμ hneg hx h0 (hT.1.indep () x hx h0)⟩) o

/-- Pieces built over one side are carried. -/
theorem IsBuiltOver.isCarried (hκ : IsLevelCopy κ h) (hT : IsBuiltOver X φ h κ U T)
    (hT' : IsBuiltOver X φ h κ U T') (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  obtain ⟨ν, v, hT, hν⟩ := hT
  obtain ⟨μ, w, hT', hμ⟩ := hT'
  refine IsBuilt.isCarried_of_neg_eq hT hT' (fun x hx => ?_) o
  obtain ⟨q, rfl⟩ : x ∈ range κ := hκ.range_eq.symm ▸ hx
  exact (hμ q).trans (hν q).symm

/-- A regular side with the orbits to zeros of index two starting in it has built pieces. -/
theorem exists_isBuiltOver [Nonempty N.carrier] (hA : A.IsOf X φ) (hκ : IsLevelCopy κ A.level)
    (hU : IsRegularSide U) (hK : ∀ q, κ q ∈ twoSet X φ A.level → q ∈ U) :
    ∃ T, IsBuiltOver X φ A.level κ U T := by
  obtain ⟨k, hk, hreg, rfl⟩ := hU
  have hh : IsFlowCut X A.level := hA.cut_level.isFlowCut ()
  obtain ⟨ν, hνs, hν⟩ := hκ.exists_extension hh (hA.flow ()).isFlow
    (u := fun _ => k) (hk.comp contMDiff_snd)
  have hν0 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ν 0) := hνs.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨v, T, hT⟩ := exists_isBuilt_of_side hA hh hν0 (hA.level_neg_iff ())
    (fun x hx hx0 => hκ.linearIndependent_extension hh hν0 (hν 0) hreg hx hx0)
    fun y q hy hq ht => by
      obtain ⟨p, rfl⟩ : y ∈ range κ := hκ.range_eq.symm ▸ hy
      rw [hν 0 p]
      exact hK p ⟨hy, q, hq, ht⟩
  exact ⟨T, ν 0, v, hT, fun q => by rw [hν 0 q]; rfl⟩

/-- **Pieces are carried when the side is moved by flows off a set holding the orbits to zeros of
index two.** -/
theorem IsBuiltOver.isCarried_of_flowsOff [Nonempty N.carrier] (hA : A.IsOf X φ)
    (hκ : IsLevelCopy κ A.level) (hK : ∀ q, κ q ∈ twoSet X φ A.level → q ∈ D)
    (hU : IsRegularSide U) (hDU : D ⊆ U) (hUV : IsFlowMovableOff 3 D U V)
    (hT : IsBuiltOver X φ A.level κ U T) (hT' : IsBuiltOver X φ A.level κ V T')
    (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  have hh : IsFlowCut X A.level := hA.cut_level.isFlowCut ()
  suffices key : IsRegularSide V ∧ D ⊆ V ∧
      ∀ T', IsBuiltOver X φ A.level κ V T' → IsCarried o T T' from key.2.2 T' hT'
  clear hT'
  induction hUV with
  | refl => exact ⟨hU, hDU, fun T' hT' => hT.isCarried hκ hT' o⟩
  | @tail B C _ hstep ih =>
    obtain ⟨ψ, Z, hZ, hψ, hZD, rfl⟩ := hstep
    obtain ⟨hB, hDB, ih⟩ := ih
    have hfix : ∀ q ∈ D, ∀ t, ψ t q = q := fun q hq t =>
      hψ.eq_self_of_field_eq_zero hZ (hZD q hq).self_of_nhds t
    let Φ : ℝ → N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier := fun t =>
      { toFun := ψ t
        invFun := ψ (-t)
        left_inv := fun x => by rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
        right_inv := fun x => by rw [← hψ.map_add, add_neg_cancel, hψ.map_zero]
        contMDiff_toFun := hψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := hψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id) }
    have hDΦ : ∀ t, D ⊆ Φ t '' B := fun t q hq => ⟨q, hDB hq, hfix q hq t⟩
    refine ⟨hB.image (Φ 1), hDΦ 1, fun T' hT' => ?_⟩
    obtain ⟨T₁, hT₁⟩ := exists_isBuiltOver hA hκ hB fun q hq => hDB (hK q hq)
    refine (ih T₁ hT₁).trans ?_
    obtain ⟨k, hk, hreg, rfl⟩ := hB
    obtain ⟨ν₁, v₁, hb₁, hν₁⟩ := hT₁
    obtain ⟨μ, w, hb', hμ⟩ := hT'
    obtain ⟨ν, hνs, hν⟩ := hκ.exists_extension hh (hA.flow ()).isFlow
      (u := fun t q => k (ψ (-t) q)) (hk.comp (hψ.contMDiff.comp
        ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
    have hν' : ∀ t, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ν t) := fun t =>
      hνs.comp (contMDiff_const.prodMk contMDiff_id)
    have hindep : ∀ t x, A.level x = 0 → ν t x = 0 → LinearIndependent ℝ
        ![differential (𝓡 4) 𝓘(ℝ, ℝ) A.level x, differential (𝓡 4) 𝓘(ℝ, ℝ) (ν t) x] :=
      fun t x hx hx0 => hκ.linearIndependent_extension hh (hν' t) (hν t)
        (fun q hq e => hreg _ hq
          ((isCriticalPoint_comp_diffeomorph_iff (g := k) (Φ t).symm).1
            ⟨(hk.comp (Φ t).symm.contMDiff).mdifferentiableAt (by simp), e⟩).2) hx hx0
    have hneg : ∀ t y q, A.level y = 0 → IsLinearZero X q 2 →
        Tendsto (fun s => φ s y) atTop (𝓝 q) → ν t y < 0 := fun t y q hy hq ht => by
      obtain ⟨p, rfl⟩ : y ∈ range κ := hκ.range_eq.symm ▸ hy
      have hp := hK p ⟨hy, q, hq, ht⟩
      rw [hν, hfix p hp]
      exact hDB hp
    obtain ⟨v₀, S₀, hS₀⟩ := exists_isBuilt_of_side hA hh (hν' 0) (hA.level_neg_iff ())
      (hindep 0) (hneg 0)
    obtain ⟨v₂, S₂, hS₂⟩ := exists_isBuilt_of_side hA hh (hν' 1) (hA.level_neg_iff ())
      (hindep 1) (hneg 1)
    have hmem : ∀ {μ' : M → ℝ} (t : ℝ), (∀ q, μ' (κ q) < 0 ↔ k (ψ (-t) q) < 0) →
        ∀ x, A.level x = 0 → (μ' x < 0 ↔ ν t x < 0) := fun {μ'} t he x hx => by
      obtain ⟨p, rfl⟩ : x ∈ range κ := hκ.range_eq.symm ▸ hx
      rw [he, hν]
    refine ((IsBuilt.isCarried_of_neg_eq hb₁ hS₀ (fun x hx => (hmem 0 (fun q => ?_) x hx).symm)
      o).trans (IsBuilt.isCarried_family (H := fun _ => A.level) (N := ν)
        (hh.contMDiff.comp contMDiff_snd) hνs (fun _ _ => hh) (fun _ _ => hA.level_neg_iff ())
        (fun t _ => hindep t) (fun t _ => hneg t) hS₀ hS₂ o)).trans
      (IsBuilt.isCarried_of_neg_eq hS₂ hb' (hmem 1 fun q => ?_) o)
    · rw [neg_zero, hψ.map_zero]
      exact hν₁ q
    · exact (hμ q).trans (mem_image_equiv (f := (Φ 1).toEquiv) (S := {q | k q < 0}))

end HandleCalculus.Trisect

end
