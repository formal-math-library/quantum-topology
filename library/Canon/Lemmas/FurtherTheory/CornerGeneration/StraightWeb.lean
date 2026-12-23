/-
Webs whose edges are straight near their ends on the walls.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.StraightEnd

/-!
# Webs which are straight near the walls

Every web in a strip is isotopic to one whose edges run near their ends on the walls along lines
perpendicular to the walls, at different heights.

## Main results

* `FurtherTheory.CornerGeneration.exists_straight_end`: one end.
* `FurtherTheory.CornerGeneration.exists_isotopic_straight`: all ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **Straightening an edge near an end on a wall.** -/
theorem exists_straight_end (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n} (hW : IsDrawing W c e s) (j₀ : Fin nE)
    (bb : Bool) (hx : (endFrame e (j₀, bb)).proj.1 ∈ (𝓡∂ 2).boundary S) {K : Set ℝ}
    (hK : K.Finite) :
    ∃ (g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (W' : FramedWeb (𝓡∂ 2) S n)
      (y k ε : ℝ), IsDrawing W' c (update e j₀ g) s ∧ W.Isotopic W' ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ |t - endTime bb| → g t = e j₀ t) ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
        k ∉ K ∧ (g (endTime bb)).proj.1 = (endFrame e (j₀, bb)).proj.1 ∧
        IsStraightEnd X Y g bb y k ε := by
  obtain ⟨g₁, W₁, β, η, hW₁, hiso₁, hη, hη2, hproj, hout₁, hv⟩ :=
    exists_vertical_end h hM hW j₀ bb hx
  have hend : (endFrame (update e j₀ g₁) (j₀, bb)).proj = (endFrame e (j₀, bb)).proj := by
    simp only [endFrame, update_self]
    exact hproj _ (endTime_mem_Icc bb)
  obtain ⟨g, W', y, k, ε, hW', hiso, hout, hε, hε2, hk, hg, hs⟩ :=
    exists_straight_of_vertical h hM hW₁ j₀ bb (by rw [hend]; exact hx) hη hη2
      (by simpa only [update_self, hend] using hv) hK
  rw [update_idem] at hW'
  refine ⟨g, W', y, k, ε, hW', .trans _ _ _ hiso₁ hiso, fun t ht h1 => ?_, hε, hε2, hk,
    hg.trans (by rw [hend]), hs⟩
  rw [hout t ht h1, update_self, hout₁ t ht h1]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Changes near the other end do not matter. -/
theorem IsStraightEnd.congr {F F' : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {b : Bool}
    {y k ε : ℝ} (h : IsStraightEnd X Y F b y k ε) (hε : 0 < ε)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime b| < ε → F' t = F t) :
    IsStraightEnd X Y F' b y k ε := fun t ht h1 => by
  have hb : F' (endTime b) = F (endTime b) := hF _ (endTime_mem_Icc b) (by simpa using hε)
  have h2 : edgeCoord X Y F' =ᶠ[𝓝[Icc 0 1] t] edgeCoord X Y F := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt
      (continuous_id.sub continuous_const).abs continuous_const).mem_nhds h1)] with r hr hr'
    exact congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => coord X Y z.proj)
      (hF r hr hr')
  rw [h2.self_of_nhdsWithin ht, hF t ht h1, hb, h2.derivWithin_eq (h2.self_of_nhdsWithin ht)]
  exact h t ht h1

/-- Every web is isotopic to one whose edges are straight near their ends on the walls, at different
heights. -/
theorem exists_isotopic_straight (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    (W : FramedWeb (𝓡∂ 2) S n) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
      (W' : FramedWeb (𝓡∂ 2) S n) (y k ε : Fin nE × Bool → ℝ),
      IsDrawing W' c e s ∧ W.Isotopic W' ∧
      (∀ x, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S →
        0 < ε x ∧ ε x ≤ 1 / 2 ∧ IsStraightEnd X Y (e x.1) x.2 (y x) (k x) (ε x)) ∧
      InjOn k {x | (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S} := by
  classical
  obtain ⟨nC, nE, c, e₀, s, hW⟩ := W.exists_param
  suffices key : ∀ F : Finset (Fin nE × Bool),
      ∃ (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (W' : FramedWeb (𝓡∂ 2) S n) (y k ε : Fin nE × Bool → ℝ),
        IsDrawing W' c e s ∧ W.Isotopic W' ∧
        (∀ x, (endFrame e x).proj.1 = (endFrame e₀ x).proj.1) ∧
        (∀ x ∈ F, (endFrame e₀ x).proj.1 ∈ (𝓡∂ 2).boundary S →
          0 < ε x ∧ ε x ≤ 1 / 2 ∧ IsStraightEnd X Y (e x.1) x.2 (y x) (k x) (ε x)) ∧
        InjOn k {x | x ∈ F ∧ (endFrame e₀ x).proj.1 ∈ (𝓡∂ 2).boundary S} by
    obtain ⟨e, W', y, k, ε, hW', hiso, hend, hs, hk⟩ := key Finset.univ
    refine ⟨nC, nE, c, e, s, W', y, k, ε, hW', hiso, fun x hx => ?_, fun x hx z hz hxz => ?_⟩
    · rw [hend] at hx
      exact hs x (Finset.mem_univ x) hx
    · rw [mem_ofPred_eq, hend] at hx hz
      exact hk ⟨Finset.mem_univ x, hx⟩ ⟨Finset.mem_univ z, hz⟩ hxz
  intro F
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨e₀, W, fun _ => 0, fun _ => 0, fun _ => 0, hW, .refl _, fun _ => rfl,
      fun x hx => absurd hx (Finset.notMem_empty x),
      fun x hx => absurd hx.1 (Finset.notMem_empty x)⟩
  | insert x F hxF ih =>
    obtain ⟨e, W', y, k, ε, hW', hiso, hend, hs, hk⟩ := ih
    by_cases hx : (endFrame e₀ x).proj.1 ∈ (𝓡∂ 2).boundary S
    · obtain ⟨j₀, bb⟩ := x
      obtain ⟨g, W'', y₀, k₀, ε₀, hW'', hiso', hout, hε, hε2, hkK, hg, hs'⟩ :=
        exists_straight_end h hM hW' j₀ bb (by rw [hend]; exact hx)
          (K := k '' F) (F.finite_toSet.image k)
      refine ⟨update e j₀ g, W'', update y (j₀, bb) y₀, update k (j₀, bb) k₀,
        update ε (j₀, bb) ε₀, hW'', .trans _ _ _ hiso hiso', fun z => ?_, fun z hz hzb => ?_,
        fun z hz z' hz' hzz' => ?_⟩
      · rcases eq_or_ne z (j₀, bb) with rfl | h1
        · simp only [endFrame, update_self]
          exact hg.trans (hend _)
        · rw [endFrame_update_of_ne (by norm_num) hout h1, hend]
      · rcases eq_or_ne z (j₀, bb) with rfl | h1
        · simp only [update_self]
          exact ⟨hε, hε2, hs'⟩
        · simp only [update_of_ne h1]
          obtain ⟨k1, k2, k3⟩ := hs z (Finset.mem_of_mem_insert_of_ne hz h1) hzb
          refine ⟨k1, k2, k3.congr k1 fun t ht h2 => ?_⟩
          rcases eq_or_ne z.1 j₀ with h3 | h3
          · rw [h3, update_self]
            refine hout t ht ?_
            have h4 : z.2 ≠ bb := fun h4 => h1 (Prod.ext h3 h4)
            have h5 := abs_endTime_sub h4
            have h6 := abs_sub_le (endTime z.2) t (endTime bb)
            rw [abs_sub_comm (endTime z.2) t] at h6
            linarith
          · rw [update_of_ne h3]
      · rcases eq_or_ne z (j₀, bb) with rfl | h1 <;> rcases eq_or_ne z' (j₀, bb) with rfl | h2
        · rfl
        · rw [update_self, update_of_ne h2] at hzz'
          exact absurd ⟨z', Finset.mem_of_mem_insert_of_ne hz'.1 h2, hzz'.symm⟩ hkK
        · rw [update_self, update_of_ne h1] at hzz'
          exact absurd ⟨z, Finset.mem_of_mem_insert_of_ne hz.1 h1, hzz'⟩ hkK
        · rw [update_of_ne h1, update_of_ne h2] at hzz'
          exact hk ⟨Finset.mem_of_mem_insert_of_ne hz.1 h1, hz.2⟩
            ⟨Finset.mem_of_mem_insert_of_ne hz'.1 h2, hz'.2⟩ hzz'
    · refine ⟨e, W', y, k, ε, hW', hiso, hend, fun z hz hzb => ?_, fun z hz z' hz' hzz' => ?_⟩
      · exact hs z (Finset.mem_of_mem_insert_of_ne hz fun h1 => hx (h1 ▸ hzb)) hzb
      · exact hk ⟨Finset.mem_of_mem_insert_of_ne hz.1 fun h1 => hx (h1 ▸ hz.2), hz.2⟩
          ⟨Finset.mem_of_mem_insert_of_ne hz'.1 fun h1 => hx (h1 ▸ hz'.2), hz'.2⟩ hzz'

end FurtherTheory.CornerGeneration
