/-
The framed manifold which is glued from the halves of the open book with trivial monodromy.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GluedFrame
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedFrame

/-!
# Turned gluings

The two halves of the open book with trivial monodromy are glued along the slab about the page `0`
by the end of an isotopy of the page.  The framing of the lower half and the turned framing of the
upper half are a framing of the glued manifold.

## Main definitions

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurnedGluing D Ψ ε G N j₁ j₂ k F`: the
  manifold `N` with the framing `F` is glued in this way.

## Main results

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.exists_isTurnedGluing`: such manifolds
  exist.
* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurnedGluing.exists_inclusion`: outside
  the slab the two inclusions are one map.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FarFloer.Contact (spaceCoord)
open Manifold.SpunDomain (Space)

noncomputable section

namespace FurtherProofs.KuperbergHennings.TrivialBookDiagram

variable {n : ℕ}

/-- The closed manifold `N` with the function `k` and the framing `F` is glued from the two halves
of the open book with trivial monodromy by the end of the isotopy `Ψ` of the page, with the
inclusions `j₁` of the lower half and `j₂` of the upper half, whose framing is turned by `G`. -/
structure IsTurnedGluing (D : TrivialBookDiagram n) (Ψ : PageIsotopy n) (ε : ℝ)
    (G : D.space.carrier → Space ≃ₗ[ℝ] Space) (N : BordismB.ClosedOrientedManifold 3)
    (j₁ j₂ : D.space.carrier → N.carrier) (k : N.carrier → ℝ)
    (F : (q : N.carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) q) : Prop where
  /-- The height of the slab is positive. -/
  pos : 0 < ε
  /-- The slab is in the slab of the open book. -/
  lt : ε < D.height
  /-- The framing of the upper half is turned. -/
  isTurn : D.IsTurn Ψ ε G
  /-- The manifold is glued by the isotopy. -/
  isLevelGluing : IsLevelGluing D.space N D.level (ε / 2) (D.twist Ψ) j₁ j₂ k
  /-- The frames are a framing. -/
  isFraming : Manifold.IsFraming N.orientation F
  /-- The framing of the lower half. -/
  frame_fst : ∀ y, D.level y < ε / 2 → ∀ v, F (j₁ y) v = mfderiv (𝓡 3) (𝓡 3) j₁ y (D.frame y v)
  /-- The framing of the upper half. -/
  frame_snd : ∀ y, -(ε / 2) < D.level y → ∀ v,
    F (j₂ y) v = mfderiv (𝓡 3) (𝓡 3) j₂ y ((G y).trans (D.frame y) v)

variable (D : TrivialBookDiagram n) (Ψ : PageIsotopy n)

/-- The lower circles are on the surface. -/
theorem level_lower (i : Fin n) (z : Circle) : D.level (D.lower i z) = 0 :=
  le_antisymm (D.isHeegaardDiagram.lower_subset i (mem_range_self z)).1
    (D.isHeegaardDiagram.lower_subset i (mem_range_self z)).2

/-- The upper circles are on the surface. -/
theorem level_upper (i : Fin n) (z : Circle) : D.level (D.upper i z) = 0 :=
  le_antisymm (D.isHeegaardDiagram.upper_subset i (mem_range_self z)).1
    (D.isHeegaardDiagram.upper_subset i (mem_range_self z)).2

/-- The action of the monodromy is a diffeomorphism of thin slabs. -/
theorem isSlabMap_twist {d : ℝ} (hd : d ≤ D.height) : IsSlabMap D.space D.level d (D.twist Ψ)
    (slabTwist D.slabChart D.region D.height (Ψ.inv 1)) := by
  have h := D.isSlabChart.isSlabMap D.contMDiff_level.continuous (isCompact_movedPart n)
    D.movedPart_subset (fun p hp => Ψ.toFun_one_of_notMem hp) (Ψ.contDiff_toFun_apply 1)
    (Ψ.contDiff_inv_apply 1) (Ψ.inv_toFun 1) (Ψ.toFun_inv 1) (Ψ.det_fderiv_pos 1)
    (Ψ.det_fderiv_inv_pos 1)
  exact ⟨fun y hy => h.1 y (hy.trans_le hd), fun y hy => h.2 y (hy.trans_le hd),
    fun y hy => h.3 y (hy.trans_le hd), fun y hy => h.4 y (hy.trans_le hd),
    fun y hy => h.5 y (hy.trans_le hd), fun y hy => h.6 y (hy.trans_le hd),
    fun y hy => h.7 y (hy.trans_le hd)⟩

/-- **The halves of the open book with trivial monodromy can be glued** by every isotopy of the
page, and the framing can be turned within every thin slab. -/
theorem exists_isTurnedGluing (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε < D.height) :
    ∃ G N j₁ j₂ k F, D.IsTurnedGluing Ψ ε G N j₁ j₂ k F := by
  obtain ⟨G, hG⟩ := D.exists_isTurn Ψ hε hε'
  have hy₀ := D.level_lower ⟨0, hn⟩ 1
  have hs := D.isSlabMap_twist Ψ (d := ε / 2) (by linarith)
  obtain ⟨N, j₁, j₂, k, H⟩ := hs.exists_isLevelGluing D.contMDiff_level (half_pos hε) hy₀
  obtain ⟨F, hF, hF₁, hF₂⟩ := H.exists_isFraming hs D.contMDiff_level.continuous (half_pos hε)
    D.isFraming (isFraming_trans D.isFraming hG.continuous hG.det_pos)
    fun y hy v => hG.mfderiv_twist hε hε' hy.le v
  exact ⟨G, N, j₁, j₂, k, F, hε, hε', hG, H, hF, hF₁, hF₂⟩

variable {D Ψ} {ε : ℝ} {G : D.space.carrier → Space ≃ₗ[ℝ] Space}
  {N : BordismB.ClosedOrientedManifold 3} {j₁ j₂ : D.space.carrier → N.carrier} {k : N.carrier → ℝ}
  {F : (q : N.carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

/-- **Outside the slab the two inclusions are one map** of the open book with trivial monodromy. -/
theorem IsTurnedGluing.exists_inclusion (H : D.IsTurnedGluing Ψ ε G N j₁ j₂ k F) :
    ∃ (J : D.space.carrier → N.carrier) (U : Set D.space.carrier), IsOpen U ∧
      (D.slabChart '' slabBox (movedPart n) D.height)ᶜ ⊆ U ∧
      (∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ J y) ∧ InjOn J U ∧
      (∀ y ∈ U, D.space.orientation.PreservesAt N.orientation J y) ∧
      (∀ y ∈ U, ∀ v, F (J y) v = mfderiv (𝓡 3) (𝓡 3) J y (D.frame y v)) ∧
      (∀ y ∈ U, k (J y) = D.level y) ∧ (∀ y ∈ U, D.level y ≤ 0 → J y = j₁ y) ∧
      ∀ y ∈ U, 0 ≤ D.level y → J y = j₂ y := by
  have hε := H.pos
  have hL := H.isLevelGluing
  set U : Set D.space.carrier :=
    (D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε})ᶜ with hU
  have hUo : IsOpen U := (D.isSlabChart.isClosed_image (isCompact_movedPart n) D.movedPart_subset
    H.lt).isOpen_compl
  have heq : ∀ y ∈ U, |D.level y| < ε / 2 → j₂ y = j₁ y := fun y hy hy' => by
    rw [hL.snd_eq y hy']
    refine congrArg j₁ (D.isSlabChart.slabTwist_of_notMem (fun p hp => Ψ.toFun_one_of_notMem hp) ?_)
    rintro ⟨x, hx, rfl⟩
    rw [D.isSlabChart.apply_eq x ⟨D.movedPart_subset hx.1, hx.2⟩] at hy'
    exact hy ⟨x, ⟨hx.1, by linarith⟩, rfl⟩
  classical
  let J : D.space.carrier → N.carrier := fun y => if D.level y ≤ 0 then j₁ y else j₂ y
  have hJ₁ : ∀ y ∈ U, D.level y < ε / 2 → J y = j₁ y := fun y hy hy' => by
    by_cases h : D.level y ≤ 0
    · exact if_pos h
    · exact (if_neg h).trans (heq y hy (abs_lt.2 ⟨by linarith, hy'⟩))
  have hJ₂ : ∀ y ∈ U, -(ε / 2) < D.level y → J y = j₂ y := fun y hy hy' => by
    by_cases h : D.level y ≤ 0
    · exact (if_pos h).trans (heq y hy (abs_lt.2 ⟨hy', by linarith⟩)).symm
    · exact if_neg h
  have hc := D.contMDiff_level.continuous
  have hE₁ : ∀ y ∈ U, D.level y < ε / 2 → j₁ =ᶠ[𝓝 y] J := fun y hy hy' => by
    filter_upwards [hUo.mem_nhds hy, (isOpen_lt hc continuous_const).mem_nhds hy'] with z hz hz'
    exact (hJ₁ z hz hz').symm
  have hE₂ : ∀ y ∈ U, -(ε / 2) < D.level y → j₂ =ᶠ[𝓝 y] J := fun y hy hy' => by
    filter_upwards [hUo.mem_nhds hy, (isOpen_lt continuous_const hc).mem_nhds hy'] with z hz hz'
    exact (hJ₂ z hz hz').symm
  have hcases : ∀ y, D.level y < ε / 2 ∨ -(ε / 2) < D.level y := fun y => by
    rcases lt_or_ge (D.level y) (ε / 2) with h | h
    · exact .inl h
    · exact .inr (by linarith)
  have hk : ∀ y ∈ U, k (J y) = D.level y := fun y hy => by
    rcases hcases y with h | h
    · rw [hJ₁ y hy h, hL.apply_fst y h]
    · rw [hJ₂ y hy h, hL.apply_snd y h]
  refine ⟨J, U, hUo, compl_subset_compl.2 (image_mono fun x hx => ⟨hx.1, hx.2.trans_lt H.lt⟩),
    fun y hy => ?_, fun y hy z hz hyz => ?_, fun y hy => ?_, fun y hy v => ?_, hk,
    fun y hy h => hJ₁ y hy (by linarith), fun y hy h => hJ₂ y hy (by linarith)⟩
  · rcases hcases y with h | h
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hL.isLocalDiffeomorphAt_fst y h)
        (hE₁ y hy h)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hL.isLocalDiffeomorphAt_snd y h)
        (hE₂ y hy h)
  · have hlev : D.level y = D.level z := by rw [← hk y hy, ← hk z hz, hyz]
    rcases hcases y with h | h
    · have h' : D.level z < ε / 2 := hlev ▸ h
      rw [hJ₁ y hy h, hJ₁ z hz h'] at hyz
      exact hL.injOn_fst h h' hyz
    · have h' : -(ε / 2) < D.level z := hlev ▸ h
      rw [hJ₂ y hy h, hJ₂ z hz h'] at hyz
      exact hL.injOn_snd h h' hyz
  · rcases hcases y with h | h
    · exact (hL.preservesAt_fst y h).congr_of_eventuallyEq (hE₁ y hy h)
    · exact (hL.preservesAt_snd y h).congr_of_eventuallyEq (hE₂ y hy h)
  · have h1 : ∀ q q' : N.carrier, q = q' → ((F q v : TangentSpace (𝓡 3) q) : Space) =
        (F q' v : TangentSpace (𝓡 3) q') := by
      rintro q _ rfl
      rfl
    rcases hcases y with h | h
    · exact (h1 _ _ (hJ₁ y hy h)).trans ((H.frame_fst y h v).trans
        (DFunLike.congr_fun (hE₁ y hy h).mfderiv_eq (D.frame y v)))
    · have h2 : G y = .refl ℝ Space := H.isTurn.eq_refl y hy
      have h3 := H.frame_snd y h v
      rw [h2] at h3
      exact (h1 _ _ (hJ₂ y hy h)).trans (h3.trans
        (DFunLike.congr_fun (hE₂ y hy h).mfderiv_eq (D.frame y v)))

end FurtherProofs.KuperbergHennings.TrivialBookDiagram
