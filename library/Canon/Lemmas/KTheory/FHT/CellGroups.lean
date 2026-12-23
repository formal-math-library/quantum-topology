/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.HalfBoxes
import Canon.Lemmas.KTheory.FHT.ScalarClass
import Canon.Lemmas.KTheory.FHT.TorusKernel

/-!
# The untwisted groups of coordinate subspaces

For the trivial group the untwisted groups of a coordinate subspace are infinite cyclic when the
degree plus the dimension is even: the shifts of degree lead to them from the origin.  A change
of group that keeps the coordinates commutes with the extensions between boxes and with the
shifts of degree, so the classes of the cells come from the trivial group.

## Main results

* `KTheory.CompactOperatorBundle.nonempty_axisBox_addEquiv_int`: the groups of the subspaces.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.coordPull_shiftDown`: the change of group
  commutes with the shift of degree.
-/

open Topology Set Function

noncomputable section

namespace KTheory.CompactOperatorBundle

section Groups

variable {G ι Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Subsingleton G] [Fintype ι] [DecidableEq ι] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) ℂ Q)

/-- **For the trivial group the untwisted groups of a coordinate subspace are infinite cyclic
when the degree plus the dimension is even.** -/
theorem nonempty_axisBox_addEquiv_int :
    ∀ (Z : Finset ι) {j : ℕ}, Even (j + Zᶜ.card) →
      Nonempty (σ.PartK (coordBox (axisBox Z univ)) j ≃+ ℤ) := by
  suffices key : ∀ (F : Finset ι) (j : ℕ), Even (j + F.card) →
      Nonempty (σ.PartK (coordBox (axisBox Fᶜ univ)) j ≃+ ℤ) by
    intro Z j hj
    have h := key Zᶜ j hj
    rwa [compl_compl] at h
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro j hj
    obtain ⟨m, hm⟩ := hj
    rw [Finset.card_empty, add_zero] at hm
    refine σ.nonempty_partK_addEquiv_int _ (x := (WithTrivialAction.mk 0 :
      WithTrivialAction G (ι → ℝ))) (Set.ext fun x => ?_) (m := m) (by omega)
    refine ⟨fun hx => ?_, fun hx i => ?_⟩
    · refine funext fun i => ?_
      have h := hx i
      simp [axisBox] at h
      exact h
    · rw [Set.mem_singleton_iff.1 hx]
      simp [axisBox]
      rfl
  | @insert a F ha ih =>
    intro j hj
    rw [Finset.card_insert_of_notMem ha] at hj
    obtain ⟨e⟩ := ih (j + 1) (by rwa [show j + 1 + F.card = j + (F.card + 1) by omega])
    have hins : insert a (insert a F)ᶜ = Fᶜ := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_compl]
      by_cases h : i = a
      · simp [h, ha]
      · simp [h]
    have hcast : axisBox Fᶜ (univ : Set ℝ) = axisBox (insert a (insert a F)ᶜ) univ := by rw [hins]
    have hb : Bijective (shiftDown (σ := σ) (Z := (insert a F)ᶜ) (i := a) (by simp) j ∘
        σ.boxCast hcast (j + 1)) :=
      (bijective_shiftDown σ.halfBoxesVanish (by simp) j).comp (σ.bijective_boxCast hcast _)
    exact ⟨(AddEquiv.ofBijective ((shiftDown (σ := σ) (Z := (insert a F)ᶜ) (i := a) (by simp)
      j).comp (σ.boxCast hcast (j + 1))) hb).symm.trans e⟩

end Groups

section Coordinates

variable {G K ι : Type*} [Group G] [Group K]

/-- The identity of the coordinates maps a box to itself. -/
theorem mapsTo_coordId (s : ι → Set ℝ) :
    MapsTo (fun y : WithTrivialAction K (ι → ℝ) => (WithTrivialAction.mk y.out :
      WithTrivialAction G (ι → ℝ))) (coordBox (G := K) s : Set (WithTrivialAction K (ι → ℝ)))
      (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ))) :=
  fun _ hy => hy

/-- The identity of the coordinates is proper on a box. -/
theorem isProperMap_coordId (s : ι → Set ℝ) :
    IsProperMap ((mapsTo_coordId (G := G) (K := K) s).restrict _ _ _) :=
  (⟨⟨fun y => ⟨WithTrivialAction.mk y.1.out, y.2⟩, fun y => ⟨WithTrivialAction.mk y.1.out, y.2⟩,
    fun _ => rfl, fun _ => rfl⟩, continuous_subtype_val.subtype_mk fun y => y.2,
    continuous_subtype_val.subtype_mk fun y => y.2⟩ :
      (coordBox (G := K) s) ≃ₜ (coordBox (G := G) s)).isProperMap

end Coordinates

section ChangeGroup

variable {G K ι H H' Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction K Q']
  {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q}
  {σ' : CompactOperatorBundle K (WithTrivialAction K (ι → ℝ)) H Q'}
  {φ : K →* G} {F : Q' → Q}

namespace IsBundleMapAlong

variable (hb : IsBundleMapAlong φ σ' σ
    (fun y : WithTrivialAction K (ι → ℝ) => WithTrivialAction.mk y.out) F) (hφ : Continuous φ)
include hb hφ

/-- The change of group on the groups of a box. -/
def coordPull (s : ι → Set ℝ) (j : ℕ) :
    σ.PartK (coordBox s) j →+ σ'.PartK (coordBox s) j :=
  hb.pullK hφ (mapsTo_coordId s) (isProperMap_coordId s) j

omit [DecidableEq ι] in
/-- **The change of group commutes with extensions between boxes.** -/
theorem coordPull_boxPush {s s' : ι → Set ℝ} (h : ∀ i, s i ⊆ s' i)
    (ho : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U) (j : ℕ) (x : σ.PartK (coordBox s) j) :
    hb.coordPull hφ s' j (σ.boxPush h ho j x) = σ'.boxPush h ho j (hb.coordPull hφ s j x) :=
  hb.pullK_pushK hφ (coordBox_mono h) (coordBox_mono h) (isOpenEmbedding_coordBox h ho)
    (isOpenEmbedding_coordBox h ho) (mapsTo_coordId s') (mapsTo_coordId s)
    (isProperMap_coordId s') (isProperMap_coordId s) (fun _ _ hy => hy) j x

/-- **The change of group commutes with the shift from a point of a line.** -/
theorem coordPull_upperBoundary {s : ι → Set ℝ} {k : ι} (hs : ∀ i, i ≠ k → IsCellCoord (s i))
    (a : ℝ) (j : ℕ) (x : σ.PartK (coordBox (update s k {a})) (j + 1)) :
    hb.coordPull hφ (update s k univ) j (σ.upperBoundary hs a j x) =
      σ'.upperBoundary hs a j (hb.coordPull hφ (update s k {a}) (j + 1) x) := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  have := locallyCompactSpace_coordBox (G := K)
    (isLocallyClosed_update hs (B := Ici a) isClosed_Ici.isLocallyClosed)
  simp only [upperBoundary, AddMonoidHom.comp_apply]
  rw [hb.coordPull_boxPush hφ, coordPull, coordPull,
    hb.pullK_boundary hφ (isCut_Ioi a) (isCut_Ioi a) (mapsTo_coordId _)
      (mapsTo_coordId _) (mapsTo_coordId _) (isProperMap_coordId _) (isProperMap_coordId _)
      (isProperMap_coordId _) j x]

/-- **The change of group commutes with the shift of degree between subspaces.** -/
theorem coordPull_shiftDown {Z : Finset ι} {i : ι} (h : i ∉ Z) (j : ℕ)
    (x : σ.PartK (coordBox (axisBox (insert i Z) univ)) (j + 1)) :
    hb.coordPull hφ (axisBox Z univ) j (shiftDown h j x) =
      shiftDown h j (hb.coordPull hφ (axisBox (insert i Z) univ) (j + 1) x) := by
  simp only [shiftDown, boxCast, AddMonoidHom.comp_apply]
  rw [hb.coordPull_boxPush hφ, hb.coordPull_upperBoundary hφ, hb.coordPull_boxPush hφ]

end IsBundleMapAlong

end ChangeGroup

end KTheory.CompactOperatorBundle
