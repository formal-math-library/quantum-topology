import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Slab
import Canon.Lemmas.Kontsevich.Bracketed.RegionLabelling
import Canon.Lemmas.Kontsevich.Combinatorial.LevelSteps
import Canon.Lemmas.Tangle.StringLinkGaps

/-!
# The regions of the picture of a string link in its group

The loops through the gaps of the cuts of a q-tangle diagram label the regions of the picture that a
string link draws by elements of its group.  At the top and at the bottom the labels on the two
sides of a string are parted by its meridians.

## Main results

* `FiniteTypeFoundations.isRegionStep_gapLoop`: the gap loops above and below a level.
* `FiniteTypeFoundations.exists_isRegionLabelling`: the labels of the regions in the group of a
  string link.
-/

open Set Filter TangleB
open Autonomous.WordCat (Slab Gen)
open scoped Topology

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich

variable {X : Type} {a c : ℕ} {T : TangleB a c} {D : QTangleDecomposition X}

/-- The gap loops above and below a level. -/
theorem isRegionStep_gapLoop (l : Level) {z₁ z₂ : ℝ} (h₀ : 0 ≤ z₁) (h₁ : z₁ ≤ z₂)
    (h₂ : z₂ ≤ T.height) (h : T.IsWordIn 0 T.width z₁ z₂ [] (levelSlab l).toList) :
    IsRegionStep l.shape (gapLoop T z₂) (gapLoop T z₁) := by
  obtain ⟨n1, n2⟩ := signList_lengths l
  obtain ⟨sh, top, bottom, hu, hu', ho⟩ := l
  simp only at n1 n2
  cases sh with
  | @crossing pos t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hi
    have hlen : (((Level.signList top).map not).take i).length = i := by
      rw [List.length_take, List.length_map]; omega
    have hp := IsWordIn.gapLoop_of_singleton h h₀ h₂
    have hc := IsWordIn.gapLoop_cross h rfl h₀ h₂ hlen
    simp only [hlen, Gen.dom, Gen.cod] at hp
    refine ⟨fun k hk => ?_, hc⟩
    rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
    · exact hp.1 k (by omega)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ k by omega)
      exact hp.2 r
  | @cap t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hi
    have hlen : (((Level.signList top).map not).take i).length = i := by
      rw [List.length_take, List.length_map]; omega
    have hp := IsWordIn.gapLoop_of_singleton h h₀ h₂
    simp only [hlen, Gen.dom, Gen.cod] at hp
    exact ⟨hp.1, hp.2⟩
  | @cup t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hi
    have hlen : (((Level.signList bottom).map not).take i).length = i := by
      rw [List.length_take, List.length_map]; omega
    have hp := IsWordIn.gapLoop_of_singleton h h₀ h₂
    simp only [hlen, Gen.dom, Gen.cod] at hp
    exact ⟨hp.1, hp.2⟩
  | move rev t i A B C =>
    intro k
    exact gapLoop_eq_of_regular isPreconnected_Icc (Icc_subset_Icc h₀ h₂)
      (IsWordIn.forall_isLevelWord_of_nil h) (left_mem_Icc.2 h₁) (right_mem_Icc.2 h₁) k

open DrawnTangle (place place_eq_ncard_carrier)

/-- **The labels of the regions in the group of a string link** that a q-tangle diagram draws: at
the top the strings are parted by their meridians, and at the bottom by the meridians of the bottom
face with the front edge. -/
theorem exists_isRegionLabelling {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0} {e : X ≃ Fin n ⊕ Fin 0}
    (hT : T.IsStringLink p) (hD : D.Draws e T) :
    ∃ g : ℕ → ℕ → (FundamentalGroup T.complement T.basePoint)ᵐᵒᵖ,
      D.IsRegionLabelling g ∧ ∀ x k, e x = .inl k →
        (∀ i, (0, i) ∈ D.walk x → g 0 i * (g 0 (i + 1))⁻¹ = hT.meridianHom (.of k)) ∧
        ∀ i, (D.levels.length, i) ∈ D.walk x →
          g D.levels.length i * (g D.levels.length (i + 1))⁻¹ =
            .op (.fromPath (.mk (T.frontEdge.trans ((hT.meridianLoopBottom k).trans
              T.frontEdge.symm)))) := by
  obtain ⟨-, z, hz, hN, h0, htop, hbot, hlev, hcut⟩ := hD
  have hle : ∀ i j, i ≤ j → j ≤ D.levels.length → z j ≤ z i := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (hz j hj).le.trans (ih (Nat.le_of_succ_le hj))
  have hanti : ∀ j ≤ D.levels.length, z j ≤ z 0 ∧ z D.levels.length ≤ z j := fun j hj =>
    ⟨hle 0 j (Nat.zero_le j) hj, hle j _ hj le_rfl⟩
  have hbox : ∀ j ≤ D.levels.length, z j ∈ Icc 0 T.height := fun j hj =>
    ⟨hN.le.trans (hanti j hj).2, (hanti j hj).1.trans h0.le⟩
  refine ⟨fun j => gapLoop T (z j), ⟨fun j hj => ?_, fun j => ?_⟩, fun x k hk => ⟨fun i hi => ?_,
    fun i hi => ?_⟩⟩
  · have := gapLoop_eq (T := T) (x := 0) ⟨le_rfl, T.width_pos.le⟩ (hbox j hj)
      (isLevelWord_self fun j hj _ => (T.fst_mem_Ioo_of_mem_jets hj).1.ne')
    exact this.trans (regionLoop_zero (hbox j hj))
  · exact isRegionStep_gapLoop _ (hbox _ j.2).1 (hz j j.2).le (hbox _ j.2.le).2 (hlev j)
  · obtain ⟨t, ht, htz, hti⟩ := (hcut 0).2 x i hi
    rw [hk] at ht htz hti
    obtain ⟨l, hl⟩ := htop.exists_levelWord h0.le (hbox 0 (Nat.zero_le _)).1 le_rfl
    have hp : place T (.inl k) 0 = i := by
      rw [← hT.place_eq_of_bundle ⟨hN.trans_le (hanti 0 (Nat.zero_le _)).2, h0⟩ (Or.inl ⟨rfl, rfl⟩)
        (by rwa [uIcc_of_le h0.le]) ht htz, place_eq_ncard_carrier, htz]
      exact hti
    have hg : ∀ i, gapLoop T (z 0) i = gapLoop T T.height i := fun i =>
      gapLoop_eq_of_regular isPreconnected_Icc (Icc_subset_Icc_left (hbox 0 (Nat.zero_le _)).1)
        (fun y hy => ⟨l, hl y hy⟩) (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) i
    have key := hT.gapLoop_mul_inv (Or.inl ⟨rfl, rfl⟩) (hl _ (right_mem_Icc.2 h0.le)) k
    rw [if_pos rfl, hp] at key
    exact (congrArg₂ (fun a b => a * b⁻¹) (hg i) (hg (i + 1))).trans key
  · obtain ⟨t, ht, htz, hti⟩ := (hcut (Fin.last _)).2 x i hi
    rw [hk] at ht htz hti
    rw [Fin.val_last] at htz hti
    have hNH := (hanti _ le_rfl).1.trans_lt h0
    obtain ⟨l, hl⟩ := hbot.exists_levelWord hN.le le_rfl hNH.le
    have hp : place T (.inl k) 1 = i := by
      rw [← hT.place_eq_of_bundle ⟨hN, hNH⟩ (Or.inr ⟨rfl, rfl⟩) (by rwa [uIcc_of_ge hN.le]) ht htz,
        place_eq_ncard_carrier, htz]
      exact hti
    have hg : ∀ i, gapLoop T (z D.levels.length) i = gapLoop T 0 i := fun i =>
      gapLoop_eq_of_regular isPreconnected_Icc (Icc_subset_Icc_right hNH.le)
        (fun y hy => ⟨l, hl y hy⟩) (right_mem_Icc.2 hN.le) (left_mem_Icc.2 hN.le) i
    have key := hT.gapLoop_mul_inv (Or.inr ⟨rfl, rfl⟩) (hl _ (left_mem_Icc.2 hN.le)) k
    rw [if_neg one_ne_zero, hp] at key
    exact (congrArg₂ (fun a b => a * b⁻¹) (hg i) (hg (i + 1))).trans key

end FiniteTypeFoundations
