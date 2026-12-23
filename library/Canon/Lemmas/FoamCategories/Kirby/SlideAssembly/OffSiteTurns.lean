/-
Cables of colours off a site.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteCollapse
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteTowers
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie

/-!
# Cables off a site

The cable of colours is straight at every two bundles of a level, so with a word there it is a
tower off the site; so is the tower of a site.

## Main results

* `FoamCat.TangleMarking.isOffSite_straight`, `FoamCat.TangleMarking.siteTower_eq_offSiteTower`:
  the cables.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {m : Fin r → ℕ}
  {j P₀ : ℕ} {y₁ y₂ : TangleStrand r}

include M in
/-- **The cable is straight at every two bundles.** -/
theorem isOffSite_straight (m : Fin r → ℕ) (hpos : 0 < j) (hlt : j < T.layers.length)
    (hy₁ : (levelWord u T.layers j)[P₀]? = some y₁)
    (hy₂ : (levelWord u T.layers j)[P₀ + 1]? = some y₂) :
    IsOffSite u T.layers (cableBase m) j P₀ (cableBase m y₁.1) (cableBase m y₂.1)
      (segmentBase T.layers m) (fun _ => []) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have width : ∀ {P : ℕ} {y : TangleStrand r}, (levelWord u T.layers (j' + 1))[P]? = some y →
      (belowMultiplicities u T.layers (cableBase m) (segmentBase T.layers m) (j' + 1))[P]? =
        some (cableBase m y.1) := by
    intro P y hy
    obtain ⟨t, t', σ, σ', g, g', c₁, -, -, -, -, -, hν⟩ := exists_pointSegments T.isPath hlt hy
    rw [(hν _ _).1]
    simp [segmentBase, g, c₁]
  have hc : IsConfig u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => []) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · intro l hl
      have := M.isConfig_of_path (base := cableBase m) (ν := segmentBase T.layers m)
        (W := fun _ => []) rfl (fun s σ hσ hn => by simp [segmentBase, hσ, hn, cableBase])
        (fun _ _ _ _ => rfl) (fun i => i.elim0)
      exact this l hl
    · exact M.isConfig_straight m ⟨0, hr⟩
  refine ⟨hc, rfl, hpos, hlt, (List.getElem?_eq_some_iff.1 hy₂).1, rfl, rfl, width hy₁,
    width hy₂, fun p hp => ?_⟩
  obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hp
  have hlen := (List.getElem?_eq_some_iff.1 hP).1
  rw [configPieces, (hc _ hlt.le).length_levelPieces] at hlen
  obtain ⟨x, A, B, -, -, -, e, hw⟩ := (hc _ hlt.le).getElem hlen
  obtain rfl : pointPiece x.2 A B [] = p := Option.some_injective _ (e.symm.trans hP)
  exact isCapsCups_pointPiece hw (a := []) (b := []) rfl (by simp) (by simp)

variable {i : Fin r}

/-- **The tower of the cable at the level of a mark** is a tower off the site. -/
theorem siteTower_eq_offSiteTower (hpos : 0 < (M.point i).1)
    (hlt : (M.point i).1 < T.layers.length) (q q' : ℕ → ℤ) (g : ℤ) (γ : List PlanarPiece) :
    M.siteTower m i P₀ q q' g γ = offSiteTower u T.layers (cableBase m) (M.point i).1 P₀
      (segmentBase T.layers m) (fun _ => []) false
      (fun l => if l ≤ (M.point i).1 then q l else q' l) g (q' (M.point i).1) γ := by
  obtain ⟨eb, ea⟩ := M.multiplicities_siteLevel (m := m) (i := i) hpos hlt
  set j := (M.point i).1 with hj
  have eo : M.siteOffset m i P₀ =
      offSiteShift u T.layers (cableBase m) (segmentBase T.layers m) j P₀ false := by
    simp only [offSiteShift, offSiteMid, cond_false, ea]
    simp [siteOffset, siteLevel, List.map_take, ← hj]
  set q'' : ℕ → ℤ := fun l => if l ≤ j then q l else q' l with hq''
  set P := configPieces u T.layers (cableBase m) (segmentBase T.layers m) fun _ => []
  have lo : ∀ l ≤ j, lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
      (M.siteLevel m i) j l = P l := fun l hl => by
    simp only [lowerPieces, P, configPieces]
    split_ifs with e
    · rw [e, ea]
    · rfl
  have hi : ∀ l, j ≤ l → upperPieces u T.layers (cableBase m) (segmentBase T.layers m)
      (fun _ => []) (M.siteLevel m i) j l = P l := fun l hl => by
    simp only [upperPieces, P, configPieces]
    split_ifs with e
    · rw [e, eb]
    · rfl
  obtain ⟨pre, post, hl₀, -, eS, eS'⟩ := stateTower_surgery_junction
    (μ := segmentBase T.layers m) (base := cableBase m) (P := P) (P' := P) (q := q'')
    (q' := fun l => if l = j then q' l else q'' l) hlt.le (fun _ _ => rfl)
    (fun l hl => by simp [hl])
  have e₁ : (stateTower T.layers (cableBase m) (segmentBase T.layers m)
      (lowerPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
        (M.siteLevel m i) j) q).take (2 * j + 1) =
      (stateTower T.layers (cableBase m) (segmentBase T.layers m) P q'').take (2 * j + 1) :=
    take_stateTower_congr hlt.le lo (fun l hl => by simp [hq'', hl]) fun _ _ _ => rfl
  have e₂ : (stateTower T.layers (cableBase m) (segmentBase T.layers m)
      (upperPieces u T.layers (cableBase m) (segmentBase T.layers m) (fun _ => [])
        (M.siteLevel m i) j) q').drop (2 * j) =
      (stateTower T.layers (cableBase m) (segmentBase T.layers m) P
        (fun l => if l = j then q' l else q'' l)).drop (2 * j) :=
    drop_stateTower_congr hlt.le hi (fun l hl => by
      rcases eq_or_ne l j with rfl | hne
      · simp
      · simp [hq'', hne, show ¬ l ≤ j by omega]) fun _ _ _ => rfl
  have est : stateStage T.layers (cableBase m) P (fun l => if l = j then q' l else q'' l) j =
      (0, q' j, []) := by
    have hlev := M.isConfig_straight m i j hlt.le
    have hP : (M.point i).2 < (levelWord u T.layers j).length := by
      obtain ⟨-, d, hd⟩ := M.exists_point_strand i
      exact (List.getElem?_eq_some_iff.1 hd).1
    obtain ⟨x, _, _, -, -, -, -, e⟩ := sideWord_levelPieces_single hlev hP fun _ _ _ => rfl
    have ew : sideWord (P j) = [] := e.trans (by cases x.2 <;> simp [pointPiece, turnWord])
    simp [stateStage, junctionBalance, show j ≠ 0 by omega, ew]
  unfold siteTower offSiteTower middleTower
  rw [← hj, e₁, e₂, eo, eS', ← hl₀, List.drop_append_of_le_length le_rfl, List.drop_length,
    est, eS]
  simp [List.take_append, List.drop_append]

end TangleMarking

end FoamCat

end
