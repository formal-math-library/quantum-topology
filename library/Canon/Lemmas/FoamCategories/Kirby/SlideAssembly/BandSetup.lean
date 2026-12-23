/-
The site and the markings of a short band sum.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedMarking
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteGen

/-!
# The setting of a short band sum

A short band sum has a band in the doubled diagram, at a level strictly inside the diagram.  With
the component slid over marked at the band, and the slid one too if it is closed, the two points
at the band are a site in every cable: the bundle beside the mark has the colour of the slid
component, and the other components have no point there.  The places from the band run against
those of the satellite exactly if the push-off is on the left of the component, along it.  Both
diagrams have satellite functors at these markings.

## Main results

* `FoamCat.BandFrame.positions`: the two points at the band are neighbours.
* `FoamCat.BandFrame.isBandSite`, `FoamCat.BandFrame.siteLevel_beside`,
  `FoamCat.BandFrame.beside_name_ne`, `FoamCat.BandFrame.isMirrored_eq`: the site.
* `FoamCat.BandFrame.point_not_mem_site`: the other marks are off the site.
* `FoamCat.TangleMarking.exists_satellite`: the satellite functor at any marking.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

/-- A point of a closed component lies strictly inside the diagram. -/
theorem levelWord_name_inner (T : FramedTangle r u v) {j pos : ℕ} {x : TangleStrand r} {c : Fin r}
    (h : (levelWord u T.layers j)[pos]? = some x) (hx : x.1 = some c) :
    0 < j ∧ j < T.layers.length := by
  obtain ⟨circ, hc⟩ := T.exists_circuit c
  obtain ⟨t, τ, -, hτ, e⟩ := exists_segment_tail T h hx hc
  constructor
  · refine Nat.pos_of_ne_zero fun hj => ?_
    subst hj
    simp only [levelWord, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    simp at hx
  · by_contra hlt
    obtain ⟨-, htop⟩ := levelWord_eq T.isPath
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt) with e | hgt
    · rw [← e, htop] at h
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨b, -, rfl⟩ := h
      simp at hx
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      simp [levelWord, List.getElem?_eq_none (show T.layers.length ≤ j by omega)] at h

namespace BandFrame

variable {T T' : FramedTangle r u v} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}
  {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {z w : TangleStrand r}
  {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY)

include F

/-- **The two points at the band are neighbours**, and the push-off of `i` is on the side of the
other strand. -/
theorem positions :
    (posZ + 1 = posW ∧ side = w.2) ∨ (posW + 1 = posZ ∧ side = !w.2) := by
  set D := pushOffStrands i J side flip
  set L := levelWord u T.layers j₀
  set S := fun t => ((L.take t).map fun x => (D x).length).sum
  have hz : z.1 ≠ some i := F.z_eq ▸ F.slid_ne
  have lz : (D z).length = 1 := by simp [D, pushOffStrands, hz]
  have lw : (D w).length = 2 := by
    simp only [D, pushOffStrands, F.w_eq, if_true]
    split_ifs <;> rfl
  have step : ∀ {t : ℕ} {x : TangleStrand r}, L[t]? = some x → S (t + 1) = S t + (D x).length :=
    fun {t x} h => by simp [S, List.take_add_one, h]
  have mono : ∀ {a b : ℕ}, a ≤ b → b ≤ L.length → S a + (b - a) ≤ S b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      obtain ⟨x, hx⟩ : ∃ x, L[b]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have : 0 < (D x).length := by
        simp only [D, pushOffStrands]
        split_ifs <;> simp
      have := step hx
      have := ih (by omega)
      omega
  have eZ : placeZ = S posZ := by
    rw [← F.placeZ_eq, lanePlace_eq F.z_at, lz, flatPlace]
    simp [laneIndex, S, D, L]
  obtain ⟨o, ho, eY⟩ : ∃ o, o = laneIndex 2 w.2 (bif side then 0 else 1) ∧
      placeY = S posW + o := by
    refine ⟨_, rfl, ?_⟩
    rw [← F.placeY_eq, lanePlace_eq F.w_at, lw, flatPlace]
  have ho2 : o < 2 := ho ▸ laneIndex_lt _ (by cases side <;> simp)
  have hne : posZ ≠ posW := fun e => hz <| by
    rw [show z = w from Option.some.inj (F.z_at.symm.trans (e ▸ F.w_at)), F.w_eq]
  have hzl : posZ < L.length := (List.getElem?_eq_some_iff.1 F.z_at).1
  have hwl : posW < L.length := (List.getElem?_eq_some_iff.1 F.w_at).1
  have sz := step F.z_at
  have sw := step F.w_at
  rw [lz] at sz
  rw [lw] at sw
  have hp := F.places
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := mono (show posZ + 1 ≤ posW by omega) hwl.le
    obtain ⟨e₁, e₂⟩ : posZ + 1 = posW ∧ o = 0 := by omega
    refine Or.inl ⟨e₁, ?_⟩
    cases side <;> cases hd : w.2 <;> simp [hd, laneIndex, e₂] at ho ⊢
  · have := mono (show posW + 1 ≤ posZ by omega) hzl.le
    obtain ⟨e₁, e₂⟩ : posW + 1 = posZ ∧ o = 1 := by omega
    refine Or.inr ⟨e₁, ?_⟩
    cases side <;> cases hd : w.2 <;> simp [hd, laneIndex, e₂] at ho ⊢

variable (M : TangleMarking T) (hi : M.point i = (j₀, posW))

include hi

/-- **The two points at the band are a site** in every cable. -/
theorem isBandSite {m : Fin r → ℕ} {a : ℕ} (ha : a ≤ m i) :
    M.IsBandSite m i a (min posZ posW) := by
  obtain ⟨hpos, hlt⟩ := levelWord_name_inner T F.w_at F.w_eq
  have hzl : posZ < (levelWord u T.layers j₀).length := (List.getElem?_eq_some_iff.1 F.z_at).1
  have hwl : posW < (levelWord u T.layers j₀).length := (List.getElem?_eq_some_iff.1 F.w_at).1
  have hadj := F.positions
  refine ⟨ha, hi ▸ hpos, hi ▸ hlt, by rw [hi]; dsimp only; omega, by rw [hi]; dsimp only; omega,
    fun P y hP hne hy => ?_⟩
  rw [hi] at hne hy
  obtain rfl : P = posZ := by dsimp only at hne; omega
  rw [← Option.some.inj (F.z_at.symm.trans hy), F.z_eq]
  exact F.slid_ne

/-- The place beside the mark is that of the strand of the slid component. -/
theorem besidePlace_eq : M.besidePlace i (min posZ posW) = posZ := by
  have := F.positions
  rw [TangleMarking.besidePlace, hi]
  dsimp only
  split_ifs <;> omega

/-- **The bundle beside the mark has the colour of the slid component.** -/
theorem siteLevel_beside (m : Fin r → ℕ) :
    (M.siteLevel m i)[M.besidePlace i (min posZ posW)]? = some (cableBase m J) := by
  simp [F.besidePlace_eq M hi, TangleMarking.siteLevel, hi, F.z_at, F.z_eq]

/-- A component that is not slid has no point beside the mark. -/
theorem beside_name_ne {c : Fin r} (hc : some c ≠ J) (y : TangleStrand r)
    (hy : (levelWord u T.layers (M.point i).1)[M.besidePlace i (min posZ posW)]? = some y) :
    y.1 ≠ some c := by
  rw [F.besidePlace_eq M hi, hi] at hy
  rw [← Option.some.inj (F.z_at.symm.trans hy), F.z_eq]
  exact Ne.symm hc

/-- **The places from the band run against those of the satellite** exactly if the push-off is
on the left of the component. -/
theorem isMirrored_eq : M.isMirrored i (min posZ posW) = !side := by
  have hw : M.runsUp (M.point i) = w.2 := by simp [TangleMarking.runsUp, hi, F.w_at]
  rw [TangleMarking.isMirrored, hw, hi]
  rcases F.positions with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · rw [decide_eq_false (show posW ≠ min posZ posW by omega)]
    simp
  · rw [decide_eq_true (show posW = min posZ posW by omega)]
    simp

/-- **The mark of a further component is off the site.** -/
theorem point_not_mem_site {c : Fin r} (hci : c ≠ i) (hc : some c ≠ J) :
    ¬((M.point c).1 = (M.point i).1 ∧
      ((M.point c).2 = min posZ posW ∨ (M.point c).2 = min posZ posW + 1)) := by
  rintro ⟨e, e'⟩
  obtain ⟨y, hy, hyc, -⟩ := M.exists_markStrand c
  rw [e, hi] at hy
  have := F.positions
  obtain rfl | rfl : (M.point c).2 = posW ∨ (M.point c).2 = posZ := by omega
  · rw [← Option.some.inj (F.w_at.symm.trans hy), F.w_eq] at hyc
    exact hci (Option.some.inj hyc).symm
  · rw [← Option.some.inj (F.z_at.symm.trans hy), F.z_eq] at hyc
    exact hc hyc.symm

end BandFrame

/-- The widths of the slid component have one parity for tuples of one parity. -/
theorem cableBase_insertNth_mod_two {n : ℕ} (i : Fin (n + 1)) (J : Option (Fin (n + 1)))
    {μ μ' : Fin n → ℕ} (h : ∀ l, μ l % 2 = μ' l % 2) :
    cableBase (i.insertNth 0 μ) J % 2 = cableBase (i.insertNth 0 μ') J % 2 := by
  rcases J with _ | c
  · rfl
  rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨l, rfl⟩ <;> simp [cableBase, h]

/-- **A satellite functor at any marking**, with the maps of its generators. -/
theorem TangleMarking.exists_satellite {T : FramedTangle r u v} (M : TangleMarking T) (k : Type)
    [Field k] [CharZero k] :
    ∃ (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
      (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m),
      IsSatelliteFunctor T Φ ∧ ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)
        (a b : ℕ) (hn : a + g.dom + b = m i),
        ∃ f, M.IsGenMap g i a t (Function.update t i (t i - g.degree)) m
            (Function.update m i (a + g.cod + b)) f ∧
          Φ.map (tupleGen g t m i a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv :=
  M.exists_satellite_of_gen (gen := (M.soloFamily k).gen)
    (fun i g a b {_ _ _ _} hn hm hd ho => M.isGenMap_soloFamily k i g a b hn hm hd ho)
    (M.soloFamily_keepsLaws k).toHomotopy

end FoamCat

end
