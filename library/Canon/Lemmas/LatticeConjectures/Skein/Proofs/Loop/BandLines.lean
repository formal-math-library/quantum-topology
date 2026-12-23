/-
The lines over one edge in their order across it.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandDiagrams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackLines
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.ChannelCollapse

/-!
# The lines of a band

The lines over an edge are counted from left to right as seen along the edge, that is by falling
distance to the left of its middle. First come the lanes of the loop in the bottom sheet, then
those in the top sheet and last the edge itself. By their points at the tail the lanes of each
sheet come in the order of the word of the bundle. Bent boxes with these places exist, and their
bottom rows consist of the ends of the lines.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.lineAt`: the lines of an edge from left to right.
* `LatticeConjectures.Skein.ThickGraph.bandU`, `LatticeConjectures.Skein.ThickGraph.bandColour`:
  their distances from the middle and their signed colours.
* `LatticeConjectures.Skein.ThickGraph.tailLabel`: the point of a line at the tail of its edge.
* `LatticeConjectures.Skein.ThickGraph.bandPlace`: the places of the ends of a line in the row.

## Main results

* `LatticeConjectures.Skein.ThickGraph.ofFn_tailLabel`: the order is that of the bundle, bottom
  sheet before top sheet before label.
* `LatticeConjectures.Skein.ThickGraph.exists_bendProfiles`: bent boxes for all edges.
* `LatticeConjectures.Skein.ThickGraph.mem_boundary_bandRow_iff_line`: the bottom rows.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open LatticeConjectures.Modular (isExit pointCurve)
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

open ThickGraph (loopLength loopPoint)

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*}

namespace ThickGraph

variable (G : ThickGraph Γ) (L : PlaquetteCurves Γ P) (p : P)

/-- The lines of an edge can be counted from left to right. -/
theorem exists_strictAnti_lineU [Finite E] (e : E) :
    ∃ f : Fin (Nat.card {i : LineIndex L p // lineEdge L p i = e}) ≃
        {i : LineIndex L p // lineEdge L p i = e},
      StrictAnti fun j => G.lineU L p (f j).1 := by
  have : Finite {i : LineIndex L p // lineEdge L p i = e} := Subtype.finite
  let f₀ := (Finite.equivFin {i : LineIndex L p // lineEdge L p i = e}).symm
  let key := fun j => -G.lineU L p (f₀ j).1
  have hinj : Function.Injective key := fun j j' h => f₀.injective (Subtype.ext (injective_lineU
    (G := G) (Prod.ext ((f₀ j).2.trans (f₀ j').2.symm) (neg_injective h))))
  refine ⟨(Tuple.sort key).trans f₀, fun j j' hjj => neg_lt_neg_iff.1 ?_⟩
  exact (Tuple.monotone_sort key).strictMono_of_injective (hinj.comp (Equiv.injective _)) hjj

/-- The lines of an edge from left to right. -/
def lineAt [Finite E] (e : E) : Fin (Nat.card {i : LineIndex L p // lineEdge L p i = e}) ≃
    {i : LineIndex L p // lineEdge L p i = e} :=
  (G.exists_strictAnti_lineU L p e).choose

/-- The distances of the lines of an edge from its middle. -/
def bandU [Finite E] (e : E) (j : Fin (Nat.card {i : LineIndex L p // lineEdge L p i = e})) : ℝ :=
  G.lineU L p (G.lineAt L p e j).1

/-- The signed colours of the lines of an edge as they leave the tail. -/
def bandColour [Finite E] {C : Type w} (X : C) (dir : Bool) (up : E → Bool) (col : E → C) (e : E)
    (j : Fin (Nat.card {i : LineIndex L p // lineEdge L p i = e})) : C × Bool :=
  (Sum.elim (fun _ => X) col (G.lineAt L p e j).1, G.lineDir L p dir up (G.lineAt L p e j).1)

/-- The point of a line at the tail of its edge, or the edge of a middle line. -/
def tailLabel : LineIndex L p → Γ.SidePoint L.mid L.corner ⊕ E :=
  Sum.map (fun k => if G.tail (Γ.edge (L.chord (loopPoint L p (k.1 : ℤ))).1) =
      (L.chord (loopPoint L p (k.1 : ℤ))).1 then L.chord (loopPoint L p (k.1 : ℤ))
    else joinPoint (L.chord (loopPoint L p (k.1 : ℤ)))) id

/-- The places of the two ends of a line in the bottom row of the bent box of its edge. -/
def bandPlace [Finite E] (i : LineIndex L p) (b : Bool) : ℝ :=
  bif b then 1 / 2 + laneY (Nat.card {i' : LineIndex L p // lineEdge L p i' = lineEdge L p i})
      ((G.lineAt L p (lineEdge L p i)).symm ⟨i, rfl⟩).rev / 2
  else laneY (Nat.card {i' : LineIndex L p // lineEdge L p i' = lineEdge L p i})
      ((G.lineAt L p (lineEdge L p i)).symm ⟨i, rfl⟩) / 2

variable {G L p}

/-- The lines are counted by falling distance to the left. -/
theorem strictAnti_bandU [Finite E] (e : E) : StrictAnti (G.bandU L p e) :=
  (G.exists_strictAnti_lineU L p e).choose_spec

/-- The lines lie in the band. -/
theorem lineU_mem_band (i : LineIndex L p) : G.lineU L p i ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) := by
  rcases i with k | e
  · have h := laneU_mem_Ioo (G := G) k.2
    simp only [lineU, Sum.elim_inl]
    constructor <;> linarith [h.1, h.2]
  · simp only [lineU, Sum.elim_inr]
    constructor <;> norm_num

/-- A sum over the lines is a sum over the edges and the lines of each. -/
theorem iSup_lineAt [Finite E] {α : Type*} [CompleteLattice α] (g : LineIndex L p → α) :
    ⨆ i, g i = ⨆ e, ⨆ j, g (G.lineAt L p e j).1 := by
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun e => iSup_le fun j => le_iSup g _)
  refine le_iSup_of_le (lineEdge L p i)
    (le_iSup_of_le ((G.lineAt L p (lineEdge L p i)).symm ⟨i, rfl⟩) ?_)
  rw [Equiv.apply_symm_apply]

/-! ### The order -/

/-- At the tail of its edge a line has its distance and colour. -/
theorem tailLabel_spec (i : LineIndex L p) :
    G.lineU L p i = Sum.elim (fun x => G.laneU L x) (fun _ => 0) (G.tailLabel L p i) ∧
      Sum.elim (fun x => G.tail (lineEdge L p i) = x.1 ∧ x.2.1 = false ∧ pointCurve L x = p)
        (fun e => lineEdge L p i = e) (G.tailLabel L p i) ∧
      ∀ (dir : Bool) (up : E → Bool), G.lineDir L p dir up i =
        Sum.elim (fun x => isExit L x == dir) up (G.tailLabel L p i) := by
  rcases i with ⟨k, hk⟩ | e
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := lane_ends (G := G) (L := L) (p := p) _ hk
    by_cases ht : G.tail (Γ.edge (L.chord (loopPoint L p (k : ℤ))).1) =
        (L.chord (loopPoint L p (k : ℤ))).1
    · simp only [tailLabel, lineU, lineEdge, lineDir, Sum.map_inl, Sum.elim_inl, ht, if_true,
        decide_true, true_and]
      refine ⟨⟨hk, LatticeConjectures.Modular.eq_pointCurve
        (Or.inr (by rw [L.chord_chord]; exact entersAt_loopPoint p _))⟩, fun dir _ => ?_⟩
      rw [isExit_chord_loopPoint]
      cases dir <;> rfl
    · simp only [tailLabel, lineU, lineEdge, lineDir, Sum.map_inl, Sum.elim_inl, if_neg ht,
        decide_eq_false ht]
      rw [← h₅]
      refine ⟨h₂.symm, ⟨?_, h₄, LatticeConjectures.Modular.eq_pointCurve
        (Or.inl (entersAt_loopPoint p _))⟩, fun dir _ => ?_⟩
      · rw [h₅, (joinPoint_mid hk).1]
        rw [← flip_tail_of_ne G ht, Γ.flip_flip]
        simp only [Γ.edge_flip_apply, G.edge_tail]
      · rw [isExit_loopPoint]
        cases dir <;> rfl
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Every point of the loop on the tail of an edge is the point of a line there. -/
theorem exists_tailLabel_eq {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (hp : pointCurve L x = p) (ht : G.tail (Γ.edge x.1) = x.1) :
    ∃ i : LineIndex L p, lineEdge L p i = Γ.edge x.1 ∧ G.tailLabel L p i = Sum.inl x := by
  rcases LatticeConjectures.Modular.entersAt_pointCurve x with hin | hout
  · obtain ⟨n, hn⟩ := exists_loopPoint_eq (hp ▸ hin)
    obtain ⟨k, hk⟩ := exists_loopPoint_eq (entersAt_loopPoint (L := L) p ((n : ℤ) - 1))
    have hz : joinPoint (L.chord (loopPoint L p (k : ℤ))) = x := by
      rw [hk, joinPoint_chord_loopPoint, sub_add_cancel, hn]
    have hkm : (L.chord (loopPoint L p (k : ℤ))).2.1 = false := by
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      rw [← hz, (joinPoint_corner hc).2.1] at hx
      exact Bool.false_ne_true hx.symm
    obtain ⟨h₁, -, h₃, -, h₅⟩ := lane_ends (G := G) (L := L) (p := p) _ hkm
    rw [h₅, hz] at h₁ h₃
    refine ⟨.inl ⟨k, hkm⟩, h₁.symm, ?_⟩
    simp only [tailLabel, Sum.map_inl, Sum.inl.injEq]
    rw [if_neg, hz]
    intro h
    rw [← h₁, ht] at h
    rw [← h] at h₃
    cases hb : G.isHead x.1 <;> rw [hb] at h₃ <;> exact Bool.noConfusion h₃
  · obtain ⟨k, hk⟩ := exists_loopPoint_eq (hp ▸ hout)
    have hy : L.chord (loopPoint L p (k : ℤ)) = x := by rw [hk, L.chord_chord]
    refine ⟨.inl ⟨k, hy ▸ hx⟩, congrArg (fun z : Γ.SidePoint L.mid L.corner => Γ.edge z.1) hy, ?_⟩
    simp only [tailLabel, Sum.map_inl, hy, ht, if_true]

/-- At a tail the distance to the left grows with the number of the point. -/
theorem laneU_lt_of_lt {d : D} (hd : G.tail (Γ.edge d) = d) {top : Bool}
    {i j : Fin (Γ.sidePoints L.mid L.corner d false top)} (h : i < j) :
    G.laneU L ⟨d, false, top, i⟩ < G.laneU L ⟨d, false, top, j⟩ := by
  have hij : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  have hlt : ((i : ℕ) + 1 : ℝ) / ((Γ.sidePoints L.mid L.corner d false top : ℕ) + 1) <
      ((j : ℕ) + 1) / ((Γ.sidePoints L.mid L.corner d false top : ℕ) + 1) := by gcongr
  simp only [laneU, bandFactor, legSlot, pointAcross, hd, if_true, Bool.false_eq_true, if_false]
  linarith

/-- **The lines of an edge from left to right** are the points of the bundle in the bottom sheet,
those in the top sheet and the edge. -/
theorem ofFn_tailLabel [Finite E] [DecidableEq P] {dir : E → D} (htail : G.tail = dir) (e : E) :
    List.ofFn (fun j => G.tailLabel L p (G.lineAt L p e j).1) =
      (Modular.bundleWord L (fun q => decide (q = p)) dir e false ++
        Modular.bundleWord L (fun q => decide (q = p)) dir e true).map Sum.inl ++
          [Sum.inr e] := by
  subst htail
  set key : Γ.SidePoint L.mid L.corner ⊕ E → ℝ := Sum.elim (fun x => G.laneU L x) fun _ => 0
    with hkey
  set word := Modular.bundleWord L (fun q => decide (q = p)) G.tail e with hword
  have hmem : ∀ {top x}, x ∈ word top ↔ (x.1 = G.tail e ∧ x.2.1 = false ∧ x.2.2.1 = top) ∧
      pointCurve L x = p := fun {top x} => by
    rw [hword, Modular.mem_bundleWord, decide_eq_true_iff]
  have h₁ : (List.ofFn fun j => G.tailLabel L p (G.lineAt L p e j).1).Pairwise
      fun a b => key b < key a := List.pairwise_ofFn.2 fun i j hij => by
    simp only [hkey, ← (tailLabel_spec (G := G) _).1]
    exact strictAnti_bandU (G := G) e hij
  have hw : ∀ top, (word top).Pairwise fun x y => G.laneU L y < G.laneU L x := fun top => by
    refine List.Pairwise.filter _ ?_
    simp only [Modular.edgeWord, Modular.sideWord, cond_false, List.pairwise_reverse]
    exact List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h =>
      laneU_lt_of_lt (by rw [G.edge_tail]) h)
  have h₂ : ((word false ++ word true).map Sum.inl ++ [Sum.inr e]).Pairwise
      fun a b => key b < key a := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, List.pairwise_singleton _ _,
      fun a ha b hb => ?_⟩
    · refine List.pairwise_append.2 ⟨hw false, hw true, fun x hx y hy => ?_⟩
      obtain ⟨⟨-, hxm, hxs⟩, -⟩ := hmem.1 hx
      obtain ⟨⟨-, hym, hys⟩, -⟩ := hmem.1 hy
      have a₁ := laneU_mem (G := G) hxm
      have a₂ := laneU_mem (G := G) hym
      rw [hxs] at a₁
      rw [hys] at a₂
      simp only [Bool.false_eq_true, if_false, if_true] at a₁ a₂
      simp only [hkey, Sum.elim_inl]
      linarith [a₁.1, a₂.2]
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_singleton] at hb
      subst hb
      rcases List.mem_append.1 hx with h | h <;>
        simpa [hkey] using lt_trans (by norm_num) (laneU_mem_Ioo (G := G) (hmem.1 h).1.2.1).1
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (not_lt.2 hba.le)) h₁ h₂
    ((List.perm_ext_iff_of_nodup (h₁.imp fun h => fun he => h.ne' (congrArg key he))
      (h₂.imp fun h => fun he => h.ne' (congrArg key he))).2 fun a => ?_)
  simp only [List.mem_ofFn, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨-, hspec, -⟩ := tailLabel_spec (G := G) (G.lineAt L p e j).1
    rw [(G.lineAt L p e j).2] at hspec
    rcases hx : G.tailLabel L p (G.lineAt L p e j).1 with x | e' <;> rw [hx] at hspec
    · obtain ⟨hd, hm, hc⟩ := hspec
      refine Or.inl ⟨x, ?_, rfl⟩
      rcases Bool.eq_false_or_eq_true x.2.2.1 with hs | hs
      · exact Or.inr (hmem.2 ⟨⟨hd.symm, hm, hs⟩, hc⟩)
      · exact Or.inl (hmem.2 ⟨⟨hd.symm, hm, hs⟩, hc⟩)
    · exact Or.inr (congrArg Sum.inr (show e = e' from hspec).symm)
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · obtain ⟨top, hx⟩ : ∃ top, x ∈ word top := hx.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      obtain ⟨⟨hd, hm, -⟩, hc⟩ := hmem.1 hx
      have he : Γ.edge x.1 = e := by rw [hd, G.edge_tail]
      obtain ⟨i, hi, hl⟩ := exists_tailLabel_eq (G := G) hm hc (by rw [he, hd])
      exact ⟨(G.lineAt L p e).symm ⟨i, hi.trans he⟩, by rw [Equiv.apply_symm_apply, hl]⟩
    · exact ⟨(G.lineAt L p e).symm ⟨Sum.inr e, rfl⟩, by
        rw [Equiv.apply_symm_apply]; rfl⟩

variable {C : Type w}

/-- **The signed colours of the lines of an edge from left to right**: those of the points of the
bundle, bottom sheet before top sheet, and that of the edge. -/
theorem ofFn_bandColour [Finite E] [DecidableEq P] {tl : E → D} (htail : G.tail = tl) (X : C)
    (dir : Bool) (up : E → Bool) (col : E → C) (e : E) :
    List.ofFn (G.bandColour L p X dir up col e) =
      (Modular.bundleWord L (fun q => decide (q = p)) tl e false ++
        Modular.bundleWord L (fun q => decide (q = p)) tl e true).map
          (fun x => (X, isExit L x == dir)) ++ [(col e, up e)] := by
  have h := congrArg (List.map (Sum.elim (fun x => (X, isExit L x == dir)) fun e => (col e, up e)))
    (ofFn_tailLabel (G := G) (p := p) htail e)
  rw [List.map_ofFn, List.map_append, List.map_map, List.map_singleton] at h
  refine (congrArg List.ofFn (funext fun j => ?_)).trans h
  obtain ⟨-, -, hd⟩ := tailLabel_spec (G := G) (G.lineAt L p e j).1
  simp only [bandColour, comp_apply, hd dir up]
  rcases (G.lineAt L p e j).1 with k | e' <;> rfl

/-! ### The bent boxes -/

/-- **Bent boxes with the places of the lines** exist over all edges. -/
theorem exists_bendProfiles [Finite E] :
    ∃ Bd : E → BendProfile, ∀ e, (Bd e).HasLanes (G.bandU L p e) :=
  ⟨_, fun e =>
    (exists_bendProfile (strictAnti_bandU (G := G) e) fun _ => lineU_mem_band _).choose_spec⟩

/-- In bent boxes with these places the ends of a line stand over its two legs. -/
theorem row_bandPlace [Finite E] {Bd : E → BendProfile}
    (hBd : ∀ e, (Bd e).HasLanes (G.bandU L p e)) (i : LineIndex L p) :
    ((Bd (lineEdge L p i)).row (G.bandPlace L p i false) ∈
        Icc (1 / 6 - (Bd (lineEdge L p i)).width) (1 / 6 + (Bd (lineEdge L p i)).width) ∧
      (Bd (lineEdge L p i)).across (1 / 6 - (Bd (lineEdge L p i)).row (G.bandPlace L p i false)) =
        G.lineU L p i) ∧
    ((Bd (lineEdge L p i)).row (G.bandPlace L p i true) ∈
        Icc (5 / 6 - (Bd (lineEdge L p i)).width) (5 / 6 + (Bd (lineEdge L p i)).width) ∧
      (Bd (lineEdge L p i)).across ((Bd (lineEdge L p i)).row (G.bandPlace L p i true) - 5 / 6) =
        G.lineU L p i) := by
  set j := (G.lineAt L p (lineEdge L p i)).symm ⟨i, rfl⟩ with hj
  have hu : G.bandU L p (lineEdge L p i) j = G.lineU L p i := by
    simp only [bandU, hj, Equiv.apply_symm_apply]
  obtain ⟨h₁, h₂, -, -⟩ := hBd (lineEdge L p i) j
  obtain ⟨-, -, h₃, h₄⟩ := hBd (lineEdge L p i) j.rev
  rw [Fin.rev_rev] at h₄
  simp only [bandPlace, cond_false, cond_true, ← hj]
  exact ⟨⟨Ioo_subset_Icc_self h₁, h₂.trans hu⟩, Ioo_subset_Icc_self h₃, h₄.trans hu⟩

/-- **The bottom row of a bent box consists of the ends of the lines** of its edge. -/
theorem mem_boundary_bandRow_iff_line [Finite E] (X : C) (dir : Bool) (up : E → Bool)
    (col : E → C) (e : E) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    a ∈ (boundary (bandRow (G.bandColour L p X dir up col e))).pts ↔
      ∃ i b, lineEdge L p i = e ∧ a = ((1 / 2, G.bandPlace L p i b), (1, 0),
        Sum.elim (fun _ => X) col i, !(b == G.lineDir L p dir up i)) := by
  have hplace : ∀ (j : Fin (Nat.card {i : LineIndex L p // lineEdge L p i = e})) (b : Bool),
      G.bandPlace L p (G.lineAt L p e j).1 b =
        bif b then 1 / 2 + laneY (Nat.card {i : LineIndex L p // lineEdge L p i = e}) j.rev / 2
        else laneY (Nat.card {i : LineIndex L p // lineEdge L p i = e}) j / 2 := fun j b => by
    obtain ⟨⟨i, rfl⟩, hi⟩ : ∃ x, G.lineAt L p e j = x := ⟨_, rfl⟩
    rw [hi]
    simp only [bandPlace, ← hi, Equiv.symm_apply_apply]
  rw [mem_boundary_bandRow]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨_, false, (G.lineAt L p e j).2, ?_⟩
      rw [hplace]
      simp [bandColour]
    · refine ⟨_, true, (G.lineAt L p e j).2, ?_⟩
      rw [hplace]
      simp [bandColour]
  · rintro ⟨i, b, rfl, rfl⟩
    obtain ⟨j, hj⟩ := (G.lineAt L p (lineEdge L p i)).surjective ⟨i, rfl⟩
    have hi : (G.lineAt L p (lineEdge L p i) j).1 = i := congrArg Subtype.val hj
    have hp := hplace j b
    rw [hi] at hp
    rw [hp]
    cases b
    · exact Or.inl ⟨j, by simp [bandColour, hi]⟩
    · exact Or.inr ⟨j, by simp [bandColour, hi]⟩

end ThickGraph

end LatticeConjectures.Skein
