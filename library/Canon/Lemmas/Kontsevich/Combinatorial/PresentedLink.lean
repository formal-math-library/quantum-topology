/-
The framed link that a decomposed parenthesised diagram presents.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Assembly
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.DiagramComponents
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.LevelCuts
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.DrawsLevels

/-!
# A diagram presents one framed link

Every decomposed parenthesised diagram is the picture of a closed tangle: its word is the word of
some tangle, whose closed curves are numbered as the components of the diagram.  Two links with the
same diagram are isotopic, as both are isotopic to the link of a plat of its word.  So a diagram
presents exactly one framed oriented link, up to isotopy, and every framed link has a diagram
(`Kontsevich.ParenthesizedDiagram.exists_presents`).

## Main results

* `Kontsevich.ParenthesizedDiagram.exists_tangle_draws`: every diagram is the picture of a closed
  tangle.
* `Kontsevich.ParenthesizedDiagram.exists_forall_presents_iff`: the framed links that it presents
  are one isotopy class.
-/

open scoped Manifold
open Braid StrandChord StrandChord.Plat StrandChord.SlicedPlat Autonomous.WordCat

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ}

/-- The links that a diagram presents are isotopic to one link, that of a plat of its word. -/
theorem exists_isotopicB_of_presents (D : ParenthesizedDiagram k) :
    ∃ L₁ : Link3 k, ∀ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
      D.Presents L → L.toLink.IsotopicB L₁ := by
  have hΨ := kzAssociator_isAssociator
  obtain ⟨f, g, hf, hgf, hrho, hcap, -, -⟩ := D.exists_plat hΨ D.walk_ne_nil
    D.maxima_eq_numCaps.symm (D.toPerm_eventsWord hΨ)
  have hbase : Plat.IsBase D.platPerm f g := by
    intro s i
    rw [Plat.sameCycle_slotPerm_iff hf.parity]
    have hinv : ∀ (m : ℕ) b, g ((rho D.platPerm)^[m] b) = g b := by
      intro m b
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', hrho, ih]
    refine ⟨fun hs => ?_, ?_⟩
    · obtain ⟨i', ⟨m, hm⟩, -⟩ := hf.existsUnique s
      have e : g s = i' := by rw [← hm, hinv, hgf]
      exact ⟨m, by rw [← hs, e]; exact hm⟩
    · rintro ⟨m, rfl⟩
      rw [hinv, hgf]
  have hsucc : ∀ j, D.capsAbove (j + 1) = D.capsAbove j + Plat.numCaps (D.window j) := fun j => by
    simp [capsAbove, List.range_succ]
  have hmono : Monotone D.capsAbove := monotone_nat_of_le_succ fun j => by rw [hsucc]; omega
  have hlt : ∀ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ)
      {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) → D.capsAbove j < D.maxima := by
    intro j hj t i hi hl
    have h := D.two_mul_capsAbove le_rfl
    rw [D.dead_length, Level.Shape.cutWidth_of_le le_rfl] at h
    have h1 : Plat.numCaps (D.window j) = 1 := by
      simp [window, List.getElem?_eq_getElem hj, hl, slab, Plat.numCaps]
    have h2 := hmono (Nat.succ_le_of_lt hj)
    rw [Nat.succ_eq_add_one, hsucc, h1] at h2
    omega
  rw [← D.toPerm_eventsWord hΨ] at hbase hcap
  clear hf hrho
  revert f g hbase hcap hgf hlt
  rw [D.maxima_eq_numCaps]
  intro f g hgf hcap hbase hlt
  have hw := D.isPath_slabWord
  obtain ⟨L₁, hM, hP, -⟩ := (Plat.hierDatum D.platWord (1 / 4)).exists_link
    (Plat.isPlat_hierDatum (Plat.isPlatWord_eventsWord hw) (by norm_num) (by norm_num))
    (f := f) (g := g) hbase
  refine ⟨L₁, fun L hD => ?_⟩
  rcases k with _ | k
  · exact Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun c => c.elim0)
  let comp : ℕ → Fin (k + 1) := fun j => if h : j < Plat.numCaps D.slabWord then
    g (slot ((BraidGroup.toPerm _ (BraidGroup.mk _ (FreeGroup.mk D.platWord))).symm
      (StrandChord.Plat.even ⟨j, h⟩))) else 0
  refine hD.isotopicB_plat hw hgf comp (fun j hj t i _ hl => ?_) (fun b => ?_)
    (ε := 1 / 4) (by norm_num) (by norm_num) hM hP
  · simp only [comp, dif_pos (hlt j hj t i hl)]
    exact hcap j hj t i hl ⟨_, hlt j hj t i hl⟩ rfl
  · simp only [comp, dif_pos b.isLt]

open SkeinStructure.LoopExpansion in
/-- Diagrams with the same levels and directions have their points distributed alike over the
components. -/
theorem componentOf_eq_of_levels_eq {k' : ℕ} {D : ParenthesizedDiagram k}
    {D' : ParenthesizedDiagram k'} (hl : D'.levels = D.levels) (hd : D'.dirs = D.dirs)
    {s t : D.Strand} {s' t' : D'.Strand} (hs : s'.1 = s.1) (ht : t'.1 = t.1)
    (h : D.componentOf s = D.componentOf t) : D'.componentOf s' = D'.componentOf t' := by
  have hpt : ∀ u : D.Strand, u.1 ∈ Level.cutPoints D'.dirs D'.levels.length := fun u => by
    rw [hl, hd]
    exact u.2
  have hlen : D'.levels.length = D.levels.length := congrArg _ hl
  have hlev : ∀ (j : ℕ) (hj : j < D.levels.length),
      D'.levels[j]'(hj.trans_eq hlen.symm) = D.levels[j] := fun j hj => by simp [hl]
  have key := eq_of_componentOf_eq D (fun u => D'.componentOf ⟨u.1, hpt u⟩)
    (fun u v hj hne h1 h2 => D'.componentOf_eq_of_edge_eq (D'.edge_thru (s := ⟨u.1, hpt u⟩)
      (s' := ⟨v.1, hpt v⟩) (hj.trans_eq hlen.symm) (by rwa [hlev _ hj]) h1 (by rwa [hlev _ hj])))
    (fun j hj u v h1 h2 h3 h4 => componentOf_eq_of_isCapEnd D' (hj.trans_eq hlen.symm) h1 h2
      (by rwa [hlev _ hj]) (by rwa [hlev _ hj]))
    (fun j hj u v h1 h2 h3 h4 => componentOf_eq_of_isCupEnd D' (hj.trans_eq hlen.symm) h1 h2
      (by rwa [hlev _ hj]) (by rwa [hlev _ hj])) h
  exact (congrArg D'.componentOf (Subtype.ext hs)).trans
    (key.trans (congrArg D'.componentOf (Subtype.ext ht)).symm)

/-- Diagrams with the same levels and directions have the same components, up to their numbers. -/
theorem exists_equiv_walk {k' : ℕ} {D : ParenthesizedDiagram k} {D' : ParenthesizedDiagram k'}
    (hl : D'.levels = D.levels) (hd : D'.dirs = D.dirs) :
    ∃ e : Fin k ≃ Fin k', ∀ c x, x ∈ D.walk c ↔ x ∈ D'.walk (e c) := by
  have hp : ∀ {n : ℕ} (E : ParenthesizedDiagram n) (c : Fin n), ∃ s : E.Strand,
      E.componentOf s = c := fun E c => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (E.walk_ne_nil c)
    exact ⟨⟨x, E.mem_cutPoints_of_mem_walk hx⟩, (E.componentOf_eq_iff _ c).2 hx⟩
  choose p hp' using hp D
  choose q hq using hp D'
  have hpt : ∀ u : D.Strand, u.1 ∈ Level.cutPoints D'.dirs D'.levels.length := fun u => by
    rw [hl, hd]
    exact u.2
  have hqt : ∀ u : D'.Strand, u.1 ∈ Level.cutPoints D.dirs D.levels.length := fun u => by
    rw [← hl, ← hd]
    exact u.2
  have hiff : ∀ (u v : D.Strand), D.componentOf u = D.componentOf v ↔
      D'.componentOf ⟨u.1, hpt u⟩ = D'.componentOf ⟨v.1, hpt v⟩ := fun u v =>
    ⟨componentOf_eq_of_levels_eq hl hd rfl rfl, componentOf_eq_of_levels_eq hl.symm hd.symm rfl rfl⟩
  refine ⟨Equiv.ofBijective (fun c => D'.componentOf ⟨(p c).1, hpt _⟩) ⟨fun c c' h => ?_,
    fun c => ⟨D.componentOf ⟨(q c).1, hqt _⟩, ?_⟩⟩, fun c x => ?_⟩
  · rw [← hp' c, ← hp' c']
    exact (hiff _ _).2 h
  · exact ((hiff _ _).1 (hp' _)).trans (hq c)
  · constructor
    · intro hx
      have hx' := D.mem_cutPoints_of_mem_walk hx
      refine (D'.componentOf_eq_iff ⟨x, hpt ⟨x, hx'⟩⟩ _).1 ((hiff ⟨x, hx'⟩ _).1 ?_)
      rw [hp', D.componentOf_eq_iff]
      exact hx
    · intro hx
      have hx' := D'.mem_cutPoints_of_mem_walk hx
      refine (D.componentOf_eq_iff ⟨x, hqt ⟨x, hx'⟩⟩ _).1 ?_
      rw [← hp' c, hiff]
      exact (D'.componentOf_eq_iff ⟨x, hx'⟩ _).2 hx

open SkeinStructure.LoopExpansion in
/-- **Every diagram is drawn**: it is the picture of a closed tangle. -/
theorem exists_tangle_draws (D : ParenthesizedDiagram k) : ∃ T : TangleB 0 k, D.Draws T := by
  obtain ⟨a, c, S, -, -, ⟨hbot, htop⟩, hW⟩ :=
    TangleB.exists_isMorseWord_of_isPath D.slabWord D.isPath_slabWord
  obtain rfl : a = 0 := by
    have h : S.toTangleB.topWord.length + S.toTangleB.botWord.length = 2 * a :=
      S.toTangleB.length_topWord_add_length_botWord
    rw [show S.toTangleB.botWord = [] from hbot, show S.toTangleB.topWord = [] from htop] at h
    simp at h
    omega
  let st : List (Level.Shape × Option (Slab TangleB.RibbonCat.sig) × List Bool) :=
    List.ofFn fun j : Fin D.levels.length => (D.levels[j], D.slab j D.levels[j], D.signs j)
  have hlen : st.length = D.levels.length := List.length_ofFn
  have hget : ∀ j (hj : j < st.length),
      st[j] = (D.levels[j]'(hlen ▸ hj), D.slab j (D.levels[j]'(hlen ▸ hj)), D.signs j) :=
    fun j hj => by simp [st]
  have hend : ∀ j, D.levels.length ≤ j → D.signs j = [] := fun j hj => by
    have hj' : D.slices.length ≤ j := by simpa [levels, Level.shapes] using hj
    rcases hj'.eq_or_lt with rfl | hj'
    · simp [signs, dirs, Level.dirsOf]
    · rw [signs, dirs, Level.dirsOf, List.getD_eq_default _ _ (by simpa using hj')]
      rfl
  have hcut : ∀ j, ((st.map fun x => x.2.2) ++ [([] : List Bool)]).getD j [] = D.signs j := by
    intro j
    rcases lt_or_ge j D.levels.length with hj | hj
    · rw [List.getD_append _ _ _ _ (by simpa [hlen] using hj), List.getD_eq_getElem _ _
        (by simpa [hlen] using hj), List.getElem_map, hget j (hj.trans_eq hlen.symm)]
    · rw [hend j hj, List.getD_append_right _ _ _ _ (by simpa [hlen] using hj)]
      rcases j - (st.map fun x => x.2.2).length with _ | m <;> simp
  have hslabs : (st.filterMap fun x => x.2.1) = D.slabWord.reverse := by
    have h1 : ∀ o : Option (Slab TangleB.RibbonCat.sig), o.toList.reverse = o.toList := by
      rintro (_ | _) <;> rfl
    rw [slabWord, List.reverse_flatten, List.map_reverse, List.reverse_reverse, List.map_map,
      List.filterMap_eq_flatMap_toList, List.flatMap]
    refine congrArg List.flatten (List.ext_getElem (by simp [hlen]) fun j h h' => ?_)
    have hj : j < st.length := by simpa using h
    rw [List.getElem_map, hget j hj]
    simp [window, h1, List.getElem?_eq_getElem (hj.trans_eq hlen)]
  have hfst : st.map Prod.fst = D.levels := by
    simp [st, List.map_ofFn, Function.comp_def]
  have hzero : D.signs 0 = [] := by
    by_cases h : D.levels = []
    · exact hend 0 (by simp [h])
    · exact D.signs_zero h
  obtain ⟨D', hl, hs, hT⟩ := exists_draws_of_cuts hW hslabs (by rw [hcut, hzero])
    (fun j hj => by rw [hcut, hget j hj]; exact draws₁_level D (hlen ▸ hj))
    (by rw [hfst]; exact D.brackets)
  rw [hfst] at hl
  have hd : D'.dirs = D.dirs := by
    have hn : D'.slices.length = D.slices.length := by
      simpa [levels, Level.shapes] using congrArg List.length hl
    refine List.ext_getElem (by simp [dirs, Level.dirsOf, hn]) fun j h h' => ?_
    have h2 : D'.signs j = D.signs j := (hs j).trans (hcut j)
    rw [signs, signs, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h'] at h2
    exact List.map_injective_iff.2 Bool.not_injective h2
  obtain ⟨e, he⟩ := exists_equiv_walk hl hd
  obtain ⟨D'', hl', hd', hw', hT'⟩ := exists_renumber D' e hT
  obtain ⟨z, h1, h2, h3⟩ := hT'
  have hl'' : D''.levels = D.levels := hl'.trans hl
  have hd'' : D''.dirs = D.dirs := hd'.trans hd
  have hlen'' : D''.levels.length = D.levels.length := congrArg _ hl''
  refine ⟨selectCircles S.toTangleB e.toEmbedding, z, hlen'' ▸ h1, hlen'' ▸ h2, fun j => ?_⟩
  obtain ⟨hx, hy, hon⟩ := h3 (Fin.cast hlen''.symm j)
  have hsg : ∀ i, D''.signs i = D.signs i := fun i => by rw [signs, signs, hd'']
  have hsl : D''.slab j D.levels[j] = D.slab j D.levels[j] := by
    cases D.levels[j] <;> simp [slab, signs, isUp, hd'']
  refine ⟨hsg j ▸ hx, ?_, fun c i hi => hon c i (by rw [hw']; exact (he c _).1 hi)⟩
  rw [← hsl]
  simpa [hl''] using hy

/-- **A diagram presents exactly one framed oriented link**: there is one, and the framed links that
the diagram presents are those isotopic to it, component by component, with the same framing. -/
theorem exists_forall_presents_iff (D : ParenthesizedDiagram k) :
    ∃ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k, ∀ L',
      D.Presents L' ↔ L'.framing = L.framing ∧ L.toLink.IsotopicB L'.toLink := by
  obtain ⟨T, hT⟩ := D.exists_tangle_draws
  have hL : D.Presents ⟨circleLink3 T, D.selfWrithe⟩ :=
    ⟨fun _ => rfl, T, circleLink3 T, hT, fun _ _ => ofBoxSpace_apply _, .refl _⟩
  obtain ⟨L₁, h₁⟩ := D.exists_isotopicB_of_presents
  refine ⟨_, fun L' => ⟨fun h => ⟨funext h.1, (h₁ _ hL).trans (h₁ _ h).symm⟩, fun h => ?_⟩⟩
  exact ⟨fun c => congrFun h.1 c, T, circleLink3 T, hT, fun _ _ => ofBoxSpace_apply _, h.2.symm⟩

end Kontsevich.ParenthesizedDiagram
