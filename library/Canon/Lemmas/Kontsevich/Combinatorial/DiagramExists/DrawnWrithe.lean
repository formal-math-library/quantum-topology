/-
The self-writhe of a drawn diagram as the blackboard number of the tangle.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.BoardCrossings
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.SlabRow
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramWord
import Canon.Lemmas.Kontsevich.Combinatorial.DrawsWalk

/-!
# The self-writhe of a drawn diagram

The double points of the projection of a drawn tangle are the crossings of the diagram: each lies
in the window of a level with a crossing, and the branches through it leave the window upwards at
the two points of the cut above the crossing.  A component of the tangle therefore crosses itself
at exactly the crossings of which both upper points lie on its walk, and the self-writhe of the
component is its blackboard number.

* `Kontsevich.CutWalk.exists_passage`: the passage of a window through a point inside it.
* `Kontsevich.CutWalk.exists_top_place`: the upper end of a branch of a crossing.
* `Kontsevich.ParenthesizedDiagram.Draws.selfWrithe_eq_boardNumber`.
-/

open Set Filter Topology Autonomous.WordCat TangleB

namespace TangleB

variable {a c : ℕ} {T : TangleB a c}

/-- Points over one point of the plane at a regular level are one point. -/
theorem IsLevelWord.eq_of_proj_eq {z : ℝ} {l : List Bool} (h : T.IsLevelWord 0 T.width z l)
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hj' : j' ∈ T.jets) (hz : j.1.2.2 = z)
    (he : proj j.1 = proj j'.1) : j = j' := by
  obtain ⟨-, js, hm, hpw, -, -⟩ := h
  obtain ⟨h1, h2⟩ : j.1.1 = j'.1.1 ∧ j.1.2.2 = j'.1.2.2 := Prod.mk.injEq .. ▸ he
  by_contra hne
  exact fst_ne_of_pairwise_fst_lt hpw
    ((hm _).2 ⟨hj, hz, (T.fst_mem_Ioo_of_mem_jets hj).1, (T.fst_mem_Ioo_of_mem_jets hj).2⟩)
    ((hm _).2 ⟨hj', h2 ▸ hz, (T.fst_mem_Ioo_of_mem_jets hj').1,
      (T.fst_mem_Ioo_of_mem_jets hj').2⟩) hne h1

/-- Two points over one point of the plane in a window with one node lie over the node, and the
node is a crossing. -/
theorem eq_node_of_proj_eq {x ζ lo hi : ℝ} {s : Slab RibbonCat.sig}
    (hn : T.IsNode (x, ζ) s.gen) (hL : T.IsStrandWord 0 x ζ s.left)
    (hR : T.IsStrandWord x T.width ζ s.right)
    (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l)
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hj' : j' ∈ T.jets)
    (he : proj j.1 = proj j'.1) (hne : j.1 ≠ j'.1) (hz : j.1.2.2 ∈ Icc lo hi) :
    proj j.1 = (x, ζ) ∧ ∃ b, s.gen = .box b := by
  have hne' : j ≠ j' := fun e => hne (congrArg Prod.fst e)
  obtain ⟨h1, h2⟩ : j.1.1 = j'.1.1 ∧ j.1.2.2 = j'.1.2.2 := Prod.mk.injEq .. ▸ he
  have hζ : j.1.2.2 = ζ := by
    by_contra hζ
    obtain ⟨l, hl⟩ := hreg _ hz hζ
    exact hne' (hl.eq_of_proj_eq hj hj' rfl he)
  obtain ⟨hx₀, hx₁⟩ := T.fst_mem_Ioo_of_mem_jets hj
  have hx : j.1.1 = x := by
    rcases lt_trichotomy j.1.1 x with hlt | heq | hgt
    · obtain ⟨js, hm, hpw, -⟩ := hL
      exact absurd h1 (fst_ne_of_pairwise_fst_lt hpw ((hm _).2 ⟨hj, hζ, hx₀, hlt⟩)
        ((hm _).2 ⟨hj', h2 ▸ hζ, h1 ▸ hx₀, h1 ▸ hlt⟩) hne')
    · exact heq
    · obtain ⟨js, hm, hpw, -⟩ := hR
      exact absurd h1 (fst_ne_of_pairwise_fst_lt hpw ((hm _).2 ⟨hj, hζ, hgt, hx₁⟩)
        ((hm _).2 ⟨hj', h2 ▸ hζ, h1 ▸ hgt, h1 ▸ hx₁⟩) hne')
  have hq : proj j.1 = (x, ζ) := Prod.ext hx hζ
  refine ⟨hq, ?_⟩
  cases hg : s.gen with
  | box b => exact ⟨b, rfl⟩
  | cup b =>
    rw [hg] at hn
    obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hn
    exact absurd ((hall _ hj hq).trans (hall _ hj' (he ▸ hq)).symm) hne
  | cap b =>
    rw [hg] at hn
    obtain ⟨κ, t, -, -, -, -, -, -, hall⟩ := hn
    exact absurd ((hall _ hj hq).trans (hall _ hj' (he ▸ hq)).symm) hne

end TangleB

namespace Kontsevich

namespace CutWalk

variable {k : ℕ} {T : TangleB 0 k} {κ κ' : Fin k} {lo hi ζ : ℝ}

/-- The place of a point counts the points of the tangle on its left at its height. -/
theorem circlePlace_eq_ncard_carrier (T : TangleB 0 k) (κ : Fin k) (τ : ℝ) :
    circlePlace T κ τ =
      {q ∈ T.carrier | q.2.2 = circleHeight T κ τ ∧ q.1 < (T.circle κ τ).1}.ncard := by
  have he : {q ∈ T.carrier | q.2.2 = circleHeight T κ τ ∧ q.1 < (T.circle κ τ).1} =
      Prod.fst '' T.levelJets 0 (T.circle κ τ).1 (circleHeight T κ τ) := by
    ext q
    rw [carrier_eq_image_jets]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hz, hx⟩
      exact ⟨j, ⟨hj, hz, (T.fst_mem_Ioo_of_mem_jets hj).1, hx⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hz, -, hx⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hz, hx⟩
  rw [he, InjOn.ncard_image fun j hj j' hj' e => T.jets_ext hj.1 hj'.1 e]
  rfl

/-- **The passage of a window through a point inside it.** -/
theorem exists_passage {τ₀ σ : ℝ} (hlo : lo < circleHeight T κ τ₀)
    (hhi : circleHeight T κ τ₀ < hi) (hσ : circleHeight T κ σ ∉ Ioo lo hi) :
    ∃ t t', IsPassage T lo hi κ t t' ∧ τ₀ ∈ Ioo t t' := by
  set S := {τ | circleHeight T κ τ ∉ Ioo lo hi}
  have hclosed : IsClosed S :=
    (isOpen_Ioo.preimage (T.contDiff_circleHeight κ).continuous).isClosed_compl
  have hper : ∀ n : ℤ, σ + n ∈ S := fun n => by
    have h := (T.circleHeight_periodic κ).int_mul n σ
    rw [mul_one] at h
    show circleHeight T κ (σ + n) ∉ Ioo lo hi
    rwa [h]
  have hbelow : (S ∩ Iic τ₀).Nonempty :=
    ⟨σ + ⌊τ₀ - σ⌋, hper _, by simpa using (le_sub_iff_add_le').1 (Int.floor_le (τ₀ - σ))⟩
  have habove : (S ∩ Ici τ₀).Nonempty :=
    ⟨σ + ⌈τ₀ - σ⌉, hper _, by simpa using (sub_le_iff_le_add').1 (Int.le_ceil (τ₀ - σ))⟩
  have h₀ : τ₀ ∉ S := fun h => h ⟨hlo, hhi⟩
  have hb : BddAbove (S ∩ Iic τ₀) := ⟨τ₀, fun _ h => h.2⟩
  have ha : BddBelow (S ∩ Ici τ₀) := ⟨τ₀, fun _ h => h.2⟩
  have hmt := (hclosed.inter isClosed_Iic).csSup_mem hbelow hb
  have hmt' := (hclosed.inter isClosed_Ici).csInf_mem habove ha
  set t := sSup (S ∩ Iic τ₀)
  set t' := sInf (S ∩ Ici τ₀)
  have ht : t < τ₀ := lt_of_le_of_ne hmt.2 fun e => h₀ (e ▸ hmt.1)
  have ht' : τ₀ < t' := lt_of_le_of_ne hmt'.2 fun e => h₀ (e.symm ▸ hmt'.1)
  have hin : ∀ τ ∈ Ioo t t', lo < circleHeight T κ τ ∧ circleHeight T κ τ < hi := by
    intro τ hτ
    by_contra h
    have hS : τ ∈ S := fun h' => h h'
    rcases le_total τ τ₀ with hle | hle
    · exact (le_csSup hb ⟨hS, hle⟩).not_gt hτ.1
    · exact (csInf_le ha ⟨hS, hle⟩).not_gt hτ.2
  have hend : ∀ τ ∈ closure (Ioo t t'), τ ∈ S →
      circleHeight T κ τ = lo ∨ circleHeight T κ τ = hi := by
    intro τ hτ hS
    have hmem : circleHeight T κ τ ∈ Icc lo hi :=
      closure_minimal (fun _ h => Ioo_subset_Icc_self h) isClosed_Icc
        (map_mem_closure (T.contDiff_circleHeight κ).continuous hτ fun σ' hσ' => hin σ' hσ')
    rcases eq_or_lt_of_le hmem.1 with e | e
    · exact Or.inl e.symm
    · exact Or.inr (eq_of_le_of_not_lt hmem.2 fun h => hS ⟨e, h⟩)
  have htt' := ht.trans ht'
  refine ⟨t, t', ⟨htt', hend t ?_ hmt.1, hend t' ?_ hmt'.1, hin⟩, ht, ht'⟩ <;>
    rw [closure_Ioo htt'.ne]
  · exact left_mem_Icc.2 htt'.le
  · exact right_mem_Icc.2 htt'.le

variable {s : Slab RibbonCat.sig}

/-- **The upper end of a branch of a crossing.** The branch with the larger slope reaches the
upper side of the window at the right place of the crossing, the other one at the left place. -/
theorem exists_top_place (hlo : lo < ζ) (hhi : ζ < hi) (hlay : T.IsLayerAt 0 T.width ζ s)
    (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l)
    {b : Bool × Bool × Bool} (hg : s.gen = .box b) {τ₀ σ' : ℝ}
    (hz : circleHeight T κ τ₀ = ζ) (hw : (deriv (T.circle κ) τ₀).2.2 ≠ 0)
    (hproj : proj (T.circle κ' σ') = proj (T.circle κ τ₀))
    (hne : T.circle κ' σ' ≠ T.circle κ τ₀) :
    ∃ τ, circleHeight T κ τ = hi ∧ circlePlace T κ τ =
      s.left.length + (1 - if circleSlope T κ' σ' < circleSlope T κ τ₀ then 0 else 1) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, circleHeight T κ σ ∉ Ioo lo hi := by
    by_contra! hall
    obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (nonempty_Icc.2 zero_le_one) (T.contDiff_circleHeight κ).continuous.continuousOn
    have hmax : ∀ τ, circleHeight T κ τ ≤ circleHeight T κ r := fun τ => by
      obtain ⟨u, hu, he⟩ := (T.circleHeight_periodic κ).exists_mem_Ico₀ zero_lt_one τ
      exact he ▸ hr (Ico_subset_Icc_self hu)
    have hr0 : (deriv (T.circle κ) r).2.2 = 0 :=
      IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hmax) (hasDerivAt_circleHeight T κ r)
    have hrζ : circleHeight T κ r = ζ := by
      by_contra hne
      obtain ⟨l, hl⟩ := hreg _ (Ioo_subset_Icc_self (hall r)) hne
      exact vert_ne_zero_of_isLevelWord hl hr0
    exact hw (IsLocalMax.hasDerivAt_eq_zero
      (Eventually.of_forall fun τ => (hmax τ).trans_eq (hrζ.trans hz.symm))
      (hasDerivAt_circleHeight T κ τ₀))
  obtain ⟨t, t', hp, hmem⟩ := exists_passage (hz ▸ hlo) (hz ▸ hhi) hσ
  have hne' := hp.height_ne hlo hhi hlay hreg hmem hz hw
  have hb := hp.crossing_branch hlo hhi hlay hreg hg hmem hz hproj hne
  rcases hp.left with e | e
  · exact ⟨t', hp.right.resolve_left (e ▸ hne'.symm),
      hb.2.2 (hp.right.resolve_left (e ▸ hne'.symm))⟩
  · exact ⟨t, e, hb.1.2 e⟩

end CutWalk

namespace ParenthesizedDiagram

open CutWalk

variable {k : ℕ} {D : ParenthesizedDiagram k} {T : TangleB 0 k}

/-- A crossing of a drawn diagram: the point of the plane over which it lies in the window of its
level, its kind, and the components that cross themselves there. -/
theorem exists_crossing_point {lo hi : ℝ} {j : ℕ} (hj : j < D.levels.length) {pos : Bool}
    {t₀ : FreeMagma Unit} {i : ℕ} {hi₀ : i < t₀.length}
    (hl : D.levels[j] = .crossing pos t₀ i (hi := hi₀))
    (hword : T.IsWordIn 0 T.width lo hi [] (D.slab j D.levels[j]).toList)
    (hlevel : T.IsLevelWord 0 T.width hi (D.signs j))
    (hwalk : ∀ c m, (j, m) ∈ D.walk c → ∃ p ∈ range (T.circle c), p.2.2 = hi ∧
      {q ∈ T.carrier | q.2.2 = hi ∧ q.1 < p.1}.ncard = m) :
    ∃ (q : ℝ × ℝ) (s t : Bool), T.IsCross q pos s t ∧
      (D.isUp (j, i) = D.isUp (j, i + 1) ↔ s = t) ∧ lo < q.2 ∧ q.2 < hi ∧
      (∀ J ∈ T.jets, ∀ J' ∈ T.jets, proj J.1 = proj J'.1 → J.1 ≠ J'.1 →
        J.1.2.2 ∈ Icc lo hi → proj J.1 = q) ∧
      ∀ c c', (∃ σ σ', T.circle c σ ≠ T.circle c' σ' ∧ proj (T.circle c σ) = q ∧
          proj (T.circle c' σ') = q) ↔ ((j, i) ∈ D.walk c ∧ (j, i + 1) ∈ D.walk c') ∨
            ((j, i) ∈ D.walk c' ∧ (j, i + 1) ∈ D.walk c) := by
  rw [hl] at hword
  obtain ⟨ζ, hlo, hhi, hlay, hreg⟩ := hword.exists_layer_of_singleton
  obtain ⟨-, x, -, -, hn, hL, hR⟩ := id hlay
  -- the words of the cut above the crossing
  have hpath := D.isPath_window hj
  simp only [window, List.getElem?_eq_getElem hj, hl, Option.bind_some, slab, Option.toList_some,
    IsPath, Slab.tgt, Gen.cod] at hpath
  have hlen : i + 2 ≤ (D.signs j).length := by
    have h := congrArg List.length hpath.2
    simp at h
    omega
  have hsign : ∀ m, m < (D.signs j).length → (D.signs j)[m]? = some (!D.isUp (j, m)) := by
    intro m hm
    have hm' : m < (D.dirs.getD j []).length := by simpa [signs] using hm
    rw [signs, isUp, List.getElem?_map, List.getElem?_eq_getElem hm', Option.map_some,
      List.getD_eq_getElem _ _ hm']
  have hst : D.isUp (j, i) = D.isUp (j, i + 1) ↔
      (!D.isUp (j + 1, i)) = (!D.isUp (j + 1, i + 1)) := by
    have h0 := congrArg (fun l : List Bool => l[i]?) hpath.2
    have h1 := congrArg (fun l : List Bool => l[i + 1]?) hpath.2
    simp only [hsign i (by omega), hsign (i + 1) (by omega)] at h0 h1
    have hi' : i ≤ (D.signs j).length := by omega
    simp [List.length_take, Nat.min_eq_left hi'] at h0 h1
    rw [h0, h1]
    cases D.isUp (j, i) <;> cases D.isUp (j, i + 1) <;> simp
  refine ⟨(x, ζ), _, _, hn, hst, hlo, hhi,
    fun J hJ J' hJ' he hne hz => (eq_node_of_proj_eq hn hL hR hreg hJ hJ' he hne hz).1, ?_⟩
  -- the two branches
  obtain ⟨J, hJ, J', hJ', hJq, hJq', hy, hall, hw, hw', hslope, -⟩ := hn
  obtain ⟨κ, σ, rfl⟩ := exists_circle_of_mem_jets hJ
  obtain ⟨κ', σ', rfl⟩ := exists_circle_of_mem_jets hJ'
  have hne : T.circle κ σ ≠ T.circle κ' σ' := fun e => hy (by rw [e])
  have hproj : proj (T.circle κ' σ') = proj (T.circle κ σ) := hJq'.trans hJq.symm
  obtain ⟨τ, hτ, hτp⟩ := exists_top_place hlo hhi hlay hreg rfl (congrArg Prod.snd hJq) hw hproj
    hne.symm
  obtain ⟨τ', hτ', hτp'⟩ := exists_top_place hlo hhi hlay hreg rfl (congrArg Prod.snd hJq') hw'
    hproj.symm hne
  have hslope' : circleSlope T κ' σ' < circleSlope T κ σ := hslope
  rw [if_pos hslope'] at hτp
  rw [if_neg (not_lt.2 hslope'.le)] at hτp'
  have hi' : i ≤ (D.signs j).length := by omega
  simp only [List.length_take, Nat.min_eq_left hi', Nat.sub_zero, Nat.sub_self,
    Nat.add_zero] at hτp hτp'
  -- the component at a point of the cut
  have owner : ∀ {κ₁ τ₁ m}, circleHeight T κ₁ τ₁ = hi → circlePlace T κ₁ τ₁ = m →
      m < (D.signs j).length → ∀ c, (j, m) ∈ D.walk c ↔ c = κ₁ := by
    intro κ₁ τ₁ m hz hm hlt c
    have uniq : ∀ c, (j, m) ∈ D.walk c → c = κ₁ := by
      intro c hc
      obtain ⟨p, ⟨r, rfl⟩, hpz, hpm⟩ := hwalk c m hc
      have hcar : ∀ κ r, T.circle κ r ∈ T.carrier := fun κ r => by
        rw [carrier_eq_image_jets]
        exact ⟨_, Or.inr ⟨κ, r, rfl⟩, rfl⟩
      refine (T.circle_eq_imp (Plat.eq_of_ncard_left_eq hlevel (hcar c r) (hcar κ₁ τ₁) hpz hz ?_)).1
      rw [hpm, ← hm, circlePlace_eq_ncard_carrier, hz]
    refine ⟨uniq c, ?_⟩
    rintro rfl
    have hmem : (j, m) ∈ Level.cutPoints D.dirs D.levels.length := by
      simp [Level.cutPoints, hj]
      simpa [signs] using hlt
    obtain ⟨l, hl', hml⟩ := List.mem_flatten.1 (D.covers.mem_iff.2 hmem)
    obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hl'
    exact uniq c' hml ▸ hml
  intro c c'
  rw [owner hτ' hτp' (by omega) c, owner hτ hτp (by omega) c, owner hτ' hτp' (by omega) c',
    owner hτ hτp (by omega) c']
  constructor
  · rintro ⟨r, r', hrr, hrq, hrq'⟩
    have two : ∀ c r, proj (T.circle c r) = (x, ζ) →
        T.circle c r = T.circle κ σ ∨ T.circle c r = T.circle κ' σ' := fun c r hr =>
      hall (T.circle c r, deriv (T.circle c) r) (Or.inr ⟨c, r, rfl⟩) hr
    rcases two c r hrq with e | e <;> rcases two c' r' hrq' with e' | e'
    · exact absurd (e.trans e'.symm) hrr
    · exact Or.inr ⟨(T.circle_eq_imp e').1, (T.circle_eq_imp e).1⟩
    · exact Or.inl ⟨(T.circle_eq_imp e).1, (T.circle_eq_imp e').1⟩
    · exact absurd (e.trans e'.symm) hrr
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨σ', σ, hne.symm, hJq', hJq⟩
    · exact ⟨σ, σ', hne, hJq, hJq'⟩

/-- **The self-writhe of a drawn diagram is the blackboard number of the tangle.** -/
theorem Draws.selfWrithe_eq_boardNumber (hT : D.Draws T) {w : List (Slab RibbonCat.sig)}
    (hW : T.IsMorseWord w) (c : Fin k) :
    (D.selfWrithe c : ℝ) = boardNumber T (Sum.inr c) := by
  classical
  obtain ⟨z, hz, hout, hlev⟩ := hT
  set n := D.levels.length
  let P : Fin n → Prop := fun j => ∃ pos t i, ∃ hi, D.levels[j] = Level.Shape.crossing pos t
      i (hi := hi) ∧
    ((j : ℕ), i) ∈ D.walk c ∧ ((j : ℕ), i + 1) ∈ D.walk c
  let sgn : ℝ × ℝ → ℤ := fun q => if h : ∃ g : Bool × Bool × Bool, T.IsCross q g.1 g.2.1 g.2.2 then
    if (h.choose.1 = true ↔ h.choose.2.1 = h.choose.2.2) then 1 else -1 else 0
  have hsgn : ∀ {q p s t}, T.IsCross q p s t → sgn q = if (p = true ↔ s = t) then 1 else -1 := by
    intro q p s t h
    have hex : ∃ g : Bool × Bool × Bool, T.IsCross q g.1 g.2.1 g.2.2 := ⟨(p, s, t), h⟩
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec.unique h
    simp only [sgn, dif_pos hex, h1, h2, h3]
  have hpt : ∀ j, P j → ∃ q : ℝ × ℝ, z ((j : ℕ) + 1) < q.2 ∧ q.2 < z j ∧
      D.selfSign c j D.levels[j] = sgn q ∧
      (∀ J ∈ T.jets, ∀ J' ∈ T.jets, proj J.1 = proj J'.1 → J.1 ≠ J'.1 →
        J.1.2.2 ∈ Icc (z ((j : ℕ) + 1)) (z j) → proj J.1 = q) ∧
      ∃ σ σ', T.circle c σ ≠ T.circle c σ' ∧ proj (T.circle c σ) = q ∧
        proj (T.circle c σ') = q := by
    rintro j ⟨pos, t₀, i, hi₀, hl, h1, h2⟩
    obtain ⟨q, s, t, hcr, hst, hlo, hhi, honly, hiff⟩ := exists_crossing_point j.2 hl
      (hlev j).2.1 (hlev j).1 (hlev j).2.2
    refine ⟨q, hlo, hhi, ?_, honly, (hiff c c).2 (Or.inl ⟨h1, h2⟩)⟩
    rw [hsgn hcr, hl]
    simp only [selfSign, if_pos (And.intro h1 h2), hst]
    cases pos <;> by_cases e : s = t <;> simp [e]
  choose! g hlo hhi hgsgn honly hgself using hpt
  have hanti : ∀ {a b : ℕ}, a ≤ b → b ≤ n → z b ≤ z a := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | step h ih => exact (hz _ (Set.mem_Iio.2 (by omega))).le.trans (ih (by omega))
  have hginj : InjOn g ↑(Finset.univ.filter P) := by
    intro j hj j' hj' e
    have hP := (Finset.mem_filter.1 hj).2
    have hP' := (Finset.mem_filter.1 hj').2
    rcases lt_trichotomy j j' with h | h | h
    · exact absurd (congrArg Prod.snd e) (((hhi _ hP').trans_le
        (hanti (Fin.lt_def.1 h) (by omega))).trans (hlo _ hP)).ne'
    · exact h
    · exact absurd (congrArg Prod.snd e) (((hhi _ hP).trans_le
        (hanti (Fin.lt_def.1 h) (by omega))).trans (hlo _ hP')).ne
  have hQ : ∀ q, q ∈ (Finset.univ.filter P).image g ↔ ∃ σ σ', T.circle c σ ≠ T.circle c σ' ∧
      proj (T.circle c σ) = q ∧ proj (T.circle c σ') = q := by
    intro q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hgself j hj
    · rintro ⟨σ, σ', hne, hq, hq'⟩
      have hJ : (T.circle c σ, deriv (T.circle c) σ) ∈ T.jets := Or.inr ⟨c, σ, rfl⟩
      have hJ' : (T.circle c σ', deriv (T.circle c) σ') ∈ T.jets := Or.inr ⟨c, σ', rfl⟩
      have hcar : T.circle c σ ∈ T.carrier := by
        rw [carrier_eq_image_jets]
        exact ⟨_, hJ, rfl⟩
      set h := (T.circle c σ).2.2 with hh
      obtain ⟨j, hj, hj1, hj2⟩ : ∃ j, j < n ∧ z (j + 1) ≤ h ∧ h < z j := by
        by_contra hno
        push Not at hno
        have hall : ∀ j ≤ n, h < z j := by
          intro j hj
          induction j with
          | zero => exact (hout _ hcar).2
          | succ j ih =>
            by_contra hle
            exact (ih (by omega)).not_ge (hno j (by omega) (not_lt.1 hle))
        exact (hout _ hcar).1.not_gt (hall _ le_rfl)
      have hmemI : h ∈ Icc (z (j + 1)) (z j) := ⟨hj1, hj2.le⟩
      cases hl : D.levels[j] with
      | @move rev t i A B C hp =>
        have hword := (hlev ⟨j, hj⟩).2.1
        simp only [Fin.getElem_fin, hl, slab, Option.toList_none] at hword
        obtain ⟨l, hlw⟩ := hword.forall_isLevelWord_of_nil h hmemI
        exact absurd (congrArg Prod.fst (hlw.eq_of_proj_eq hJ hJ' hh.symm (hq.trans hq'.symm))) hne
      | cap t i | cup t i =>
        have hword := (hlev ⟨j, hj⟩).2.1
        simp only [Fin.getElem_fin, hl, slab, Option.toList_some] at hword
        obtain ⟨ζ, -, -, hlay, hreg⟩ := hword.exists_layer_of_singleton
        obtain ⟨-, x, -, -, hn, hL, hR⟩ := hlay
        obtain ⟨-, b, hb⟩ :=
          eq_node_of_proj_eq hn hL hR hreg hJ hJ' (hq.trans hq'.symm) hne hmemI
        simp at hb
      | @crossing pos t₀ i hp =>
        obtain ⟨q₀, s, t, -, -, -, -, honly₀, hiff⟩ := exists_crossing_point hj hl
          (hlev ⟨j, hj⟩).2.1 (hlev ⟨j, hj⟩).1 (hlev ⟨j, hj⟩).2.2
        have hq₀ := honly₀ _ hJ _ hJ' (hq.trans hq'.symm) hne hmemI
        have hP : P ⟨j, hj⟩ :=
          ⟨pos, t₀, i, hp, hl, ((hiff c c).1 ⟨σ, σ', hne, hq₀,
            (hq'.trans hq.symm).trans hq₀⟩).elim id id⟩
        exact ⟨⟨j, hj⟩, hP,
          ((honly _ hP _ hJ _ hJ' (hq.trans hq'.symm) hne hmemI).symm).trans hq⟩
  rw [boardNumber_circle_eq_sum_selfCrossings hW c _ hQ sgn fun q _ p s t h => hsgn h,
    Finset.sum_image hginj]
  refine congrArg Int.cast ?_
  rw [selfWrithe, List.sum_ofFn]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P)) ?_).symm.trans
    (Finset.sum_congr rfl fun j hj => hgsgn j (Finset.mem_filter.1 hj).2)
  intro j _ hj
  cases hl : D.levels[(j : ℕ)] with
  | @crossing pos t i hp =>
    simp only [selfSign, ite_eq_right_iff]
    exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, pos, t, i, hp, hl, h⟩) hj
  | @cap t i hp => simp [selfSign]
  | @cup t i hp => simp [selfSign]
  | @move rev t i A B C hp => simp [selfSign]

end ParenthesizedDiagram

end Kontsevich
