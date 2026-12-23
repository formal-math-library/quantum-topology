/-
Chains of the local model that agree beyond what a third chain sees.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelJoint
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelCorners

/-!
# Chains that agree beyond a third

Two chains of the local model into one web give one map as soon as a third chain after them gives
one map and, at each colouring of the web between that the third does not see alone, the two have
one coloured chain each, with the same surfaces and arcs.  The comparison of two coloured foams
that the model makes is here made for one pair of colourings at a time.

* `KhovanovStudies.LasagnaBraid.transferWeight_eq_of_pairing`: one pair of colourings.
* `KhovanovStudies.LasagnaBraid.agreeBeyond`: the condition on the model.
* `KhovanovStudies.LasagnaBraid.modelMap_eq_of_agreeBeyond`: the maps.
-/

open GlFoam GlFoam.BraidModel GlFoam.DrawnDiagram Triangulation

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3

section Pairing

open GlFoam.SlabFoam

variable {N : ℕ} {Γ Γ' : PlaneWeb}

open Classical in
/-- The circle sides of a coloured foam follow the arcs, and are carried to another's. -/
theorem circleSides_of_pairing {T T' : SlabFoam Γ Γ'} {c : Colouring N T.toFoam}
    {c' : Colouring N T'.toFoam} {i j : Fin N}
    {Q Q' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop} (hQ : HasArcs c i j Q) (hQ' : HasArcs c' i j Q')
    (uniq : ∀ a b a' b' v, Q a b → Q a' b' → IsOutside v → (v = a ∨ v = b) →
      (v = a' ∨ v = b') → a = a' ∧ b = b')
    (exit : ∀ a b, Q a b → ∃ w, IsOutside w ∧ Relation.EqvGen Q a w)
    (same : ∀ v w, IsOutside v → IsOutside w → Relation.EqvGen Q v w →
      Relation.EqvGen Q' v w) :
    (∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 0 ∨ 1 ≤ v.2) → ∀ u u', c.IsCircleSide i j u →
      c.IsCircleSide i j u' → v ∈ edge T.vertex u → v ∈ edge T.vertex u' →
        edge T.vertex u = edge T.vertex u') ∧
    (∀ u, c.IsCircleSide i j u → ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧
      (c.circleGraph i j).Reachable (tail T.vertex u) w) ∧
    ∀ u, c.IsCircleSide i j u → (c'.circleGraph i j).Reachable
      (endOfPath Q (tail T.vertex u)) (endOfPath Q (head T.vertex u)) := by
  refine ⟨fun v hv u u' hu hu' hm hm' => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, hab, he⟩ := hQ.1 u hu
    obtain ⟨a', b', hab', he'⟩ := hQ.1 u' hu'
    rw [he] at hm ⊢
    rw [he'] at hm' ⊢
    obtain ⟨rfl, rfl⟩ := uniq a b a' b' v hab hab' hv (Sym2.mem_iff.1 hm) (Sym2.mem_iff.1 hm')
    rfl
  all_goals
    obtain ⟨a, b, hab, he⟩ := hQ.1 u hu
    replace he := Sym2.eq_iff.1 he
  · obtain ⟨w, hw, hr⟩ := exit a b hab
    refine ⟨w, hw, ?_⟩
    rcases he with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    exacts [hQ.reachable hr, ((hQ.reachable (.rel a b hab)).symm).trans (hQ.reachable hr)]
  · have k := hQ'.reachable (eqvGen_endOfPath exit same hab)
    rcases he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂]
    exacts [k, k.symm]

open Classical in
/-- **Comparison of one pair of colourings.**  Two coloured slab foams with the same ends, Euler
characteristics, and arcs that join the same points of the planes have one transfer weight. -/
theorem transferWeight_eq_of_pairing {S S' : SlabFoam Γ Γ'} (c : Colouring N S.toFoam)
    (c' : Colouring N S'.toFoam) (hb : S'.bottomPigments c' = S.bottomPigments c)
    (ht : S'.topPigments c' = S.topPigments c)
    (hmono : ∀ i, eulerChar S'.vertex (c'.monochrome i) = eulerChar S.vertex (c.monochrome i))
    (hbi : ∀ i j,
      eulerChar S'.vertex (c'.bichrome i j) = eulerChar S.vertex (c.bichrome i j))
    (R R' : Fin N → Fin N → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop)
    (hR : ∀ i j, HasArcs c i j (R i j)) (hR' : ∀ i j, HasArcs c' i j (R' i j))
    (hp : ∀ i j, IsArcPairing (R i j) (R' i j)) :
    transferWeight S c = transferWeight S' c' := by
  by_cases hfill : FoamBetween.IsFillable (S.bottomPigments c) ∧
      FoamBetween.IsFillable (S.topPigments c)
  swap
  · rw [transferWeight, dif_neg hfill, transferWeight, dif_neg (by rwa [hb, ht])]
  obtain ⟨F, G₀, c₀, e₁⟩ := id hfill.1
  obtain ⟨F₁, G, c₁, e₂⟩ := id hfill.2
  set x := F.lowerColouring G₀ c₀
  set z := F₁.upperColouring G c₁
  have e₂' : S.topPigments c = G.bottomPigments z :=
    e₂.symm.trans (F₁.topPigments_lowerColouring G c₁)
  have glue : ∀ {T : SlabFoam Γ Γ'} (y : Colouring N T.toFoam),
      F.topPigments x = T.bottomPigments y → T.topPigments y = G.bottomPigments z →
      ∃ d : Colouring N ((F.toSlab.stack T).stack G.toSlab).toFoam,
        F.toSlab.lowerColouring T ((F.toSlab.stack T).lowerColouring G.toSlab d) = x ∧
        F.toSlab.upperColouring T ((F.toSlab.stack T).lowerColouring G.toSlab d) = y ∧
        (F.toSlab.stack T).upperColouring G.toSlab d = z := by
    intro T y ey ey'
    obtain ⟨hl, hr⟩ := restrict_glueColouring F.toSlab T x y ey
    obtain ⟨hl', hr'⟩ := restrict_glueColouring (F.toSlab.stack T) G.toSlab
      (F.toSlab.glueColouring T x y ey) z (by rw [topPigments_stack, hr]; exact ey')
    exact ⟨_, (congrArg (F.toSlab.lowerColouring T) hl').trans hl,
      (congrArg (F.toSlab.upperColouring T) hl').trans hr, hr'⟩
  obtain ⟨d, dx, dy, dz⟩ := glue c e₁ e₂'
  obtain ⟨d', dx', dy', dz'⟩ := glue c' (e₁.trans hb.symm) (ht.trans e₂')
  have hw : d.colourWeight = d'.colourWeight := by
    refine d.colourWeight_congr d' (fun i => ?_) (fun i k => ?_) fun i k => ?_
    · rw [eulerChar_monochrome_stack, eulerChar_monochrome_stack, eulerChar_monochrome_stack,
        eulerChar_monochrome_stack, topPigments_stack, topPigments_stack, dx, dy, dz, dx', dy',
        dz', hmono i, ht]
    · rw [eulerChar_bichrome_stack, eulerChar_bichrome_stack, eulerChar_bichrome_stack,
        eulerChar_bichrome_stack, topPigments_stack, topPigments_stack, dx, dy, dz, dx', dy',
        dz', hbi i k, ht]
    · obtain ⟨u, r, f⟩ := circleSides_of_pairing (hR i k) (hR' i k) (hp i k).unique (hp i k).exit
        fun v w hv hw => ((hp i k).same v w hv hw).1
      obtain ⟨u', r', g⟩ := circleSides_of_pairing (hR' i k) (hR i k) (hp i k).unique'
        (hp i k).exit' fun v w hv hw => ((hp i k).same v w hv hw).2
      exact positiveCircleCount_stack_stack_eq F.toSlab G.toSlab d d' c c' dy dy'
        (dx.trans dx'.symm) (dz.trans dz'.symm) i k (endOfPath (R i k)) (endOfPath (R' i k))
        (fun _ hv => endOfPath_of_outside hv) (fun _ hv => endOfPath_of_outside hv) u u' r r' f g
  have k := colourWeight_stack_stack F S G d (by rw [dy]; exact hfill.1) (by rw [dy]; exact hfill.2)
  have k' := colourWeight_stack_stack F S' G d' (by rw [dy', hb]; exact hfill.1)
    (by rw [dy', ht]; exact hfill.2)
  rw [dx, dy, dz] at k
  rw [dx', dy', dz'] at k'
  rw [k, k'] at hw
  exact mul_left_cancel₀ ((FoamBetween.lowerWeight_ne_zero_iff F x).2 (e₁.symm ▸ hfill.1))
    (mul_right_cancel₀ ((FoamBetween.upperWeight_ne_zero_iff G z).2 (e₂' ▸ hfill.2)) hw)

end Pairing

/-- At each colouring `t` at which `P` or `P'` ends, `R` sees `t` alone or each of `P` and `P'` has
one coloured chain to it, with the same data. -/
def agreeBeyond (g : List ℕ) (P P' R : List Step) : Bool :=
  (colourings g).all fun μ =>
    ((histories P μ ++ histories P' μ).map (top μ)).all fun t =>
      (isAlone (lastWeb P g) R t && (List.range 3).all fun i =>
        (choices (21 + i) ((lastWeb P g).getD (21 + i) 0)).contains (t.getD (21 + i) 0)) ||
      match (histories P μ).filter (top μ · == t), (histories P' μ).filter (top μ · == t) with
      | [h], [h'] => sameData P P' μ h h'
      | _, _ => false

variable {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings} (h : D.IsBraidWord c)
  (hD : D.IsUncoloured) (r : D.State) {N : ℕ}

section Matrices

variable {gl gt gu : List ℕ} {hgl : isWeb gl = true} {hgt : isWeb gt = true}
  {hgu : isWeb gu = true} {P P' R : List Step}
  {S S' : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgt)}
  {T : SlabFoam (h.modelWeb hD r hgt) (h.modelWeb hD r hgu)}

/-- A colouring with one coloured chain to a colouring of the top is alone in its entry. -/
theorem eq_of_filter_eq_singleton {idx : Fin N → ℕ} {μ t : List ℕ} {hs : List (ℕ × List ℕ)}
    {f : Colouring N S.toFoam → List (ℕ × List ℕ)}
    {γ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)}
    {e : Fin (h.modelWeb hD r hgt).numEdges → Finset (Fin N)}
    (hf : ∀ y, S.bottomPigments y = γ → h.IsReading hD r idx μ P S y (f y))
    (finj : ∀ y y', S.bottomPigments y = γ → S.bottomPigments y' = γ → f y = f y' → y = y')
    (fsurj : ∀ hs ∈ histories P μ, ∃ y, S.bottomPigments y = γ ∧ f y = hs)
    (ht : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gt) e) t)
    (hoff : ∀ x, (∀ k < 27, x ∉ D.edgePath c k) →
      D.webColour (D.modelThickness c r gt) e x = D.webColour (D.modelThickness c r gl) γ x)
    (hone : (histories P μ).filter (BraidModel.top μ · == t) = [hs]) :
    ∃ y, (∀ z, S.bottomPigments z = γ ∧ S.topPigments z = e ↔ z = y) ∧
      h.IsReading hD r idx μ P S y hs := by
  have hm : hs ∈ (histories P μ).filter (BraidModel.top μ · == t) := hone ▸ List.mem_cons_self
  rw [List.mem_filter, beq_iff_eq] at hm
  obtain ⟨y, hy, ey⟩ := fsurj hs hm.1
  have hr := hf y hy
  rw [ey] at hr
  refine ⟨y, fun z => ⟨fun hz => finj z y hz.1 hy ?_, fun hz => ?_⟩, hr⟩
  · have hzr := hf z hz.1
    have : f z ∈ [hs] := by
      rw [← hone, List.mem_filter, beq_iff_eq]
      exact ⟨hzr.mem, h.readsEdges_unique (hz.2 ▸ hzr.top) ht⟩
    rw [ey, List.mem_singleton.1 this]
  · subst hz
    have htop := hr.top
    rw [hm.2] at htop
    exact ⟨hy, IsBraidWord.eq_of_readsEdges htop ht fun x hx => by rw [hr.off x hx, hy, hoff x hx]⟩

/-- Entries with one coloured chain each, with the same data, are equal. -/
theorem colourMatrix_apply_eq_of_sameData (hS : h.HasReadings N hD r P S)
    (hS' : h.HasReadings N hD r P' S') (hP : P ≠ []) (hP' : P' ≠ [])
    (hw : ∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21) (hw' : ∀ t ∈ P', ∀ x ∈ t.walk, x.1 < 21)
    {idx : Fin N → ℕ} (hn : IsNaming idx) (hidx : ∀ i, idx i < 4)
    {γ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)}
    (hγ : (h.modelWeb hD r hgl).IsColouring γ) {μ : List ℕ}
    (hμ : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) γ) μ)
    {e : Fin (h.modelWeb hD r hgt).numEdges → Finset (Fin N)} {t : List ℕ}
    (ht : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gt) e) t)
    (hoff : ∀ x, (∀ k < 27, x ∉ D.edgePath c k) →
      D.webColour (D.modelThickness c r gt) e x = D.webColour (D.modelThickness c r gl) γ x)
    {hs hs' : List (ℕ × List ℕ)}
    (hone : (histories P μ).filter (BraidModel.top μ · == t) = [hs])
    (hone' : (histories P' μ).filter (BraidModel.top μ · == t) = [hs'])
    (hdata : sameData P P' μ hs hs' = true) :
    SlabFoam.colourMatrix N S γ e = SlabFoam.colourMatrix N S' γ e := by
  classical
  obtain ⟨f, hf, finj, fsurj⟩ := hS idx γ μ hn hγ hμ
  obtain ⟨f', hf', finj', fsurj'⟩ := hS' idx γ μ hn hγ hμ
  obtain ⟨y, hy, hr⟩ := eq_of_filter_eq_singleton h hD r hf finj fsurj ht hoff hone
  obtain ⟨y', hy', hr'⟩ := eq_of_filter_eq_singleton h hD r hf' finj' fsurj' ht hoff hone'
  obtain ⟨hb, he⟩ := (hy y).2 rfl
  obtain ⟨hb', he'⟩ := (hy' y').2 rfl
  have arcs : ∀ i j, ∃ A A', SlabFoam.HasArcs y i j A ∧ SlabFoam.HasArcs y' i j A' ∧
      SlabFoam.IsArcPairing A A' := fun i j => by
    obtain ⟨A, B, hR, hA, -, hc⟩ := hr.arcs i j
    obtain ⟨A', B', hR', hA', -, hc'⟩ := hr'.arcs i j
    obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hP)
    obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hP')
    obtain ⟨hexit, hexit', hjoin⟩ := pairing_of_sameData hw
      (length_of_mem_histories hr.mem) hL hw' (length_of_mem_histories hr'.mem) hL'
      hdata (hidx i) (hidx j)
    rw [hL] at hR hc
    rw [hL'] at hR' hc'
    exact ⟨_, _, hR, hR', SlabFoam.isArcPairing_of_contraction hc hc'
      (by rw [hA, hA', hb, hb']) hexit hexit' hjoin⟩
  choose A A' hA hA' hp using arcs
  simp only [SlabFoam.colourMatrix]
  rw [Finset.sum_eq_single y (fun z hz hne => absurd ((hy z).1 (Finset.mem_filter.1 hz).2) hne)
      (fun hn => by simp [(hy y).2 rfl] at hn),
    Finset.sum_eq_single y' (fun z hz hne => absurd ((hy' z).1 (Finset.mem_filter.1 hz).2) hne)
      (fun hn => by simp [(hy' y').2 rfl] at hn),
    hr.numerator, hr'.numerator]
  congr 1
  exact transferWeight_eq_of_pairing y y' (hb'.trans hb.symm) (he'.trans he.symm)
    (fun i => by rw [hr.mono i, hr'.mono i]; exact (sameData_mono hdata (hidx i)).symm)
    (fun i j => by
      rw [hr.bi i j, hr'.bi i j]
      exact (sameData_pair hdata (hidx i) (hidx j)).1.symm)
    A A' hA hA' hp

/-- **Vectors.**  If a third chain after the two gives one vector, so do the two. -/
theorem vecMul_eq_of_agreeBeyond (hS : h.HasReadings N hD r P S)
    (hS' : h.HasReadings N hD r P' S') (hT : h.HasReadings N hD r R T) (hP : P ≠ [])
    (hP' : P' ≠ []) (hw : ∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21)
    (hw' : ∀ t ∈ P', ∀ x ∈ t.walk, x.1 < 21) (hwR : ∀ t ∈ R, ∀ x ∈ t.walk, x.1 < 21)
    (hag : agreeBeyond gl P P' R = true) (hlast : lastWeb P gl = gt)
    {v : ColourFunction N (h.modelWeb hD r hgl)}
    (hv : ∀ γ, ¬ (h.modelWeb hD r hgl).IsColouring γ → v γ = 0)
    (h₀ : Matrix.vecMul (Matrix.vecMul v (SlabFoam.colourMatrix N S) -
      Matrix.vecMul v (SlabFoam.colourMatrix N S')) (SlabFoam.colourMatrix N T) = 0) :
    Matrix.vecMul v (SlabFoam.colourMatrix N S) = Matrix.vecMul v (SlabFoam.colourMatrix N S') := by
  classical
  funext e
  by_contra hne
  obtain ⟨γ, hγne⟩ : ∃ γ, v γ * SlabFoam.colourMatrix N S γ e ≠
      v γ * SlabFoam.colourMatrix N S' γ e := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne (Finset.sum_congr rfl fun γ _ => hall γ)
  have hγ : (h.modelWeb hD r hgl).IsColouring γ := by
    by_contra hn
    exact hγne (by rw [hv γ hn, zero_mul, zero_mul])
  obtain ⟨idx, μ, hn, hidx, hμ, hmem⟩ := h.exists_reading_bottom hD r hgl hγ
  obtain ⟨t, htm, ht, hoff, hcol⟩ : ∃ t ∈ (histories P μ ++ histories P' μ).map (BraidModel.top μ),
      D.ReadsEdges c idx (D.webColour (D.modelThickness c r gt) e) t ∧
      (∀ x, (∀ k < 27, x ∉ D.edgePath c k) →
        D.webColour (D.modelThickness c r gt) e x = D.webColour (D.modelThickness c r gl) γ x) ∧
      (h.modelWeb hD r hgt).IsColouring e := by
    have found : ∀ {Q : List Step} {U : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgt)},
        h.HasReadings N hD r Q U → SlabFoam.colourMatrix N U γ e ≠ 0 →
        ∃ hs ∈ histories Q μ,
          D.ReadsEdges c idx (D.webColour (D.modelThickness c r gt) e) (BraidModel.top μ hs) ∧
          (∀ x, (∀ k < 27, x ∉ D.edgePath c k) → D.webColour (D.modelThickness c r gt) e x =
            D.webColour (D.modelThickness c r gl) γ x) ∧
          (h.modelWeb hD r hgt).IsColouring e := by
      intro Q U hU hne'
      obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 hy).2
      obtain ⟨f, hf, -, -⟩ := hU idx _ μ hn hγ hμ
      exact ⟨_, (hf y rfl).mem, (hf y rfl).top, (hf y rfl).off, U.isColouring_topPigments y⟩
    by_cases h1 : SlabFoam.colourMatrix N S γ e = 0
    · obtain ⟨hs, hm, hrest⟩ := found hS' fun h2 => hγne (by rw [h1, h2])
      exact ⟨_, List.mem_map.2 ⟨hs, List.mem_append_right _ hm, rfl⟩, hrest⟩
    · obtain ⟨hs, hm, hrest⟩ := found hS h1
      exact ⟨_, List.mem_map.2 ⟨hs, List.mem_append_left _ hm, rfl⟩, hrest⟩
  simp only [agreeBeyond, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.mem_range,
    List.contains_iff_mem, hlast] at hag
  rcases hag μ hmem t htm with ⟨halone, hleg⟩ | hpair
  · exact hne (sub_eq_zero.1 (h.eq_zero_of_isAlone hD r hT hwR hn hleg hcol ht halone h₀))
  · split at hpair
    · rename_i hs hs' hone hone'
      exact hγne (congrArg (v γ * ·) (colourMatrix_apply_eq_of_sameData h hD r hS hS' hP hP' hw
        hw' hn hidx hγ hμ ht hoff hone hone' hpair))
    · exact absurd hpair Bool.false_ne_true

end Matrices

include h hD in
/-- **Chains that agree beyond a third** give one map if they do so followed by the third. -/
theorem modelMap_eq_of_agreeBeyond (s : Step) (P : List Step) (s' : Step) (P' : List Step)
    (t : Step) (R : List Step) {g : List ℕ} (hP : chainFits (s :: P) g = true)
    (hP' : chainFits (s' :: P') g = true)
    (hR : chainFits (t :: R) (lastWeb (s :: P) g) = true)
    (hag : agreeBeyond g (s :: P) (s' :: P') (t :: R) = true)
    (he : lastWeb (s' :: P') g = lastWeb (s :: P) g)
    (hb : ∀ u ∈ s :: P, ∃ x ∈ u.walk, x.2 = false)
    (hb' : ∀ u ∈ s' :: P', ∃ x ∈ u.walk, x.2 = false)
    (hbR : ∀ u ∈ t :: R, ∃ x ∈ u.walk, x.2 = false) {Γ Γ' Γ'' : PlaneWeb}
    (e : h.modelWeb hD r (isWeb_of_chainFits hP) = Γ)
    (e' : h.modelWeb hD r (isWeb_lastWeb hP) = Γ')
    (e'' : h.modelWeb hD r (isWeb_lastWeb hP') = Γ')
    (f : h.modelWeb hD r (isWeb_of_chainFits hR) = Γ')
    (f' : h.modelWeb hD r (isWeb_lastWeb hR) = Γ'')
    (h₀ : h.modelMap hD N r t R hR f f' ∘ₗ h.modelMap hD N r s P hP e e' =
      h.modelMap hD N r t R hR f f' ∘ₗ h.modelMap hD N r s' P' hP' e e'') :
    h.modelMap hD N r s P hP e e' = h.modelMap hD N r s' P' hP' e e'' := by
  subst e e' f'
  obtain ⟨S', hS', hmap⟩ : ∃ S' : SlabFoam (h.modelWeb hD r (isWeb_of_chainFits hP))
      (h.modelWeb hD r (isWeb_lastWeb hP)), h.HasReadings N hD r (s' :: P') S' ∧
      h.modelMap hD N r s' P' hP' rfl e'' =
        S'.map (h.isDualWeb_modelWeb hD r _ N) (h.isDualWeb_modelWeb hD r _ N) := by
    refine ⟨e'' ▸ h.modelStack hD r s' P' hP', IsBraidWord.HasReadings.cast h hD r he e''
      (h.hasReadings_modelStack hD r P' s' hP' hb'), ?_⟩
    have key : ∀ {Δ Δ₁ Δ' : PlaneWeb} (eq : Δ₁ = Δ') (W : SlabFoam Δ Δ₁) (i : IsDualWeb N Δ)
        (i₁ : IsDualWeb N Δ₁) (i' : IsDualWeb N Δ'),
        (webEquiv (N := N) eq).toLinearMap ∘ₗ W.map i i₁ = (eq ▸ W).map i i' := by
      intro Δ Δ₁ Δ' eq W i i₁ i'
      subst eq
      rfl
    exact key e'' (h.modelStack hD r s' P' hP') (h.isDualWeb_modelWeb hD r _ N)
      (h.isDualWeb_modelWeb hD r _ N) (h.isDualWeb_modelWeb hD r _ N)
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun h₀ x
  simp only [LinearMap.comp_apply, hmap] at hx ⊢
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [← sub_eq_zero, ← map_sub] at hx
  rw [← sub_eq_zero]
  change (h.modelStack hD r t R hR).map (h.isDualWeb_modelWeb hD r _ N)
    (h.isDualWeb_modelWeb hD r _ N)
    ((h.modelStack hD r s P hP).map (h.isDualWeb_modelWeb hD r _ N)
      (h.isDualWeb_modelWeb hD r _ N) (classOfVector N _ v) -
    S'.map (h.isDualWeb_modelWeb hD r _ N) (h.isDualWeb_modelWeb hD r _ N)
      (classOfVector N _ v)) = 0 at hx
  show (h.modelStack hD r s P hP).map (h.isDualWeb_modelWeb hD r _ N)
      (h.isDualWeb_modelWeb hD r _ N) (classOfVector N _ v) -
    S'.map (h.isDualWeb_modelWeb hD r _ N) (h.isDualWeb_modelWeb hD r _ N)
      (classOfVector N _ v) = 0
  rw [SlabFoam.map_classOfVector, SlabFoam.map_classOfVector, ← map_sub] at hx ⊢
  rw [SlabFoam.map_classOfVector_eq_zero_iff] at hx
  have := vecMul_eq_of_agreeBeyond h hD r (h.hasReadings_modelStack hD r P s hP hb) hS'
    (h.hasReadings_modelStack hD r R t hR hbR) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
    (lt_of_chainFits hP) (lt_of_chainFits hP') (lt_of_chainFits hR) hag rfl
    (fun γ hγ => eq_zero_of_mem_colourLattice v.2 hγ) hx
  refine (congrArg (classOfVector N _) (Subtype.ext ?_)).trans (map_zero (classOfVector N _))
  exact sub_eq_zero.2 this

end KhovanovStudies.LasagnaBraid
