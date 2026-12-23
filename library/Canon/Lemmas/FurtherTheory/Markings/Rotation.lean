/-
Markings of bracketings which differ by a rotation agree outside one piece.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.TreeMarking
import Canon.Lemmas.BordismPresentation.GenusZero.TreeRotation
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType

/-!
# Rotations change the marking in one piece

A rotation replaces the circle around the blocks `p`, `q` by the one around `q`, `r`.  The two
circles meet, and each runs through the two new nodes of the other bracketing, so all that
changes lies in one component of the surface cut along the common curves, a piece with one curve
inside.

## Main results

* `FurtherTheory.Markings.exists_movePiece_of_rotates`: the piece.
-/

open scoped Manifold ContDiff
open Metric Set Surface BordismPresentation BordismPresentation.GenusZero

noncomputable section

namespace FurtherTheory.Markings

/-- A real point inside the interval of a node and outside those of its two blocks lies in the
open node. -/
theorem ofReal_mem_nodeRegion {k : ℕ} (x : ℕ × ℕ × ℕ) (v : ℝ)
    (h₁ : 2 * x.1 - k + 1 / (2 * ((x.2.1 : ℝ) + x.2.2)) < v)
    (h₂ : v < 2 * (x.1 + x.2.1 + x.2.2 : ℝ) - k - 1 / (2 * ((x.2.1 : ℝ) + x.2.2)))
    (h₃ : v < 2 * x.1 - k + 1 / (2 * (x.2.1 : ℝ)) ∨
      2 * (x.1 + x.2.1 : ℝ) - k - 1 / (2 * (x.2.1 : ℝ)) < v)
    (h₄ : v < 2 * (x.1 + x.2.1 : ℝ) - k + 1 / (2 * (x.2.2 : ℝ)) ∨
      2 * (x.1 + x.2.1 + x.2.2 : ℝ) - k - 1 / (2 * (x.2.2 : ℝ)) < v) :
    (v : ℂ) ∈ nodeRegion k x := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, nodeCentre, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, nodeRadius, abs_lt]
    push_cast
    constructor <;> linarith
  · rintro (h | h) <;>
      rw [mem_closedBall, dist_eq_norm, nodeCentre, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, nodeRadius, abs_le] at h <;> push_cast at h
    · rcases h₃ with h' | h' <;> linarith [h.1, h.2]
    · rcases h₄ with h' | h' <;> linarith [h.1, h.2]

/-- The two ends of the interval of a circle lie on it. -/
theorem ends_mem_nodeCircle {k : ℕ} (x : ℕ × ℕ × ℕ) (h : 1 ≤ x.2.1 + x.2.2) :
    ((2 * x.1 - k + 1 / (2 * ((x.2.1 : ℝ) + x.2.2)) : ℝ) : ℂ) ∈ nodeCircle k x ∧
      ((2 * (x.1 + x.2.1 + x.2.2 : ℝ) - k - 1 / (2 * ((x.2.1 : ℝ) + x.2.2)) : ℝ) : ℂ) ∈
        nodeCircle k x := by
  have hr := (nodeRadius_pos h).le
  constructor <;>
    rw [nodeCircle, mem_sphere, dist_eq_norm, nodeCentre, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, nodeRadius] <;>
    rw [nodeRadius] at hr <;> push_cast at hr ⊢
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Φ : ℂ → S} {t t' : Bracketing Unit} {M M' : Marking X}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The circles of a marking of a bracketing: in its interior, connected, and one for each node
below the root. -/
theorem nodeCircle_spec (hΦ : IsParam X k Φ) (ht : size t = k)
    (hT : IsTreeMarking X Φ t M) {x : ℕ × ℕ × ℕ} (hx : x ∈ (pieces 0 t).tail) :
    Φ '' nodeCircle k x ∈ M.curves ∧ IsPreconnected (Φ '' nodeCircle k x) ∧
      Φ (nodePoint k x) ∈ M.points := by
  refine ⟨hT.curves_eq ▸ mem_image_of_mem _ (ht ▸ mem_image_of_mem _ hx), ?_,
    hT.points_eq ▸ mem_image_of_mem _ (ht ▸ mem_image_of_mem _ hx)⟩
  exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _
    (nodeRadius_pos (by have := mem_pieces (List.mem_of_mem_tail hx); omega)).le).isPreconnected.image
      Φ (hΦ.continuousOn.mono
        ((nodeCircle_subset_modelRegion ht hx).trans modelRegion_subset_modelDisc))

omit [FiniteDimensional ℝ E] in
/-- An open node avoids the boundary and all circles of its bracketing, and every seam of it
passes through it. -/
theorem node_spec (hΦ : IsParam X k Φ) (ht : size t = k) (hk : 2 ≤ k)
    (hT : IsTreeMarking X Φ t M) {x : ℕ × ℕ × ℕ} (hx : x ∈ pieces 0 t) :
    Φ '' nodeRegion k x ⊆ (I.boundary S ∪ ⋃₀ M.curves)ᶜ ∧
      IsPreconnected (Φ '' nodeRegion k x) ∧
      ∀ A ∈ nodeSeams k x, ((Φ '' A) ∩ Φ '' nodeRegion k x).Nonempty := by
  obtain ⟨y, hy, e⟩ := hΦ.isCutComponent_node ht hk hx
  refine ⟨?_, e ▸ isPreconnected_connectedComponentIn, ?_⟩
  · rw [e, hT.curves_eq]
    exact connectedComponentIn_subset _ _
  · rintro _ ⟨B, hB, rfl⟩
    obtain ⟨hp, hq, -, -⟩ := mem_pieces hx
    obtain ⟨z, hz, hzi⟩ := (PantsModel.seams_subset Planar.isPantsSeams_standardSeams hB).2
    exact ⟨_, mem_image_of_mem Φ (mem_image_of_mem _ hz), mem_image_of_mem Φ
      ((nodeMap_mem_nodeRegion hp hq).2 (PantsModel.inner_eq ▸ hzi))⟩

omit [FiniteDimensional ℝ E] in
/-- **A rotation changes the marking in one four-holed sphere**: the markings of two bracketings
which differ by a rotation agree outside a place of moves with one curve of each inside. -/
theorem exists_movePiece_of_rotates (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (ht : size t = k)
    (hr : t.Rotates t') (hT : IsTreeMarking X Φ t M) (hT' : IsTreeMarking X Φ t' M') :
    ∃ U, Marking.IsMovePiece U ∧ Marking.AgreeOutside U M M' ∧
      BordismPresentation.Markings.inner M U ≠ BordismPresentation.Markings.inner M' U := by
  have ht' : size t' = k := by rw [← ht, size, size, hr.word_eq]
  obtain ⟨s, p, q, r, hp, hq, hr', hA, hB, hpieces⟩ := exists_pieces_of_rotates hr 0
  have hA' : (s, p, q + r) ∈ pieces 0 t' := (hpieces _).2 (Or.inl rfl)
  have hB' : (s + p, q, r) ∈ pieces 0 t' := (hpieces _).2 (Or.inr (Or.inl rfl))
  obtain ⟨-, -, -, hAe⟩ := mem_pieces hA
  simp only at hAe
  have tail : ∀ {u : Bracketing Unit} {x : ℕ × ℕ × ℕ}, size u = k → x ∈ pieces 0 u →
      x.2.1 + x.2.2 < k → x ∈ (pieces 0 u).tail := fun hu hx hlt =>
    (eq_root_or_mem_tail hx).resolve_left fun h => by omega
  have hBt := tail ht hB (show p + q < k by omega)
  have hBt' := tail ht' hB' (show q + r < k by omega)
  -- a node of `t` other than `(s, p, q)` has the circle and point of one of `t'`, and conversely
  have fwd : ∀ {x}, x ∈ (pieces 0 t).tail → x ≠ (s, p, q) → ∃ x' ∈ (pieces 0 t').tail,
      nodeCircle k x' = nodeCircle k x ∧ nodePoint k x' = nodePoint k x := fun {x} hx hne => by
    have hlt := ht ▸ mem_pieces_tail hx
    by_cases e : x = (s, p + q, r)
    · subst e
      exact ⟨_, tail ht' hA' (by simp only at hlt ⊢; omega),
        by simp only [nodeCircle, Nat.add_assoc], by simp only [nodePoint, Nat.add_assoc]⟩
    · exact ⟨x, tail ht' ((hpieces x).2 (Or.inr (Or.inr ⟨List.mem_of_mem_tail hx, e, hne⟩))) hlt,
        rfl, rfl⟩
  have bwd : ∀ {x}, x ∈ (pieces 0 t').tail → x ≠ (s + p, q, r) → ∃ x' ∈ (pieces 0 t).tail,
      x' ≠ (s, p, q) ∧ nodeCircle k x' = nodeCircle k x ∧ nodePoint k x' = nodePoint k x :=
    fun {x} hx hne => by
    have hlt := ht' ▸ mem_pieces_tail hx
    rcases (hpieces x).1 (List.mem_of_mem_tail hx) with rfl | e | ⟨h, h₁, h₂⟩
    · exact ⟨(s, p + q, r), tail ht hA (by simp only at hlt ⊢; omega), by simp; omega,
        by simp only [nodeCircle, Nat.add_assoc], by simp only [nodePoint, Nat.add_assoc]⟩
    · exact absurd e hne
    · exact ⟨x, tail ht h hlt, h₂, rfl, rfl⟩
  have one_div_lt : ∀ {a b : ℕ}, 1 ≤ a → a < b → 1 / (2 * (b : ℝ)) < 1 / (2 * (a : ℝ)) :=
    fun ha hab => one_div_lt_one_div_of_lt (by positivity)
      (by have : (_ : ℝ) < _ := Nat.cast_lt.2 hab; linarith)
  have small : ∀ {a : ℕ}, 1 ≤ a → 0 < 1 / (2 * (a : ℝ)) ∧ 1 / (2 * (a : ℝ)) ≤ 1 / 2 :=
    fun {a} ha => by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith)⟩
  have h1 := one_div_lt hq (show q < q + r by omega)
  have h2 := one_div_lt hr' (show r < q + r by omega)
  have h3 := one_div_lt hp (show p < p + q by omega)
  have h4 := one_div_lt hq (show q < p + q by omega)
  have h5 := one_div_lt (show 1 ≤ q + r by omega) (show q + r < p + q + r by omega)
  have h6 := one_div_lt (show 1 ≤ p + q by omega) (show p + q < p + q + r by omega)
  have f1 := small hp
  have f2 := small hq
  have f3 := small hr'
  have f4 := small (show 1 ≤ p + q by omega)
  have f5 := small (show 1 ≤ q + r by omega)
  have f6 := small (show 1 ≤ p + q + r by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr'
  push_cast at h1 h2 h3 h4 h5 h6 f1 f2 f3 f4 f5 f6
  set L : ℂ := ((2 * s - k + 1 / (2 * ((p : ℝ) + q)) : ℝ) : ℂ) with hL
  set R : ℂ := ((2 * (s + p + q : ℝ) - k - 1 / (2 * ((p : ℝ) + q)) : ℝ) : ℂ) with hR
  set L' : ℂ := ((2 * (s + p : ℝ) - k + 1 / (2 * ((q : ℝ) + r)) : ℝ) : ℂ) with hL'
  set R' : ℂ := ((2 * (s + p + q + r : ℝ) - k - 1 / (2 * ((q : ℝ) + r)) : ℝ) : ℂ) with hR'
  obtain ⟨eL, eR⟩ := ends_mem_nodeCircle (k := k) (s, p, q) (by simp only; omega)
  obtain ⟨eL', eR'⟩ := ends_mem_nodeCircle (k := k) (s + p, q, r) (by simp only; omega)
  simp only [Nat.cast_add] at eL eR eL' eR'
  have iL' : L' ∈ nodeRegion k (s, p, q) := by
    refine ofReal_mem_nodeRegion _ _ ?_ ?_ (Or.inr ?_) (Or.inl ?_) <;> push_cast <;> linarith
  have iR' : R' ∈ nodeRegion k (s, p + q, r) := by
    refine ofReal_mem_nodeRegion _ _ ?_ ?_ (Or.inr ?_) (Or.inr ?_) <;> push_cast <;> linarith
  have iR : R ∈ nodeRegion k (s + p, q, r) := by
    refine ofReal_mem_nodeRegion _ _ ?_ ?_ (Or.inr ?_) (Or.inl ?_) <;> push_cast <;> linarith
  have iL : L ∈ nodeRegion k (s, p, q + r) := by
    refine ofReal_mem_nodeRegion _ _ ?_ ?_ (Or.inl ?_) (Or.inl ?_) <;> push_cast <;>
      (try simp only [← add_assoc]) <;> linarith
  -- the two circles meet
  obtain ⟨w, hwB', hwB⟩ : ∃ w ∈ nodeCircle k (s + p, q, r), w ∈ nodeCircle k (s, p, q) := by
    obtain ⟨w, hw, hw'⟩ := ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
      (nodeCentre k (s + p) (q + r))
      (nodeRadius_pos (show 1 ≤ q + r by omega)).le).isPreconnected).intermediate_value eL' eR'
      (f := fun z => dist z (nodeCentre k s (p + q))) (by fun_prop)
      (show nodeRadius (p + q) ∈ Icc _ _ from ⟨(mem_ball.1 iL'.1).le,
        le_of_not_ge fun h => iR'.2 (Or.inl (mem_closedBall.2 h))⟩)
    exact ⟨w, hw, mem_sphere.2 hw'⟩
  set c := Φ '' nodeCircle k (s, p, q) with hc
  set c' := Φ '' nodeCircle k (s + p, q, r) with hc'
  set D := M.curves \ {c} with hD
  obtain ⟨hcM, hcc, hpc⟩ := nodeCircle_spec hΦ ht hT hBt
  obtain ⟨hcM', hcc', hpc'⟩ := nodeCircle_spec hΦ ht' hT' hBt'
  obtain ⟨hrB, hnB, hsB⟩ := node_spec hΦ ht hk hT hB
  obtain ⟨hrA, hnA, hsA⟩ := node_spec hΦ ht hk hT hA
  obtain ⟨hrB', hnB', hsB'⟩ := node_spec hΦ ht' hk hT' hB'
  obtain ⟨hrA', hnA', hsA'⟩ := node_spec hΦ ht' hk hT' hA'
  have hc'not : c' ∉ M.curves := fun h => hrB (mem_image_of_mem Φ iL')
    (Or.inr ⟨_, h, mem_image_of_mem Φ eL'⟩)
  have curvesT : ∀ {d}, d ∈ D → ∃ x, x ∈ (pieces 0 t).tail ∧ x ≠ (s, p, q) ∧
      Φ '' nodeCircle k x = d := fun {d} ⟨hd, hdc⟩ => by
    rw [hT.curves_eq] at hd
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hd
    rw [ht] at hdc ⊢
    exact ⟨x, hx, fun e => hdc (e ▸ rfl), rfl⟩
  have hcurves' : M'.curves = insert c' D := by
    refine subset_antisymm (fun d hd => ?_) (insert_subset hcM' fun d hd => ?_)
    · rw [hT'.curves_eq] at hd
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hd
      rw [ht']
      by_cases e : x = (s + p, q, r)
      · exact e ▸ mem_insert _ _
      obtain ⟨y, hy, hyne, hyc, -⟩ := bwd hx e
      refine Or.inr ⟨hyc ▸ (nodeCircle_spec hΦ ht hT hy).1, fun e' => ?_⟩
      have hm := mem_pieces (List.mem_of_mem_tail hy)
      obtain ⟨z, hz⟩ : (nodeCircle k y).Nonempty :=
        ⟨_, nodePoint_mem_nodeCircle (by omega)⟩
      exact notMem_empty z ((disjoint_nodeCircle (List.mem_of_mem_tail hy) hB hyne).le_bot
        ⟨hz, by
          obtain ⟨w', hw', ew⟩ : Φ z ∈ c := e' ▸ hyc ▸ mem_image_of_mem Φ hz
          have hsub : ∀ {v}, v ∈ (pieces 0 t).tail → nodeCircle k v ⊆ modelDisc k := fun hv =>
            (nodeCircle_subset_modelRegion ht hv).trans modelRegion_subset_modelDisc
          exact hΦ.injOn (hsub hBt hw') (hsub hy hz) ew ▸ hw'⟩)
    · obtain ⟨x, hx, hne, rfl⟩ := curvesT hd
      obtain ⟨y, hy, hyc, -⟩ := fwd hx hne
      exact hyc ▸ (nodeCircle_spec hΦ ht' hT' hy).1
  have hcurves : M.curves = insert c D := by
    rw [hD, insert_sdiff_singleton, insert_eq_of_mem hcM]
  have hDM' : D ⊆ M'.curves := hcurves' ▸ subset_insert _ _
  have reg : ∀ {N : Marking X} {d}, D ⊆ N.curves → d ∈ N.curves → d ∉ D →
      d ⊆ (I.boundary S ∪ ⋃₀ D)ᶜ := fun {N d} hDN hd hdD z hz h => by
    rcases h with h | ⟨e, he, hze⟩
    · exact disjoint_left.1 (N.disjoint_boundary d hd) hz h
    · exact disjoint_left.1 (N.pairwise_disjoint hd (hDN he) fun h => hdD (h ▸ he)) hz hze
  have hreg : ∀ {N : Marking X}, D ⊆ N.curves →
      (I.boundary S ∪ ⋃₀ N.curves)ᶜ ⊆ (I.boundary S ∪ ⋃₀ D)ᶜ := fun hDN =>
    compl_subset_compl.2 (union_subset_union_right _ (sUnion_mono hDN))
  have hcD : c ⊆ (I.boundary S ∪ ⋃₀ D)ᶜ := reg sdiff_subset hcM fun h => h.2 rfl
  have hcD' : c' ⊆ (I.boundary S ∪ ⋃₀ D)ᶜ := reg hDM' hcM' fun h => hc'not h.1
  set U := connectedComponentIn (I.boundary S ∪ ⋃₀ D)ᶜ (Φ w) with hU
  have hw := hcD (mem_image_of_mem Φ hwB)
  have hcU : c ⊆ U := hcc.subset_connectedComponentIn (mem_image_of_mem Φ hwB) hcD
  have hcU' : c' ⊆ U := hcc'.subset_connectedComponentIn (mem_image_of_mem Φ hwB') hcD'
  have join : ∀ {P : Set S} {z}, IsPreconnected P → P ⊆ (I.boundary S ∪ ⋃₀ D)ᶜ → z ∈ P → z ∈ U →
      P ⊆ U := fun hP hPD hz hzU => by
    rw [hU, connectedComponentIn_eq hzU]
    exact hP.subset_connectedComponentIn hz hPD
  have jB := join hnB (hrB.trans (hreg sdiff_subset)) (mem_image_of_mem Φ iL')
    (hcU' (mem_image_of_mem Φ eL'))
  have jA := join hnA (hrA.trans (hreg sdiff_subset)) (mem_image_of_mem Φ iR')
    (hcU' (mem_image_of_mem Φ eR'))
  have jB' := join hnB' (hrB'.trans (hreg hDM')) (mem_image_of_mem Φ iR)
    (hcU (mem_image_of_mem Φ eR))
  have jA' := join hnA' (hrA'.trans (hreg hDM')) (mem_image_of_mem Φ iL)
    (hcU (mem_image_of_mem Φ eL))
  have outD : ∀ d ∈ D, ¬ d ⊆ U := fun d hd h => by
    obtain ⟨γ, -, rfl⟩ := M.isSimpleClosedCurve d hd.1
    obtain ⟨z, hz⟩ := range_nonempty γ
    exact connectedComponentIn_subset _ _ (h hz) (Or.inr ⟨_, hd, hz⟩)
  have hout : ∀ {e}, e ⊆ U → {d ∈ insert e D | ¬ d ⊆ U} = D := fun {e} he => Subset.antisymm
    (fun d hd => hd.1.resolve_left fun h => hd.2 (h ▸ he)) fun d hd => ⟨Or.inr hd, outD d hd⟩
  have hin : ∀ {e}, e ⊆ U → {d ∈ insert e D | d ⊆ U} = {e} := fun {e} he => Subset.antisymm
    (fun d hd => hd.1.resolve_right fun h => outD d h hd.2)
    (singleton_subset_iff.2 ⟨mem_insert _ _, he⟩)
  have hMU : M.IsAdapted U := ⟨D, sdiff_subset, _, hw, rfl⟩
  have iM : BordismPresentation.Markings.inner M U = {c} :=
    (congrArg (fun C : Set (Set S) => {d ∈ C | d ⊆ U}) hcurves).trans (hin hcU)
  have iM' : BordismPresentation.Markings.inner M' U = {c'} :=
    (congrArg (fun C : Set (Set S) => {d ∈ C | d ⊆ U}) hcurves').trans (hin hcU')
  refine ⟨U, BordismPresentation.Markings.isMovePiece_of_ncard_eq_one hMU
    (by rw [iM, ncard_singleton]), ⟨hMU, ⟨D, hDM', _, hw, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [hcurves, hcurves', hout hcU, hout hcU']
  · ext z
    rw [hT.points_eq, hT'.points_eq]
    constructor
    · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hzU⟩
      rw [ht] at hzU ⊢
      obtain ⟨y, hy, -, hyp⟩ := fwd hx fun e => hzU
        (hcU (mem_image_of_mem Φ (e ▸ nodePoint_mem_nodeCircle (by subst e; simp only; omega))))
      exact ⟨⟨_, ⟨y, hy, rfl⟩, by rw [ht', hyp]⟩, hzU⟩
    · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hzU⟩
      rw [ht'] at hzU ⊢
      obtain ⟨y, hy, -, -, hyp⟩ := bwd hx fun e => hzU
        (hcU' (mem_image_of_mem Φ (e ▸ nodePoint_mem_nodeCircle (by subst e; simp only; omega))))
      exact ⟨⟨_, ⟨y, hy, rfl⟩, by rw [ht, hyp]⟩, hzU⟩
  · ext Z
    rw [hT.seams_eq, hT'.seams_eq]
    constructor
    · rintro ⟨⟨W, hW, rfl⟩, hZU⟩
      have hmem : Φ '' W ∈ (fun A => Φ '' A) '' treeSeams t := mem_image_of_mem _ hW
      obtain ⟨x, hx, hWx⟩ := mem_iUnion₂.1 hW
      rw [ht] at hWx
      have hne : x ≠ (s, p + q, r) ∧ x ≠ (s, p, q) := by
        constructor <;> rintro rfl
        · exact hZU ⟨hmem, (hsA W hWx).mono (inter_subset_inter_right _ jA)⟩
        · exact hZU ⟨hmem, (hsB W hWx).mono (inter_subset_inter_right _ jB)⟩
      refine ⟨⟨W, mem_iUnion₂.2 ⟨x, (hpieces x).2 (Or.inr (Or.inr ⟨hx, hne⟩)),
        by rw [ht']; exact hWx⟩, rfl⟩, fun h => hZU ⟨hmem, h.2⟩⟩
    · rintro ⟨⟨W, hW, rfl⟩, hZU⟩
      have hmem : Φ '' W ∈ (fun A => Φ '' A) '' treeSeams t' := mem_image_of_mem _ hW
      obtain ⟨x, hx, hWx⟩ := mem_iUnion₂.1 hW
      rw [ht'] at hWx
      rcases (hpieces x).1 hx with rfl | rfl | ⟨hx', -⟩
      · exact absurd ⟨hmem, (hsA' W hWx).mono (inter_subset_inter_right _ jA')⟩ hZU
      · exact absurd ⟨hmem, (hsB' W hWx).mono (inter_subset_inter_right _ jB')⟩ hZU
      · exact ⟨⟨W, mem_iUnion₂.2 ⟨x, hx', by rw [ht]; exact hWx⟩, rfl⟩,
          fun h => hZU ⟨hmem, h.2⟩⟩
  · rw [iM, iM', Ne, singleton_eq_singleton_iff]
    exact fun e => hc'not (e ▸ hcM)

end FurtherTheory.Markings
