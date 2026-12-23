/-
Two chains of the local model that tell vectors apart.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelChain
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelSquares

/-!
# Chains that tell vectors apart

Two chains from a web of the model are compared column by column.  A colouring that alone leads
to some colouring at the top of one of them is seen there.  Two colourings that share their columns
in both chains are seen when the two cross products of the weights have different squares, which
the Euler characteristics decide.

* `GlFoam.BraidModel.column`: the coloured chains that lead to one colouring.
* `GlFoam.BraidModel.isJointlyInjective`: the condition on the model.
* `GlFoam.DrawnDiagram.IsBraidWord.eq_zero_of_vecMul_joint`: **the vectors.**
* `GlFoam.DrawnDiagram.IsBraidWord.eq_zero_of_chainMap`: **the classes.**
-/

namespace GlFoam

open Triangulation BraidModel

set_option maxSynthPendingDepth 3

namespace BraidModel

/-- The coloured chains over a web that lead to the masks `t`. -/
def column (g : List ℕ) (P : List Step) (t : List ℕ) : List (List ℕ × List (ℕ × List ℕ)) :=
  (colourings g).flatMap fun μ => ((histories P μ).filter (top μ · == t)).map (μ, ·)

/-- A colouring alone leads to some colouring at the top. -/
def isAlone (g : List ℕ) (P : List Step) (μ : List ℕ) : Bool :=
  (histories P μ).any fun h => column g P (top μ h) == [(μ, h)]

/-- Two chains over `μ` and two over `ν` whose cross products differ as in a split. -/
def isCrossSplit (P Q : List Step) (μ ν : List ℕ) (h h' k k' : List (ℕ × List ℕ)) (a b c : ℕ) :
    Bool :=
  (List.range 4).all fun x => (List.range 4).all fun y =>
    euler (separates x y) P μ h + euler (separates x y) Q ν k' -
        (euler (separates x y) P ν h' + euler (separates x y) Q μ k) ==
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 2
      else if (x = a ∧ y = c) ∨ (x = c ∧ y = a) then -2 else 0

/-- Two colourings share their columns in both chains with cross products that differ. -/
def isPaired (g : List ℕ) (P Q : List Step) (μ : List ℕ) : Bool :=
  (List.range 3).all (fun t => μ.getD (21 + t) 0 == 2 ^ t) &&
    (histories P μ).any fun h => (histories Q μ).any fun k =>
      match (column g P (top μ h)).filter (·.1 != μ), (column g Q (top μ k)).filter (·.1 != μ) with
      | [(ν, h')], [(ν', k')] => ν == ν' &&
          (column g P (top μ h)).filter (·.1 == μ) == [(μ, h)] &&
          (column g Q (top μ k)).filter (·.1 == μ) == [(μ, k)] &&
          [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)].any fun x =>
            isCrossSplit P Q μ ν h h' k k' x.1 x.2.1 x.2.2
      | _, _ => false

/-- Two chains tell the vectors on the colourings of a web apart. -/
def isJointlyInjective (g : List ℕ) (P Q : List Step) : Bool :=
  (colourings g).all fun μ =>
    (List.range 3).all (fun t =>
      (choices (21 + t) (g.getD (21 + t) 0)).contains (μ.getD (21 + t) 0)) &&
    (isAlone g P μ || isAlone g Q μ || isPaired g P Q μ)

/-- A history of a chain keeps the masks of the legs. -/
theorem getD_top_of_mem_histories : ∀ {P : List Step} {μ : List ℕ} {hs : List (ℕ × List ℕ)},
    hs ∈ histories P μ → (∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21) →
    ∀ k, 21 ≤ k → k < 27 → (top μ hs).getD k 0 = μ.getD k 0
  | [], _, _, h, _, _, _, _ => by simp_all [histories, top]
  | s :: P, μ, hs, h, hw, k, h21, hk => by
    obtain ⟨u, -, -, t, ht, rfl⟩ := mem_histories_cons.1 h
    have ih := getD_top_of_mem_histories ht (fun t ht => hw t (List.mem_cons_of_mem _ ht)) k h21 hk
    have e : top μ ((u, (List.range 27).map (movedMask s.walk u μ)) :: t) =
        top ((List.range 27).map (movedMask s.walk u μ)) t := by
      cases t with
      | nil => rfl
      | cons a t => simp [top, List.getLast?_eq_some_getLast]
    have hn : ∀ b, (k, b) ∉ s.walk := fun b hb => by
      have := hw s List.mem_cons_self _ hb
      omega
    rw [e, ih, getD_map_range hk, movedMask]
    simp [hn]

/-- The members of a column. -/
theorem mem_column {g : List ℕ} {P : List Step} {t : List ℕ}
    {p : List ℕ × List (ℕ × List ℕ)} :
    p ∈ column g P t ↔ p.1 ∈ colourings g ∧ p.2 ∈ histories P p.1 ∧ top p.1 p.2 = t := by
  obtain ⟨μ, h⟩ := p
  simp [column, List.mem_flatMap]

end BraidModel

variable {N : ℕ}

/-- A quotient as in a split is not a sign. -/
theorem split_sq_ne_one {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X a - MvPolynomial.X c) /
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X a - MvPolynomial.X b)) ^ 2 ≠ 1 := fun e => by
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (algebraMap_X_sub_X_ne_zero hab)), ← map_pow,
    ← map_pow] at e
  have h := congrArg (MvPolynomial.eval (Pi.single c (1 : ℤ)))
    (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) _ e)
  simp [hac, hbc] at h

/-- Products of powers of the differences of pigments, added and subtracted. -/
theorem prod_zpow_sub (e₁ e₂ e₃ e₄ : Fin N × Fin N → ℤ) :
    (∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (-(e₁ p + e₂ p - (e₃ p + e₄ p)))) =
      (∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ)
          (FractionRing (MvPolynomial (Fin N) ℤ))
          (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (-e₁ p)) *
        (∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ)
          (FractionRing (MvPolynomial (Fin N) ℤ))
          (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (-e₂ p)) /
      ((∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ)
          (FractionRing (MvPolynomial (Fin N) ℤ))
          (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (-e₃ p)) *
        ∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ)
          (FractionRing (MvPolynomial (Fin N) ℤ))
          (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (-e₄ p)) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hne := algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne
  rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_sub₀ hne]
  congr 1
  ring

namespace DrawnDiagram

variable {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings}

namespace IsBraidWord

variable (h : D.IsBraidWord c) (hD : D.IsUncoloured) (r : D.State) {gl gt : List ℕ}
  {hgl : isWeb gl = true} {hgt : isWeb gt = true} {P : List Step}
  {S : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgt)}

include h

/-- The colourings of a foam that lead where one does are read by the column of its history. -/
theorem exists_labels (hS : h.HasReadings N hD r P S) (hw : ∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21)
    {idx : Fin N → ℕ} (hn : IsNaming idx) {μ : List ℕ}
    (hleg : ∀ t < 3, μ.getD (21 + t) 0 ∈ choices (21 + t) (gl.getD (21 + t) 0))
    {y : Colouring N S.toFoam} {hs : List (ℕ × List ℕ)}
    (hr : h.IsReading hD r idx μ P S y hs) :
    ∃ L : Colouring N S.toFoam → List ℕ × List (ℕ × List ℕ),
      (∀ z, S.topPigments z = S.topPigments y → L z ∈ column gl P (BraidModel.top μ hs) ∧
        D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) (S.bottomPigments z)) (L z).1 ∧
        h.IsReading hD r idx (L z).1 P S z (L z).2 ∧
        ∀ x, (∀ k < 27, x ∉ D.edgePath c k) →
          D.webColour (D.modelThickness c r gl) (S.bottomPigments z) x =
            D.webColour (D.modelThickness c r gl) (S.bottomPigments y) x) ∧
      Set.InjOn L {z | S.topPigments z = S.topPigments y} := by
  classical
  have hrec : ∀ γ μ', ∃ f : Colouring N S.toFoam → List (ℕ × List ℕ),
      (h.modelWeb hD r hgl).IsColouring γ →
        D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) γ) μ' →
        (∀ z, S.bottomPigments z = γ → h.IsReading hD r idx μ' P S z (f z)) ∧
        ∀ z z', S.bottomPigments z = γ → S.bottomPigments z' = γ → f z = f z' → z = z' := by
    intro γ μ'
    by_cases hh : (h.modelWeb hD r hgl).IsColouring γ ∧
        D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) γ) μ'
    · obtain ⟨f, hf, finj, -⟩ := hS idx γ μ' hn hh.1 hh.2
      exact ⟨f, fun _ _ => ⟨hf, finj⟩⟩
    · exact ⟨fun _ => [], fun a b => absurd ⟨a, b⟩ hh⟩
  choose F hF using hrec
  have hmask : ∀ z, ∃ μ', S.topPigments z = S.topPigments y → μ' ∈ colourings gl ∧
      D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) (S.bottomPigments z)) μ' := by
    intro z
    by_cases hz : S.topPigments z = S.topPigments y
    · have hγ := S.isColouring_bottomPigments z
      obtain ⟨idx', μ₀, hn', -, hμ₀, -⟩ := h.exists_reading_bottom hD r hgl hγ
      obtain ⟨f, hf, -, -⟩ := hS idx' _ μ₀ hn' hγ hμ₀
      have hz' := hf z rfl
      have hg := (h.isThinning_model hD r hgl).choose_spec
      have hκ := (isPieceColouring_webColour_iff hg).2 hγ
      have legs : ∀ k, 21 ≤ k → k < 27 →
          Reads idx (D.webColour (D.modelThickness c r gl) (S.bottomPigments z)
            (D.firstPiece c k)) (μ.getD k 0) := fun k h21 hk => by
        have hm := h.firstPiece_mem hk
        have e₁ := hμ₀.reads k hk _ hm
        have e₂ := hz'.top.reads k hk _ hm
        rw [getD_top_of_mem_histories hz'.mem hw k h21 hk, hz] at e₂
        have e₃ := hr.top.reads k hk _ hm
        rw [getD_top_of_mem_histories hr.mem hw k h21 hk, ← e₁.ext e₂] at e₃
        exact e₃
      obtain ⟨μ', hμ'⟩ := h.exists_readsEdges_of_legs hκ hg hn fun k hk i hi => by
        have hk' : 21 ≤ k ∧ k < 27 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          omega
        exact (legs k hk'.1 hk'.2).idx_lt hi
      refine ⟨μ', fun _ => ⟨mem_colourings hμ'.length (fun k hk => ?_)
        (fun v hv => h.conserved_of_readsEdges hκ hg hμ' hv), hμ'⟩⟩
      have hread := hμ'.reads k hk _ (h.firstPiece_mem hk)
      have hsize : size (μ'.getD k 0) = gl.getD k 0 := by
        rw [← hread.card_eq hn, hκ.card, h.modelThickness_edge r gl hk (h.firstPiece_mem hk)]
      by_cases h21 : 21 ≤ k ∧ k < 24
      · rw [hread.eq (legs k h21.1 hk)]
        obtain ⟨t, rfl⟩ : ∃ t, k = 21 + t := ⟨k - 21, by omega⟩
        exact hleg t (by omega)
      · rw [choices, List.mem_filter, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨List.mem_range.2 hread.lt_eight, by simpa using hsize⟩
    · exact ⟨[], fun e => absurd e hz⟩
  choose M hM using hmask
  refine ⟨fun z => (M z, F (S.bottomPigments z) (M z) z), fun z hz => ?_, fun z hz z' hz' e => ?_⟩
  · obtain ⟨hmem, hμ'⟩ := hM z hz
    have hzr := (hF _ _ (S.isColouring_bottomPigments z) hμ').1 z rfl
    refine ⟨mem_column.2 ⟨hmem, hzr.mem, h.readsEdges_unique hzr.top (hz ▸ hr.top)⟩, hμ', hzr,
      fun x hx => ?_⟩
    rw [← hzr.off x hx, hz, hr.off x hx]
  · have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    simp only at e₁ e₂
    obtain ⟨-, hμ₁⟩ := hM z hz
    obtain ⟨-, hμ₂⟩ := hM z' hz'
    have h₁ := (hF _ _ (S.isColouring_bottomPigments z) hμ₁).1 z rfl
    have h₂ := (hF _ _ (S.isColouring_bottomPigments z') hμ₂).1 z' rfl
    have hb : S.bottomPigments z = S.bottomPigments z' :=
      eq_of_readsEdges hμ₁ (e₁ ▸ hμ₂) fun x hx => by
        rw [← h₁.off x hx, ← h₂.off x hx, hz, hz']
    rw [← hb, ← e₁] at e₂
    exact (hF _ _ (S.isColouring_bottomPigments z) hμ₁).2 z z' rfl hb.symm e₂

/-- A vector killed by the matrix, read at one colouring of the top. -/
theorem sum_eq_zero_of_vecMul (hS : h.HasReadings N hD r P S)
    {v : ColourFunction N (h.modelWeb hD r hgl)}
    (h₁ : Matrix.vecMul v (SlabFoam.colourMatrix N S) = 0)
    (e : Fin (h.modelWeb hD r hgt).numEdges → Finset (Fin N)) :
    ∑ z ∈ Finset.univ.filter (fun z : Colouring N S.toFoam => S.topPigments z = e),
      v (S.bottomPigments z) * SlabFoam.transferWeight S z = 0 := by
  classical
  rw [← Finset.sum_fiberwise _ S.bottomPigments]
  refine (Finset.sum_congr rfl fun γ _ => ?_).trans (congrFun h₁ e)
  simp only [SlabFoam.colourMatrix, Finset.mul_sum, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun z _ => and_comm) fun z hz => ?_
  obtain ⟨idx, μ, hn, -, hμ, -⟩ :=
    h.exists_reading_bottom hD r hgl (S.isColouring_bottomPigments z)
  obtain ⟨f, hf, -, -⟩ := hS idx _ μ hn (S.isColouring_bottomPigments z) hμ
  rw [(hf z rfl).numerator, map_one, one_mul, (Finset.mem_filter.1 hz).2.1]

/-- A colouring alone in a column is seen. -/
theorem eq_zero_of_isAlone (hS : h.HasReadings N hD r P S)
    (hw : ∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21) {idx : Fin N → ℕ} (hn : IsNaming idx) {μ : List ℕ}
    (hleg : ∀ t < 3, μ.getD (21 + t) 0 ∈ choices (21 + t) (gl.getD (21 + t) 0))
    {γ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)}
    (hγ : (h.modelWeb hD r hgl).IsColouring γ)
    (hμ : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) γ) μ)
    (hone : isAlone gl P μ = true) {v : ColourFunction N (h.modelWeb hD r hgl)}
    (h₁ : Matrix.vecMul v (SlabFoam.colourMatrix N S) = 0) : v γ = 0 := by
  classical
  simp only [isAlone, List.any_eq_true, beq_iff_eq] at hone
  obtain ⟨hs, hmem, hcol⟩ := hone
  obtain ⟨f, hf, -, fsurj⟩ := hS idx γ μ hn hγ hμ
  obtain ⟨y, rfl, rfl⟩ := fsurj hs hmem
  obtain ⟨L, hL, Linj⟩ := h.exists_labels hD r hS hw hn hleg (hf y rfl)
  have hsum := h.sum_eq_zero_of_vecMul hD r hS h₁ (S.topPigments y)
  have honly : ∀ z, S.topPigments z = S.topPigments y → z = y := fun z hz => by
    refine Linj hz rfl ?_
    have e₁ := (hL z hz).1
    have e₂ := (hL y rfl).1
    rw [hcol, List.mem_singleton] at e₁ e₂
    rw [e₁, e₂]
  rw [show Finset.univ.filter (fun z => S.topPigments z = S.topPigments y) = {y} by
    ext z
    simpa using ⟨honly z, fun e => e ▸ rfl⟩, Finset.sum_singleton] at hsum
  exact (mul_eq_zero.1 hsum).resolve_right (SlabFoam.transferWeight_ne_zero _ _
    ((h.isThinning_model hD r hgl).choose_spec.isFillable _ (S.isColouring_bottomPigments y))
    ((h.isThinning_model hD r hgt).choose_spec.isFillable _ (S.isColouring_topPigments y)))

variable {gt' : List ℕ} {hgt' : isWeb gt' = true} {Q : List Step}
  {S' : SlabFoam (h.modelWeb hD r hgl) (h.modelWeb hD r hgt')}

/-- Two colourings that share their columns are seen. -/
theorem eq_zero_of_isPaired (hS : h.HasReadings N hD r P S) (hS' : h.HasReadings N hD r Q S')
    (hw : ∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21) (hw' : ∀ t ∈ Q, ∀ x ∈ t.walk, x.1 < 21)
    {idx : Fin N → ℕ} (hn : IsNaming idx) (hidx : ∀ i, idx i < 4) {μ : List ℕ}
    (hleg : ∀ t < 3, μ.getD (21 + t) 0 ∈ choices (21 + t) (gl.getD (21 + t) 0))
    {γ : Fin (h.modelWeb hD r hgl).numEdges → Finset (Fin N)}
    (hγ : (h.modelWeb hD r hgl).IsColouring γ)
    (hμ : D.ReadsEdges c idx (D.webColour (D.modelThickness c r gl) γ) μ)
    (hpair : isPaired gl P Q μ = true) {v : ColourFunction N (h.modelWeb hD r hgl)}
    (h₁ : Matrix.vecMul v (SlabFoam.colourMatrix N S) = 0)
    (h₂ : Matrix.vecMul v (SlabFoam.colourMatrix N S') = 0) : v γ = 0 := by
  classical
  simp only [isPaired, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    List.any_eq_true] at hpair
  obtain ⟨hlegs, hs, hmem, ks, kmem, hmatch⟩ := hpair
  split at hmatch
  swap
  · exact absurd hmatch Bool.false_ne_true
  rename_i ν hs' ν' ks' eP eQ
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hmatch
  obtain ⟨⟨⟨rfl, eP'⟩, eQ'⟩, ⟨a, b, d⟩, hperm, hsplit⟩ := hmatch
  have hνP : (ν, hs') ∈ column gl P (BraidModel.top μ hs) ∧ ν ≠ μ := by
    have := List.mem_filter.1 (eP.symm ▸ List.mem_cons_self : (ν, hs') ∈ List.filter _ _)
    simpa using this
  have hνQ : (ν, ks') ∈ column gl Q (BraidModel.top μ ks) := by
    have := List.mem_filter.1 (eQ.symm ▸ List.mem_cons_self : (ν, ks') ∈ List.filter _ _)
    exact this.1
  have colP : ∀ p ∈ column gl P (BraidModel.top μ hs), p = (μ, hs) ∨ p = (ν, hs') := fun p hp => by
    by_cases e : p.1 = μ
    · left
      simpa [eP'] using (List.mem_filter.2 ⟨hp, by simpa using e⟩ :
        p ∈ (column gl P (BraidModel.top μ hs)).filter (·.1 == μ))
    · right
      simpa [eP] using (List.mem_filter.2 ⟨hp, by simpa using e⟩ :
        p ∈ (column gl P (BraidModel.top μ hs)).filter (·.1 != μ))
  have colQ : ∀ p ∈ column gl Q (BraidModel.top μ ks), p = (μ, ks) ∨ p = (ν, ks') := fun p hp => by
    by_cases e : p.1 = μ
    · left
      simpa [eQ'] using (List.mem_filter.2 ⟨hp, by simpa using e⟩ :
        p ∈ (column gl Q (BraidModel.top μ ks)).filter (·.1 == μ))
    · right
      simpa [eQ] using (List.mem_filter.2 ⟨hp, by simpa using e⟩ :
        p ∈ (column gl Q (BraidModel.top μ ks)).filter (·.1 != μ))
  obtain ⟨f, hf, -, fsurj⟩ := hS idx γ μ hn hγ hμ
  obtain ⟨y, rfl, rfl⟩ := fsurj hs hmem
  obtain ⟨L, hL, Linj⟩ := h.exists_labels hD r hS hw hn hleg (hf y rfl)
  have fill := fun (g : List ℕ) (hg : isWeb g = true) =>
    (h.isThinning_model hD r hg).choose_spec.isFillable (N := N)
  have tne : SlabFoam.transferWeight S y ≠ 0 := SlabFoam.transferWeight_ne_zero _ _
    (fill _ hgl _ (S.isColouring_bottomPigments y)) (fill _ hgt _ (S.isColouring_topPigments y))
  have hLy : L y = (μ, f y) := by
    obtain ⟨hc, hread, -, -⟩ := hL y rfl
    exact (colP _ hc).resolve_right fun e =>
      hνP.2 ((congrArg Prod.fst e).symm.trans (h.readsEdges_unique hread hμ))
  have hsum := h.sum_eq_zero_of_vecMul hD r hS h₁ (S.topPigments y)
  by_cases hex : ∃ z, S.topPigments z = S.topPigments y ∧ z ≠ y
  swap
  · rw [show Finset.univ.filter (fun z => S.topPigments z = S.topPigments y) = {y} by
      ext z
      simpa using ⟨fun e => by_contra fun hne => hex ⟨z, e, hne⟩, fun e => e ▸ rfl⟩,
      Finset.sum_singleton] at hsum
    exact (mul_eq_zero.1 hsum).resolve_right tne
  obtain ⟨z, hz, hzy⟩ := hex
  obtain ⟨hzc, hzμ, hzr, hzoff⟩ := hL z hz
  have hLz : L z = (ν, hs') :=
    (colP _ hzc).resolve_left fun e => hzy (Linj hz rfl (e.trans hLy.symm))
  rw [hLz] at hzμ hzr
  simp only at hzμ hzr
  have hset : Finset.univ.filter (fun w => S.topPigments w = S.topPigments y) = {y, z} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hw => ?_, ?_⟩
    · exact (colP _ (hL w hw).1).imp (fun e => Linj hw rfl (e.trans hLy.symm))
        fun e => Linj hw hz (e.trans hLz.symm)
    · rintro (rfl | rfl)
      exacts [rfl, hz]
  rw [hset, Finset.sum_pair (Ne.symm hzy)] at hsum
  obtain ⟨f', hf', -, fsurj'⟩ := hS' idx _ μ hn hγ hμ
  obtain ⟨y', hy', rfl⟩ := fsurj' ks kmem
  have hμ' : D.ReadsEdges c idx
      (D.webColour (D.modelThickness c r gl) (S'.bottomPigments y')) μ := hy'.symm ▸ hμ
  obtain ⟨L', hL', Linj'⟩ := h.exists_labels hD r hS' hw' hn hleg (hf' y' hy')
  obtain ⟨f₂, hf₂, -, fsurj₂⟩ := hS' idx _ ν hn (S.isColouring_bottomPigments z) hzμ
  obtain ⟨-, hk₂, htop₂⟩ := mem_column.1 hνQ
  obtain ⟨z', hz', ez'⟩ := fsurj₂ ks' hk₂
  have hr₂ := hf₂ z' hz'
  have ht₂ := hr₂.top
  rw [ez', htop₂] at ht₂
  have hzt : S'.topPigments z' = S'.topPigments y' :=
    eq_of_readsEdges ht₂ (hf' y' hy').top fun x hx => by
      rw [hr₂.off x hx, (hf' y' hy').off x hx, hz', hzoff x hx, hy']
  have hzy' : z' ≠ y' := fun e => hνP.2
    (h.readsEdges_unique hzμ (by rw [← hz', e]; exact hμ'))
  have hLy' : L' y' = (μ, f' y') := by
    obtain ⟨hc, hread, -, -⟩ := hL' y' rfl
    exact (colQ _ hc).resolve_right fun e =>
      hνP.2 ((congrArg Prod.fst e).symm.trans (h.readsEdges_unique hread hμ'))
  obtain ⟨hzc', -, hzr', -⟩ := hL' z' hzt
  have hLz' : L' z' = (ν, ks') :=
    (colQ _ hzc').resolve_left fun e => hzy' (Linj' hzt rfl (e.trans hLy'.symm))
  rw [hLz'] at hzr'
  simp only at hzr'
  have hset' : Finset.univ.filter (fun w => S'.topPigments w = S'.topPigments y') = {y', z'} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hw => ?_, ?_⟩
    · exact (colQ _ (hL' w hw).1).imp (fun e => Linj' hw rfl (e.trans hLy'.symm))
        fun e => Linj' hw hzt (e.trans hLz'.symm)
    · rintro (rfl | rfl)
      exacts [rfl, hzt]
  have hsum' := h.sum_eq_zero_of_vecMul hD r hS' h₂ (S'.topPigments y')
  rw [hset', Finset.sum_pair (Ne.symm hzy'), hy', hz'] at hsum'
  by_contra hv
  have hdet : SlabFoam.transferWeight S y * SlabFoam.transferWeight S' z' =
      SlabFoam.transferWeight S z * SlabFoam.transferWeight S' y' :=
    mul_left_cancel₀ hv (by
      linear_combination SlabFoam.transferWeight S' z' * hsum -
        SlabFoam.transferWeight S z * hsum')
  have hγ₀ := fill _ hgl _ (S.isColouring_bottomPigments y)
  have hγ₁ := fill _ hgl _ (S.isColouring_bottomPigments z)
  have he := fill _ hgt _ (S.isColouring_topPigments y)
  have he' := fill _ hgt' _ (S'.isColouring_topPigments y')
  have q₀ := SlabFoam.transferWeight_sq S y hγ₀ he
  have q₁ := SlabFoam.transferWeight_sq S z hγ₁ (hz ▸ he)
  have q₂ := SlabFoam.transferWeight_sq S' y' (hy' ▸ hγ₀) he'
  have q₃ := SlabFoam.transferWeight_sq S' z' (hz' ▸ hγ₁) (hzt ▸ he')
  rw [hz] at q₁
  rw [hy'] at q₂
  rw [hz', hzt] at q₃
  have hcross : y.squareWeight * z'.squareWeight = z.squareWeight * y'.squareWeight := by
    refine mul_right_cancel₀
      (mul_ne_zero ((FoamBetween.webSquare_ne_zero_iff _).2 he)
        ((FoamBetween.webSquare_ne_zero_iff _).2 he')) ?_
    calc _ = y.squareWeight * FoamBetween.webSquare (S.topPigments y) *
          (z'.squareWeight * FoamBetween.webSquare (S'.topPigments y')) :=
        mul_mul_mul_comm _ _ _ _
      _ = (SlabFoam.transferWeight S y * SlabFoam.transferWeight S' z') ^ 2 *
          (FoamBetween.webSquare (S.bottomPigments y) *
            FoamBetween.webSquare (S.bottomPigments z)) := by rw [← q₀, ← q₃]; ring
      _ = (SlabFoam.transferWeight S z * SlabFoam.transferWeight S' y') ^ 2 *
          (FoamBetween.webSquare (S.bottomPigments y) *
            FoamBetween.webSquare (S.bottomPigments z)) := by rw [hdet]
      _ = z.squareWeight * FoamBetween.webSquare (S.topPigments y) *
          (y'.squareWeight * FoamBetween.webSquare (S'.topPigments y')) := by
        rw [← q₁, ← q₂]; ring
      _ = _ := mul_mul_mul_comm _ _ _ _
  have hname : ∀ t < 3, ∃ i, idx i = t := fun t ht => by
    have hk := hμ.reads (21 + t) (by omega) _ (h.firstPiece_mem (by omega))
    rw [hlegs t ht] at hk
    exact (hk.used t (Nat.testBit_two_pow_self ..)).2
  have hp : a < 3 ∧ b < 3 ∧ d < 3 ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hperm
    omega
  obtain ⟨ha3, hb3, hd3, hab, had, hbd⟩ := hp
  obtain ⟨ia, rfl⟩ := hname a ha3
  obtain ⟨ib, rfl⟩ := hname b hb3
  obtain ⟨id', rfl⟩ := hname d hd3
  simp only [isCrossSplit, List.all_eq_true, List.mem_range, beq_iff_eq] at hsplit
  have key : ∀ i x, idx x < 3 → (idx i = idx x ↔ i = x) := fun i x hx =>
    ⟨fun e => (hn x i hx e.symm).symm, congrArg idx⟩
  have hab' : ia ≠ ib := fun e => hab (e ▸ rfl)
  have had' : ia ≠ id' := fun e => had (e ▸ rfl)
  have hbd' : ib ≠ id' := fun e => hbd (e ▸ rfl)
  refine split_sq_ne_one hab' had' hbd' ?_
  refine (prod_zpow_split hab' had' hbd'
    (e := fun p => eulerChar S.vertex (y.bichrome p.1 p.2) +
      eulerChar S'.vertex (z'.bichrome p.1 p.2) - (eulerChar S.vertex (z.bichrome p.1 p.2) +
        eulerChar S'.vertex (y'.bichrome p.1 p.2))) fun p _ => ?_).1.symm.trans ?_
  · rw [(hf y rfl).bi, hzr'.bi, hzr.bi, (hf' y' hy').bi,
      hsplit _ (hidx p.1) _ (hidx p.2)]
    simp only [key _ _ ha3, key _ _ hb3, key _ _ hd3]
  · exact (prod_zpow_sub _ _ _ _).trans (div_eq_one_iff_eq (mul_ne_zero
      (Colouring.squareWeight_ne_zero _) (Colouring.squareWeight_ne_zero _)) |>.2 hcross)

/-- **Two such chains tell vectors apart.** -/
theorem eq_zero_of_vecMul_joint (hS : h.HasReadings N hD r P S)
    (hS' : h.HasReadings N hD r Q S') (hw : ∀ t ∈ P, ∀ x ∈ t.walk, x.1 < 21)
    (hw' : ∀ t ∈ Q, ∀ x ∈ t.walk, x.1 < 21) (hj : isJointlyInjective gl P Q = true)
    {v : ColourFunction N (h.modelWeb hD r hgl)}
    (hv : ∀ γ, ¬ (h.modelWeb hD r hgl).IsColouring γ → v γ = 0)
    (h₁ : Matrix.vecMul v (SlabFoam.colourMatrix N S) = 0)
    (h₂ : Matrix.vecMul v (SlabFoam.colourMatrix N S') = 0) : v = 0 := by
  funext γ
  by_cases hγ : (h.modelWeb hD r hgl).IsColouring γ
  · obtain ⟨idx, μ, hn, hidx, hμ, hmem⟩ := h.exists_reading_bottom hD r hgl hγ
    simp only [isJointlyInjective, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      List.mem_range, List.contains_iff_mem] at hj
    obtain ⟨hleg, (hone | hone) | hpair⟩ := hj μ hmem
    · exact h.eq_zero_of_isAlone hD r hS hw hn hleg hγ hμ hone h₁
    · exact h.eq_zero_of_isAlone hD r hS' hw' hn hleg hγ hμ hone h₂
    · exact h.eq_zero_of_isPaired hD r hS hS' hw hw' hn hidx hleg hγ hμ hpair h₁ h₂
  · exact hv γ hγ

/-- **Two such chains tell classes apart.** -/
theorem eq_zero_of_chainMap {s s' : Step} {P Q : List Step} {g : List ℕ}
    (hP : chainFits (s :: P) g = true) (hQ : chainFits (s' :: Q) g = true)
    (hb : ∀ t ∈ s :: P, ∃ x ∈ t.walk, x.2 = false)
    (hb' : ∀ t ∈ s' :: Q, ∃ x ∈ t.walk, x.2 = false)
    (hj : isJointlyInjective g (s :: P) (s' :: Q) = true)
    {x : StateSpace N ℤ (h.modelWeb hD r (isWeb_of_chainFits hP))}
    (h₁ : h.chainMap hD r N s P hP x = 0) (h₂ : h.chainMap hD r N s' Q hQ x = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  rw [chainMap, SlabFoam.map_classOfVector_eq_zero_iff] at h₁ h₂
  rw [show v = 0 from Subtype.ext (h.eq_zero_of_vecMul_joint hD r
    (h.hasReadings_modelStack hD r P s hP hb) (h.hasReadings_modelStack hD r Q s' hQ hb')
    (lt_of_chainFits hP) (lt_of_chainFits hQ) hj
    (fun _ hγ => eq_zero_of_mem_colourLattice v.2 hγ) h₁ h₂), map_zero]

end IsBraidWord

end DrawnDiagram

end GlFoam
