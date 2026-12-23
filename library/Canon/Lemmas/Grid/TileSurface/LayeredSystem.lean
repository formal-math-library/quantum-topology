/-
Lemmas only: layered tiles with nonzero signed counts give the greatest grading of hat homology.
-/
import Canon.Lemmas.Grid.HalfTurnGrading
import Canon.Lemmas.Grid.StateSumDet
import Canon.Lemmas.Grid.TileSurface.LayerCount
import Canon.Lemmas.Grid.TileSurface.Nonvanishing

/-!
# Layered systems of tiles

A *layered system* on a diagram `G` (`Grid.Diagram.IsLayeredSystem`) is a finite family of signed
tiles with levels: no decoration and no corner lies inside a tile, the tiles of level `0` are a
tiled surface, and those of each level are a layer over the decorations and the corners of the
lower levels.

If the tiles of level `0` number `R` with `R - n + 1 = 2 g` and the two signed counts of states,
with one point in each positive tile and none in the negative ones and the other way round, are
not zero, then `g` is the greatest Alexander grading of nonzero hat homology of the knot
(`Grid.Diagram.IsLayeredSystem.isGreatest_nontrivial_gridHomology`).  The first count bounds the
grading of the top states by `g` from above, the second, on the turned diagram, from below.
-/

open scoped DirectSum Manifold

namespace Grid

variable {n : ℕ} {ι : Type*}

/-- The decorations and the corners of the tiles of level less than `j`. -/
def layeredCells (G : Diagram n) (T : ι → RectB n) (lev : ι → ℕ) (j : ℕ) : Set (Fin n × Fin n) :=
  G.markCells ∪ {p | ∃ t, lev t < j ∧ IsTileCorner (T t) p}

namespace Diagram

/-- Signed tiles with levels and weights, each level a layer over the lower ones and the level
`0` a tiled surface. -/
structure IsLayeredSystem [Fintype ι] (G : Diagram n) (T : ι → RectB n) (σ : ι → ℤˣ) (a : ι → ℤ)
    (lev : ι → ℕ) : Prop where
  /-- No corner of a tile lies inside a tile. -/
  free : ∀ t t' p, IsTileCorner (T t') p → ¬ InTileBlock (T t) p
  /-- No decoration lies inside a tile. -/
  free_marks : ∀ t, ∀ p ∈ G.markCells, ¬ InTileBlock (T t) p
  /-- The signed corners of the tiles of level `0` are the `X`s minus the `O`s. -/
  corners : ∀ p : Fin n × Fin n,
    ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), (σ t : ℤ) * cornerChain (T t) p =
      (if G.X p.1 = p.2 then 1 else 0) - (if G.O p.1 = p.2 then 1 else 0)
  /-- The signed corners of each level vanish outside the cells of the lower levels. -/
  balanced : ∀ j p, p ∉ layeredCells G T lev j →
    ∑ t ∈ Finset.univ.filter (fun t => lev t = j), (σ t : ℤ) * cornerChain (T t) p = 0
  /-- The weighted corners of each level are positive outside the cells of the lower levels. -/
  weights : ∀ j p, p ∉ layeredCells G T lev j → (∃ t, lev t = j ∧ IsTileCorner (T t) p) →
    0 < ∑ t ∈ Finset.univ.filter (fun t => lev t = j), a t * cornerChain (T t) p

variable [Fintype ι] {G : Diagram n} {T : ι → RectB n} {σ : ι → ℤˣ} {a : ι → ℤ} {lev : ι → ℕ}

/-- The tiles of level `0` are a tiled surface. -/
theorem IsLayeredSystem.isTiling (h : G.IsLayeredSystem T σ a lev) :
    G.IsTiling (fun t : {t // lev t = 0} => T t) fun t => σ t where
  block_X t i := h.free_marks t _ (Or.inl rfl)
  block_O t i := h.free_marks t _ (Or.inr rfl)
  block_corner t t' p hp := h.free t t' p hp
  corners p := by
    rw [← h.corners p]
    exact (Finset.sum_subtype _ (fun t => by simp) fun t => (σ t : ℤ) * cornerChain (T t) p).symm

/-- **The levels form a top family**: its cells are the decorations and all corners of lower
level, its states the states of the grading that are top in all tiles of lower level. -/
theorem IsLayeredSystem.isTopFamily (h : G.IsLayeredSystem T σ a lev) (s : ℤ) (j : ℕ) :
    G.IsTopFamily s (layeredCells G T lev j)
      {x | G.alexander x = (fun _ => (s : ℚ)) ∧
        ∀ t, lev t < j → (tileColumns (T t) x).card = if σ t = 1 then 1 else 0} := by
  induction j with
  | zero =>
    rw [show layeredCells G T lev 0 = G.markCells by simp [layeredCells]]
    simpa using IsTopFamily.start (G := G) (s := s)
  | succ j ih =>
    set e := (Fintype.equivFin {t // lev t = j}).symm
    have hsum : ∀ f : ι → ℤ,
        ∑ k, f (e k) = ∑ t ∈ Finset.univ.filter (fun t => lev t = j), f t := fun f =>
      (e.sum_comp fun t : {t // lev t = j} => f t).trans
        (Finset.sum_subtype _ (fun t => by simp) f).symm
    have hcor : ∀ p, p ∈ cornerCells (fun k => T (e k)) ↔
        ∃ t, lev t = j ∧ IsTileCorner (T t) p := fun p =>
      ⟨fun ⟨k, hk⟩ => ⟨_, (e k).2, hk⟩,
        fun ⟨t, ht, hp⟩ => ⟨e.symm ⟨t, ht⟩, by simpa using hp⟩⟩
    have hL : IsLayer (layeredCells G T lev j) (fun k => T (e k)) (fun k => σ (e k))
        fun k => a (e k) := by
      refine ⟨fun k p hp => ⟨?_, ?_⟩, fun p hp => ?_, fun p hp hp' => ?_⟩
      · rintro (hm | ⟨t', -, ht'⟩)
        · exact h.free_marks _ p hm hp
        · exact h.free _ t' p ht' hp
      · rintro ⟨k', hk'⟩
        exact h.free _ _ p hk' hp
      · rw [hsum fun t => (σ t : ℤ) * cornerChain (T t) p]
        exact h.balanced j p hp
      · rw [hsum fun t => a t * cornerChain (T t) p]
        exact h.weights j p hp' ((hcor p).1 hp)
    convert ih.layer _ _ _ hL using 1
    · ext p
      simp only [layeredCells, Set.mem_union, Set.mem_ofPred_eq, hcor, Nat.lt_succ_iff_lt_or_eq,
        or_and_right, exists_or, or_assoc]
    · ext x
      simp only [topStates, Set.mem_ofPred_eq]
      constructor
      · exact fun ⟨h1, h2⟩ => ⟨⟨h1, fun t ht => h2 t (by omega)⟩, fun k => h2 _ (by
          have := (e k).2
          omega)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | ht'
        · exact h2 t ht'
        · simpa using h3 (e.symm ⟨t, ht'⟩)

/-- The reflected tiles with opposite signs are a layered system of the turned diagram. -/
theorem IsLayeredSystem.halfTurn (h : G.IsLayeredSystem T σ a lev) :
    G.halfTurn.IsLayeredSystem (fun t => (T t).flipTile) (fun t => -σ t) a lev := by
  have hmark : ∀ p : Fin n × Fin n,
      p ∈ G.halfTurn.markCells ↔ (p.2, p.1) ∈ G.markCells := fun ⟨i, j⟩ => by
    have e1 : G.halfTurn.X i = j ↔ G.O j = i :=
      ⟨fun e => by rw [← e]; exact G.O.apply_symm_apply i,
        fun e => by rw [← e]; exact G.O.symm_apply_apply j⟩
    have e2 : G.halfTurn.O i = j ↔ G.X j = i :=
      ⟨fun e => by rw [← e]; exact G.X.apply_symm_apply i,
        fun e => by rw [← e]; exact G.X.symm_apply_apply j⟩
    simp only [markCells, Set.mem_ofPred_eq, e1, e2, or_comm]
  have hcorner : ∀ t (p : Fin n × Fin n),
      IsTileCorner (T t).flipTile p ↔ IsTileCorner (T t) (p.2, p.1) := fun t ⟨i, j⟩ => by
    simp only [IsTileCorner, RectB.flipTile, Prod.mk.injEq]
    tauto
  have hblock : ∀ t (p : Fin n × Fin n),
      InTileBlock (T t).flipTile p ↔ InTileBlock (T t) (p.2, p.1) := fun t p => and_comm
  have hcells : ∀ k (p : Fin n × Fin n), p ∈ layeredCells G.halfTurn (fun t => (T t).flipTile)
      lev k ↔ (p.2, p.1) ∈ layeredCells G T lev k := fun k p => by
    simp only [layeredCells, Set.mem_union, Set.mem_ofPred_eq, hmark, hcorner]
  refine ⟨fun t t' p hp => ?_, fun t p hp => ?_, fun p => ?_, fun k p hp => ?_,
    fun k p hp hc => ?_⟩
  · exact mt (hblock t p).1 (h.free t t' _ ((hcorner t' p).1 hp))
  · exact mt (hblock t p).1 (h.free_marks t _ ((hmark p).1 hp))
  · rw [← h.isTiling.halfTurn.corners p]
    exact Finset.sum_subtype _ (fun t => by simp)
      fun t => ((-σ t : ℤˣ) : ℤ) * cornerChain (T t).flipTile p
  · obtain ⟨i, j⟩ := p
    simp only [cornerChain_flipTile, Units.val_neg, neg_mul, Finset.sum_neg_distrib,
      h.balanced k (j, i) (mt (hcells k (i, j)).2 hp), neg_zero]
  · obtain ⟨i, j⟩ := p
    simp only [cornerChain_flipTile]
    exact h.weights k (j, i) (mt (hcells k (i, j)).2 hp)
      (let ⟨t, ht, hp'⟩ := hc; ⟨t, ht, (hcorner t _).1 hp'⟩)

open Classical in
/-- If the signed count of the states with one point in each positive tile and none in the
negative ones is not zero, the Alexander grading of such a state is at most any bound of the
gradings of nonzero hat homology of the diagram. -/
theorem IsLayeredSystem.exists_top_le (h : G.IsLayeredSystem T σ a lev)
    (hG : ∀ i j, G.comp i = G.comp j) (i₀ : Fin n)
    (hcount : ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T σ Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0)
    {S : SignAssignment n} {g : ℤ}
    (hle : ∀ d t : ℤ, Nontrivial (G.gridHomology ℤ S.sign {i₀} d fun _ => (t : ℚ)) → t ≤ g) :
    ∃ x ∈ topStates T σ Set.univ, G.totalAlexander x ≤ g := by
  obtain ⟨c, hc⟩ := h.isTiling.exists_totalAlexander_eq hG
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_of_sum_ne_zero hcount
  have hx₀' : x₀ ∈ topStates T σ Set.univ := (Finset.mem_filter.1 hx₀).2
  refine ⟨x₀, hx₀', ?_⟩
  set s := G.totalAlexander x₀
  have hconst : ∀ x, (∀ t, (tileColumns (T t) x).card = if σ t = 1 then 1 else 0) →
      G.totalAlexander x = s := fun x hx => by
    simp only [s, hc, hx, hx₀'.2]
  obtain ⟨j, hj⟩ : ∃ j, ∀ t, lev t < j :=
    ⟨(Finset.univ.sup lev) + 1, fun t => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ t))⟩
  have hfam := h.isTopFamily s j
  have hset : ({x | G.alexander x = (fun _ => (s : ℚ)) ∧
      ∀ t, lev t < j → (tileColumns (T t) x).card = if σ t = 1 then 1 else 0} :
      Set (Equiv.Perm (Fin n))) = topStates T σ Set.univ := by
    ext x
    simp only [topStates, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    refine ⟨fun hx t => hx.2 t (hj t), fun hx => ⟨funext fun k => ?_, fun t _ => hx t⟩⟩
    rw [G.alexander_eq_totalAlexander hG, hconst x hx]
  rw [hset] at hfam
  obtain ⟨d, hd⟩ := hfam.exists_nontrivial_gridHomology_univ hG (by
    simp only [G.negOnePow_maslov, Units.val_mul, ← Finset.mul_sum]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hcount) ℤ
    (S.isSignFunction ℤ)
  obtain ⟨l, hl⟩ := exists_nontrivial_gridHomology_singleton hG ℤ (S.isSignFunction ℤ) i₀ hd
  have := hle _ _ hl
  omega

open Classical in
/-- **A top family in the grading of the surface.**  A layered system whose level `0` has `R` tiles
with `R - n + 1 = 2 g` and both of whose signed counts are not zero gives a top family of grading
`g` with nonzero signed count. -/
theorem IsLayeredSystem.exists_isTopFamily
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (h : G.IsLayeredSystem T σ a lev) {g : ℤ}
    (hg : ((Finset.univ.filter fun t => lev t = 0).card : ℤ) - n + 1 = 2 * g)
    (hpos : ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T σ Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0)
    (hneg : ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T (fun t => -σ t) Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0) :
    ∃ (Q : Set (Fin n × Fin n)) (C : Set (Equiv.Perm (Fin n))), G.IsTopFamily g Q C ∧
      ∑ x ∈ Finset.univ.filter (fun x => x ∈ C), ((G.maslov x).negOnePow : ℤ) ≠ 0 := by
  obtain ⟨start, hstart⟩ := presents_iff_exists_presentsAt.mp hK
  have hKH : G.halfTurn.Presents K :=
    presents_iff_exists_presentsAt.mpr ⟨_, hstart.halfTurn⟩
  have hsub : ∀ {l : ℕ} {H : Diagram l}, H.Presents K → ∀ i j, H.comp i = H.comp j :=
    fun {l H} hH i j => by
    have : Subsingleton H.Component := Fintype.card_le_one_iff_subsingleton.1 hH.card_eq.le
    exact Subsingleton.elim _ _
  have hcard : (Fintype.card {t // lev t = 0} : ℤ) - n + 1 = 2 * g := by
    rwa [Fintype.card_subtype]
  obtain ⟨S₀⟩ := nonempty_signAssignment n
  obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨start 0⟩
  have hle : ∀ (H : Diagram n), H.Presents K → ∀ d t : ℤ,
      Nontrivial (H.gridHomology ℤ S₀.sign {i₀} d fun _ => (t : ℚ)) → t ≤ g := by
    intro H hH d t ht
    obtain ⟨e⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton (hsub hH) S₀ i₀ d t
    have := h.isTiling.two_mul_le_of_nontrivial hK H hH S₀ _ _ t e.toEquiv.nontrivial
    omega
  obtain ⟨x, hx, hxg⟩ := h.exists_top_le (hsub hK) i₀ hpos (hle G hK)
  -- the same for the turned diagram
  have hflip : ∀ y : Equiv.Perm (Fin n),
      y⁻¹ ∈ topStates T (fun t => -σ t) Set.univ ↔
        y ∈ topStates (fun t => (T t).flipTile) (fun t => -σ t) Set.univ := fun y => by
    simp only [topStates, Set.mem_ofPred_eq, card_tileColumns_flipTile, Set.mem_univ]
  obtain ⟨y, hy, hyg⟩ := h.halfTurn.exists_top_le (hsub hKH) i₀ (by
    refine fun e => hneg (Eq.trans ?_ e)
    exact Finset.sum_bij' (fun x _ => x⁻¹) (fun x _ => x⁻¹)
      (fun x hx => by
        simpa [← hflip] using hx)
      (fun x hx => by
        simpa [hflip] using hx)
      (fun x _ => inv_inv x) (fun x _ => inv_inv x) fun x _ => by rw [Equiv.Perm.sign_inv])
    (hle G.halfTurn hKH)
  obtain ⟨c, hc⟩ := h.isTiling.exists_totalAlexander_eq (hsub hK)
  have hy' : G.halfTurn.totalAlexander y = -G.totalAlexander y⁻¹ - ((n : ℤ) - 1) := by
    have h' := G.halfTurn_alexander_inv y⁻¹ i₀
    rw [inv_inv, G.halfTurn.alexander_eq_totalAlexander (hsub hKH),
      G.alexander_eq_totalAlexander (hsub hK)] at h'
    have hnum : G.numO (G.comp i₀) = n := by
      unfold numO
      rw [Finset.eq_univ_of_forall fun i => G.mem_columns.2 (hsub hK i i₀), Finset.card_fin]
    rw [hnum] at h'
    have h'' : ((G.halfTurn.totalAlexander y : ℤ) : ℚ) =
        ((-G.totalAlexander y⁻¹ - ((n : ℤ) - 1) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h''
  have hdiff : G.totalAlexander x - G.totalAlexander y⁻¹ = Fintype.card {t // lev t = 0} := by
    have hy'' := ((hflip y).2 hy).2
    rw [hc, hc, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun t _ => by
        rw [hx.2 t, hy'' t]
        rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e]]
    simp
  have hxe : G.totalAlexander x = g := by omega
  -- nonvanishing in that grading
  obtain ⟨j, hj⟩ : ∃ j, ∀ t, lev t < j :=
    ⟨(Finset.univ.sup lev) + 1, fun t => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ t))⟩
  refine ⟨_, _, h.isTopFamily g j, ?_⟩
  simp only [G.negOnePow_maslov, Units.val_mul, ← Finset.mul_sum]
  refine mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    (fun e => hpos (Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) e))
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, topStates, Set.mem_ofPred_eq,
    Set.mem_univ]
  refine ⟨fun hz => ⟨funext fun k => ?_, fun t _ => hz t⟩, fun hz t => hz.2 t (hj t)⟩
  rw [G.alexander_eq_totalAlexander (hsub hK), hc, ← hxe, hc]
  simp only [hz, hx.2]

open Classical in
/-- **The greatest grading of hat homology from a layered system.**  A layered system whose level
`0` has `R` tiles with `R - n + 1 = 2 g` and both of whose signed counts are not zero makes `g`
the greatest Alexander grading of nonzero hat homology of every diagram of the knot. -/
theorem IsLayeredSystem.isGreatest_nontrivial_gridHomology
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (h : G.IsLayeredSystem T σ a lev) {g : ℤ}
    (hg : ((Finset.univ.filter fun t => lev t = 0).card : ℤ) - n + 1 = 2 * g)
    (hpos : ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T σ Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0)
    (hneg : ∑ x ∈ Finset.univ.filter (fun x => x ∈ topStates T (fun t => -σ t) Set.univ),
      (Equiv.Perm.sign x : ℤ) ≠ 0)
    {m : ℕ} (G' : Diagram m) (hK' : G'.Presents K) (S : SignAssignment m) (i : Fin m) :
    IsGreatest {t : ℤ | Nontrivial (⨁ d : ℤ, G'.gridHomology ℤ S.sign {i} d fun _ => (t : ℚ))}
      g := by
  obtain ⟨Q, C, hfam, hcount⟩ := h.exists_isTopFamily hK hg hpos hneg
  exact h.isTiling.isGreatest_nontrivial_gridHomology hK (by rwa [Fintype.card_subtype]) hfam
    hcount G' hK' S i

end Diagram

end Grid
