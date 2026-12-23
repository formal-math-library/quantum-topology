/-
Two arcs of a disc that cross twice.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingSplit

/-!
# Matching two arcs that cross twice

Of two arcs that cross twice the second comes back to the side of the first on which it starts,
and its two end pieces reach the first arc in the order of their ends on the circle.  So two such
systems with corresponding ends are carried onto one another.

## Main results

* `FloerLinks.MovePlacement.IsUnitArcs.bigon_facts`: the sides of the three pieces.
* `FloerLinks.MovePlacement.exists_homeomorph_bigon`: the matching.
-/

open Set Metric Filter Topology Jordan FoamCat ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

variable {α β : Fin 2 → ℝ → ℂ} {J₁ J₂ : Set ℂ} {s s' t t' σ σ' τ τ' : ℝ}
  {P : Set ((Fin 2 × ℝ) × Fin 2 × ℝ)}

/-- The arcs of a bigon are simple. -/
theorem IsUnitArcs.injOn_bigon (h : IsUnitArcs α P)
    (hP : P = {((0, s), 1, t), ((0, s'), 1, t')}) (i : Fin 2) : InjOn (α i) (Icc 0 1) :=
  h.injOn fun p hp => by
    subst hP
    rcases hp with rfl | rfl <;> intro hi <;> subst hi <;> simp

/-- Where the second arc meets the first. -/
theorem IsUnitArcs.eq_or_eq_of_mem (h : IsUnitArcs α P)
    (hP : P = {((0, s), 1, t), ((0, s'), 1, t')}) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hm : α 1 y ∈ α 0 '' Icc 0 1) : y = t ∨ y = t' := by
  obtain ⟨u, hu, he⟩ := hm
  rcases h.meet 0 1 u hu y hy he (by simp) with hp | hp <;> simp [hP] at hp
  rcases hp with ⟨-, h'⟩ | ⟨-, h'⟩ <;> simp [h']

/-- **The three pieces of the second arc**, if it starts on the rim arc `J₁` of the first: its
ends lie on `J₁` and its middle piece in the other cell. -/
theorem IsUnitArcs.bigon_facts (h : IsUnitArcs α P)
    (hP : P = {((0, s), 1, t), ((0, s'), 1, t')}) (ht : t < t')
    (hc : IsCut (sphere 0 1) J₁ J₂ (α 0 '' Icc 0 1) (α 0 0) (α 0 1)) (hJ : α 1 0 ∈ J₁) :
    IsHalf α P J₁ J₂ 0 1 0 t s ∧ IsHalf α P J₁ J₂ 0 1 1 t' s' ∧
      α 1 '' Ioo t t' ⊆ inside (J₂ ∪ α 0 '' Icc 0 1) := by
  have hinj := h.injOn_bigon hP
  obtain ⟨hs, htm, -, hst⟩ := h.mem ((0, s), 1, t) (by simp [hP])
  obtain ⟨hs', htm', -, hst'⟩ := h.mem ((0, s'), 1, t') (by simp [hP])
  dsimp only at hs htm hst hs' htm' hst'
  have hfree : ∀ y ∈ Icc (0 : ℝ) 1, y ≠ t → y ≠ t' → α 1 y ∉ α 0 '' Icc 0 1 :=
    fun y hy h₁ h₂ hm => (h.eq_or_eq_of_mem hP hy hm).elim h₁ h₂
  have hH : IsHalf α P J₁ J₂ 0 1 0 t s := ⟨h, hc, hinj 0, hinj 1, by decide, Or.inl rfl, htm, hs,
    hst.symm, fun y hy => by
      rw [uIoo_of_lt htm.1] at hy
      exact hfree y ⟨hy.1.le, hy.2.le.trans htm.2.le⟩ hy.2.ne (hy.2.trans ht).ne, hJ⟩
  have cross : ∀ {K K' : Set ℂ} {x f y σ : ℝ}, ((0, σ), 1, x) ∈ P →
      IsCut (sphere 0 1) K K' (α 0 '' Icc 0 1) (α 0 0) (α 0 1) → f ∈ Icc (0 : ℝ) 1 →
      y ∈ Icc (0 : ℝ) 1 → x ∈ Ioo f y → (∀ u ∈ Ioo x y, u ≠ t ∧ u ≠ t') →
      α 1 '' Ioo f x ⊆ inside (K ∪ α 0 '' Icc 0 1) →
      α 1 '' Ioo x y ⊆ inside (K' ∪ α 0 '' Icc 0 1) := by
    intro K K' x f y σ hp hK hf hy hx hne hin
    obtain ⟨hσ, hxm, -, he⟩ := h.mem _ hp
    dsimp only at hσ hxm he
    obtain ⟨v, w, hvw, hd⟩ := h.cross _ hp
    rw [← uIoo_of_lt hx.2]
    refine crossing_sides hK (z := α 0 σ) (v := v) (w := w) (f := f) he.symm
      (by rw [inside_sphere one_pos, mem_ball_zero_iff]; exact h.norm_lt 0 σ hσ)
      (mem_image_of_mem _ (Ioo_subset_Icc_self hσ))
      (h.eventually_on_line (hinj 0) (Ioo_subset_Icc_self hσ) rfl (hvw.mono fun u hu => hu.1))
      hd (hvw.mono fun u hu => hu.2) (by rw [uIoo_of_lt (hx.1.trans hx.2)]; exact hx)
      ((h.continuousOn 1).mono (uIoo_subset_uIcc_self.trans
        (uIcc_subset_Icc (Ioo_subset_Icc_self hxm) hy))) ?_ ?_ (by rwa [uIoo_of_lt hx.1])
    · rw [uIoo_of_lt hx.2]
      exact h.image_Ioo_subset 1 hxm.1.le hy.2
    · rw [uIoo_of_lt hx.2]
      exact fun u hu =>
        hfree u ⟨(hxm.1.trans hu.1).le, hu.2.le.trans hy.2⟩ (hne u hu).1 (hne u hu).2
  have h₀ := hH.subset_inside
  rw [uIoo_of_lt htm.1] at h₀
  have hmid : α 1 '' Ioo t t' ⊆ inside (J₂ ∪ α 0 '' Icc 0 1) :=
    cross (σ := s) (by simp [hP]) hc (by simp) (Ioo_subset_Icc_self htm') ⟨htm.1, ht⟩
      (fun u hu => ⟨hu.1.ne', hu.2.ne⟩) h₀
  have hlast : α 1 '' Ioo t' 1 ⊆ inside (J₁ ∪ α 0 '' Icc 0 1) :=
    cross (σ := s') (by simp [hP]) hc.symm (Ioo_subset_Icc_self htm) (by simp) ⟨ht, htm'.2⟩
      (fun u hu => ⟨(ht.trans hu.1).ne', hu.1.ne'⟩) hmid
  have hfree' : ∀ y ∈ uIoo (1 : ℝ) t', α 1 y ∉ α 0 '' Icc 0 1 := fun y hy => by
    rw [uIoo_of_gt htm'.2] at hy
    exact hfree y ⟨(htm'.1.trans hy.1).le, hy.2.le⟩ (ht.trans hy.1).ne' hy.1.ne'
  exact ⟨hH, ⟨h, hc, hinj 0, hinj 1, by decide, Or.inr rfl, htm', hs', hst'.symm, hfree',
    h.end_mem hc (by decide) (Or.inr rfl) (Ioo_subset_Icc_self htm') htm'.2.ne' (hinj 1) hfree'
      (by rwa [uIoo_of_gt htm'.2])⟩, hmid⟩

/-- The two end pieces of the second arc are disjoint. -/
theorem IsUnitArcs.disjoint_bigon (h : IsUnitArcs α P)
    (hP : P = {((0, s), 1, t), ((0, s'), 1, t')}) (ht : t < t') :
    Disjoint (α 1 '' uIcc 1 t') (α 1 '' uIcc 0 t) := by
  obtain ⟨-, htm, -⟩ := h.mem ((0, s), 1, t) (by simp [hP])
  obtain ⟨-, htm', -⟩ := h.mem ((0, s'), 1, t') (by simp [hP])
  dsimp only at htm htm'
  rw [uIcc_of_ge htm'.2.le, uIcc_of_le htm.1.le]
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have := h.injOn_bigon hP 1 ⟨hy.1, hy.2.trans htm.2.le⟩ ⟨htm'.1.le.trans hx.1, hx.2⟩ he
  linarith [hy.2, hx.1]

/-- The map of the disc for two bigons, the crossings taken in their order along the second
arc. -/
theorem exists_cellMap_bigon {Q : Set ((Fin 2 × ℝ) × Fin 2 × ℝ)} (h : IsUnitArcs α P)
    (hP : P = {((0, s), 1, t), ((0, s'), 1, t')}) (h' : IsUnitArcs β Q)
    (hQ : Q = {((0, σ), 1, τ), ((0, σ'), 1, τ')}) (ht : t < t') (hτ : τ < τ') {T : ℂ ≃ₜ ℂ}
    (hT : T '' closedBall 0 1 = closedBall 0 1)
    (hends : ∀ i, T (α i 0) = β i 0 ∧ T (α i 1) = β i 1) :
    ∃ (π : Fin 2 → ℝ → ℝ) (F H : ℂ → ℂ), (∀ i, ContinuousOn (π i) (Icc 0 1) ∧
        StrictMonoOn (π i) (Icc 0 1) ∧ π i 0 = 0 ∧ π i 1 = 1) ∧
      EqOn F T (sphere 0 1) ∧ (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, F (α i u) = β i (π i u)) ∧
      ContinuousOn H (cell (sphere (0 : ℂ) 1)) ∧ InjOn H (cell (sphere (0 : ℂ) 1)) ∧
      H '' cell (sphere (0 : ℂ) 1) = cell (sphere (0 : ℂ) 1) ∧
      EqOn H F (sphere 0 1 ∪ ⋃ i, α i '' Icc 0 1) := by
  have hinj := h.injOn_bigon hP
  have hinj' := h'.injOn_bigon hQ
  obtain ⟨hs, htm, -, hst⟩ := h.mem ((0, s), 1, t) (by simp [hP])
  obtain ⟨hs', htm', -, hst'⟩ := h.mem ((0, s'), 1, t') (by simp [hP])
  dsimp only at hs htm hst hs' htm' hst'
  obtain ⟨hσ, hτm, -, hστ⟩ := h'.mem ((0, σ), 1, τ) (by simp [hQ])
  obtain ⟨hσ', hτm', -, hστ'⟩ := h'.mem ((0, σ'), 1, τ') (by simp [hQ])
  dsimp only at hσ hτm hστ hσ' hτm' hστ'
  have hss : s ≠ s' := fun he => ht.ne (hinj 1 (Ioo_subset_Icc_self htm) (Ioo_subset_Icc_self htm')
    (hst.symm.trans (he ▸ hst')))
  have hσσ : σ ≠ σ' := fun he => hτ.ne (hinj' 1 (Ioo_subset_Icc_self hτm)
    (Ioo_subset_Icc_self hτm') (hστ.symm.trans (he ▸ hστ')))
  -- the rim arc on which the second arc starts
  obtain ⟨J₁, J₂, hc, hJ⟩ : ∃ J₁ J₂, IsCut (sphere 0 1) J₁ J₂ (α 0 '' Icc 0 1) (α 0 0) (α 0 1) ∧
      α 1 0 ∈ J₁ := by
    have hc := h.isCut (hinj 0)
    rcases (hc.union_eq.symm ▸ mem_sphere_zero_iff_norm.2 (h.norm_ends 1).1 :
      α 1 0 ∈ _ ∪ _) with hm | hm
    exacts [⟨_, _, hc, hm⟩, ⟨_, _, hc.symm, hm⟩]
  have hc' : IsCut (sphere 0 1) (T '' J₁) (T '' J₂) (β 0 '' Icc 0 1) (β 0 0) (β 0 1) := by
    have h0 := h'.isCut (hinj' 0)
    have hr := isCut_rim_image (image_sphere_of_image_closedBall hT) hc
      (L' := β 0 '' Icc 0 1) (by rw [(hends 0).1, (hends 0).2]; exact h0.arc)
      (by rw [(hends 0).1, (hends 0).2]; exact h0.subset)
    rwa [(hends 0).1, (hends 0).2] at hr
  obtain ⟨hH₀, hH₁, hmid⟩ := h.bigon_facts hP ht hc hJ
  obtain ⟨hK₀, hK₁, hmid'⟩ := h'.bigon_facts hQ hτ hc' ((hends 1).1 ▸ mem_image_of_mem T hJ)
  -- the crossings come in the same order along the first arc
  have horder : s' < s ↔ σ' < σ := by
    obtain ⟨Pa, Pb, ha, hb, hu, hi⟩ := hH₀.exists_split
    have e₁ := hH₀.mem_iff_of_disjoint hH₁ ha hb hu hi (h.disjoint_bigon hP ht)
    have e₂ := hK₀.mem_iff_of_disjoint hK₁ (Pa := T '' Pa) (Pb := T '' Pb)
      (by rw [← (hends 0).1, ← (hends 1).1]
          exact ha.image T.continuous.continuousOn T.injective.injOn)
      (by rw [← (hends 0).2, ← (hends 1).1]
          exact hb.image T.continuous.continuousOn T.injective.injOn)
      (by rw [← image_union, hu])
      (by rw [← image_inter T.injective, hi, image_singleton, (hends 1).1])
      (h'.disjoint_bigon hQ hτ)
    rw [← e₁, ← e₂, ← (hends 1).2, T.injective.mem_set_image]
  obtain ⟨π₀, hπ₀, hv₀⟩ := exists_reparam (p := fun b : Bool => bif b then s else s')
    (q := fun b : Bool => bif b then σ else σ') (by rintro (_ | _); exacts [hs', hs])
    (by rintro (_ | _); exacts [hσ', hσ])
    (by
      rintro (_ | _) (_ | _) <;>
        simp only [cond_true, cond_false, lt_self_iff_false, IsEmpty.forall_iff]
      · exact horder.1
      · exact fun hlt => lt_of_le_of_ne (not_lt.1 fun hlt' => hlt.not_gt (horder.2 hlt')) hσσ)
    (by
      rintro (_ | _) (_ | _) <;> simp only [cond_true, cond_false, implies_true]
      · exact fun he => absurd he.symm hss
      · exact fun he => absurd he hss)
  obtain ⟨π₁, hπ₁, hv₁⟩ := exists_reparam (p := fun b : Bool => bif b then t else t')
    (q := fun b : Bool => bif b then τ else τ') (by rintro (_ | _); exacts [htm', htm])
    (by rintro (_ | _); exacts [hτm', hτm])
    (by
      rintro (_ | _) (_ | _) <;>
        simp only [cond_true, cond_false, lt_self_iff_false, IsEmpty.forall_iff]
      · exact fun hlt => absurd hlt ht.not_gt
      · exact fun _ => hτ)
    (by
      rintro (_ | _) (_ | _) <;> simp only [cond_true, cond_false, implies_true]
      · exact fun he => absurd he.symm ht.ne
      · exact fun he => absurd he ht.ne)
  have hσe : π₀ s = σ ∧ π₀ s' = σ' := ⟨hv₀ true, hv₀ false⟩
  have hτe : π₁ t = τ ∧ π₁ t' = τ' := ⟨hv₁ true, hv₁ false⟩
  set π : Fin 2 → ℝ → ℝ := ![π₀, π₁]
  have hπ : ∀ i, ContinuousOn (π i) (Icc 0 1) ∧ StrictMonoOn (π i) (Icc 0 1) ∧ π i 0 = 0 ∧
      π i 1 = 1 := Fin.forall_fin_two.2 ⟨hπ₀, hπ₁⟩
  obtain ⟨F, hFc, hFi, hFs, hF⟩ := exists_skeletonMap h h' hT hends hπ (by
    rw [hP, hQ, image_pair]
    simp [π, hσe.1, hσe.2, hτe.1, hτe.2])
  set W : Set ℂ := sphere 0 1 ∪ ⋃ i, α i '' Icc 0 1
  have hW : ∀ i, α i '' Icc 0 1 ⊆ W := fun i =>
    subset_union_of_subset_right (subset_iUnion (fun j => α j '' Icc 0 1) i) _
  have hA : F '' (α 0 '' Icc 0 1) = β 0 '' Icc 0 1 := by
    rw [image_piece hπ₀.1 hπ₀.2.1 (hF 0) le_rfl zero_le_one le_rfl, hπ₀.2.2.1, hπ₀.2.2.2]
  have hJi : ∀ K ⊆ sphere (0 : ℂ) 1, F '' K = T '' K := fun K hK => (hFs.mono hK).image_eq
  have hJW : ∀ K ⊆ sphere (0 : ℂ) 1, K ∪ α 0 '' Icc 0 1 ⊆ W := fun K hK =>
    union_subset (hK.trans subset_union_left) (hW 0)
  -- the pieces
  have hcontact : ∀ {x u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → α 1 x = α 0 u → α 1 x ∈ α 0 '' Icc 0 1 :=
    fun hu he => he ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hu)
  have hpiece : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → α 1 '' uIcc x y ⊆ W :=
    fun hx hy => (image_mono (uIcc_subset_Icc hx hy)).trans (hW 1)
  have hopen : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      F '' (α 1 '' uIoo x y) ⊆ β 1 '' uIoo (π₁ x) (π₁ y) := fun hx hy =>
    (image_piece_uIcc hπ₁.1 hπ₁.2.1 (hF 1) hx hy).2
  have fam₁ : IsPieceFamily F W (J₁ ∪ α 0 '' Icc 0 1) (T '' J₁ ∪ β 0 '' Icc 0 1) Finset.univ
      (fun b : Bool => bif b then α 1 '' uIcc 0 t else α 1 '' uIcc 1 t')
      (fun b => bif b then α 1 0 else α 1 1) (fun b => bif b then α 0 s else α 0 s') := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _) -
      exacts [hH₁.isArc.1, hH₀.isArc.1]
    · rintro (_ | _) -
      exacts [hpiece (by simp) (Ioo_subset_Icc_self htm'),
        hpiece (by simp) (Ioo_subset_Icc_self htm)]
    · rintro (_ | _) -
      exacts [⟨Or.inl hH₁.rim, Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hs'))⟩,
        ⟨Or.inl hH₀.rim, Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hs))⟩]
    · rintro (_ | _) -
      exacts [hH₁.isArc.2.subset.trans hH₁.subset_inside,
        hH₀.isArc.2.subset.trans hH₀.subset_inside]
    · rintro (_ | _) -
      · show F '' (α 1 '' uIcc 1 t' \ {α 1 1, α 0 s'}) ⊆ _
        rw [hH₁.isArc.2]
        refine (hopen (by simp) (Ioo_subset_Icc_self htm')).trans ?_
        rw [hπ₁.2.2.2, hτe.2]
        exact hK₁.subset_inside
      · show F '' (α 1 '' uIcc 0 t \ {α 1 0, α 0 s}) ⊆ _
        rw [hH₀.isArc.2]
        refine (hopen (by simp) (Ioo_subset_Icc_self htm)).trans ?_
        rw [hπ₁.2.2.1, hτe.1]
        exact hK₀.subset_inside
    · rintro (_ | _) - (_ | _) - hne <;> first | exact absurd rfl hne | skip
      exacts [h.disjoint_bigon hP ht, (h.disjoint_bigon hP ht).symm]
  have hmarc := isArc_image_uIcc (h.continuousOn 1) (hinj 1) (Ioo_subset_Icc_self htm)
    (Ioo_subset_Icc_self htm') ht.ne
  have fam₂ : IsPieceFamily F W (J₂ ∪ α 0 '' Icc 0 1) (T '' J₂ ∪ β 0 '' Icc 0 1) Finset.univ
      (fun _ : Unit => α 1 '' uIcc t t') (fun _ => α 1 t) (fun _ => α 1 t') := by
    refine ⟨fun _ _ => hmarc.1,
      fun _ _ => hpiece (Ioo_subset_Icc_self htm) (Ioo_subset_Icc_self htm'),
      fun _ _ => ⟨Or.inr (hcontact hs hst.symm), Or.inr (hcontact hs' hst'.symm)⟩,
      fun _ _ => ?_, fun _ _ => ?_, fun i _ j _ hne => absurd (Subsingleton.elim i j) hne⟩
    · rw [hmarc.2, uIoo_of_lt ht]
      exact hmid
    · rw [hmarc.2]
      refine (hopen (Ioo_subset_Icc_self htm) (Ioo_subset_Icc_self htm')).trans ?_
      rw [hτe.1, hτe.2, uIoo_of_lt hτ]
      exact hmid'
  -- the two cells
  obtain ⟨H₁, h₁c, h₁i, h₁m, h₁J, h₁K⟩ := fam₁.exists_homeomorph_cell hc.isJordanCurve_left
    hc'.isJordanCurve_left hFc hFi (hJW _ hc.left_subset)
    (by rw [image_union, hA, hJi _ hc.left_subset])
  obtain ⟨H₂, h₂c, h₂i, h₂m, h₂J, h₂K⟩ := fam₂.exists_homeomorph_cell hc.isJordanCurve_right
    hc'.isJordanCurve_right hFc hFi (hJW _ hc.right_subset)
    (by rw [image_union, hA, hJi _ hc.right_subset])
  obtain ⟨H, hHc, hHi, hHm, he₁, he₂⟩ := exists_glue_cells hc hc' hA h₁c h₁i h₁m
    (h₁J.mono subset_union_right) h₂c h₂i h₂m (h₂J.mono subset_union_right)
  refine ⟨π, F, H, hπ, hFs, hF, hHc, hHi, hHm, ?_⟩
  rintro z (hz | hz)
  · rw [← hc.union_eq] at hz
    rcases hz with hz | hz
    · exact (he₁ (Or.inr (Or.inl hz))).trans (h₁J (Or.inl hz))
    · exact (he₂ (Or.inr (Or.inl hz))).trans (h₂J (Or.inl hz))
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
  fin_cases i
  · exact (he₁ (Or.inr (Or.inr (mem_image_of_mem _ hu)))).trans
      (h₁J (Or.inr (mem_image_of_mem _ hu)))
  rcases le_or_gt u t with hle | hgt
  · have hm : α 1 u ∈ α 1 '' uIcc 0 t :=
      mem_image_of_mem _ (by rw [uIcc_of_le htm.1.le]; exact ⟨hu.1, hle⟩)
    exact (he₁ (fam₁.subset_cell (i := true) (Finset.mem_univ _) hm)).trans
      (h₁K true (Finset.mem_univ _) hm)
  rcases le_or_gt u t' with hle | hgt'
  · have hm : α 1 u ∈ α 1 '' uIcc t t' :=
      mem_image_of_mem _ (by rw [uIcc_of_le ht.le]; exact ⟨hgt.le, hle⟩)
    exact (he₂ (fam₂.subset_cell (i := ()) (Finset.mem_univ _) hm)).trans
      (h₂K () (Finset.mem_univ _) hm)
  · have hm : α 1 u ∈ α 1 '' uIcc 1 t' :=
      mem_image_of_mem _ (by rw [uIcc_of_ge htm'.2.le]; exact ⟨hgt'.le, hu.2⟩)
    exact (he₁ (fam₁.subset_cell (i := false) (Finset.mem_univ _) hm)).trans
      (h₁K false (Finset.mem_univ _) hm)

/-- **Two arcs that cross twice** are carried onto any others that do so with corresponding
ends. -/
theorem exists_homeomorph_bigon {c : ℝ × ℝ} {r r' : ℝ} {γ γ' : Fin 2 → ℝ → ℝ × ℝ}
    {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {s₁ s₂ t₁ t₂ s₁' s₂' t₁' t₂' : ℝ} (hs : s₁ < s₂) (hs' : s₁' < s₂')
    (hγ : IsArcs c r γ {((0, s₁), 1, t₁), ((0, s₂), 1, t₂)})
    (hγ' : IsArcs c r' γ' {((0, s₁'), 1, t₁'), ((0, s₂'), 1, t₂')})
    (hdisc : T '' roundDisc c r = roundDisc c r')
    (hends : ∀ i, T (γ i 0) = γ' i 0 ∧ T (γ i 1) = γ' i 1) :
    ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, r' ≤ ‖planeVector c x‖ → k x = x) ∧
      CarriesArcs (k ∘ T) γ γ' := by
  set u₁ := unitChart c hγ.pos
  set u₂ := unitChart c hγ'.pos
  set T' := u₁.symm.trans (T.trans u₂)
  have hT' : T' '' closedBall 0 1 = closedBall 0 1 := by
    have e : ⇑T' = u₂ ∘ T ∘ u₁.symm := rfl
    rw [e, image_comp, image_comp]
    conv_lhs => rw [← image_unitChart c hγ.pos, ← image_comp _ u₁, Homeomorph.symm_comp_self,
      image_id, hdisc, image_unitChart]
  -- the two crossings in their order along the second arc
  have sorted : ∀ {ρ : ℝ} {δ : Fin 2 → ℝ → ℝ × ℝ} {a b x y : ℝ}, a < b →
      IsArcs c ρ δ {((0, a), 1, x), ((0, b), 1, y)} →
      ∃ a' x' b' y' : ℝ, ({((0, a), 1, x), ((0, b), 1, y)} : Set ((Fin 2 × ℝ) × Fin 2 × ℝ)) =
        {((0, a'), 1, x'), ((0, b'), 1, y')} ∧ x' < y' := by
    intro ρ δ a b x y hab hδ
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact ⟨a, x, b, y, rfl, hlt⟩
    · obtain ⟨ha, -, -, h₁⟩ := hδ.mem ((0, a), 1, x) (Or.inl rfl)
      obtain ⟨hb, -, -, h₂⟩ := hδ.mem ((0, b), 1, y) (Or.inr rfl)
      refine absurd (hδ.unitArcs.injOn_bigon rfl 0 (Ioo_subset_Icc_self ha)
        (Ioo_subset_Icc_self hb) ?_) hab.ne
      show unitChart c hδ.pos (δ 0 a) = unitChart c hδ.pos (δ 0 b)
      exact congrArg _ (h₁.trans ((congrArg (δ 1) heq).trans h₂.symm))
    · exact ⟨b, y, a, x, pair_comm _ _, hgt⟩
  obtain ⟨a, x, b, y, hP, hxy⟩ := sorted hs hγ
  obtain ⟨a', x', b', y', hQ, hxy'⟩ := sorted hs' hγ'
  obtain ⟨π, F, H, hπ, hFs, hF, hHc, hHi, hHm, hHF⟩ := exists_cellMap_bigon hγ.unitArcs hP
    hγ'.unitArcs hQ hxy hxy' hT'
    (fun i => by simp [T', u₁, u₂, Homeomorph.trans_apply, (hends i).1, (hends i).2])
  exact exists_carries hγ hdisc hπ hFs hF hHc hHi hHm hHF

end FloerLinks.MovePlacement

end
