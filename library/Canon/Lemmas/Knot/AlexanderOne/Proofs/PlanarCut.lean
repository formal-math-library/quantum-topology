/-
A surface of genus `g` cut along `g` circles with connected complement is planar.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.DiscTheoremBoundary
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TubeGluingGenus
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.Surface.Capping

/-!
# Cutting a surface to a planar domain

Let a surface of type `(g, 1, 0)` carry `g` disjoint open annuli whose middle circles do not
separate it together.  Without the open bands `-1 < t < 1` it has type `(0, 2 g + 1, 0)`: what is
left has a type by `BordismPresentation.Markings.exists_isOfType_of_collars`, and it gives the
closed surface back when the two sides of every band are glued, so
`Surface.IsCircleGluing.genus_eq_zero_of_tubes` applies.

## Main results

* `Surface.isOfType_compl_bands_standard`
* `Surface.IsOfType.isOfType_compl_bands`
-/

open Set Metric Topology Function

noncomputable section

namespace Surface

/-- The odd map of the line that closes the gap `-1 < t < 1` and is the identity for
`2 ≤ |t|`. -/
def closeGap (t : ℝ) : ℝ := t - max (-1) (min 1 t) * max 0 (2 - |t|)

/-- Closing the gap is continuous. -/
theorem continuous_closeGap : Continuous closeGap := by
  unfold closeGap
  fun_prop

/-- Closing the gap does not move the points with `2 ≤ |t|`. -/
theorem closeGap_of_two_le {t : ℝ} (h : 2 ≤ |t|) : closeGap t = t := by
  simp [closeGap, max_eq_left (sub_nonpos.2 h : 2 - |t| ≤ 0)]

/-- Closing the gap is odd. -/
theorem closeGap_neg (t : ℝ) : closeGap (-t) = -closeGap t := by
  have h : max (-1 : ℝ) (min 1 (-t)) = -max (-1) (min 1 t) := by
    rcases le_total t (-1) with h1 | h1
    · rw [min_eq_left (le_neg.2 h1), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        min_eq_right (h1.trans (by norm_num)), max_eq_left h1, neg_neg]
    rcases le_total t 1 with h2 | h2
    · rw [min_eq_right (neg_le.2 h1), max_eq_right (neg_le_neg h2), min_eq_right h2, max_eq_right
        h1]
    · rw [min_eq_right (by linarith), max_eq_left (neg_le_neg h2), min_eq_left h2,
        max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [closeGap, abs_neg, h]
  ring

/-- The values on the right of the gap. -/
theorem closeGap_of_one_le {t : ℝ} (h : 1 ≤ t) : closeGap t = min (2 * t - 2) t := by
  rw [closeGap, min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), one_mul,
    abs_of_nonneg (zero_le_one.trans h)]
  rcases le_total t 2 with h' | h'
  · rw [max_eq_right (sub_nonneg.2 h'), min_eq_left
      (sub_le_iff_le_add.2 ((two_mul _).trans_le (add_le_add le_rfl h')))]
    ring
  · rw [max_eq_left (sub_nonpos.2 h'), min_eq_right
      (le_sub_iff_add_le.2 ((add_le_add le_rfl h').trans_eq (two_mul _).symm)), sub_zero]

/-- Every number is the value at a point off the gap. -/
theorem exists_closeGap_eq (s : ℝ) : ∃ t, 1 ≤ |t| ∧ closeGap t = s := by
  have key : ∀ s : ℝ, 0 ≤ s → ∃ t, 1 ≤ t ∧ closeGap t = s := fun s hs => by
    rcases le_total s 2 with h | h
    · exact ⟨s / 2 + 1, by linarith, by
        rw [closeGap_of_one_le (le_add_of_nonneg_left (div_nonneg hs zero_le_two)), min_eq_left
            (by linarith)]; ring⟩
    · exact ⟨s, one_le_two.trans h, by
        rw [closeGap_of_one_le (one_le_two.trans h), min_eq_right
            (le_sub_iff_add_le.2 ((add_le_add le_rfl h).trans_eq (two_mul _).symm))]⟩
  rcases le_total 0 s with h | h
  · obtain ⟨t, ht, he⟩ := key s h
    exact ⟨t, ht.trans (le_abs_self t), he⟩
  · obtain ⟨t, ht, he⟩ := key (-s) (neg_nonneg.2 h)
    exact ⟨-t, by rw [abs_neg]; exact ht.trans (le_abs_self t), by rw [closeGap_neg, he, neg_neg]⟩

/-- Off the gap only its two ends are brought together. -/
theorem closeGap_eq_iff {t u : ℝ} (ht : 1 ≤ |t|) (hu : 1 ≤ |u|) :
    closeGap t = closeGap u ↔ t = u ∨ (|t| = 1 ∧ u = -t) := by
  have hpos : ∀ t : ℝ, 1 ≤ t → (0 ≤ closeGap t ∧ (closeGap t = 0 → t = 1)) := fun t h => by
    rw [closeGap_of_one_le h]
    refine ⟨le_min (by linarith) (by linarith), fun h0 => ?_⟩
    rcases le_total t 2 with h' | h'
    · rw [min_eq_left (by linarith)] at h0
      linarith
    · rw [min_eq_right (by linarith)] at h0
      linarith
  have hinj : ∀ t u : ℝ, 1 ≤ t → 1 ≤ u → closeGap t = closeGap u → t = u := fun t u h1 h2 h => by
    rw [closeGap_of_one_le h1, closeGap_of_one_le h2] at h
    rcases le_total t 2 with a | a <;> rcases le_total u 2 with b | b
    · rw [min_eq_left (by linarith), min_eq_left (by linarith)] at h; linarith
    · rw [min_eq_left (by linarith), min_eq_right (by linarith)] at h; linarith
    · rw [min_eq_right (by linarith), min_eq_left (by linarith)] at h; linarith
    · rw [min_eq_right (by linarith), min_eq_right (by linarith)] at h; linarith
  constructor
  · intro h
    rcases le_abs.1 ht with h1 | h1 <;> rcases le_abs.1 hu with h2 | h2
    · exact Or.inl (hinj t u h1 h2 h)
    · right
      have e1 := hpos t h1
      have e2 := hpos (-u) h2
      rw [closeGap_neg, ← h] at e2
      have ht0 : closeGap t = 0 := le_antisymm (by linarith [e2.1]) e1.1
      have t1 := e1.2 ht0
      have u1 := e2.2 (by rw [ht0, neg_zero])
      exact ⟨by rw [t1, abs_one], by linarith⟩
    · right
      have e1 := hpos (-t) h1
      have e2 := hpos u h2
      rw [closeGap_neg, h] at e1
      have hu0 : closeGap u = 0 := le_antisymm (by linarith [e1.1]) e2.1
      have u1 := e2.2 hu0
      have t1 := e1.2 (by rw [hu0, neg_zero])
      exact ⟨by rw [show t = -1 by linarith, abs_neg, abs_one], by linarith⟩
    · exact Or.inl (neg_inj.1 (hinj (-t) (-u) h1 h2 (by rw [closeGap_neg, closeGap_neg, h])))
  · rintro (rfl | ⟨h, rfl⟩)
    · rfl
    · have h1 : closeGap 1 = 0 := by
        rw [closeGap_of_one_le le_rfl]
        norm_num
      rcases (abs_eq zero_le_one).1 h with rfl | rfl
      · rw [closeGap_neg, h1, neg_zero]
      · rw [neg_neg, closeGap_neg, h1, neg_zero]

variable {g : ℕ}

/-- The open bands of a family of annuli. -/
def bands {Y : Type*} {ι : Type*} (A : ι → Circle × ℝ → Y) : Set Y :=
  ⋃ i, A i '' (univ ×ˢ Ioo (-1 : ℝ) 1)

/-- **Cutting the closed surface to a planar domain.**  The standard surface of genus `g` without
`g` disjoint open bands whose middle circles do not separate it has type `(0, 2 g, 0)`. -/
theorem isOfType_compl_bands_standard {A : Fin g → Circle × ℝ → standard g}
    (hA : ∀ i, IsOpenEmbedding (A i))
    (hd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
    (hc : IsConnected (⋃ i, A i '' (univ ×ˢ {(0 : ℝ)}))ᶜ) :
    IsOfType ↥(bands A)ᶜ 0 (2 * g) 0 := by
  classical
  have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  -- the two sides of the bands
  let σ : Bool → ℝ := fun b => bif b then 1 else -1
  have hσ : ∀ b, σ b * σ b = 1 ∧ |σ b| = 1 ∧ σ (!b) = -σ b := fun b => by
    cases b <;> simp [σ]
  have huniq : ∀ {i j : Fin g} {p q : Circle × ℝ}, A i p = A j q → i = j ∧ p = q := by
    intro i j p q h
    obtain rfl : i = j := by_contra fun hne =>
      disjoint_left.1 (hd hne) (mem_range_self p) ⟨q, h.symm⟩
    exact ⟨rfl, (hA i).injective h⟩
  have hband : ∀ {i : Fin g} {p : Circle × ℝ}, A i p ∈ bands A ↔ |p.2| < 1 := by
    intro i p
    rw [abs_lt]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, ⟨mem_univ _, h⟩, rfl⟩⟩
    obtain ⟨j, q, ⟨-, hq⟩, hqe⟩ := mem_iUnion.1 h
    obtain ⟨-, rfl⟩ := huniq hqe
    exact hq
  have hcomp : ∀ K : Set ℝ, IsCompact K → IsClosed (⋃ i, A i '' (univ ×ˢ K)) := fun K hK =>
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod hK).image (hA i).continuous).isClosed
  set Q : Set (standard g) := (bands A)ᶜ with hQdef
  have hQc : IsCompact Q :=
    ((isOpen_iUnion fun i => (hA i).isOpenMap _
      (isOpen_univ.prod isOpen_Ioo)).isClosed_compl).isCompact
  -- the map that closes the bands
  let q₀ : standard g → standard g := fun y =>
    if h : ∃ a : Fin g × (Circle × ℝ), A a.1 a.2 = y then
      A h.choose.1 (h.choose.2.1, closeGap h.choose.2.2) else y
  have hq₀A : ∀ i p, q₀ (A i p) = A i (p.1, closeGap p.2) := by
    intro i p
    have h : ∃ a : Fin g × (Circle × ℝ), A a.1 a.2 = A i p := ⟨(i, p), rfl⟩
    simp only [q₀, dif_pos h]
    obtain ⟨h1, h2⟩ := huniq h.choose_spec
    rw [h1, h2]
  have hq₀id : ∀ y, y ∉ ⋃ i, A i '' (univ ×ˢ Icc (-2 : ℝ) 2) → q₀ y = y := by
    intro y hy
    by_cases h : ∃ a : Fin g × (Circle × ℝ), A a.1 a.2 = y
    · obtain ⟨⟨i, p⟩, rfl⟩ := h
      rw [hq₀A, closeGap_of_two_le]
      refine le_of_lt (not_le.1 fun h => hy ?_)
      exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩
    · exact dif_neg h
  have hq₀c : Continuous q₀ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ ⋃ i, A i '' (univ ×ˢ Icc (-2 : ℝ) 2)
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hy
      refine (hA i).continuousAt_iff.1 ?_
      rw [show q₀ ∘ A i = fun p => A i (p.1, closeGap p.2) from funext (hq₀A i)]
      exact ((hA i).continuous.comp
        (continuous_fst.prodMk (continuous_closeGap.comp continuous_snd))).continuousAt
    · refine continuousAt_id.congr ?_
      filter_upwards [(hcomp _ isCompact_Icc).isOpen_compl.mem_nhds hy] with z hz
      exact (hq₀id z hz).symm
  let q : Q → standard g := fun y => q₀ y
  have hqc : Continuous q := hq₀c.comp continuous_subtype_val
  have hQA : ∀ {i : Fin g} {p : Circle × ℝ}, A i p ∈ Q ↔ 1 ≤ |p.2| := fun {i p} => by
    simp [hQdef, hband]
  let γ : Fin g → Bool → Circle → Q := fun i s z => ⟨A i (z, σ s), hQA.2 (hσ s).2.1.ge⟩
  have hqγ : ∀ i s z, q (γ i s z) = A i (z, 0) := fun i s z => by
    refine (hq₀A i _).trans ?_
    have h1 : closeGap 1 = 0 := by rw [closeGap_of_one_le le_rfl]; norm_num
    cases s
    · simp [σ, closeGap_neg, h1]
    · simp [σ, h1]
  have hfib : ∀ x y : Q, q x = q y ↔ x = y ∨ ∃ i s z, x = γ i s z ∧ y = γ i (!s) z := by
    intro x y
    refine ⟨fun h => ?_, ?_⟩
    · by_cases hx : ∃ a : Fin g × (Circle × ℝ), A a.1 a.2 = x <;>
        by_cases hy : ∃ a : Fin g × (Circle × ℝ), A a.1 a.2 = y
      · obtain ⟨⟨i, ⟨z, t⟩⟩, hx⟩ := hx
        obtain ⟨⟨j, ⟨w, u⟩⟩, hy⟩ := hy
        have h' : A i (z, closeGap t) = A j (w, closeGap u) := by
          rw [← hq₀A i (z, t), ← hq₀A j (w, u)]
          exact (congrArg q₀ hx).trans (h.trans (congrArg q₀ hy.symm))
        obtain ⟨rfl, h''⟩ := huniq h'
        obtain ⟨rfl, htu⟩ := Prod.ext_iff.1 h''
        have ht : 1 ≤ |t| := (hQA (i := i) (p := (z, t))).1 (hx.symm ▸ x.2)
        have hu : 1 ≤ |u| := (hQA (i := i) (p := (z, u))).1 (hy.symm ▸ y.2)
        rcases (closeGap_eq_iff ht hu).1 htu with rfl | ⟨h1, rfl⟩
        · exact Or.inl (Subtype.ext (hx.symm.trans hy))
        · refine Or.inr ?_
          rcases (abs_eq zero_le_one).1 h1 with rfl | rfl
          · exact ⟨i, true, z, Subtype.ext hx.symm, Subtype.ext hy.symm⟩
          · exact ⟨i, false, z, Subtype.ext hx.symm,
              Subtype.ext (hy.symm.trans (by simp [γ, σ]))⟩
      · exfalso
        obtain ⟨⟨i, p⟩, hx⟩ := hx
        refine hy ⟨(i, (p.1, closeGap p.2)), ?_⟩
        rw [← hq₀A]
        exact (congrArg q₀ hx).trans (h.trans (dif_neg hy))
      · exfalso
        obtain ⟨⟨i, p⟩, hy⟩ := hy
        refine hx ⟨(i, (p.1, closeGap p.2)), ?_⟩
        rw [← hq₀A]
        exact (congrArg q₀ hy).trans (h.symm.trans (dif_neg hx))
      · exact Or.inl (Subtype.ext ((dif_neg hx).symm.trans (h.trans (dif_neg hy))))
    · rintro (rfl | ⟨i, s, z, rfl, rfl⟩)
      · rfl
      · rw [hqγ, hqγ]
  have hqs : Surjective q := by
    intro y
    by_cases h : ∃ a : Fin g × (Circle × ℝ), A a.1 a.2 = y
    · obtain ⟨⟨i, ⟨z, s⟩⟩, rfl⟩ := h
      obtain ⟨t, ht, hts⟩ := exists_closeGap_eq s
      exact ⟨⟨A i (z, t), hQA.2 ht⟩, (hq₀A i (z, t)).trans (by rw [hts])⟩
    · refine ⟨⟨y, fun hb => h ?_⟩, dif_neg h⟩
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hb
      exact ⟨(i, p), hp⟩
  -- connectedness
  have hQconn : IsConnected Q := by
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
    let C : Set (standard g) := (⋃ i, A i '' (univ ×ˢ {(0 : ℝ)}))ᶜ
    let E : Set Q := q ⁻¹' C
    have hbij : Bijective (C.restrictPreimage q) := by
      refine ⟨fun a b hab => Subtype.ext ?_, fun y => ?_⟩
      · rcases (hfib a.1 b.1).1 (congrArg Subtype.val hab) with h | ⟨i, s, z, ha, -⟩
        · exact h
        · exact (a.2 (mem_iUnion.2 ⟨i, (z, 0), ⟨mem_univ _, rfl⟩,
            ((congrArg q ha).trans (hqγ i s z)).symm⟩)).elim
      · obtain ⟨x, hx⟩ := hqs y
        exact ⟨⟨x, by show q x ∈ C; rw [hx]; exact y.2⟩, Subtype.ext hx⟩
    let e : E ≃ₜ C := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
      (hqc.restrictPreimage) ((hqc.isClosedMap).restrictPreimage C)
    have hEc : IsConnected E := by
      have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hc
      have : ConnectedSpace E := e.symm.surjective.connectedSpace e.symm.continuous
      exact isConnected_iff_connectedSpace.2 this
    have hdense : closure E = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : q x ∈ C
      · exact subset_closure hx
      obtain ⟨i, ⟨z, t⟩, ⟨-, rfl : t = 0⟩, hxe⟩ := mem_iUnion.1 (not_not.1 hx)
      obtain ⟨x', hx'⟩ : ∃ s, x = γ i s z := by
        rcases (hfib x (γ i true z)).1 (hxe.symm.trans (hqγ i true z).symm) with
          h | ⟨j, s, w, h1, h2⟩
        · exact ⟨true, h⟩
        · obtain ⟨rfl, hp⟩ := huniq (congrArg (fun y : Q => (y : standard g)) h2)
          obtain rfl : z = w := congrArg Prod.fst hp
          exact ⟨s, h1⟩
      subst hx'
      let c : Ici (0 : ℝ) → Q := fun u => ⟨A i (z, σ x' * (1 + u)), hQA.2 (by
        rw [abs_mul, (hσ x').2.1, one_mul]
        exact le_trans (le_add_of_nonneg_right u.2.out) (le_abs_self _))⟩
      have hcc : Continuous c := ((hA i).continuous.comp (by fun_prop)).subtype_mk _
      have h0 : c ⟨0, mem_Ici.2 le_rfl⟩ = γ i x' z := Subtype.ext (by simp [c, γ])
      rw [← h0]
      refine map_mem_closure hcc (s := {u : Ici (0 : ℝ) | 0 < (u : ℝ)}) ?_ fun u hu => ?_
      · rw [closure_subtype]
        have hsub : Ioi (0 : ℝ) ⊆ Subtype.val '' {u : Ici (0 : ℝ) | 0 < (u : ℝ)} :=
          fun v hv => ⟨⟨v, le_of_lt (mem_Ioi.1 hv)⟩, hv, rfl⟩
        refine closure_mono hsub ?_
        rw [closure_Ioi]
        exact mem_Ici.2 le_rfl
      · have hu0 : 0 < (u : ℝ) := hu
        by_contra hm
        change q (c u) ∉ C at hm
        obtain ⟨j, ⟨w, v⟩, ⟨-, rfl : v = 0⟩, hj⟩ := mem_iUnion.1 (not_not.1 hm)
        have h' := hj.trans (hq₀A i (z, σ x' * (1 + u)))
        obtain ⟨-, hp⟩ := huniq h'
        have hp' : (0 : ℝ) = closeGap (σ x' * (1 + u)) := (Prod.ext_iff.1 hp).2
        have h1 : closeGap (σ x') = 0 := by
          have h1 : closeGap 1 = 0 := by rw [closeGap_of_one_le le_rfl]; norm_num
          cases x' <;> simp [σ, closeGap_neg, h1]
        have hb : 1 ≤ |σ x' * (1 + (u : ℝ))| := by
          rw [abs_mul, (hσ x').2.1, one_mul]
          exact le_trans (le_add_of_nonneg_right hu0.le) (le_abs_self _)
        rcases (closeGap_eq_iff hb (hσ x').2.1.ge).1 (hp'.symm.trans h1.symm) with h | ⟨h, -⟩
        · rcases Bool.eq_false_or_eq_true x' with rfl | rfl <;> simp [σ] at h <;> linarith
        · rw [abs_mul, (hσ x').2.1, one_mul, abs_of_pos (add_pos zero_lt_one hu0)] at h
          linarith
    have hu : IsConnected (univ : Set Q) := hdense ▸ hEc.closure
    simpa using hu.image Subtype.val continuous_subtype_val.continuousOn
  -- the type
  let ψ : ℝ → ℝ := fun t => t / (2 * (1 + |t|))
  have hψc : Continuous ψ :=
    continuous_id.div (by fun_prop) fun t => by positivity
  have hψ : ∀ t, |ψ t| < 1 / 2 ∧ (0 ≤ ψ t ↔ 0 ≤ t) := fun t => by
    have hpos : (0 : ℝ) < 2 * (1 + |t|) := by positivity
    refine ⟨?_, ?_⟩
    · rw [abs_div, abs_of_pos hpos, div_lt_div_iff₀ hpos two_pos]
      linarith
    · rw [le_div_iff₀ hpos, zero_mul]
  have hψm : StrictMono ψ := by
    intro a b hab
    have ha : (0 : ℝ) < 2 * (1 + |a|) := by positivity
    have hb : (0 : ℝ) < 2 * (1 + |b|) := by positivity
    simp only [ψ]
    rw [div_lt_div_iff₀ ha hb]
    rcases le_total 0 a with h | h <;> rcases le_total 0 b with h' | h'
    · rw [abs_of_nonneg h, abs_of_nonneg h']; nlinarith
    · linarith
    · rw [abs_of_nonpos h, abs_of_nonneg h']; nlinarith
    · rw [abs_of_nonpos h, abs_of_nonpos h']; nlinarith
  have hψr : OrdConnected (range ψ) := (isPreconnected_range hψc).ordConnected
  have hψe : IsOpenEmbedding ψ := by
    refine ⟨hψm.isEmbedding_of_ordConnected hψr, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨t, rfl⟩
    exact Filter.mem_of_superset (Icc_mem_nhds (hψm (sub_one_lt t)) (hψm (lt_add_one t)))
      (hψr.out (mem_range_self _) (mem_range_self _))
  let κ : Fin g × Bool → Circle × ℝ → standard g := fun k p =>
    A k.1 (p.1, σ k.2 * (1 + ψ p.2))
  have hκ : ∀ k, IsOpenEmbedding (κ k) := fun k => by
    show IsOpenEmbedding (A k.1 ∘ Prod.map id fun t => σ k.2 * (1 + ψ t))
    refine (hA k.1).comp (IsOpenEmbedding.id.prodMap ?_)
    have h1 : σ k.2 ≠ 0 := fun h => by simpa [h] using (hσ k.2).1
    exact ((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulLeft₀ (σ k.2) h1)).isOpenEmbedding.comp
      hψe
  have hκpos : ∀ t, 0 < 1 + ψ t := fun t => sub_lt_iff_lt_add'.1
      (lt_of_le_of_lt (by norm_num) (abs_lt.1 (hψ t).1).1)
  have hκd : Pairwise fun k l => Disjoint (range (κ k)) (range (κ l)) := by
    intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    obtain ⟨h1, h2⟩ := huniq hp'
    refine hkl (Prod.ext h1.symm ?_)
    have h3 : σ l.2 * (1 + ψ p'.2) = σ k.2 * (1 + ψ p.2) := (Prod.ext_iff.1 h2).2
    rcases hk : k.2 <;> rcases hl : l.2 <;> simp [hk, hl, σ] at h3 ⊢ <;>
      linarith [hκpos p.2, hκpos p'.2]
  have hκmem : ∀ k p, κ k p ∈ Q ↔ 0 ≤ p.2 := fun k p => by
    rw [hQA, abs_mul, (hσ k.2).2.1, one_mul, abs_of_pos (hκpos _), le_add_iff_nonneg_right,
      (hψ p.2).2]
  have hrim : ∀ k z, κ k (z, 0) = γ k.1 k.2 z := fun k z => by simp [κ, γ, ψ]
  have hor : ∀ y ∈ Q, y ∈ interior Q ∨ ∃ k z, κ k (z, 0) = y := by
    intro y hy
    by_cases h : y ∈ ⋃ i, A i '' (univ ×ˢ Icc (-1 : ℝ) 1)
    · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
      have h1 : |t| = 1 := le_antisymm (abs_le.2 ht) (hQA.1 hy)
      rcases (abs_eq zero_le_one).1 h1 with rfl | rfl
      · exact Or.inr ⟨(i, true), z, (hrim _ _).trans rfl⟩
      · exact Or.inr ⟨(i, false), z, (hrim _ _).trans rfl⟩
    · refine Or.inl (interior_maximal (fun x hx => ?_) (hcomp _ isCompact_Icc).isOpen_compl h)
      exact fun hb => hx (iUnion_mono (fun i => image_mono
        (prod_mono Subset.rfl Ioo_subset_Icc_self)) hb)
  have hY : Canon.HasPlaneCharts (standard g) := fun y => by
    obtain ⟨c, hc⟩ := hM y
    refine ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph, ?_⟩
    simpa using hc
  have hYo : Canon.IsOrientableManifold 2 (standard g) :=
    Canon.isOrientableManifold_of_manifoldOrientation (standardOrientation g).toOther
  obtain ⟨h, n, hhn, hnp⟩ := BordismPresentation.Markings.exists_isOfType_of_collars hY hYo hκ hκd
    hQc hQconn hκmem hor
  -- the number of circles
  have hn : n = 2 * g := by
    obtain ⟨D, P, hD, hDd, hDP, -, ⟨e⟩⟩ := id hhn
    have h1 := card_connectedComponents_not_isPlanarAt_of_homeomorph D (P : Set (standard h))
      (StandardModel.exists_chart h) (fun j => (hD j).continuous) (fun j => (hD j).injective)
      hDd P.finite_toSet hDP e
    let U : Set (standard g) := ⋃ k : Fin g × Bool, range fun z => κ k (z, 0)
    let eU : {x : Q // ¬ IsPlanarAt x} ≃ₜ U :=
      { toFun := fun b => ⟨b.1.1, by
          obtain ⟨k, z, hz⟩ := (hnp b.1).1 b.2
          exact mem_iUnion.2 ⟨k, z, hz⟩⟩
        invFun := fun c => ⟨⟨c.1, by
          obtain ⟨k, z, hz⟩ := mem_iUnion.1 c.2
          exact hz ▸ (hκmem k (z, 0)).2 le_rfl⟩, (hnp _).2 (by
          obtain ⟨k, z, hz⟩ := mem_iUnion.1 c.2
          exact ⟨k, z, hz⟩)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hcc : ∀ k : Fin g × Bool, Continuous fun z => κ k (z, 0) := fun k =>
      (hκ k).continuous.comp (by fun_prop)
    rw [FinitePieces.card_connectedComponents_congr eU,
      FinitePieces.card_connectedComponents (fun k => isConnected_range (hcc k))
        (fun k => (isCompact_range (hcc k)).isClosed)
        (fun k l hkl => (hκd hkl).mono (range_subset_iff.2 fun z => mem_range_self _)
          (range_subset_iff.2 fun z => mem_range_self _)),
      Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      mul_comm] at h1
    exact h1.symm
  subst hn
  -- the genus
  have hG : IsCircleGluing (fun i : Fin 0 => i.elim0) γ (fun i : Fin 0 => i.elim0) q :=
    { continuous_circle := by
        rintro (i | ⟨i, s⟩ | i)
        · exact i.elim0
        · exact ((hA i).continuous.comp (by fun_prop)).subtype_mk _
        · exact i.elim0
      injective_circle := by
        rintro (i | ⟨i, s⟩ | i)
        · exact i.elim0
        · exact fun z w h => (Prod.ext_iff.1 (huniq (Subtype.ext_iff.1 h)).2).1
        · exact i.elim0
      not_isPlanarAt := by
        rintro (i | ⟨i, s⟩ | i) z
        · exact i.elim0
        · exact (hnp _).2 ⟨(i, s), z, hrim _ _⟩
        · exact i.elim0
      pairwise_disjoint := by
        rintro (i | ⟨i, s⟩ | i) (j | ⟨j, s'⟩ | j) hne
        case inr.inl.inr.inl =>
          refine disjoint_left.2 ?_
          rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
          obtain ⟨rfl, hp⟩ := huniq (Subtype.ext_iff.1 hw)
          refine hne ?_
          have h2 : σ s' = σ s := (Prod.ext_iff.1 hp).2
          cases s <;> cases s' <;> simp [σ] at h2 ⊢ <;> norm_num at h2
        all_goals first | exact i.elim0 | exact j.elim0
      continuous := hqc
      eq_iff := fun x y => by simp [hfib, Fin.exists_iff] }
  have h0 : h = 0 :=
    hG.genus_eq_zero_of_tubes (by simpa using hhn) hqs
  exact h0 ▸ hhn

/-- The cylinder is planar everywhere. -/
theorem isPlanarAt_circle_prod_real (y : Circle × ℝ) : IsPlanarAt y :=
  ⟨((chartAt (EuclideanSpace ℝ (Fin 1)) y.1).prod
      ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
        (PiLp.homeomorph 2 _).symm).toOpenPartialHomeomorph).trans
    (TopManifold.euclideanAppend 1 1).toOpenPartialHomeomorph, by simp⟩

/-- **Cutting to a planar domain.**  A surface of type `(g, 1, 0)` without `g` disjoint open bands
whose middle circles do not separate it has type `(0, 2 g + 1, 0)`. -/
theorem IsOfType.isOfType_compl_bands {S : Type*} [TopologicalSpace S] (hS : IsOfType S g 1 0)
    {A : Fin g → Circle × ℝ → S} (hA : ∀ i, IsOpenEmbedding (A i))
    (hd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
    (hc : IsConnected (⋃ i, A i '' (univ ×ˢ {(0 : ℝ)}))ᶜ) :
    IsOfType ↥(bands A)ᶜ 0 (2 * g + 1) 0 := by
  obtain ⟨D, P, hD, -, -, hP, ⟨e₀⟩⟩ := hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  let e := e₀.trans (Homeomorph.setCongr
    (show ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ =
      (D 0 '' ball 0 1)ᶜ by simp [iInter_const, Fin.eq_zero]))
  have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
  let ι : S → standard g := fun x => e x
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp e.isEmbedding
  let A' : Fin g → Circle × ℝ → standard g := fun i p => ι (A i p)
  have hA' : ∀ i, IsOpenEmbedding (A' i) := fun i =>
    isOpenEmbedding_subtype_val_comp (e.isOpenEmbedding.comp (hA i)) isPlanarAt_circle_prod_real hM
  have hoff : ∀ i p, A' i p ∉ D 0 '' closedBall 0 1 := by
    intro i p h
    obtain ⟨v, hv, hvp⟩ := h
    rw [mem_closedBall_zero_iff] at hv
    rcases hv.lt_or_eq with hlt | heq
    · exact (e (A i p)).2 ⟨v, mem_ball_zero_iff.2 hlt, hvp⟩
    · have hp : IsPlanarAt (e (A i p)) :=
        (isPlanarAt_circle_prod_real p).map (e.isOpenEmbedding.comp (hA i))
      have hmem := IsPlanarAt.mem_nhds_of_subtype (e (A i p)).2 (hM _) hp
      have hcl : A' i p ∈ closure (D 0 '' ball 0 1) := by
        rw [← hvp]
        refine image_closure_subset_closure_image (hD 0).continuous ⟨v, ?_, rfl⟩
        rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_closedBall_zero_iff]
        exact hv
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hcl _ hmem
      exact hz hz'
  have hd' : Pairwise fun i j => Disjoint (range (A' i)) (range (A' j)) := fun i j hij => by
    show Disjoint (range (ι ∘ A i)) (range (ι ∘ A j))
    rw [range_comp, range_comp]
    exact (hd hij).image hι.injective.injOn (subset_univ _) (subset_univ _)
  have himg : ∀ (K : Set ℝ) (x : S), ι x ∈ ⋃ i, A' i '' (univ ×ˢ K) ↔
      x ∈ ⋃ i, A i '' (univ ×ˢ K) := by
    intro K x
    simp only [mem_iUnion, mem_image, A', hι.injective.eq_iff]
  have hlift : ∀ y, y ∉ D 0 '' ball 0 1 → ∃ x, ι x = y := fun y hy =>
    ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hc' : IsConnected (⋃ i, A' i '' (univ ×ˢ {(0 : ℝ)}))ᶜ := by
    have hset : (⋃ i, A' i '' (univ ×ˢ {(0 : ℝ)}))ᶜ =
        ι '' (⋃ i, A i '' (univ ×ˢ {(0 : ℝ)}))ᶜ ∪ D 0 '' closedBall 0 1 := by
      ext y
      refine ⟨fun hy => ?_, ?_⟩
      · by_cases hb : y ∈ D 0 '' ball 0 1
        · exact Or.inr (image_mono ball_subset_closedBall hb)
        · obtain ⟨x, rfl⟩ := hlift y hb
          exact Or.inl ⟨x, fun h => hy ((himg _ x).2 h), rfl⟩
      · rintro (⟨x, hx, rfl⟩ | hy) h
        · exact hx ((himg _ x).1 h)
        · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
          exact hoff i p hy
    rw [hset]
    refine IsConnected.union ?_ (hc.image ι hι.continuous.continuousOn)
      ((Metric.isConnected_closedBall zero_le_one).image _ (hD 0).continuous.continuousOn)
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))).2
      (zero_le_one' ℝ)
    have hvb : D 0 v ∉ D 0 '' ball 0 1 := fun ⟨w, hw, hwv⟩ => by
      rw [(hD 0).injective hwv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hw
      exact lt_irrefl _ hw
    obtain ⟨x, hx⟩ := hlift _ hvb
    refine ⟨D 0 v, ⟨x, fun h => ?_, hx⟩, v, sphere_subset_closedBall hv, rfl⟩
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
    exact hoff i p ⟨v, sphere_subset_closedBall hv, hx.symm⟩
  have hQ := isOfType_compl_bands_standard hA' hd' hc'
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  obtain ⟨D', hD', hD'O, -, hD'b, -, -⟩ := exists_isOpenEmbedding_range_subset (hD 0)
    (O := (⋃ i, A' i '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ)
    (isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod isCompact_Icc).image (hA' i).continuous).isClosed).isOpen_compl
    (fun y hy h => by
      obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
      exact hoff i p hy)
  have hD'Q : ∀ v, D' v ∈ (bands A')ᶜ := fun v h => hD'O (mem_range_self v)
    (iUnion_mono (fun i => image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)) h)
  let d : EuclideanSpace ℝ (Fin 2) → ↥(bands A')ᶜ := fun v => ⟨D' v, hD'Q v⟩
  have hdo : IsOpenEmbedding d := by
    refine ⟨hD'.isEmbedding.codRestrict _ hD'Q, ?_⟩
    have : range d = Subtype.val ⁻¹' range D' := by
      ext y
      exact ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
    rw [this]
    exact hD'.isOpen_range.preimage continuous_subtype_val
  have hres := hQ.compl_image_ball hdo fun v => (isPlanarAt_euclideanSpace v).map hdo
  have hball : ∀ y : ↥(bands A')ᶜ, y ∈ d '' ball 0 1 ↔ (y : standard g) ∈ D 0 '' ball 0 1 := by
    intro y
    rw [← hD'b]
    exact ⟨fun ⟨v, hv, hvy⟩ => ⟨v, hv, congrArg Subtype.val hvy⟩,
      fun ⟨v, hv, hvy⟩ => ⟨v, hv, Subtype.ext hvy⟩⟩
  refine hres.of_homeomorph
    { toFun := fun y => ⟨e.symm ⟨y.1, fun h => y.2 ((hball _).2 h)⟩, fun h =>
        y.1.2 (by
          have h' := (himg _ _).2 h
          rwa [show ι (e.symm ⟨y.1, _⟩) = y.1 from congrArg Subtype.val (e.apply_symm_apply _)]
            at h')⟩
      invFun := fun x => ⟨⟨ι x, fun h => x.2 ((himg _ _).1 h)⟩, fun h => (e x).2 ((hball _).1 h)⟩
      left_inv := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        show ι (e.symm ⟨y.1, fun h => y.2 ((hball _).2 h)⟩) = y.1.1
        simp [ι]
      right_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end Surface
