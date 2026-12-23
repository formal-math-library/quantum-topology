/-
Matching two arcs of a disc that cross themselves once.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingCircle
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingTether

/-!
# Matching kinks

Two kinks with the same ends and the same sign have tethers to the same point of the circle, so a
homeomorphism carries one onto the other.

## Main results

* `FloerLinks.MovePlacement.exists_cellMap_kink`: the map of the disc.
* `FloerLinks.MovePlacement.exists_homeomorph_kink`: the matching.
-/

open Set Metric Filter Topology Jordan FoamCat ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

variable {α β : Fin 1 → ℝ → ℂ} {P Q : Set ((Fin 1 × ℝ) × Fin 1 × ℝ)} {s t u s' t' u' : ℝ}
  {g g' : ℝ → ℂ}

/-- A point of the circle on the side of the loop of a second kink with corresponding ends and
the same sign. -/
theorem IsUnitArcs.exists_common_tether (h : IsUnitArcs α P) (hP : P = {((0, s), 0, t)})
    (hlt : s < t) (h' : IsUnitArcs β Q) (hQ : Q = {((0, s'), 0, t')}) (hlt' : s' < t')
    {v w v' w' : ℂ} (hvw : IsUnitStraight α ((0, s), 0, t) v w) (hd : (w * conj v).im ≠ 0)
    (hvw' : IsUnitStraight β ((0, s'), 0, t') v' w') (hd' : (w' * conj v').im ≠ 0)
    (hturn : 0 < (w * conj v).im ↔ 0 < (w' * conj v').im) {T : ℂ ≃ₜ ℂ} {l R : ℝ} (hl : 0 < l)
    (hTfar : ∀ z : ℂ, R ≤ ‖z‖ → T z = l • z) (hT : T '' closedBall 0 1 = closedBall 0 1)
    (hends : ∀ i, T (α i 0) = β i 0 ∧ T (α i 1) = β i 1) :
    ∃ (u u' : ℝ) (g g' : ℝ → ℂ), IsTether α s t u g ∧ IsTether β s' t' u' g' ∧
      T (g 1) = g' 1 := by
  obtain ⟨J, J', hc, hloop⟩ := h.exists_loopSide hP hlt
  obtain ⟨m, hm, hm'⟩ := closure_nonempty_iff.1 ⟨α 0 0, hc.left.left_mem_closure_diff⟩
  obtain ⟨u, g, hg, hgm⟩ := h.exists_tether hP hlt hc hloop hm hm'
  obtain ⟨K, K', hk, hkloop⟩ := h'.exists_loopSide hQ hlt'
  obtain ⟨m₂, hm₂, hm₂'⟩ := closure_nonempty_iff.1 ⟨β 0 0, hk.left.left_mem_closure_diff⟩
  obtain ⟨u₂, g₂, hg₂, hg₂m⟩ := h'.exists_tether hQ hlt' hk hkloop hm₂ hm₂'
  have key := hg.turn_iff h hP hvw hd hl hTfar hT
  have key' := hg₂.turn_iff h' hQ hvw' hd' (T := Homeomorph.refl ℂ) (l := 1) (R := 0) one_pos
    (fun z _ => (one_smul ℝ z).symm) (by simp)
  simp only [Homeomorph.refl_apply, id] at key'
  rw [(hends 0).1, (hends 0).2, hgm] at key
  rw [hg₂m] at key'
  have hTm : T m ∈ sphere (0 : ℂ) 1 :=
    image_sphere_of_image_closedBall hT ▸ mem_image_of_mem T (hc.left_subset hm)
  have hTm' : T m ∉ ({β 0 0, β 0 1} : Set ℂ) := by
    rw [← (hends 0).1, ← (hends 0).2]
    rintro (he | he)
    exacts [hm' (Or.inl (T.injective he)), hm' (Or.inr (T.injective he))]
  -- the image point is on the side of the second loop
  have hside : T m ∈ K := by
    refine (hk.union_eq.symm ▸ hTm : T m ∈ K ∪ K').resolve_right fun hK' => ?_
    obtain ⟨h₂, h₁, hopp⟩ := chordSide_pos_iff_neg hk hm₂ hm₂' hK' hTm'
    have e : (0 < chordSide (β 0 0) (T m) (β 0 1)) ↔ 0 < chordSide (β 0 0) m₂ (β 0 1) := by
      rw [← key, ← key', hturn]
    rw [chordSide_swap_right (β 0 0) (β 0 1) (T m), chordSide_swap_right (β 0 0) (β 0 1) m₂,
      neg_pos, neg_pos] at e
    rcases h₂.lt_or_gt with hlt | hgt
    · exact hlt.not_gt (hopp.2 (e.2 hlt))
    · exact hgt.not_gt (e.1 (hopp.1 hgt))
  obtain ⟨u', g', hg', hgm'⟩ := h'.exists_tether hQ hlt' hk hkloop hside hTm'
  exact ⟨u, u', g, g', hg, hg', by rw [hgm, hgm']⟩

/-- The map of the disc for two tethered kinks. -/
theorem exists_cellMap_kink (h : IsUnitArcs α P) (hP : P = {((0, s), 0, t)})
    (h' : IsUnitArcs β Q) (hQ : Q = {((0, s'), 0, t')}) (hg : IsTether α s t u g)
    (hg' : IsTether β s' t' u' g') {T : ℂ ≃ₜ ℂ}
    (hT : T '' closedBall 0 1 = closedBall 0 1)
    (hends : ∀ i, T (α i 0) = β i 0 ∧ T (α i 1) = β i 1) (hm : T (g 1) = g' 1) :
    ∃ (π : Fin 1 → ℝ → ℝ) (F H : ℂ → ℂ), (∀ i, ContinuousOn (π i) (Icc 0 1) ∧
        StrictMonoOn (π i) (Icc 0 1) ∧ π i 0 = 0 ∧ π i 1 = 1) ∧
      EqOn F T (sphere 0 1) ∧ (∀ i, ∀ x ∈ Icc (0 : ℝ) 1, F (α i x) = β i (π i x)) ∧
      ContinuousOn H (cell (sphere (0 : ℂ) 1)) ∧ InjOn H (cell (sphere (0 : ℂ) 1)) ∧
      H '' cell (sphere (0 : ℂ) 1) = cell (sphere (0 : ℂ) 1) ∧
      EqOn H F (sphere 0 1 ∪ ⋃ i, α i '' Icc 0 1) := by
  obtain ⟨hs, ht, hin⟩ := h.kink_mem hP
  obtain ⟨hs', ht', hin'⟩ := h'.kink_mem hQ
  have hu := hin u hg.mem
  have hu' := hin' u' hg'.mem
  obtain ⟨hg0, hg₁, hg₂⟩ := hg.ends h hP
  obtain ⟨hg0', -, -⟩ := hg'.ends h' hQ
  have hA := hg.arcs h hP
  have hA' := hg'.arcs h' hQ
  have hTs := image_sphere_of_image_closedBall hT
  -- one change of parameters for the arc and the tether
  obtain ⟨π, hπ, hv⟩ := exists_reparam (p := ![s, u, t]) (q := ![s', u', t'])
    (by intro i; fin_cases i; exacts [hs, hu, ht]) (by intro i; fin_cases i; exacts [hs', hu', ht'])
    (by
      have h₁ := hg.mem.1
      have h₂ := hg.mem.2
      have h₁' := hg'.mem.1
      have h₂' := hg'.mem.2
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> intros <;> linarith)
    (by
      have h₁ := hg.mem.1
      have h₂ := hg.mem.2
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> intros <;> linarith)
  have hπs : π s = s' := hv 0
  have hπu : π u = u' := hv 1
  have hπt : π t = t' := hv 2
  have hmaps : MapsTo π (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨hπ.2.2.1 ▸ hπ.2.1.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1,
      hπ.2.2.2 ▸ hπ.2.1.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2⟩
  have heqπ : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → (π x = π y ↔ x = y) :=
    fun hx hy => hπ.2.1.injOn.eq_iff hx hy
  have hpt : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → (π x = s' ↔ x = s) ∧ (π x = t' ↔ x = t) ∧
      (π x ≤ u' ↔ x ≤ u) := fun hx =>
    ⟨by rw [← hπs, heqπ hx (Ioo_subset_Icc_self hs)],
      by rw [← hπt, heqπ hx (Ioo_subset_Icc_self ht)],
      by rw [← hπu, hπ.2.1.le_iff_le hx (Ioo_subset_Icc_self hu)]⟩
  have hend : ∀ {f f' : ℝ → ℂ}, T (f 0) = f' 0 → T (f 1) = f' 1 →
      (∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ = 1 → x = 0 ∨ x = 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, ‖f' x‖ = 1 → x = 0 ∨ x = 1) → ∀ x ∈ Icc (0 : ℝ) 1,
      T (f x) ∈ sphere (0 : ℂ) 1 ∨ f' (π x) ∈ sphere (0 : ℂ) 1 → T (f x) = f' (π x) := by
    intro f f' h0 h1 hf hf' x hx hor
    have hcase : x = 0 ∨ x = 1 := by
      rcases hor with hor | hor
      · refine hf x hx (mem_sphere_zero_iff_norm.1 ?_)
        rwa [← T.injective.mem_set_image, hTs]
      · rcases hf' _ (hmaps hx) (mem_sphere_zero_iff_norm.1 hor) with h₀ | h₀
        · exact Or.inl ((heqπ hx (left_mem_Icc.2 zero_le_one)).1 (h₀.trans hπ.2.2.1.symm))
        · exact Or.inr ((heqπ hx (right_mem_Icc.2 zero_le_one)).1 (h₀.trans hπ.2.2.2.symm))
    rcases hcase with rfl | rfl
    · rw [hπ.2.2.1, h0]
    · rw [hπ.2.2.2, h1]
  obtain ⟨F, hFc, hFi, hFid, hF⟩ := exists_map_of_coincidence (S := sphere 0 1)
    (α := fun i x => T (![α 0, g] i x)) (β := fun i x => ![β 0, g'] i (π x))
    (fun i => by
      fin_cases i
      exacts [T.continuous.comp_continuousOn (h.continuousOn 0),
        T.continuous.comp_continuousOn hg.continuousOn])
    (fun i => by
      fin_cases i
      exacts [(h'.continuousOn 0).comp hπ.1 hmaps, hg'.continuousOn.comp hπ.1 hmaps])
    isClosed_sphere
    (fun i j x hx y hy => by
      have hff : α 0 x = α 0 y ↔ β 0 (π x) = β 0 (π y) := by
        rw [h.eq_iff_kink hP hx hy, h'.eq_iff_kink hQ (hmaps hx) (hmaps hy), heqπ hx hy,
          (hpt hx).1, (hpt hx).2.1, (hpt hy).1, (hpt hy).2.1]
      have hfg : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
          (α 0 x = g y ↔ β 0 (π x) = g' (π y)) := fun hx hy => by
        rw [hg.eq_iff h hP hx hy, hg'.eq_iff h' hQ (hmaps hx) (hmaps hy), heqπ hx hy,
          (hpt hx).2.1, (hpt hy).1, (hpt hy).2.2]
      simp only [T.injective.eq_iff]
      fin_cases i <;> fin_cases j
      · exact hff
      · exact hfg hx hy
      · exact eq_comm.trans ((hfg hy hx).trans eq_comm)
      · exact ⟨fun he => congrArg _ (congrArg π (hg.injOn hx hy he)),
          fun he => congrArg _ ((heqπ hx hy).1 (hg'.injOn (hmaps hx) (hmaps hy) he))⟩)
    (fun i x hx hor => by
      fin_cases i
      · exact hend (hends 0).1 (hends 0).2 (fun x hx => h.eq_zero_or_one hx)
          (fun x hx => h'.eq_zero_or_one hx) x hx hor
      · exact hend (by rw [hg0, hg0', (hends 0).1]) hm
          (fun x hx => hA.eq_zero_or_one (i := 0) hx)
          (fun x hx => hA'.eq_zero_or_one (i := 0) hx) x hx hor)
  set W : Set ℂ := sphere 0 1 ∪ ⋃ i, ![α 0, g] i '' Icc 0 1
  have hW : ∀ z ∈ W, T z ∈ sphere (0 : ℂ) 1 ∪ ⋃ i, (fun x => T (![α 0, g] i x)) '' Icc 0 1 := by
    rintro z (hz | hz)
    · exact Or.inl (hTs ▸ mem_image_of_mem T hz)
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
      exact Or.inr (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  set G := F ∘ T
  have hGc : ContinuousOn G W := hFc.comp T.continuous.continuousOn hW
  have hGi : InjOn G W := fun x hx y hy he => T.injective (hFi (hW x hx) (hW y hy) he)
  have hGs : EqOn G T (sphere 0 1) := fun x hx => hFid (hTs ▸ mem_image_of_mem T hx)
  have hGf : ∀ x ∈ Icc (0 : ℝ) 1, G (α 0 x) = β 0 (π x) := fun x hx => hF 0 x hx
  have hGg : ∀ x ∈ Icc (0 : ℝ) 1, G (g x) = g' (π x) := fun x hx => hF 1 x hx
  have hfW : α 0 '' Icc 0 1 ⊆ W :=
    subset_union_of_subset_right (subset_iUnion (fun i => ![α 0, g] i '' Icc 0 1) 0) _
  have hgW : g '' Icc 0 1 ⊆ W :=
    subset_union_of_subset_right (subset_iUnion (fun i => ![α 0, g] i '' Icc 0 1) 1) _
  have hL : G '' (g '' Icc 0 1) = g' '' Icc 0 1 := by
    rw [image_piece hπ.1 hπ.2.1 hGg le_rfl zero_le_one le_rfl, hπ.2.2.1, hπ.2.2.2]
  -- the two cells
  obtain ⟨K, K', hc, hq⟩ : ∃ K K', IsCut (sphere 0 1) K K' (g '' Icc 0 1) (g 0) (g 1) ∧
      α 0 1 ∈ K := by
    have hc : IsCut (sphere 0 1) (leftRim (g 0) (g 1)) (leftRim (g 1) (g 0)) (g '' Icc 0 1) (g 0)
        (g 1) := hA.isCut (i := 0) hg.injOn
    rcases (hc.union_eq.symm ▸ mem_sphere_zero_iff_norm.2 (h.norm_ends 0).2 :
      α 0 1 ∈ _ ∪ _) with hm | hm
    exacts [⟨_, _, hc, hm⟩, ⟨_, _, hc.symm, hm⟩]
  have he0 : T (g 0) = g' 0 := by rw [hg0, hg0', (hends 0).1]
  have hc' : IsCut (sphere 0 1) (T '' K) (T '' K') (g' '' Icc 0 1) (g' 0) (g' 1) := by
    have h0 : IsCut (sphere 0 1) (leftRim (g' 0) (g' 1)) (leftRim (g' 1) (g' 0))
        (g' '' Icc 0 1) (g' 0) (g' 1) := hA'.isCut (i := 0) hg'.injOn
    have hr := isCut_rim_image hTs hc (L' := g' '' Icc 0 1) (by rw [he0, hm]; exact h0.arc)
      (by rw [he0, hm]; exact h0.subset)
    rwa [he0, hm] at hr
  obtain ⟨⟨ha₁, hin₁⟩, ha₂, hin₂⟩ := hg.sides h hP hc hq
  obtain ⟨⟨ha₁', hin₁'⟩, ha₂', hin₂'⟩ :=
    hg'.sides h' hQ hc' ((hends 0).2 ▸ mem_image_of_mem T hq)
  have hts : α 0 t ∈ g '' Icc 0 1 :=
    ⟨s, Ioo_subset_Icc_self hs, ((hg.eq_iff h hP (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self hs)).2 ⟨hg.mem.1.le, Or.inr ⟨rfl, rfl⟩⟩).symm⟩
  have hus : α 0 u ∈ g '' Icc 0 1 :=
    ⟨u, Ioo_subset_Icc_self hu, hg.eqOn ⟨hu.1.le, le_rfl⟩⟩
  have inner : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IsArc (α 0 '' Icc a b) (α 0 a) (α 0 b) →
      G '' (α 0 '' Icc a b \ {α 0 a, α 0 b}) ⊆
        β 0 '' Icc (π a) (π b) \ {β 0 (π a), β 0 (π b)} := by
    intro a b ha hb harc
    have hsub : α 0 '' Icc a b ⊆ W := (image_mono (Icc_subset_Icc ha.1 hb.2)).trans hfW
    rintro _ ⟨z, ⟨⟨x, hx, rfl⟩, hz⟩, rfl⟩
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    refine ⟨⟨π x, ⟨hπ.2.1.monotoneOn ha hx01 hx.1, hπ.2.1.monotoneOn hx01 hb hx.2⟩,
      (hGf x hx01).symm⟩, fun he => hz ?_⟩
    rcases he with he | he
    · exact Or.inl (hGi (hsub (mem_image_of_mem _ hx)) (hsub harc.left_mem)
        (he.trans (hGf a ha).symm))
    · exact Or.inr (hGi (hsub (mem_image_of_mem _ hx)) (hsub harc.right_mem)
        (he.trans (hGf b hb).symm))
  have fam₁ : IsPieceFamily G W (K ∪ g '' Icc 0 1) (T '' K ∪ g' '' Icc 0 1) Finset.univ
      (fun _ : Unit => α 0 '' Icc t 1) (fun _ => α 0 t) (fun _ => α 0 1) :=
    ⟨fun _ _ => ha₁, fun _ _ => (image_mono (Icc_subset_Icc ht.1.le le_rfl)).trans hfW,
      fun _ _ => ⟨Or.inr hts, Or.inl hq⟩, fun _ _ => hin₁, fun _ _ =>
      (inner (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ha₁).trans
        (by rw [hπt, hπ.2.2.2]; exact hin₁'),
      fun i _ j _ hne => absurd (Subsingleton.elim i j) hne⟩
  have fam₂ : IsPieceFamily G W (K' ∪ g '' Icc 0 1) (T '' K' ∪ g' '' Icc 0 1) Finset.univ
      (fun _ : Unit => α 0 '' Icc u t) (fun _ => α 0 u) (fun _ => α 0 t) :=
    ⟨fun _ _ => ha₂, fun _ _ => (image_mono (Icc_subset_Icc hu.1.le ht.2.le)).trans hfW,
      fun _ _ => ⟨Or.inr hus, Or.inr hts⟩, fun _ _ => hin₂, fun _ _ =>
      (inner (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self ht) ha₂).trans
        (by rw [hπu, hπt]; exact hin₂'),
      fun i _ j _ hne => absurd (Subsingleton.elim i j) hne⟩
  have hJi : ∀ J ⊆ sphere (0 : ℂ) 1, G '' J = T '' J := fun J hJ => (hGs.mono hJ).image_eq
  obtain ⟨H₁, h₁c, h₁i, h₁m, h₁J, h₁K⟩ := fam₁.exists_homeomorph_cell hc.isJordanCurve_left
    hc'.isJordanCurve_left hGc hGi (union_subset (hc.left_subset.trans subset_union_left) hgW)
    (by rw [image_union, hL, hJi _ hc.left_subset])
  obtain ⟨H₂, h₂c, h₂i, h₂m, h₂J, h₂K⟩ := fam₂.exists_homeomorph_cell hc.isJordanCurve_right
    hc'.isJordanCurve_right hGc hGi (union_subset (hc.right_subset.trans subset_union_left) hgW)
    (by rw [image_union, hL, hJi _ hc.right_subset])
  obtain ⟨H, hHc, hHi, hHm, he₁, he₂⟩ := exists_glue_cells hc hc' hL h₁c h₁i h₁m
    (h₁J.mono subset_union_right) h₂c h₂i h₂m (h₂J.mono subset_union_right)
  refine ⟨fun _ => π, G, H, fun _ => hπ, hGs, fun i x hx => ?_, hHc, hHi, hHm, ?_⟩
  · fin_cases i
    exact hGf x hx
  rintro z (hz | hz)
  · rw [← hc.union_eq] at hz
    rcases hz with hz | hz
    · exact (he₁ (Or.inr (Or.inl hz))).trans (h₁J (Or.inl hz))
    · exact (he₂ (Or.inr (Or.inl hz))).trans (h₂J (Or.inl hz))
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hz
  fin_cases i
  show H (α 0 x) = G (α 0 x)
  rcases le_or_gt x u with hle | hgt
  · have hmem : α 0 x ∈ g '' Icc 0 1 := ⟨x, hx, hg.eqOn ⟨hx.1, hle⟩⟩
    exact (he₁ (Or.inr (Or.inr hmem))).trans (h₁J (Or.inr hmem))
  rcases le_or_gt x t with hle | hgt'
  · have hmem : α 0 x ∈ α 0 '' Icc u t := mem_image_of_mem _ ⟨hgt.le, hle⟩
    exact (he₂ (fam₂.subset_cell (i := ()) (Finset.mem_univ _) hmem)).trans
      (h₂K () (Finset.mem_univ _) hmem)
  · have hmem : α 0 x ∈ α 0 '' Icc t 1 := mem_image_of_mem _ ⟨hgt'.le, hx.2⟩
    exact (he₁ (fam₁.subset_cell (i := ()) (Finset.mem_univ _) hmem)).trans
      (h₁K () (Finset.mem_univ _) hmem)

/-- **Two arcs that cross themselves once** with the same sign are carried onto one another. -/
theorem exists_homeomorph_kink {c : ℝ × ℝ} {r r' : ℝ} {γ γ' : Fin 1 → ℝ → ℝ × ℝ}
    {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {s t s' t' : ℝ} (hst : s < t) (hst' : s' < t')
    (hγ : IsArcs c r γ {((0, s), 0, t)}) (hγ' : IsArcs c r' γ' {((0, s'), 0, t')})
    (hT : ∃ R, ∀ x, R ≤ ‖planeVector c x‖ → T x = x)
    (hdisc : T '' roundDisc c r = roundDisc c r')
    (hends : ∀ i, T (γ i 0) = γ' i 0 ∧ T (γ i 1) = γ' i 1)
    (hturn : IsLeftTurn γ ((0, s), 0, t) ↔ IsLeftTurn γ' ((0, s'), 0, t')) :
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
  obtain ⟨R, hR⟩ := hT
  have hfar : ∀ z : ℂ, R / r ≤ ‖z‖ → T' z = (r / r') • z := fun z hz => by
    obtain ⟨x, rfl⟩ := u₁.surjective z
    rw [norm_unitChart, div_le_div_iff_of_pos_right hγ.pos] at hz
    show u₂ (T (u₁.symm (u₁ x))) = _
    rw [u₁.symm_apply_apply, hR x hz]
    have hr := hγ.pos.ne'
    apply Complex.ext <;> simp [u₁, u₂, unitChart, planeVector] <;> field_simp
  obtain ⟨v, w, hvw, hd, hl⟩ := hγ.exists_unitStraight (p := ((0, s), 0, t)) rfl
  obtain ⟨v', w', hvw', hd', hl'⟩ := hγ'.exists_unitStraight (p := ((0, s'), 0, t')) rfl
  have hends' : ∀ i, T' (u₁ (γ i 0)) = u₂ (γ' i 0) ∧ T' (u₁ (γ i 1)) = u₂ (γ' i 1) := fun i => by
    simp [T', u₁, Homeomorph.trans_apply, (hends i).1, (hends i).2]
  obtain ⟨u, u', g, g', hg, hg', hm⟩ := hγ.unitArcs.exists_common_tether rfl hst hγ'.unitArcs rfl
    hst' hvw hd hvw' hd' (hl.symm.trans (hturn.trans hl')) (div_pos hγ.pos hγ'.pos) hfar hT' hends'
  obtain ⟨π, F, H, hπ, hFs, hF, hHc, hHi, hHm, hHF⟩ :=
    exists_cellMap_kink hγ.unitArcs rfl hγ'.unitArcs rfl hg hg' hT' hends' hm
  exact exists_carries hγ hdisc hπ hFs hF hHc hHi hHm hHF

end FloerLinks.MovePlacement

end
