/-
The discs that limits of two levels see.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DiscSize
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Subsequences

/-!
# Sizes of the discs of a limit

Discs that converge to a building of two levels see no discs but those of the building, from places
that do not move apart from them.  So discs that they see from different places are together at most
as large as the discs of the sequence.

## Main results

* `KnotContact.Compactness.StarLimit.size_pos`: discs with such limits are no cylinders.
* `KnotContact.Compactness.StarLimit.hasSizeBound`: the discs that are seen.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness.StarLimit

variable {ι : Type*} {𝒯 : Set Target} {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}
  {k : ℕ} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}
  (s : StarLimit 𝒯 L R V (fun _ => T) a u c e)

/-- The place from which the upper disc is seen. -/
private def topPlace (n : ℕ) : SL(2, ℝ) :=
  toSL2R ⟨s.shift n + s.unit n * Complex.I, by simpa using (s.pos n).1⟩

/-- The places of the lower discs, seen from the upper one. -/
private def lowerPlace (n : ℕ) (i : s.broken) : SL(2, ℝ) :=
  toSL2R ⟨s.place n i + s.size n i * Complex.I, by simpa using (s.tendstoStar.pos n i i.2).1⟩

/-- The places from which the discs of the building are seen. -/
private def levelPlace (n : ℕ) (l : Option s.broken) : SL(2, ℝ) :=
  s.topPlace n * l.elim 1 (s.lowerPlace n)

/-- The sizes of the discs of the building. -/
private def levelSize (l : Option s.broken) : ℝ ×ₗ ℤ :=
  l.elim (V.size c - ∑ i, V.size (s.chord i)) fun i =>
    V.size (s.chord i) - ∑ j : {j // s.source j = i}, V.size (e j)

private theorem coe_topPlace_smul (n : ℕ) (z : ℍ) :
    ((s.topPlace n • z : ℍ) : ℂ) = s.shift n + s.unit n * z := by
  rw [topPlace, coe_toSL2R_smul, add_comm]
  congr 1
  · simp [UpperHalfPlane.re]
  · simp [UpperHalfPlane.im]

/-- **What a place sees** is a disc of the building. -/
private theorem exists_level (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hu : ∀ n, IsEndDisc T L R V (a n) c e (u n)) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {T₀ : Target} {W : HalfMap} {d : ℝ ×ₗ ℤ}
    (hW : IsSizedDisc 𝒯 T₀ L R V W d) {g : ℕ → SL(2, ℝ)} {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hTp : TendstoTarget (fun n => T.scale (p n)⁻¹) T₀)
    (hlim : Tendsto (fun n => (U (s.index n)).move (g n) (p n)) atTop (𝓝 W)) :
    ∃ (φ : ℕ → ℕ) (l : Option s.broken) (g₀ : SL(2, ℝ)), StrictMono φ ∧
      Tendsto (fun n => (s.levelPlace (φ n) l)⁻¹ * g (φ n)) atTop (𝓝 g₀) ∧ d = s.levelSize l := by
  obtain ⟨hT₀, hd, m, b₀, c₀, e₀, w₀, hw₀, rfl, hW⟩ := hW
  have hne (hm : m = 1) : ∑ i, V.action (e₀ i) < V.action c₀ := by
    subst hm
    rw [V.size_sub_sum, ← toLex_zero, Prod.Lex.toLex_lt_toLex] at hd
    simpa using hd
  have hfac (n : ℕ) := (s.pos n).2
  have hsc (n : ℕ) : (T.scale (s.factor n)⁻¹).scale (p n / s.factor n)⁻¹ = T.scale (p n)⁻¹ := by
    have := (hfac n).ne'
    rw [Target.scale_scale]
    congr 1
    field_simp
  have hTu (n : ℕ) := And.intro (h.isFamily.scale_mem _ hT _ (inv_pos.2 (hfac n)))
    ((hu (s.index n)).comp_affine h hT (s.pos n).1 (s.shift n) (hfac n))
  obtain ⟨ψ, g₀, p₀, hψ, hp₀, h1⟩ := h.exists_seen_move hTu ⟨s.mem_target, s.isEndDisc⟩
    s.tendsto_target s.isEndDisc_lower s.tendsto_lowerTarget
    (fun j hj => (s.chord_source j hj).symm) s.tendstoStar
    (U := fun n => (U (s.index n)).move (s.topPlace n) (s.factor n))
    (fun n z => by
      rw [← s.coe_topPlace_smul, ← hU]
      rfl) hT₀ hw₀ hne hW (fun n => div_pos (hp n) (hfac n)) (by simpa only [hsc] using hTp)
    (hlim.congr fun n => by
      rw [HalfMap.move_move, mul_inv_cancel_left, div_mul_cancel₀ _ (hfac n).ne'])
  have hψ' := hψ.tendsto_atTop
  rcases h1 with ⟨h1, h2, h3⟩ | ⟨i, hi, h2, h3, h4⟩
  · refine ⟨ψ, none, g₀, hψ, by simpa [levelPlace] using h1, s.isEndDisc.size_eq h s.mem_target hT₀
      hp₀ ?_ hw₀ fun z => (hW z).symm.trans (h3 z)⟩
    refine (s.tendsto_target.comp hψ').eqOn_weight (h.isFamily.contDiffOn_weight _ s.mem_target)
      (h2.inv₀ hp₀.ne') (inv_ne_zero hp₀.ne') ?_ (h.isFamily.contDiffOn_weight _ hT₀)
    simpa only [hsc] using hTp.comp hψ'
  · obtain ⟨hmem, hw⟩ := s.isEndDisc_lower i hi
    refine ⟨ψ, some ⟨i, hi⟩, g₀, hψ, ?_, hw.size_eq h hmem hT₀ hp₀ ?_ hw₀ fun z =>
      (hW z).symm.trans (h3 z)⟩
    · simpa [levelPlace, lowerPlace, mul_assoc] using h4 (fun n => ⟨s.place n i +
        s.size n i * Complex.I, by simpa using (s.tendstoStar.pos n i hi).1⟩) fun n => rfl
    · refine ((s.tendsto_lowerTarget i hi).comp hψ').eqOn_weight
        (h.isFamily.contDiffOn_weight _ hmem) (h2.inv₀ hp₀.ne') (inv_ne_zero hp₀.ne') ?_
        (h.isFamily.contDiffOn_weight _ hT₀)
      refine (congrArg (TendstoTarget · T₀) (funext fun n => ?_)).mpr (hTp.comp hψ')
      have h5 := (hfac (ψ n)).ne'
      have h6 := (s.tendstoStar.pos (ψ n) i hi).2.1.ne'
      rw [Target.scale_scale, Target.scale_scale]
      congr 1
      field_simp

/-- The sizes of the discs of the building are together that of the sequence. -/
private theorem sum_levelSize [Fintype s.broken] :
    ∑ l, s.levelSize l = V.size c - ∑ i, V.size (e i) := by
  classical
  rw [Fintype.sum_option]
  change V.size c - ∑ i, V.size (s.chord i) + ∑ i : s.broken, (V.size (s.chord i) -
    ∑ j : {j // s.source j = i}, V.size (e j)) = _
  rw [s.tendstoStar.sum_action (fun j hj => (s.chord_source j hj).symm) V.size]
  abel

/-- The sizes of the discs of the building are positive. -/
private theorem levelSize_pos (h : IsSetting 𝒯 L R V) (l : Option s.broken) :
    0 < s.levelSize l := by
  cases l with
  | none => exact s.isEndDisc.size_pos h s.mem_target fun hm => s.action_lt (by simpa using hm)
  | some i =>
    obtain ⟨hmem, hw⟩ := s.isEndDisc_lower i i.2
    refine hw.size_pos h hmem fun hm => ?_
    obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hm
    rw [Fintype.sum_eq_single j fun j' hj' => (hj' (hj j')).elim]
    exact s.action_lt_lower i i.2 j fun j' =>
      ⟨fun h2 => congrArg Subtype.val (hj ⟨j', h2⟩), fun h2 => h2 ▸ j.2⟩

include s in
/-- Discs that have limits of two levels are no cylinders. -/
theorem size_pos (h : IsSetting 𝒯 L R V) : 0 < V.size c - ∑ i, V.size (e i) := by
  have := Fintype.ofFinite s.broken
  rw [← s.sum_levelSize]
  exact Finset.sum_pos (fun l _ => s.levelSize_pos h l) Finset.univ_nonempty

/-- **Discs that a limit of two levels sees** from different places are together at most as large as
the discs of the sequence. -/
theorem hasSizeBound (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hu : ∀ n, IsEndDisc T L R V (a n) c e (u n)) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) : HasSizeBound 𝒯 T L R V (fun n => U (s.index n))
      (V.size c - ∑ i, V.size (e i)) := by
  classical
  intro φ α _ T' W d g p hφ hW hp hT' hlim hg
  have := Fintype.ofFinite s.broken
  obtain ⟨ψ, hψ, hall⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ (l : Option s.broken) (g₀ : SL(2, ℝ)),
      Tendsto (fun n => (s.levelPlace (φ (ψ n)) l)⁻¹ * g (ψ n) i) atTop (𝓝 g₀) ∧
        d i = s.levelSize l := by
    suffices h1 : ∀ t : Finset α, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i ∈ t, ∃ (l : Option s.broken)
        (g₀ : SL(2, ℝ)), Tendsto (fun n => (s.levelPlace (φ (ψ n)) l)⁻¹ * g (ψ n) i) atTop (𝓝 g₀) ∧
          d i = s.levelSize l from by simpa using h1 Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert i t _ ih =>
      obtain ⟨ψ, hψ, ih⟩ := ih
      have hψ' := hψ.tendsto_atTop
      obtain ⟨χ, l, g₀, hχ, h1, h2⟩ := (s.comp (hφ.comp hψ)).exists_level h hT hu hU (hW i)
        (fun n => hp (ψ n) i) ((hT' i).comp hψ') ((hlim i).comp hψ')
      refine ⟨ψ ∘ χ, hψ.comp hχ, fun j hj => ?_⟩
      obtain rfl | hj := Finset.mem_insert.1 hj
      · exact ⟨l, g₀, h1, h2⟩
      · obtain ⟨l, g₀, h1, h2⟩ := ih j hj
        exact ⟨l, g₀, h1.comp hχ.tendsto_atTop, h2⟩
  choose l g₀ hg₀ hd using hall
  have hl : Function.Injective l := fun i j hij => by
    by_contra hne
    refine (tendsto_cocompact_iff_smul.1 ((hg i j hne).comp hψ.tendsto_atTop)).not_tendsto
      (disjoint_nhds_cocompact (((g₀ i)⁻¹ * g₀ j) • I)).symm
      ((((hg₀ i).inv.mul (hg₀ j)).smul_const I).congr fun n => ?_)
    rw [hij]
    simp [mul_assoc]
  simp only [hd, ← s.sum_levelSize]
  rw [← Finset.sum_image (f := s.levelSize) (g := l) fun i _ j _ hij => hl hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
    (s.levelSize_pos h i).le

end KnotContact.Compactness.StarLimit

end
