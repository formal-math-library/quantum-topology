import Canon.Lemmas.FurtherProofs.BlobAction.RegionBoxes
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.BoxCharts
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SqueezedParts

/-!
# Boxes in parts of a manifold

The boxes around a point of a part of a manifold are blobs.

## Main definitions

* `PLTopology.BoxChart.blob C hp t`: the box of size `t` in the part `p : D → X`.
* `PLTopology.BoxChart.boxes`: the family of these boxes.
-/

open Set Filter Topology PLBlob
open scoped Manifold

noncomputable section

namespace PLTopology

variable {k : ℕ} {D X : Manifold (k + 1)} {z : D} {p : D → X}

/-- The values of a function on the part `D` of a manifold at the points of a blob in `D`. -/
def levels (p : D → X) (f : D → ℝ) (b : Blob X) : Set ℝ :=
  {t | ∃ s : b.ball → D, IsPart s ∧ p ∘ s = b.map ∧ t ∈ range (f ∘ s)}

variable {f : D → ℝ} {b b' : Blob X} {t t' : ℝ}

theorem levels_mono (hp : IsPart p) (h : b ≤ b')
    (h' : ∃ s : b'.ball → D, IsPart s ∧ p ∘ s = b'.map) : levels p f b ⊆ levels p f b' := by
  rintro _ ⟨s, hs, hsb, y, rfl⟩
  obtain ⟨u, hu, hub⟩ := h
  obtain ⟨s', hs', hsb'⟩ := h'
  obtain rfl := hp.eq_of_comp_eq hs (hs'.comp hu).isPL.continuous
    (hsb.trans (by rw [← hub, ← hsb', Function.comp_assoc]))
  exact ⟨s', hs', hsb', u y, rfl⟩

/-- A continuous function that misses a value on a connected space lies on one side of it. -/
theorem lt_or_gt_of_notMem_range {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {g : Y → ℝ}
    (hg : Continuous g) {t : ℝ} (ht : t ∉ range g) : (∀ y, g y < t) ∨ ∀ y, t < g y := by
  by_contra! h
  obtain ⟨⟨y, hy⟩, z, hz⟩ := h
  exact ht (mem_range_of_exists_le_of_exists_ge hg ⟨z, hz⟩ ⟨y, hy⟩)

namespace BoxChart

variable (C : BoxChart D z)

variable (p t) in
/-- The blob `E` is the box of size `t` in the part `p : D → X`. -/
def IsBlob (E : Blob X) : Prop :=
  ∃ i : E.ball → D, IsPiece i {y | C.radius y ≤ t} ∧ IsPart i ∧ p ∘ i = E.map

/-- **Boxes are blobs.** -/
theorem exists_isBlob (hp : IsPart p) (h0 : 0 < t) (h1 : t < C.size) : ∃ E, C.IsBlob p t E := by
  have hi := C.isPiece_ofBox h0 h1
  have hq := C.isPart_ofBox h0 h1
  obtain ⟨E, e, he⟩ := Blob.exists_of_isPart (cubeBox C.centre h0).isBall (hp.comp hq)
  exact ⟨E, _ ∘ e, ⟨hi.isPL.comp e.isPL, hi.injective.comp (EquivLike.injective e),
    (EquivLike.surjective e).range_comp _ ▸ hi.range_eq⟩, hq.comp (isPart_homeo e), he⟩

variable {C} {E E' : Blob X}

/-- **Boxes in boxes.** -/
theorem exists_isPiece_of_isBlob (h0 : 0 < t) (htt : t ≤ t') (h1 : t' < C.size)
    (h : C.IsBlob p t E) {i' : E'.ball → D} (hi' : IsPiece i' {y | C.radius y ≤ t'})
    (hiE' : p ∘ i' = E'.map) : ∃ u : E.ball → E'.ball, IsPiece u {y | C.radius (i' y) ≤ t} ∧
      IsPart u ∧ E'.map ∘ u = E.map := by
  obtain ⟨i, hi, hip, hiE⟩ := h
  obtain ⟨e, he⟩ := (C.isPiece_ofBox h0 (htt.trans_lt h1)).exists_homeo hi
  obtain ⟨e', he'⟩ := (C.isPiece_ofBox (h0.trans_le htt) h1).exists_homeo hi'
  have hsub : (cubeBox C.centre h0).carrier ⊆ (cubeBox C.centre (h0.trans_le htt)).carrier :=
    fun x hx => ⟨hx.1, hx.2.trans htt⟩
  let u : E.ball → E'.ball := e'.symm ∘ Polytope.incl hsub ∘ e
  have hu : IsPart u := (isPart_homeo e'.symm).comp ((Polytope.isPart_incl hsub).comp
    (isPart_homeo e))
  have hiu : i' ∘ u = i := by
    rw [← he, ← he']
    funext x
    exact congrArg _ (e'.apply_symm_apply _)
  refine ⟨u, ⟨hu.isPL, .of_comp (f := i') (hiu ▸ hi.injective), ?_⟩, hu, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (congrArg C.radius (congrFun hiu x)).trans_le (hi.range_eq.subset (mem_range_self x))
    · intro hy
      obtain ⟨x, hx⟩ := hi.range_eq.superset hy
      exact ⟨x, hi'.injective ((congrFun hiu x).trans hx)⟩
  · rw [← hiE', Function.comp_assoc, hiu, hiE]

theorem mem_levels_of_le (hp : IsPart p) (h0 : 0 < t) (h1 : t < C.size) (hE : C.IsBlob p t E)
    (hb : ∃ s : b.ball → D, IsPart s ∧ p ∘ s = b.map) (hEb : E ≤ b) : t ∈ levels p C.radius b := by
  obtain ⟨i, hi, hip, hiE⟩ := hE
  obtain ⟨y, hy⟩ := C.exists_radius_eq h0 h1.le
  obtain ⟨x, rfl⟩ := hi.range_eq.superset hy.le
  exact levels_mono hp hEb hb ⟨i, hip, hiE, x, hy⟩

theorem le_of_mem_levels (hp : IsPart p) (hE : C.IsBlob p t E) (ht' : t' ∈ levels p C.radius E) :
    t' ≤ t := by
  obtain ⟨i, hi, hip, hiE⟩ := hE
  obtain ⟨j, hj, hjE, x, rfl⟩ := ht'
  obtain rfl := hp.eq_of_comp_eq hj hip.isPL.continuous (hjE.trans hiE.symm)
  exact hi.range_eq.subset (mem_range_self x)

/-- A blob whose points are at distance less than `t` lies in the box of size `t`. -/
theorem le_of_forall_radius_lt (hp : IsPart p) (h1 : t < C.size) (hE : C.IsBlob p t E)
    {s : b.ball → D} (hs : IsPart s) (hsb : p ∘ s = b.map) (h : ∀ y, C.radius (s y) < t) :
    b ≤ E := by
  obtain ⟨N, hN, h₁⟩ := exists_finite_isPart_lift hs C.isPL_radius
  -- a slightly smaller box
  obtain ⟨y₀, -⟩ := b.exists_notMem_rim
  obtain ⟨y₁, -, hy₁⟩ := isCompact_univ.exists_isMaxOn ⟨y₀, mem_univ _⟩
    (C.continuous_radius.comp hs.isPL.continuous).continuousOn
  obtain ⟨t', ⟨ht₁, ht₂⟩, ht'N⟩ := ((Ioo_infinite (h y₁)).sdiff hN).nonempty
  have h0 : 0 < t' := (C.radius_nonneg _).trans_lt ht₁
  obtain ⟨E', hE'⟩ := C.exists_isBlob hp h0 (ht₂.trans h1)
  obtain ⟨i', hi', hip', hiE'⟩ := id hE'
  obtain ⟨q, hq, hqs⟩ := h₁ t' ht'N (fun y => (hy₁ (mem_univ y)).trans ht₁.le) _ i' hi'
  have hbE' : b ≤ E' := ⟨q, hq, by rw [← hiE', Function.comp_assoc, hqs, hsb]⟩
  obtain ⟨i, hi, hip, hiE⟩ := hE
  obtain ⟨u, -, hu, hu'⟩ := exists_isPiece_of_isBlob h0 ht₂.le h1 hE' hi hiE
  exact hbE'.trans ⟨u, hu, hu'⟩

variable (C) in
/-- The box of size `t` in the part `p : D → X`. -/
def blob (hp : IsPart p) (t : ℝ) : Blob X :=
  @Classical.epsilon _ (C.exists_isBlob hp (half_pos C.size_pos) (half_lt_self C.size_pos)).nonempty
    (C.IsBlob p t)

theorem isBlob_blob (hp : IsPart p) (h : t ∈ Ioo 0 C.size) : C.IsBlob p t (C.blob hp t) :=
  Classical.epsilon_spec (C.exists_isBlob hp h.1 h.2)

variable (C) in
/-- **The boxes around a point** of a part `p : D → X`. -/
def boxes {n : ℕ} (S : SystemOfFields n) (hp : IsPart p) {Φ₀ : Finset (Blob X)}
    (h₀ : ∀ b ∈ Φ₀, ∃ e : b.ball.Homeo D, p ∘ e = b.map)
    (hΦ : ∀ Φ x, S.IsCut Φ x → Φ₀ ⊆ Φ → ∃ (M : Manifold (k + 1)) (h : GluingSequence M X)
      (m : S.Field M), S.Splits h x m ∧ (∀ b ∈ Φ, h.HasPart b.map) ∧ h.HasPart p)
    {I : Set ℝ} (hI : I ⊆ Ioo 0 C.size) :
    Boxes S {b : Blob X | ∃ s : b.ball → D, IsPart s ∧ p ∘ s = b.map} Φ₀ I where
  box := C.blob hp
  levels := levels p C.radius
  mem_of_le := fun ⟨u, hu, hub⟩ ⟨s, hs, hsb⟩ =>
    ⟨s ∘ u, hs.comp hu, by rw [← hub, ← hsb, Function.comp_assoc]⟩
  box_mem ht := by
    obtain ⟨i, -, hi, hiE⟩ := isBlob_blob hp (hI ht)
    exact ⟨i, hi, hiE⟩
  box_le {b t} ht hb := by
    obtain ⟨i, -, hi, hiE⟩ := isBlob_blob hp (hI ht)
    obtain ⟨e, he⟩ := h₀ b hb
    refine ⟨e.symm ∘ i, (isPart_homeo e.symm).comp hi, ?_⟩
    rw [← hiE, ← he]
    exact funext fun x => congrArg p (e.apply_symm_apply _)
  box_mono {s t} hs ht hst := by
    obtain ⟨i, hi, hip, hiE⟩ := isBlob_blob hp (hI ht)
    obtain ⟨u, -, hu, hu'⟩ := exists_isPiece_of_isBlob (hI hs).1 hst (hI ht).2
      (isBlob_blob hp (hI hs)) hi hiE
    exact ⟨u, hu, hu'⟩
  levels_mono := levels_mono hp
  mem_levels ht := mem_levels_of_le hp (hI ht).1 (hI ht).2 (isBlob_blob hp (hI ht))
  le_of_mem_levels ht := le_of_mem_levels hp (isBlob_blob hp (hI ht))
  lt_of_mem_levels := fun {b s t} ht hb htb hbt hs => by
    obtain ⟨q, hq, hqb, y, rfl⟩ := hs
    rcases lt_or_gt_of_notMem_range (C.continuous_radius.comp hq.isPL.continuous)
      (fun h => htb ⟨q, hq, hqb, h⟩) with h | h
    exacts [absurd (le_of_forall_radius_lt hp (hI ht).2 (isBlob_blob hp (hI ht)) hq hqb h) hbt, h y]
  eventually_isCut := fun {Φ x} hx h => by
    classical
    obtain ⟨M, s, m, hs, hb, hsp⟩ := hΦ Φ x hx h
    obtain ⟨N, hN, h₁⟩ := exists_isMeagre_isCut_of_hasPart S hs hb hsp C.isPL_radius
    filter_upwards [hN] with t ht htI hlev
    obtain ⟨i, hi, -, hiE⟩ := isBlob_blob hp (hI htI)
    refine h₁ t ht _ i hi hiE _ fun b hb' => (Finset.mem_insert.1 hb').imp_right
      fun hbΦ => ⟨hbΦ, ?_⟩
    by_cases hb₀ : b ∈ Φ₀
    · exact .inl (h₀ b hb₀)
    · refine .inr fun q hq hqb => ?_
      refine (lt_or_gt_of_notMem_range (C.continuous_radius.comp hq.isPL.continuous) fun h' =>
        hlev b hbΦ ⟨q, hq, hqb⟩ hb₀ ⟨q, hq, hqb, h'⟩).imp ?_ ?_
      exacts [fun h y => (h y).le, fun h y => (h y).le]
  eventually_isCut_box := fun {Φ x s} hx hs hsΦ => by
    classical
    obtain ⟨j, hj, hjp, hjE⟩ := isBlob_blob hp (hI hs)
    obtain ⟨N, hN, h₁⟩ := exists_isMeagre_isCut_insert S hx hsΦ (isPLMap_comp C.isPL_radius hj.isPL)
    filter_upwards [hN] with t ht htI hts hlev
    obtain ⟨u, hu, -, huE⟩ := exists_isPiece_of_isBlob (hI htI).1 hts (hI hs).2
      (isBlob_blob hp (hI htI)) hj hjE
    refine h₁ t ht _ u hu huE _ fun b hb => (Finset.mem_insert.1 hb).imp_right
      fun hbΦ => ⟨hbΦ, fun hbs q hq hqb => ?_⟩
    refine (lt_or_gt_of_notMem_range (C.continuous_radius.comp (hjp.comp hq).isPL.continuous)
      fun h' => hlev b hbΦ hbs ⟨j ∘ q, hjp.comp hq, by
        rw [← Function.comp_assoc, hjE, hqb], h'⟩).imp ?_ ?_
    exacts [fun h y => (h y).le, fun h y => (h y).le]

end BoxChart

end PLTopology
