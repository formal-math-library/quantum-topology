/-
The first Reidemeister move of tangles, in a disc and in a rectangle.
-/
import Canon.Lemmas.Links2.Proofs.Tangle.Strands

/-!
# Curl moves of tangles

Both the proofs and the official definition change a plane diagram of a tangle in a region of the
plane.  In the proofs the region is a round disc, officially it is a rectangle.  With the same kind
of region the two notions agree.

## Main definitions and results

* `Published2.Links.TangleBox.AddsCurlOver`: the official insertion of a curl, over any region.
* `Published2.Links.TangleBox.isCurlMove_iff`: a curl move of the proofs is the official insertion
  of a curl over a round disc.
-/

open Canon Set

noncomputable section

namespace Published2.Links.TangleBox

/-- The official condition `TangleB.AgreeOutside` on two tangles, over a region `K` with inner part
`U` in place of a rectangle. -/
def AgreeOver (K U : Set (ℝ × ℝ)) {a c a' c' : ℕ} (T : TangleB a c) (T' : TangleB a' c') : Prop :=
  T.width = T'.width ∧ T.height = T'.height ∧
  T.HasGenericProjection ∧ T'.HasGenericProjection ∧
  K ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height ∧ (U.Nonempty ∧ U ⊆ K) ∧
  T.carrier \ TangleB.proj ⁻¹' U = T'.carrier \ TangleB.proj ⁻¹' U

/-- Over a rectangle it is the official condition. -/
theorem agreeOutside_iff {a c : ℕ} {T T' : TangleB a c} {p q : ℝ × ℝ} :
    TangleB.AgreeOutside p q T T' ↔ AgreeOver (TangleB.rect p q) (TangleB.openRect p q) T T' := by
  have h : TangleB.openRect p q ⊆ TangleB.rect p q :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  simp only [AgreeOver, TangleB.AgreeOutside, h, and_true]

/-- The tangles agree outside a region, and over it they consist of the disjoint strands `α` and
`α'` with the same ends. -/
structure StrandsOver (K U : Set (ℝ × ℝ)) {a c a' c' : ℕ} (T : TangleB a c) (T' : TangleB a' c')
    {k : ℕ} (α α' : Fin k → ℝ → ℝ × ℝ × ℝ) : Prop where
  agree : AgreeOver K U T T'
  strand : ∀ j, IsStrandOver K U (α j)
  strand' : ∀ j, IsStrandOver K U (α' j)
  ends : ∀ j, α j 0 = α' j 0 ∧ α j 1 = α' j 1
  carrier : T.carrier ∩ TangleB.proj ⁻¹' K = ⋃ j, α j '' Icc 0 1
  carrier' : T'.carrier ∩ TangleB.proj ⁻¹' K = ⋃ j, α' j '' Icc 0 1
  disjoint : Pairwise fun i j => Disjoint (α i '' Icc 0 1) (α j '' Icc 0 1)
  disjoint' : Pairwise fun i j => Disjoint (α' i '' Icc 0 1) (α' j '' Icc 0 1)

variable {n m : ℕ} {T T' : Tangle n m} {s w b : ℝ} {z : ℝ × ℝ} {r : ℝ} {k : ℕ}

theorem disc_subset_iff (hr : 0 < r) :
    disc z r ⊆ Ioo 0 w ×ˢ Ioo 0 1 ↔
      0 < z.1 - r ∧ z.1 + r < w ∧ 0 < z.2 - r ∧ z.2 + r < 1 := by
  constructor
  · intro h
    have h₁ := h (show (z.1 - r, z.2) ∈ disc z r by simp [disc, Tangle.discSq])
    have h₂ := h (show (z.1 + r, z.2) ∈ disc z r by simp [disc, Tangle.discSq])
    have h₃ := h (show (z.1, z.2 - r) ∈ disc z r by simp [disc, Tangle.discSq])
    have h₄ := h (show (z.1, z.2 + r) ∈ disc z r by simp [disc, Tangle.discSq])
    exact ⟨h₁.1.1, h₂.1.2, h₃.2.1, h₄.2.2⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ p hp
    have hp : (p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2 ≤ r ^ 2 := hp
    have h := abs_le_of_sq_le_sq' (a := p.1 - z.1) (by nlinarith [sq_nonneg (p.2 - z.2)]) hr.le
    have h' := abs_le_of_sq_le_sq' (a := p.2 - z.2) (by nlinarith [sq_nonneg (p.1 - z.1)]) hr.le
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h'.1], by linarith [h'.2]⟩

/-- A strand run through backwards. -/
theorem IsStrandOver.reverse {K U : Set (ℝ × ℝ)} {α : ℝ → ℝ × ℝ × ℝ} (h : IsStrandOver K U α) :
    IsStrandOver K U fun t => α (1 - t) := by
  have hI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨h.1.comp (by fun_prop) fun t => hI, fun x hx y hy e => ?_, fun t ht =>
    h.2.2.1 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_⟩
  · linarith [h.2.1 (hI hx) (hI hy) e]
  · simpa using h.2.2.2.2
  · simpa using h.2.2.2.1

theorem image_reverse (α : ℝ → ℝ × ℝ × ℝ) : (fun t => α (1 - t)) '' Icc 0 1 = α '' Icc 0 1 := by
  have := image_const_sub_Icc (1 : ℝ) 0 1
  rw [sub_self, sub_zero] at this
  conv_rhs => rw [← this, image_image]

/-- Two tangles of the proofs agree outside a disc in the official sense. -/
theorem agreeOver_iff (h : Fits T s w b) (h' : Fits T' s w b) (hr : 0 < r) :
    AgreeOver (disc (z.1 + s, z.2) r) (openDisc (z.1 + s, z.2) r) (box T h) (box T' h') ↔
      T.IsGeneric ∧ T'.IsGeneric ∧ disc (z.1 + s, z.2) r ⊆ Ioo 0 w ×ˢ Ioo 0 1 ∧
        ∀ p : EuclideanSpace ℝ (Fin 3), r ^ 2 ≤ Tangle.discSq z (p 0, p 2) →
          (p ∈ T.image ↔ p ∈ T'.image) := by
  have hU : (openDisc (z.1 + s, z.2) r).Nonempty ∧
      openDisc (z.1 + s, z.2) r ⊆ disc (z.1 + s, z.2) r :=
    ⟨⟨(z.1 + s, z.2), by simpa [openDisc, Tangle.discSq] using pow_pos hr 2⟩,
      ofPred_subset_ofPred.2 fun _ => le_of_lt⟩
  have hinj := toBox_injective (s := s) h.depth_pos
  have hmem (p : EuclideanSpace ℝ (Fin 3)) :
      toBox s b p ∉ TangleB.proj ⁻¹' openDisc (z.1 + s, z.2) r ↔
        r ^ 2 ≤ Tangle.discSq z (p 0, p 2) := by
    rw [← not_lt, ← toBox_mem_openDisc (s := s) (b := b), mem_preimage]
  have hcar : (box T h).carrier \ TangleB.proj ⁻¹' openDisc (z.1 + s, z.2) r =
      (box T' h').carrier \ TangleB.proj ⁻¹' openDisc (z.1 + s, z.2) r ↔
        ∀ p : EuclideanSpace ℝ (Fin 3), r ^ 2 ≤ Tangle.discSq z (p 0, p 2) →
          (p ∈ T.image ↔ p ∈ T'.image) := by
    rw [carrier_box, carrier_box]
    constructor
    · intro e p hp
      have := Set.ext_iff.1 e (toBox s b p)
      simpa only [mem_sdiff, hinj.mem_set_image, hmem, hp, and_true] using this
    · intro e
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        exact ⟨mem_image_of_mem _ ((e p ((hmem p).1 hq)).1 hp), hq⟩
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        exact ⟨mem_image_of_mem _ ((e p ((hmem p).1 hq)).2 hp), hq⟩
  rw [AgreeOver, hasGenericProjection_box, hasGenericProjection_box, hcar]
  exact ⟨fun ⟨_, _, h₁, h₂, h₃, _, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨rfl, rfl, h₁, h₂, h₃, hU, h₄⟩⟩

theorem runsOver_path {σ : T.Strand} (h : σ.2.1 < σ.2.2) : RunsOver T s b σ (path T s b σ) := by
  have := image_affine_Icc' (sub_pos.2 h) σ.2.1 0 1
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at this
  refine ⟨fun u => (σ.2.2 - σ.2.1) * u + σ.2.1, by fun_prop,
    Or.inl ⟨fun x _ y _ hxy => ?_, by simp, by simp⟩, this, fun u _ => rfl⟩
  nlinarith [mul_lt_mul_of_pos_left hxy (sub_pos.2 h)]

theorem RunsOver.reverse {σ : T.Strand} {α : ℝ → ℝ × ℝ × ℝ} (h : RunsOver T s b σ α) :
    RunsOver T s b σ fun t => α (1 - t) := by
  obtain ⟨f, hfc, hf, hf', hfα⟩ := h
  have hI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have himg : (fun t => f (1 - t)) '' Icc 0 1 = f '' Icc 0 1 := by
    have := image_const_sub_Icc (1 : ℝ) 0 1
    rw [sub_self, sub_zero] at this
    conv_rhs => rw [← this, image_image]
  refine ⟨fun t => f (1 - t), hfc.comp (by fun_prop) fun t => hI, ?_, himg.trans hf',
    fun u hu => hfα _ (hI hu)⟩
  rcases hf with ⟨hf, h₀, h₁⟩ | ⟨hf, h₀, h₁⟩
  · exact Or.inr ⟨fun x hx y hy hxy => hf (hI hy) (hI hx) (by linarith), by simpa using h₁,
      by simpa using h₀⟩
  · exact Or.inl ⟨fun x hx y hy hxy => hf (hI hy) (hI hx) (by linarith), by simpa using h₁,
      by simpa using h₀⟩

/-- Tangles of the proofs which agree outside a disc agree there in the official sense, and their
strands over it are official strands with the same ends. -/
theorem exists_strandsOver (hT : T.IsGeneric) (hT' : T'.IsGeneric) {σ : Fin k → T.Strand}
    {σ' : Fin k → T'.Strand} (h : T.AgreeOutsideDisc T' σ σ') :
    ∃ (s w b : ℝ) (hf : Fits T s w b) (hf' : Fits T' s w b) (z : ℝ × ℝ) (r : ℝ)
      (α α' : Fin k → ℝ → ℝ × ℝ × ℝ), 0 < r ∧ T.IsStrandSystem z r σ ∧ T'.IsStrandSystem z r σ' ∧
      StrandsOver (disc (z.1 + s, z.2) r) (openDisc (z.1 + s, z.2) r) (box T hf) (box T' hf') α α' ∧
      (∀ j, RunsOver T s b (σ j) (α j)) ∧ ∀ j, RunsOver T' s b (σ' j) (α' j) := by
  obtain ⟨z, r, hr, hz, hz', hσ, hσ', himg, hends⟩ := h
  obtain ⟨R₁, h₁⟩ := exists_fits T
  obtain ⟨R₂, h₂⟩ := exists_fits T'
  obtain ⟨R, hR⟩ := exists_gt (max (max R₁ R₂) (|z.1| + r))
  have hf := h₁ R (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hR)
  have hf' := h₂ R (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hR)
  have hzR : |z.1| + r < R := (le_max_right _ _).trans_lt hR
  have hag := (agreeOver_iff hf hf' hr).2 ⟨hT, hT', (disc_subset_iff (z := (z.1 + R, z.2)) hr).2
    ⟨by linarith [neg_abs_le z.1], by linarith [le_abs_self z.1], hz, hz'⟩, himg⟩
  have hα' (j : Fin k) : ∃ α, IsStrandOver (disc (z.1 + R, z.2) r) (openDisc (z.1 + R, z.2) r) α ∧
      (path T R R (σ j) 0 = α 0 ∧ path T R R (σ j) 1 = α 1) ∧
      α '' Icc 0 1 = path T' R R (σ' j) '' Icc 0 1 ∧ RunsOver T' R R (σ' j) α := by
    have hj := isStrandOver_path (s := R) hf'.depth_pos hσ' j
    rcases pair_eq_pair_iff.1 (hends j) with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact ⟨_, hj, ⟨by rw [path_zero, path_zero, e₀], by rw [path_one, path_one, e₁]⟩, rfl,
        runsOver_path (hσ'.1 j).1⟩
    · refine ⟨_, hj.reverse, ⟨?_, ?_⟩, image_reverse _, (runsOver_path (hσ'.1 j).1).reverse⟩
      · rw [sub_zero, path_zero, path_one, e₀]
      · rw [sub_self, path_zero, path_one, e₁]
  choose α' hα' hαe hαi hαr using hα'
  refine ⟨R, 2 * R, R, hf, hf', z, r, fun j => path T R R (σ j), α', hr, hσ, hσ', ?_,
    fun j => runsOver_path (hσ.1 j).1, hαr⟩
  have hdisj {T : Tangle n m} (hf : Fits T R (2 * R) R) {σ : Fin k → T.Strand}
      (hσ : T.IsStrandSystem z r σ) {i j : Fin k} (hij : i ≠ j) :
      Disjoint (path T R R (σ i) '' Icc 0 1) (path T R R (σ j) '' Icc 0 1) := by
    rw [path_image (hσ.1 i).1, path_image (hσ.1 j).1,
      disjoint_image_iff (toBox_injective hf.depth_pos)]
    exact hσ.2.2.1 hij
  exact
    { agree := hag
      strand := isStrandOver_path hf.depth_pos hσ
      strand' := hα'
      ends := hαe
      carrier := carrier_inter_disc hf hσ
      carrier' := by
        rw [carrier_inter_disc hf' hσ']
        exact iUnion_congr fun j => (hαi j).symm
      disjoint := fun i j hij => hdisj hf hσ hij
      disjoint' := fun i j hij => by simpa only [hαi] using hdisj hf' hσ' hij }

/-- If there are no crossings over a region, the ends of the strands there have different
projections. -/
theorem StrandsOver.injective_ends {K U : Set (ℝ × ℝ)} {a c a' c' : ℕ} {T : TangleB a c}
    {T' : TangleB a' c'} {α α' : Fin k → ℝ → ℝ × ℝ × ℝ} (h : StrandsOver K U T T' α α')
    (hT : Disjoint T.crossings K) :
    Function.Injective fun p : Fin k × Bool => TangleB.proj (α p.1 (if p.2 then 1 else 0)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ e
  have hI (x : Bool) : (if x then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by cases x <;> simp
  have hmem (i : Fin k) (x : Bool) :
      α i (if x then 1 else 0) ∈ T.carrier ∩ TangleB.proj ⁻¹' K := by
    rw [h.carrier]
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (hI x)⟩
  have e' : α i (if x then 1 else 0) = α j (if y then 1 else 0) := by
    by_contra hne
    exact hT.le_bot ⟨⟨_, (hmem i x).1, _, (hmem j y).1, hne, rfl, e.symm⟩, (hmem i x).2⟩
  obtain rfl : i = j := by
    by_contra hij
    exact (h.disjoint hij).le_bot ⟨mem_image_of_mem _ (hI x), e' ▸ mem_image_of_mem _ (hI y)⟩
  have := (h.strand i).2.1 (hI x) (hI y) e'
  cases x <;> cases y <;> simp_all

/-- Tangles which agree officially outside a disc agree there in the sense of the proofs, if the
ends of their strands have different projections. -/
theorem exists_agreeOutsideDisc (hf : Fits T s w b) (hf' : Fits T' s w b) (hr : 0 < r)
    {α α' : Fin k → ℝ → ℝ × ℝ × ℝ} (h : StrandsOver (disc (z.1 + s, z.2) r)
      (openDisc (z.1 + s, z.2) r) (box T hf) (box T' hf') α α')
    (hends : Function.Injective fun p : Fin k × Bool =>
      TangleB.proj (α p.1 (if p.2 then 1 else 0))) :
    ∃ (σ : Fin k → T.Strand) (σ' : Fin k → T'.Strand), T.IsStrandSystem z r σ ∧
      T'.IsStrandSystem z r σ' ∧ T.AgreeOutsideDisc T' σ σ' ∧ (∀ j, RunsOver T s b (σ j) (α j)) ∧
      ∀ j, RunsOver T' s b (σ' j) (α' j) := by
  obtain ⟨-, -, hd, himg⟩ := (agreeOver_iff hf hf' hr).1 h.agree
  obtain ⟨-, -, hz, hz'⟩ := (disc_subset_iff hr).1 hd
  have hd' : disc (z.1 + s, z.2) r ⊆ univ ×ˢ Ioo 0 1 := hd.trans (prod_mono (subset_univ _) le_rfl)
  have hends' : Function.Injective fun p : Fin k × Bool =>
      TangleB.proj (α' p.1 (if p.2 then 1 else 0)) := by
    convert hends using 3 with p
    rcases p with ⟨j, x⟩
    cases x
    exacts [(h.ends j).1.symm, (h.ends j).2.symm]
  obtain ⟨σ, hσ, hσα⟩ := exists_strandSystem hf hd' h.strand h.disjoint hends h.carrier
  obtain ⟨σ', hσ', hσα'⟩ := exists_strandSystem hf' hd' h.strand' h.disjoint' hends' h.carrier'
  refine ⟨σ, σ', hσ, hσ', ⟨z, r, hr, hz, hz', hσ, hσ', himg, fun j => ?_⟩, hσα, hσα'⟩
  have hinj := toBox_injective (s := s) hf.depth_pos
  refine hinj.image_injective ?_
  rw [image_pair, image_pair]
  rcases (hσα j).ends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
    rcases (hσα' j).ends with ⟨h₀', h₁'⟩ | ⟨h₀', h₁'⟩ <;>
    rw [h₀, h₁, h₀', h₁', (h.ends j).1, (h.ends j).2]
  · exact pair_comm _ _
  · exact pair_comm _ _

/-- The official insertion of a curl, `TangleB.AddsCurl`, over a region `K` with inner part `U` in
place of a rectangle. -/
def AddsCurlOver (K U : Set (ℝ × ℝ)) (positive : Bool) {a c a' c' : ℕ} (T : TangleB a c)
    (T' : TangleB a' c') : Prop :=
  AgreeOver K U T T' ∧ ∃ α α' : ℝ → ℝ × ℝ × ℝ,
    IsStrandOver K U α ∧ IsStrandOver K U α' ∧ α 0 = α' 0 ∧ α 1 = α' 1 ∧
    T.carrier ∩ TangleB.proj ⁻¹' K = α '' Icc 0 1 ∧
    T'.carrier ∩ TangleB.proj ⁻¹' K = α' '' Icc 0 1 ∧
    Disjoint T.crossings K ∧
    ∃ c, T'.crossings ∩ K = {c} ∧ (T'.IsPositiveCrossing c ↔ positive = true)

theorem addsCurl_iff {positive : Bool} {a c : ℕ} {T T' : TangleB a c} :
    TangleB.AddsCurl positive T T' ↔
      ∃ p q, AddsCurlOver (TangleB.rect p q) (TangleB.openRect p q) positive T T' :=
  exists₂_congr fun _ _ => and_congr_left' agreeOutside_iff

/-- A curl move of the proofs is the official insertion of a curl, of some sign, in a round disc. -/
theorem isCurlMove_iff : T.IsCurlMove T' ↔ ∃ (s w b : ℝ) (h : Fits T s w b) (h' : Fits T' s w b)
    (positive : Bool) (z : ℝ × ℝ) (r : ℝ), 0 < r ∧
      AddsCurlOver (disc z r) (openDisc z r) positive (box T h) (box T' h') := by
  constructor
  · rintro ⟨hT, hT', σ, σ', hσσ', hno, p, hp⟩
    obtain ⟨s, w, b, h, h', z, r, α, α', hr, hσ, hσ', hα, -, -⟩ := exists_strandsOver hT hT' hσσ'
    classical
    refine ⟨s, w, b, h, h', decide ((box T' h').IsPositiveCrossing (site T' s σ' 0 p)),
      (z.1 + s, z.2), r, hr, hα.agree, α 0, α' 0, hα.strand 0, hα.strand' 0, (hα.ends 0).1,
      (hα.ends 0).2, ?_, ?_, ?_, site T' s σ' 0 p, ?_, by simp⟩
    · exact hα.carrier.trans (iSup_unique _)
    · exact hα.carrier'.trans (iSup_unique _)
    · rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      intro c hc
      obtain ⟨i, j, q, hq, -⟩ := (mem_crossings_inter_iff h hσ).1 hc
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hno] at hq
      exact hq
    · ext c
      rw [mem_crossings_inter_iff h' hσ', mem_singleton_iff]
      constructor
      · rintro ⟨i, j, q, hq, rfl⟩
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hp] at hq
        rw [Subsingleton.elim i 0, mem_singleton_iff.1 hq]
      · rintro rfl
        exact ⟨0, 0, p, hp.symm.subset rfl, rfl⟩
  · rintro ⟨s, w, b, h, h', positive, z, r, hr, hag, α, α', hα, hα', h₀, h₁, hcar, hcar', hno, c,
      hc, -⟩
    obtain ⟨z, rfl⟩ : ∃ z₀ : ℝ × ℝ, z = (z₀.1 + s, z₀.2) := ⟨(z.1 - s, z.2), by simp⟩
    have hα : StrandsOver (disc (z.1 + s, z.2) r) (openDisc (z.1 + s, z.2) r) (box T h) (box T' h')
        (fun _ : Fin 1 => α) fun _ : Fin 1 => α' :=
      ⟨hag, fun _ => hα, fun _ => hα', fun _ => ⟨h₀, h₁⟩, hcar.trans (iUnion_const _).symm,
        hcar'.trans (iUnion_const _).symm, fun i j hij => absurd (Subsingleton.elim i j) hij,
        fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    obtain ⟨σ, σ', hσ, hσ', hσσ', -, -⟩ :=
      exists_agreeOutsideDisc h h' hr hα (hα.injective_ends hno)
    obtain ⟨hT, hT', -, -⟩ := (agreeOver_iff h h' hr).1 hag
    refine ⟨hT, hT', σ, σ', hσσ', ?_, ?_⟩
    · exact eq_empty_iff_forall_notMem.2 fun p hp =>
        hno.le_bot ((mem_crossings_inter_iff h hσ).2 ⟨0, 0, p, hp, rfl⟩)
    · have hsite {p : ℝ × ℝ} (hp : p ∈ T'.strandCrossings σ' 0 0) : site T' s σ' 0 p = c :=
        hc.subset ((mem_crossings_inter_iff h' hσ').2 ⟨0, 0, p, hp, rfl⟩)
      obtain ⟨i, j, p, hp, -⟩ := (mem_crossings_inter_iff h' hσ').1 (hc.symm.subset rfl)
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hp
      exact ⟨p, subset_antisymm (fun q hq =>
        injOn_site h' hT' hσ' 0 0 hq hp ((hsite hq).trans (hsite hp).symm)) (by simpa using hp)⟩

end Published2.Links.TangleBox
