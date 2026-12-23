/-
Two ways to say that a Whitney disc is in general position.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.WhitneyPosition
import Canon.Lemmas.Links3.FourManifold.ModelWhitneyDisc
import Canon.Published3.FourManifold.GenericWhitneyDisc

/-!
# Whitney discs in general position, in two ways

A Whitney disc of two surfaces is in general position to a family of surfaces when only two sheets
of the disc and the surfaces meet in its points, inside it only finitely often and transversally.
The other notion says of an immersed model disc how it lies to two sets, which contain its edges.
Sets do not see how often a surface passes through a point, nor transversality, and triple points
of the disc are allowed.  With these conditions added, the two notions agree, for sets which are the
unions of two classes of surfaces.

## Main definitions and results

* `Published3.Links.WhitneyPosition.model`: the coordinates in which the model discs agree.
* `Published3.Links.WhitneyPosition.isGenericWhitneyDisc_iff`: the two notions agree.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.WhitneyPosition

open TopologicalFour Published3.FourManifold DiscEmbedding HandleCalculus.Wall

/-- The coordinates in which the two models of a Whitney disc agree. -/
def model : Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) (ℂ × ℂ) ((ℝ × ℝ × ℝ) × ℝ) ∞ where
  toFun z := ((z.1.re, z.2.re, z.2.im), -z.1.im)
  invFun x := (⟨x.1.1, -x.2⟩, ⟨x.1.2.1, x.1.2.2⟩)
  left_inv z := by simp
  right_inv x := by simp
  contMDiff_toFun := by
    refine ContDiff.contMDiff ?_
    have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have h3 : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h4 : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    exact (h1.prodMk (h3.prodMk h4)).prodMk h2.neg
  contMDiff_invFun := by
    refine ContDiff.contMDiff ?_
    refine (Complex.equivRealProdCLM.symm.contDiff.comp
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1.1, -x.2)) (by fun_prop)).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1.2.1, x.1.2.2)) (by fun_prop))

section

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- Near a point over which it has one sheet, a closed family of surfaces is just this sheet. -/
theorem eventually_mem_sheet {g : X → M} (hg : IsClosedMap g) {K : Set X} (hK : IsClosed K)
    {e : ℝ × ℝ → X} {s : ℝ × ℝ → ℂ × ℂ} {q : ℂ × ℂ → M} {a₀ : ℝ × ℝ} (hs : ContinuousAt s a₀)
    (he₀ : 𝓝 (e a₀) ≤ map e (𝓝 a₀)) (he : ∀ᶠ a in 𝓝 a₀, g (e a) = q (s a)) {V : Set (ℂ × ℂ)}
    (hV : V ∈ 𝓝 (s a₀)) (hinj : InjOn q V) (hq : ContinuousAt q (s a₀))
    (hsub : ∀ x ∈ K, g x = q (s a₀) → x = e a₀) {T : Set (ℂ × ℂ)} (hT : ∀ a, s a ∈ T) :
    ∀ᶠ p in 𝓝 (s a₀), q p ∈ g '' K → p ∈ T := by
  obtain ⟨U, hU, hUo, hUa⟩ := mem_nhds_iff.1
    (he₀ (image_mem_map (inter_mem he (hs hV))))
  have h2 : (g '' (K \ U))ᶜ ∈ 𝓝 (q (s a₀)) := by
    refine (hg _ (hK.sdiff hUo)).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, hxa⟩
    exact hx.2 (hsub x hx.1 hxa ▸ hUa)
  filter_upwards [hq h2, hV] with p hp hpV
  rintro ⟨x, hxK, hx⟩
  have hxU : x ∈ U := by_contra fun hxU => hp ⟨x, ⟨hxK, hxU⟩, hx⟩
  obtain ⟨a, ⟨ha, haV⟩, rfl⟩ := hU hxU
  rw [hinj hpV haV (hx.symm.trans ha)]
  exact hT a

end

/-- Three cardinalities with a finite sum are finite. -/
theorem exists_nat {a b c : ℕ∞} {n : ℕ} (h : a + (b + c) ≤ n) :
    ∃ i j l : ℕ, a = i ∧ b = j ∧ c = l ∧ i + (j + l) ≤ n := by
  have h1 : ∀ x ≤ a + (b + c), x ≠ ⊤ := fun x hx =>
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (hx.trans h)
  lift a to ℕ using h1 _ le_self_add
  lift b to ℕ using h1 _ (le_self_add.trans le_add_self)
  lift c to ℕ using h1 _ (le_add_self.trans le_add_self)
  exact ⟨a, b, c, rfl, rfl, rfl, mod_cast h⟩

/-- When three cardinalities, the last positive, have a sum of at most two. -/
theorem add_le_two_iff {a b c : ℕ∞} (hc : 1 ≤ c) : a + (b + c) ≤ 2 ↔ (a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 2) ∧
    (1 ≤ a → ¬1 ≤ b ∧ c ≤ 1) ∧ (1 ≤ b → c ≤ 1) := by
  constructor
  · intro h
    obtain ⟨i, j, l, rfl, rfl, rfl, h⟩ := exists_nat (n := 2) h
    norm_cast at *
    lia
  · rintro ⟨⟨ha, hb, hc'⟩, h⟩
    obtain ⟨i, j, l, rfl, rfl, rfl, -⟩ := exists_nat (n := 4)
      ((add_le_add ha (add_le_add hb hc')).trans (by norm_num))
    norm_cast at *
    lia

/-- When three cardinalities, the last positive, do not have sum one. -/
theorem add_ne_one_iff {a b c : ℕ∞} (hc : 1 ≤ c) :
    a + (b + c) ≠ 1 ↔ 1 ≤ a ∨ 1 ≤ b ∨ ¬c ≤ 1 := by
  rw [← not_iff_not, not_ne_iff]
  constructor
  · intro h
    obtain ⟨i, j, l, rfl, rfl, rfl, -⟩ := exists_nat (n := 1) h.le
    norm_cast at *
    lia
  · intro h
    simp only [not_or, not_le, Order.lt_one_iff] at h
    rw [h.1, h.2.1, zero_add, zero_add, le_antisymm (not_lt.1 h.2.2) hc]

/-- Three positive cardinalities with a sum of at most three are one. -/
theorem le_one_of_add_le_three {a b c : ℕ∞} (h : a + (b + c) ≤ 3) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 := by
  obtain ⟨i, j, l, rfl, rfl, rfl, h⟩ := exists_nat (n := 3) h
  norm_cast at *
  lia

variable {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] {HS : Type*}
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)] [∀ i, ChartedSpace HS (S i)]

/-- The sheets over a point of the surfaces with index in a set. -/
def sheetsOver (f : ∀ i, S i → M) (A : Set ι) (x : M) : Set (Σ i, S i) :=
  {s | s.1 ∈ A ∧ f s.1 s.2 = x}

variable {f : ∀ i, S i → M} {i j : ι} {p p' : S i × S j} (W : WhitneyDisc IS IS I (f i) (f j) p p')

/-- The sheets through a point are those of the surfaces, in two classes, and those of the disc. -/
theorem encard_sheets (A : Set ι) (z : ℝ × ℝ) :
    (sheetMap f W ⁻¹' {discMap f W z}).encard = (sheetsOver f A (discMap f W z)).encard +
      ((sheetsOver f Aᶜ (discMap f W z)).encard +
        (bigon ∩ discMap f W ⁻¹' {discMap f W z}).encard) := by
  have h : sheetMap f W ⁻¹' {discMap f W z} =
      Sum.inl '' (sheetsOver f A (discMap f W z) ∪ sheetsOver f Aᶜ (discMap f W z)) ∪
        Sum.inr '' ((fun y : bigon => discMap f W y) ⁻¹' {discMap f W z}) := by
    ext s
    rcases s with s | y
    · simp [sheetMap, sheetsOver, ← or_and_right, em]
    · simp [sheetMap]
  rw [h, encard_union_eq, Sum.inl_injective.encard_image, Sum.inr_injective.encard_image,
    encard_union_eq, add_assoc, ← Subtype.val_injective.encard_image]
  · congr 3
    ext y
    simp [and_comm]
  · exact disjoint_left.2 fun s hs hs' => hs'.1 hs.1
  · rw [disjoint_iff_forall_ne]
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    simp at h

/-- The point of the one model disc at a point of the other. -/
def discPoint : ℝ × ℝ ≃ₜ ℂ where
  toFun z := ⟨z.1, -z.2⟩
  invFun w := (w.re, -w.im)
  left_inv z := by simp
  right_inv w := by simp
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk continuous_snd.neg)
  continuous_invFun := Complex.continuous_re.prodMk Complex.continuous_im.neg

/-- The two model discs agree. -/
theorem discPoint_mem {z : ℝ × ℝ} : discPoint z ∈ whitneyDisc ↔ z ∈ bigon := by
  have h : discPoint z = ⟨z.1, -z.2⟩ := rfl
  simp only [h, whitneyDisc, bigon, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The interiors of the two model discs agree. -/
theorem discPoint_mem_interior {z : ℝ × ℝ} :
    discPoint z ∈ interior whitneyDisc ↔ z ∈ interior bigon := by
  rw [← mem_preimage, discPoint.preimage_interior]
  exact iff_of_eq (congrArg (z ∈ interior ·) (ext fun z => discPoint_mem))

/-- The first edges of the two model discs agree. -/
theorem discPoint_mem_bottomEdge {z : ℝ × ℝ} :
    discPoint z ∈ bottomEdge ↔ z ∈ bigon ∧ z.2 = 0 :=
  and_congr discPoint_mem neg_eq_zero

/-- The second edges of the two model discs agree. -/
theorem discPoint_mem_topEdge {z : ℝ × ℝ} :
    discPoint z ∈ topEdge ↔ z ∈ bigon ∧ z.2 = z.1 ^ 2 - 1 :=
  and_congr discPoint_mem (by
    change -z.2 = 1 - z.1 ^ 2 ↔ _
    constructor <;> intro h <;> linarith)

/-- The Whitney disc in the other coordinates. -/
theorem apply_discPoint (z : ℝ × ℝ) : (W.toFun ∘ model) (discPoint z, 0) = discMap f W z := by
  change W.toFun ((z.1, 0, 0), - -z.2) = _
  rw [neg_neg]
  rfl

/-- A point of the disc is single when the disc has one sheet there. -/
theorem single_iff {z : ℝ × ℝ} (hz : z ∈ bigon) :
    (∀ d ∈ whitneyPlate, (W.toFun ∘ model) d = (W.toFun ∘ model) (discPoint z, 0) →
      d = (discPoint z, 0)) ↔ (bigon ∩ discMap f W ⁻¹' {discMap f W z}).encard ≤ 1 := by
  rw [encard_le_one_iff]
  constructor
  · intro h
    have h1 : ∀ y ∈ bigon ∩ discMap f W ⁻¹' {discMap f W z}, y = z := fun y hy =>
      discPoint.injective (congrArg Prod.fst (h (discPoint y, 0) ⟨discPoint_mem.2 hy.1, rfl⟩
        ((apply_discPoint W y).trans (hy.2.trans (apply_discPoint W z).symm))))
    exact fun x y hx hy => (h1 x hx).trans (h1 y hy).symm
  · rintro h ⟨w, v⟩ ⟨hw, rfl⟩ hd
    obtain ⟨y, rfl⟩ := discPoint.surjective w
    rw [h y z ⟨discPoint_mem.1 hw, (apply_discPoint W y).symm.trans
      (hd.trans (apply_discPoint W z))⟩ ⟨hz, rfl⟩]

/-- Over the first arc the first surface has a sheet. -/
theorem apply_stripA {z : ℝ × ℝ} (hz : z ∈ bigon) (h : z.2 = 0) :
    f i (W.stripA (z.1, 0)) = discMap f W z := by
  obtain ⟨t, r⟩ := z
  obtain rfl : r = 0 := h
  have h1 : t ^ 2 - 1 ≤ 0 := hz.1
  exact (W.eq_plane _
    (W.arcA_subset t (abs_le.1 ((sq_le_one_iff_abs_le_one t).1 (by linarith))))).2

/-- Over the second arc the second surface has a sheet. -/
theorem apply_stripB {z : ℝ × ℝ} (hz : z ∈ bigon) (h : z.2 = z.1 ^ 2 - 1) :
    f j (W.stripB (z.1, 0)) = discMap f W z := by
  obtain ⟨t, r⟩ := z
  obtain rfl : r = t ^ 2 - 1 := h
  have h1 : t ^ 2 - 1 ≤ 0 := hz.2
  exact (W.eq_bentPlane _
    (W.arcB_subset t (abs_le.1 ((sq_le_one_iff_abs_le_one t).1 (by linarith))))).2

/-- The disc is locally injective at its edge. -/
theorem exists_injOn : ∃ V, IsOpen V ∧ (∀ z ∈ bigon, z.2 = 0 ∨ z.2 = z.1 ^ 2 - 1 →
    (discPoint z, 0) ∈ V) ∧ InjOn (W.toFun ∘ model) V := by
  obtain ⟨V, hV, h1, h2⟩ := W.exists_injOn
  refine ⟨model ⁻¹' V, hV.preimage model.continuous, ?_,
    h2.comp model.injective.injOn (mapsTo_preimage _ _)⟩
  rintro ⟨t, r⟩ ⟨h3, h4⟩ h5
  have h6 : t ∈ Icc (-1 : ℝ) 1 := by
    refine abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ?_)
    simp only at h3 h4
    linarith
  have h7 : ((t, 0, 0), r) ∈ V := by
    rcases h5 with h5 | h5
    · exact (show r = 0 from h5) ▸ (h1 t h6).1
    · exact (show r = t ^ 2 - 1 from h5) ▸ (h1 t h6).2
  change ((t, 0, 0), - -r) ∈ V
  rwa [neg_neg]

/-- The model is continuous at the points of the disc. -/
theorem continuousAt {z : ℝ × ℝ} (hz : z ∈ bigon) :
    ContinuousAt (W.toFun ∘ model) (discPoint z, 0) := by
  refine ContinuousAt.comp (W.isLocalDiffeomorphAt _ ?_).contMDiffAt.continuousAt
    model.continuous.continuousAt
  change ((z.1, 0, 0), - -z.2) ∈ _
  rw [neg_neg]
  exact W.bigon_subset _ _ hz.1 hz.2

omit [TopologicalSpace M] [∀ i, TopologicalSpace (S i)] in
/-- A point is on the surfaces with index in a set when they have a sheet over it. -/
theorem mem_iUnion_iff {A : Set ι} {x : M} :
    x ∈ ⋃ l ∈ A, range (f l) ↔ 1 ≤ (sheetsOver f A x).encard := by
  rw [one_le_encard_iff_nonempty]
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨l, hl, y, hy⟩ => ⟨⟨l, y⟩, hl, hy⟩, fun ⟨⟨l, y⟩, hl, hy⟩ => ⟨l, hl, y, hy⟩⟩

/-- Near a point over which they have one sheet, the surfaces with index in a set are this sheet. -/
theorem eventually_mem (hf : IsClosedMap fun s : Σ l, S l => f s.1 s.2) {A : Set ι} {l : ι}
    (hl : l ∈ A) {e : OpenPartialHomeomorph (ℝ × ℝ) (S l)} {s : ℝ × ℝ → ℂ × ℂ} (hs : Continuous s)
    {z : ℝ × ℝ} (hz : z ∈ bigon) (he₀ : (z.1, 0) ∈ e.source) (hs₀ : s (z.1, 0) = (discPoint z, 0))
    (he : ∀ a ∈ e.source, f l (e a) = (W.toFun ∘ model) (s a))
    (hz' : z.2 = 0 ∨ z.2 = z.1 ^ 2 - 1)
    (h1 : (sheetsOver f A (discMap f W z)).encard ≤ 1) {T : Set (ℂ × ℂ)} (hT : ∀ a, s a ∈ T) :
    ∀ᶠ p in 𝓝 ((discPoint z, 0) : ℂ × ℂ),
      (W.toFun ∘ model) p ∈ ⋃ l ∈ A, range (f l) → p ∈ T := by
  obtain ⟨V, hV, hzV, hinj⟩ := exists_injOn W
  have h2 := hzV z hz hz'
  have h3 := continuousAt W hz
  rw [← apply_discPoint W] at h1
  rw [← hs₀] at h1 h2 h3 ⊢
  have h4 := eventually_mem_sheet hf (K := Sigma.fst ⁻¹' A)
    (isClosed_sigma_iff.2 fun m => isClosed_const (p := m ∈ A))
    (e := fun a => ⟨l, e a⟩) (a₀ := (z.1, 0)) hs.continuousAt ?_
    (eventually_of_mem (e.open_source.mem_nhds he₀) he) (hV.mem_nhds h2) hinj h3
    (fun x hx hxa => encard_le_one_iff.1 h1 _ _ ⟨hx, hxa⟩ ⟨hl, he _ he₀⟩) hT
  · filter_upwards [h4] with p hp hpA
    obtain ⟨m, hm, y, hy⟩ := mem_iUnion₂.1 hpA
    exact hp ⟨⟨m, y⟩, hm, hy⟩
  · rw [Sigma.nhds_mk, ← e.map_nhds_eq he₀, map_map]
    rfl

/-- Near the first arc, the surfaces of the first class are just the sheet there. -/
theorem bottom_sheet (hf : IsClosedMap fun s : Σ l, S l => f s.1 s.2) {A : Set ι} (hi : i ∈ A)
    {z : ℝ × ℝ} (hz : z ∈ bigon) (h : z.2 = 0)
    (h1 : (sheetsOver f A (discMap f W z)).encard ≤ 1) :
    ∀ᶠ p in 𝓝 ((discPoint z, 0) : ℂ × ℂ),
      (W.toFun ∘ model) p ∈ ⋃ l ∈ A, range (f l) → p ∈ sheet := by
  refine eventually_mem W hf hi (e := W.stripA) (s := fun a => model.symm ((a.1, a.2, 0), 0))
    (model.symm.continuous.comp (by fun_prop)) hz ?_ ?_ (fun a ha => ?_) (Or.inl h) h1
    fun a => ⟨neg_zero, rfl⟩
  · exact W.arcA_subset _ (abs_le.1 ((sq_le_one_iff_abs_le_one z.1).1 (by linarith [hz.1])))
  · obtain ⟨t, r⟩ := z
    obtain rfl : r = 0 := h
    rfl
  · rw [(W.eq_plane a ha).2, comp_apply, model.apply_symm_apply]

/-- Near the second arc, the surfaces of the second class are just the sheet there. -/
theorem top_sheet (hf : IsClosedMap fun s : Σ l, S l => f s.1 s.2) {A : Set ι} (hj : j ∈ A)
    {z : ℝ × ℝ} (hz : z ∈ bigon) (h : z.2 = z.1 ^ 2 - 1)
    (h1 : (sheetsOver f A (discMap f W z)).encard ≤ 1) :
    ∀ᶠ p in 𝓝 ((discPoint z, 0) : ℂ × ℂ),
      (W.toFun ∘ model) p ∈ ⋃ l ∈ A, range (f l) → p ∈ sheet' := by
  refine eventually_mem W hf hj (e := W.stripB)
    (s := fun a => model.symm ((a.1, 0, a.2), a.1 ^ 2 - 1))
    (model.symm.continuous.comp (by fun_prop)) hz ?_ ?_ (fun a ha => ?_) (Or.inr h) h1
    fun a => ⟨neg_sub (a.1 ^ 2) 1, rfl⟩
  · exact W.arcB_subset _ (abs_le.1 ((sq_le_one_iff_abs_le_one z.1).1 (by linarith [hz.2])))
  · obtain ⟨t, r⟩ := z
    obtain rfl : r = t ^ 2 - 1 := h
    rfl
  · rw [(W.eq_bentPlane a ha).2, comp_apply, model.apply_symm_apply]

/-- Let closed surfaces be given in two classes, and a Whitney disc of two of them from different
classes.  It is in general position to the surfaces exactly when it is in Whitney position to the
unions of the two classes, each class passes at most once and the disc at most twice through a point
of the disc, and other sheets are transverse to the open disc. -/
theorem isGenericWhitneyDisc_iff (hf : IsClosedMap fun s : Σ l, S l => f s.1 s.2) {A : Set ι}
    (hi : i ∈ A) (hj : j ∈ Aᶜ) :
    IsGenericWhitneyDisc f W ↔
      IsWhitneyPosition I (W.toFun ∘ model) (model ⁻¹' W.domain) (⋃ l ∈ A, range (f l))
        (⋃ l ∈ Aᶜ, range (f l)) ∧
      (∀ z ∈ bigon, (sheetsOver f A (discMap f W z)).encard ≤ 1 ∧
        (sheetsOver f Aᶜ (discMap f W z)).encard ≤ 1 ∧
        (bigon ∩ discMap f W ⁻¹' {discMap f W z}).encard ≤ 2) ∧
      ∀ z : bigon, (z : ℝ × ℝ) ∈ interior bigon → ∀ s, s ≠ Sum.inr z →
        sheetMap f W s = discMap f W z →
          sheetTangent f W s ⊔ sheetTangent f W (Sum.inr z) = ⊤ := by
  have hc : ∀ z ∈ bigon, 1 ≤ (bigon ∩ discMap f W ⁻¹' {discMap f W z}).encard := fun z hz =>
    one_le_encard_iff_nonempty.2 ⟨z, hz, rfl⟩
  have ha : ∀ z ∈ bigon, z.2 = 0 → 1 ≤ (sheetsOver f A (discMap f W z)).encard := fun z hz h =>
    one_le_encard_iff_nonempty.2 ⟨⟨i, _⟩, hi, apply_stripA W hz h⟩
  have hb : ∀ z ∈ bigon, z.2 = z.1 ^ 2 - 1 → 1 ≤ (sheetsOver f Aᶜ (discMap f W z)).encard :=
    fun z hz h => one_le_encard_iff_nonempty.2 ⟨⟨j, _⟩, hj, apply_stripB W hz h⟩
  have hl : ∀ z, (W.toFun ∘ model) (discPoint z, 0) ∈ ⋃ l ∈ A, range (f l) ↔
      1 ≤ (sheetsOver f A (discMap f W z)).encard := fun z => by
    rw [apply_discPoint, mem_iUnion_iff]
  have hr : ∀ z, (W.toFun ∘ model) (discPoint z, 0) ∈ ⋃ l ∈ Aᶜ, range (f l) ↔
      1 ≤ (sheetsOver f Aᶜ (discMap f W z)).encard := fun z => by
    rw [apply_discPoint, mem_iUnion_iff]
  have hcorner : ∀ z ∈ bigon, z.1 ^ 2 = 1 → z.2 = 0 ∧ z.2 = z.1 ^ 2 - 1 := fun z hz h => by
    have h1 := hz.1
    have h2 := hz.2
    constructor <;> linarith
  constructor
  · intro h
    have hfin := h.finite
    simp only [encard_sheets W A] at hfin
    have hpt : ∀ z ∈ bigon, (sheetsOver f A (discMap f W z)).encard ≤ 1 ∧
        (sheetsOver f Aᶜ (discMap f W z)).encard ≤ 1 ∧
        (bigon ∩ discMap f W ⁻¹' {discMap f W z}).encard ≤ 2 ∧
        (1 ≤ (sheetsOver f A (discMap f W z)).encard ∨
          1 ≤ (sheetsOver f Aᶜ (discMap f W z)).encard →
            (bigon ∩ discMap f W ⁻¹' {discMap f W z}).encard ≤ 1) ∧
        (1 ≤ (sheetsOver f A (discMap f W z)).encard →
          1 ≤ (sheetsOver f Aᶜ (discMap f W z)).encard → z.1 ^ 2 = 1) := by
      intro z hz
      have h1 := h.encard_le z hz
      rw [encard_sheets W A] at h1
      split_ifs at h1 with h2
      · have h3 := hcorner z hz h2
        obtain ⟨h4, h5, h6⟩ := le_one_of_add_le_three h1 (ha z hz h3.1) (hb z hz h3.2) (hc z hz)
        exact ⟨h4, h5, h6.trans one_le_two, fun _ => h6, fun _ _ => h2⟩
      · obtain ⟨⟨h4, h5, h6⟩, h7, h8⟩ := (add_le_two_iff (hc z hz)).1 h1
        exact ⟨h4, h5, h6, fun h => h.elim (fun h => (h7 h).2) h8, fun h h' => absurd h' (h7 h).1⟩
    refine ⟨⟨W.isOpen_domain.preimage model.continuous, fun p hp =>
      (model.isLocalDiffeomorph p).comp _ _ (W.isLocalDiffeomorphAt _ hp), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun z hz => ⟨(hpt z hz).1, (hpt z hz).2.1, (hpt z hz).2.2.1⟩,
      h.transverse⟩
    · rintro ⟨w, v⟩ ⟨hw, rfl⟩
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      have hz := discPoint_mem.1 hw
      change ((z.1, 0, 0), - -z.2) ∈ W.domain
      rw [neg_neg]
      exact W.bigon_subset _ _ hz.1 hz.2
    · intro w hw
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      obtain ⟨hz, h0⟩ := discPoint_mem_bottomEdge.1 hw
      exact (hl z).2 (ha z hz h0)
    · intro w hw
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      obtain ⟨hz, h0⟩ := discPoint_mem_bottomEdge.1 hw
      exact bottom_sheet W hf hi hz h0 (hpt z hz).1
    · intro w hw hg
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      obtain ⟨hz, h0⟩ := discPoint_mem_bottomEdge.1 hw
      exact discPoint_mem_topEdge.2
        ⟨hz, (hcorner z hz ((hpt z hz).2.2.2.2 (ha z hz h0) ((hr z).1 hg))).2⟩
    · intro w hw
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      obtain ⟨hz, h0⟩ := discPoint_mem_topEdge.1 hw
      exact (hr z).2 (hb z hz h0)
    · intro w hw
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      obtain ⟨hz, h0⟩ := discPoint_mem_topEdge.1 hw
      exact top_sheet W hf hj hz h0 (hpt z hz).2.1
    · intro w hw hg
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      obtain ⟨hz, h0⟩ := discPoint_mem_topEdge.1 hw
      exact discPoint_mem_bottomEdge.2
        ⟨hz, (hcorner z hz ((hpt z hz).2.2.2.2 ((hl z).1 hg) (hb z hz h0))).1⟩
    · intro w hw
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      rcases hw with hw | hw
      · obtain ⟨hz, h0⟩ := discPoint_mem_bottomEdge.1 hw
        exact (single_iff W hz).2 ((hpt z hz).2.2.2.1 (Or.inl (ha z hz h0)))
      · obtain ⟨hz, h0⟩ := discPoint_mem_topEdge.1 hw
        exact (single_iff W hz).2 ((hpt z hz).2.2.2.1 (Or.inr (hb z hz h0)))
    · refine (hfin.image discPoint).subset ?_
      rintro w ⟨hw, hw'⟩
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      have hz := discPoint_mem_interior.1 hw
      exact ⟨z, ⟨hz, (add_ne_one_iff (hc z (interior_subset hz))).2 (Or.inl ((hl z).1 hw'))⟩, rfl⟩
    · refine (hfin.image discPoint).subset ?_
      rintro w ⟨hw, hw'⟩
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      have hz := discPoint_mem_interior.1 hw
      exact ⟨z, ⟨hz, (add_ne_one_iff (hc z (interior_subset hz))).2
        (Or.inr (Or.inl ((hr z).1 hw')))⟩, rfl⟩
    · refine (hfin.image discPoint).subset ?_
      rintro w ⟨hw, d, hd, hqd, hne⟩
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      have hz := discPoint_mem_interior.1 hw
      exact ⟨z, ⟨hz, (add_ne_one_iff (hc z (interior_subset hz))).2
        (Or.inr (Or.inr fun h1 => hne ((single_iff W (interior_subset hz)).2 h1 d hd hqd)))⟩, rfl⟩
    · intro w hw hwf hwk
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      have hz := discPoint_mem_interior.1 hw
      have h1 := hcorner z (interior_subset hz)
        ((hpt z (interior_subset hz)).2.2.2.2 ((hl z).1 hwf) ((hr z).1 hwk))
      have h2 : z ∈ {z : ℝ × ℝ | z.1 ^ 2 - 1 < z.2 ∧ z.2 < 0} := interior_bigon ▸ hz
      exact h2.2.ne h1.1
    · intro w hw hw'
      obtain ⟨z, rfl⟩ := discPoint.surjective w
      have hz := interior_subset (discPoint_mem_interior.1 hw)
      exact (single_iff W hz).2 ((hpt z hz).2.2.2.1 (hw'.imp (hl z).1 (hr z).1))
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun z hz => ?_, ?_, h2⟩
    · rw [encard_sheets W A]
      obtain ⟨h3, h4, h5⟩ := h1 z hz
      have h6 : z.2 = 0 → (bigon ∩ discMap f W ⁻¹' {discMap f W z}).encard ≤ 1 := fun h0 =>
        (single_iff W hz).1 (h.edge_single _ (Or.inl (discPoint_mem_bottomEdge.2 ⟨hz, h0⟩)))
      split_ifs with h7
      · exact (add_le_add h3 (add_le_add h4 (h6 (hcorner z hz h7).1))).trans (by norm_num)
      refine (add_le_two_iff (hc z hz)).2 ⟨⟨h3, h4, h5⟩, ?_⟩
      by_cases h8 : z.2 = 0
      · refine ⟨fun _ => ⟨fun h9 => h7 ?_, h6 h8⟩, fun _ => h6 h8⟩
        have h10 := (discPoint_mem_topEdge.1 (h.bottom_corner _
          (discPoint_mem_bottomEdge.2 ⟨hz, h8⟩) ((hr z).2 h9))).2
        linarith
      by_cases h9 : z.2 = z.1 ^ 2 - 1
      · have h10 := discPoint_mem_topEdge.2 ⟨hz, h9⟩
        exact ⟨fun h11 => absurd (discPoint_mem_bottomEdge.1 (h.top_corner _ h10 ((hl z).2 h11))).2
          h8, fun _ => (single_iff W hz).1 (h.edge_single _ (Or.inr h10))⟩
      have h10 : discPoint z ∈ interior whitneyDisc :=
        mem_interior_whitneyDisc (discPoint_mem.2 hz) (fun h => h8 (discPoint_mem_bottomEdge.1 h).2)
          fun h => h9 (discPoint_mem_topEdge.1 h).2
      exact ⟨fun h11 => ⟨fun h12 => h.notMem_both _ h10 ((hl z).2 h11) ((hr z).2 h12),
        (single_iff W hz).1 (h.single _ h10 (Or.inl ((hl z).2 h11)))⟩,
        fun h11 => (single_iff W hz).1 (h.single _ h10 (Or.inr ((hr z).2 h11)))⟩
    · refine (((h.finite_left.union h.finite_right).union h.finite_double).preimage
        discPoint.injective.injOn).subset ?_
      rintro z ⟨hz, hne⟩
      have hz' := interior_subset hz
      have h3 := discPoint_mem_interior.2 hz
      rw [encard_sheets W A, add_ne_one_iff (hc z hz')] at hne
      rcases hne with hne | hne | hne
      · exact Or.inl (Or.inl ⟨h3, (hl z).2 hne⟩)
      · exact Or.inl (Or.inr ⟨h3, (hr z).2 hne⟩)
      · refine Or.inr ⟨h3, ?_⟩
        by_contra h4
        push Not at h4
        exact hne ((single_iff W hz').1 h4)

end Published3.Links.WhitneyPosition
