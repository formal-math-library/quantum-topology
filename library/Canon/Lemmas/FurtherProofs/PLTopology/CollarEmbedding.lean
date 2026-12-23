import Canon.Lemmas.FurtherProofs.PLTopology.HalfBicollar
import Canon.Lemmas.StatementNotions.PLTopology.Covers

/-!
# Manifolds with outer collars

A compact piecewise-linear manifold `V` is embedded in another one `V'` such that the rest of `V'`
is an outer collar: it is fibred in intervals that start at the boundary points of `V`.

## Main definitions

* `PLTopology.CollarEmbedding V V'`: the embeddings with an outer collar.
* `PLTopology.HalfBicollar.collarEmbedding`: pushing a manifold inwards along a half bicollar.
* `PLTopology.CollarEmbedding.trans`: the composite of two embeddings.

## Main results

* `PLTopology.CollarEmbedding.IsFull.exists_homeo`: all collars of positive height are the same.
-/

open Set Filter Topology PLBlob
open scoped Manifold

noncomputable section

namespace PLTopology

variable {k : ℕ}

/-- The manifold `V'` is `V` with an outer collar: every point of `V'` lies at a height `level` over
a point `proj` of `V`, and only over boundary points there are points of positive height. -/
structure CollarEmbedding (V V' : Manifold (k + 1)) where
  /-- The embedding. -/
  incl : V → V'
  /-- The projection along the collar. -/
  proj : V' → V
  /-- The height in the collar. -/
  level : V' → ℝ
  /-- The upper ends of the intervals of the collar. -/
  top : V.boundary → V'.boundary
  isPL_incl : IsPL incl
  isPL_proj : IsPL proj
  isPL_level : PL.IsPLMap 𝓘(ℝ, ℝ) level
  isPL_top : IsPL top
  proj_incl : ∀ v, proj (incl v) = v
  level_incl : ∀ v, level (incl v) = 0
  proj_top : ∀ b, proj (V'.incl (top b)) = V.incl b
  top_surjective : Function.Surjective top
  ext : ∀ {v w}, proj v = proj w → level v = level w → v = w
  level_nonneg : ∀ v, 0 ≤ level v
  exists_incl_eq : ∀ v, level v ≠ 0 →
    ∃ b, V.incl b = proj v ∧ level v ≤ level (V'.incl (top b))
  exists_eq : ∀ b, ∀ t ∈ Icc 0 (level (V'.incl (top b))), ∃ v, proj v = V.incl b ∧ level v = t

namespace HalfBicollar

variable {M : Manifold (k + 1)} (H : HalfBicollar M)

theorem isPL_proj : IsPL H.proj := by
  have h : IsPL fun p : {p : (Fin H.seam.ambientDim → ℝ) × ℝ |
      ∃ h : p.1 ∈ H.seam.carrier, p.2 ∈ Icc 0 (H.height ⟨p.1, h⟩)} ↦
        (⟨p.1.1, p.2.choose⟩ : H.seam) :=
    isPL_of_affine (by fun_prop) (LinearMap.fst ℝ _ _).toAffineMap fun _ ↦ rfl
  exact (isPL_iff_val fun d ↦ H.chart_fst d).1 (h.comp H.chart.isPL)

theorem isPL_level : PL.IsPLMap 𝓘(ℝ, ℝ) H.level := by
  have h : IsPL fun p : {p : (Fin H.seam.ambientDim → ℝ) × ℝ |
      ∃ h : p.1 ∈ H.seam.carrier, p.2 ∈ Icc 0 (H.height ⟨p.1, h⟩)} ↦
        (⟨p.1.2, trivial⟩ : (univ : Set ℝ)) :=
    isPL_of_affine (by fun_prop) (LinearMap.snd ℝ _ _).toAffineMap fun _ ↦ rfl
  exact h.comp H.chart.isPL

theorem incl_base_eq_collar (y : H.seam) : M.incl (H.base y) =
    H.collar (H.point y (H.height y) (right_mem_Icc.2 (H.height_nonneg y))) := by
  rw [H.incl_base]
  exact congrArg H.incl (HalfBicollar.ext (by simp) (by simp))

/-- Maps that are given on the pushed manifold and on the collar. -/
theorem exists_retraction : ∃ (p : M → M) (t : M → ℝ), IsPL p ∧ PL.IsPLMap 𝓘(ℝ, ℝ) t ∧
    (∀ m, p (H.push m) = m ∧ t (H.push m) = 0) ∧
      ∀ d, p (H.collar d) = M.incl (H.base (H.proj d)) ∧ t (H.collar d) = H.level d := by
  obtain ⟨p, hp, h1, h2⟩ := H.isCover.exists_desc isPL_id
    (M.isPL_incl.comp (H.isCover.isPL_seam_left.comp H.isPL_proj)) fun y ↦ by
      simp [H.incl_bottom]
  have h0 : IsPL fun _ : M ↦ (⟨0, trivial⟩ : (univ : Set ℝ)) :=
    isPL_of_affine continuous_const (.const ℝ _ 0) fun _ ↦ rfl
  obtain ⟨t, ht, h3, h4⟩ := H.isCover.exists_desc (Q := univ) h0 (g := fun d ↦ ⟨H.level d, trivial⟩)
    H.isPL_level fun y ↦ by simp [H.incl_bottom]
  exact ⟨p, fun m ↦ t m, hp, ht, fun m ↦ ⟨h1 m, congrArg Subtype.val (h3 m)⟩,
    fun d ↦ ⟨h2 d, congrArg Subtype.val (h4 d)⟩⟩

/-- Pushing a manifold inwards along a half bicollar. -/
def collarEmbedding : CollarEmbedding M M :=
  have h := H.exists_retraction.choose_spec.choose_spec
  have htop (b : M.boundary) (hb : b ∉ range H.base) :
      H.exists_retraction.choose (M.incl b) = M.incl b ∧
        H.exists_retraction.choose_spec.choose (M.incl b) = 0 := by
    have h1 := h.2.2.1 (M.incl b)
    rwa [H.push_boundary hb] at h1
  have hbase (y : H.seam) : H.exists_retraction.choose (M.incl (H.base y)) = M.incl (H.base y) ∧
      H.exists_retraction.choose_spec.choose (M.incl (H.base y)) = H.height y := by
    have h1 := h.2.2.2 (H.point y (H.height y) (right_mem_Icc.2 (H.height_nonneg y)))
    rwa [← H.incl_base_eq_collar, proj_point, level_point] at h1
  { incl := H.push
    proj := H.exists_retraction.choose
    level := H.exists_retraction.choose_spec.choose
    top := id
    isPL_incl := H.isPL_push
    isPL_proj := h.1
    isPL_level := h.2.1
    isPL_top := isPL_id
    proj_incl m := (h.2.2.1 m).1
    level_incl m := (h.2.2.1 m).2
    proj_top b := by
      by_cases hb : b ∈ range H.base
      · obtain ⟨y, rfl⟩ := hb
        exact (hbase y).1
      · exact (htop b hb).1
    top_surjective := Function.surjective_id
    ext := by
      have key (m : M) (d : H.body) (h1 : m = M.incl (H.base (H.proj d))) (h2 : 0 = H.level d) :
          H.push m = H.collar d :=
        (H.isCover.eq_iff m d).2 ⟨H.proj d, h1, by
          rw [H.incl_bottom]
          exact HalfBicollar.ext (by simp) (by simpa using h2.symm)⟩
      intro v w h1 h2
      rcases H.isCover.mem_or_mem v with ⟨v, rfl⟩ | ⟨d, rfl⟩ <;>
        rcases H.isCover.mem_or_mem w with ⟨w, rfl⟩ | ⟨d', rfl⟩
      · rw [(h.2.2.1 v).1, (h.2.2.1 w).1] at h1
        rw [h1]
      · rw [(h.2.2.1 v).1, (h.2.2.2 d').1] at h1
        rw [(h.2.2.1 v).2, (h.2.2.2 d').2] at h2
        exact key v d' h1 h2
      · rw [(h.2.2.1 w).1, (h.2.2.2 d).1] at h1
        rw [(h.2.2.1 w).2, (h.2.2.2 d).2] at h2
        exact (key w d h1.symm h2.symm).symm
      · rw [(h.2.2.2 d).1, (h.2.2.2 d').1] at h1
        rw [(h.2.2.2 d).2, (h.2.2.2 d').2] at h2
        rw [HalfBicollar.ext (H.isCover.seam_left_injective (M.incl_injective h1)) h2]
    level_nonneg v := by
      rcases H.isCover.mem_or_mem v with ⟨v, rfl⟩ | ⟨d, rfl⟩
      · exact (h.2.2.1 v).2.ge
      · exact (H.level_mem d).1.trans_eq (h.2.2.2 d).2.symm
    exists_incl_eq v hv := by
      rcases H.isCover.mem_or_mem v with ⟨v, rfl⟩ | ⟨d, rfl⟩
      · exact absurd (h.2.2.1 v).2 hv
      · exact ⟨_, (h.2.2.2 d).1.symm,
          (h.2.2.2 d).2.trans_le ((H.level_mem d).2.trans_eq (hbase _).2.symm)⟩
    exists_eq b t ht := by
      by_cases hb : b ∈ range H.base
      · obtain ⟨y, rfl⟩ := hb
        have ht' : t ∈ Icc 0 (H.height y) := (hbase y).2 ▸ ht
        refine ⟨H.collar (H.point y t ht'), ?_, ?_⟩
        · rw [(h.2.2.2 _).1, proj_point]
        · rw [(h.2.2.2 _).2, level_point]
      · exact ⟨M.incl b, (htop b hb).1, (htop b hb).2.trans
          (ht.1.antisymm (ht.2.trans_eq (htop b hb).2))⟩ }

theorem collarEmbedding_proj_collar (d : H.body) :
    H.collarEmbedding.proj (H.collar d) = M.incl (H.base (H.proj d)) :=
  (H.exists_retraction.choose_spec.choose_spec.2.2.2 d).1

theorem collarEmbedding_level_collar (d : H.body) :
    H.collarEmbedding.level (H.collar d) = H.level d :=
  (H.exists_retraction.choose_spec.choose_spec.2.2.2 d).2

theorem collarEmbedding_level_base (y : H.seam) :
    H.collarEmbedding.level (M.incl (H.base y)) = H.height y := by
  rw [incl_base_eq_collar, collarEmbedding_level_collar, level_point]

end HalfBicollar

/-- Sums, minima and the like of piecewise-linear maps are piecewise linear. -/
theorem isPLMap_map₂ {V W W' U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] [NormedAddCommGroup U] [NormedSpace ℝ U] {op : W → W' → U}
    (hop : ∀ {F : V → W} {G : V → W'} {s : Set V}, IsPLOn F s → IsPLOn G s →
      IsPLOn (fun x ↦ op (F x) (G x)) s) {P : Set V} {f : P → W} {g : P → W'}
    (hf : PL.IsPLMap 𝓘(ℝ, W) f) (hg : PL.IsPLMap 𝓘(ℝ, W') g) :
    PL.IsPLMap 𝓘(ℝ, U) fun x ↦ op (f x) (g x) := by
  obtain ⟨F, hF⟩ := exists_extension (Q := univ) fun x ↦ ⟨f x, trivial⟩
  obtain ⟨G, hG⟩ := exists_extension (Q := univ) fun x ↦ ⟨g x, trivial⟩
  refine (isPL_iff_isPLOn (Q := univ) (f := fun x ↦ ⟨op (f x) (g x), trivial⟩)
    (f' := fun v ↦ op (F v) (G v)) fun x ↦ congrArg₂ op (hF x) (hG x)).2 fun x hx ↦ ?_
  obtain ⟨U, hU, hFU⟩ := (isPL_iff_isPLOn hF).1 hf x hx
  obtain ⟨U', hU', hGU⟩ := (isPL_iff_isPLOn hG).1 hg x hx
  exact ⟨U ∩ U', inter_mem hU hU', hop (hFU.mono inter_subset_left) (hGU.mono inter_subset_right)⟩

theorem isPLMap_comp_isPLOn {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U] {P : Set V}
    {f : P → W} (hf : PL.IsPLMap 𝓘(ℝ, W) f) {g : W → U} (hg : IsPLOn g univ) :
    PL.IsPLMap 𝓘(ℝ, U) (g ∘ f) :=
  IsPL.comp (g := fun w : (univ : Set W) ↦ (⟨g w, trivial⟩ : (univ : Set U)))
    (f := fun x ↦ ⟨f x, trivial⟩)
    ((isPL_iff_isPLOn (f' := g) fun _ ↦ rfl).2 fun _ _ ↦ ⟨univ, univ_mem, hg⟩) hf

namespace CollarEmbedding

variable {V V' V'' : Manifold (k + 1)}

/-- A manifold without an outer collar. -/
def refl (V : Manifold (k + 1)) : CollarEmbedding V V where
  incl := id
  proj := id
  level _ := 0
  top := id
  isPL_incl := isPL_id
  isPL_proj := isPL_id
  isPL_level := isPL_of_affine (Q := univ) (f := fun _ ↦ ⟨0, trivial⟩) continuous_const
    (.const ℝ _ 0) fun _ ↦ rfl
  isPL_top := isPL_id
  proj_incl _ := rfl
  level_incl _ := rfl
  proj_top _ := rfl
  top_surjective := Function.surjective_id
  ext h _ := h
  level_nonneg _ := le_rfl
  exists_incl_eq _ h := absurd rfl h
  exists_eq b _ ht := ⟨V.incl b, rfl, ht.1.antisymm ht.2⟩

variable (o : CollarEmbedding V V')

theorem top_injective : Function.Injective o.top := fun b b' h ↦
  V.incl_injective (by rw [← o.proj_top, ← o.proj_top, h])

/-- The points over a boundary point lie under the upper end. -/
theorem level_le {v : V'} {b : V.boundary} (h : o.proj v = V.incl b) :
    o.level v ≤ o.level (V'.incl (o.top b)) := by
  by_cases hv : o.level v = 0
  · exact hv.trans_le (o.level_nonneg _)
  · obtain ⟨b', hb', hle⟩ := o.exists_incl_eq v hv
    rwa [V.incl_injective (hb'.trans h)] at hle

/-- The composite of two embeddings with outer collars. -/
def trans (o' : CollarEmbedding V' V'') : CollarEmbedding V V'' where
  incl := o'.incl ∘ o.incl
  proj := o.proj ∘ o'.proj
  level v := o.level (o'.proj v) + o'.level v
  top := o'.top ∘ o.top
  isPL_incl := o'.isPL_incl.comp o.isPL_incl
  isPL_proj := o.isPL_proj.comp o'.isPL_proj
  isPL_level := isPLMap_map₂ .add (isPLMap_comp o.isPL_level o'.isPL_proj) o'.isPL_level
  isPL_top := o'.isPL_top.comp o.isPL_top
  proj_incl v := by simp [proj_incl]
  level_incl v := by simp [proj_incl, level_incl]
  proj_top b := by simp [proj_top]
  top_surjective := o'.top_surjective.comp o.top_surjective
  ext := by
    have key {v w : V''} (hv : o'.level v ≠ 0) (h1 : o.proj (o'.proj v) = o.proj (o'.proj w))
        (h2 : o.level (o'.proj v) + o'.level v = o.level (o'.proj w) + o'.level w) :
        o'.level w ≠ 0 ∧ (o'.level w ≠ 0 → v = w) := by
      obtain ⟨b', hb', -⟩ := o'.exists_incl_eq v hv
      obtain ⟨b, rfl⟩ := o.top_surjective b'
      have hw := o.level_le (h1.symm.trans (hb' ▸ o.proj_top b))
      rw [hb'] at hw
      have hv' := (o'.level_nonneg v).lt_of_ne' hv
      refine ⟨fun h ↦ by linarith, fun h ↦ ?_⟩
      obtain ⟨b₁, hb₁, -⟩ := o'.exists_incl_eq w h
      obtain ⟨b₁, rfl⟩ := o.top_surjective b₁
      rw [← hb', ← hb₁, o.proj_top, o.proj_top] at h1
      obtain rfl := V.incl_injective h1
      exact o'.ext (hb'.symm.trans hb₁) (by rw [← hb', ← hb₁] at h2; linarith)
    intro v w h1 h2
    by_cases hv : o'.level v = 0
    · by_cases hw : o'.level w = 0
      · exact o'.ext (o.ext h1 (by simpa [hv, hw] using h2)) (hv.trans hw.symm)
      · exact absurd hv (key hw h1.symm h2.symm).1
    · exact (key hv h1 h2).2 (key hv h1 h2).1
  level_nonneg v := add_nonneg (o.level_nonneg _) (o'.level_nonneg _)
  exists_incl_eq v hv := by
    by_cases h : o'.level v = 0
    · rw [h, add_zero] at hv
      obtain ⟨b, hb, hle⟩ := o.exists_incl_eq _ hv
      refine ⟨b, hb, ?_⟩
      rw [h, add_zero, Function.comp_apply, o'.proj_top]
      exact hle.trans (le_add_of_nonneg_right (o'.level_nonneg _))
    · obtain ⟨b', hb', hle⟩ := o'.exists_incl_eq v h
      obtain ⟨b, rfl⟩ := o.top_surjective b'
      refine ⟨b, by rw [Function.comp_apply, ← hb', o.proj_top], ?_⟩
      rw [← hb', Function.comp_apply, o'.proj_top]
      exact add_le_add_right hle _
  exists_eq b t ht := by
    rw [Function.comp_apply, o'.proj_top] at ht
    rcases le_total t (o.level (V'.incl (o.top b))) with h | h
    · obtain ⟨v, hv, rfl⟩ := o.exists_eq b t ⟨ht.1, h⟩
      exact ⟨o'.incl v, by simp [proj_incl, hv], by simp [proj_incl, level_incl]⟩
    · obtain ⟨v, hv, hv'⟩ := o'.exists_eq (o.top b) (t - o.level (V'.incl (o.top b)))
        ⟨sub_nonneg.2 h, sub_le_iff_le_add'.2 ht.2⟩
      exact ⟨v, by rw [Function.comp_apply, hv, o.proj_top], by rw [hv, hv']; ring⟩

/-- The collar is positive everywhere. -/
def IsFull : Prop := ∀ b, 0 < o.level (V'.incl (o.top b))

variable {o}

/-- **Uniqueness of full collars.** -/
theorem IsFull.exists_homeo (h : o.IsFull) {o' : CollarEmbedding V V''} (h' : o'.IsFull) :
    ∃ e : V'.Homeo V'', (∀ v, e (o.incl v) = o'.incl v) ∧ ∀ v, o'.proj (e v) = o.proj v := by
  classical
  -- the heights are comparable
  let φ (b : V.boundary) : ℝ := o.level (V'.incl (o.top b))
  let φ' (b : V.boundary) : ℝ := o'.level (V''.incl (o'.top b))
  have hφ : PL.IsPLMap 𝓘(ℝ, ℝ) φ := isPLMap_comp o.isPL_level (V'.isPL_incl.comp o.isPL_top)
  have hφ' : PL.IsPLMap 𝓘(ℝ, ℝ) φ' := isPLMap_comp o'.isPL_level (V''.isPL_incl.comp o'.isPL_top)
  have key {f g : V.boundary → ℝ} (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ b, 0 < g b) :
      ∃ K > 0, ∀ b, f b ≤ K * g b := by
    obtain ⟨K, hK⟩ := (isCompact_range (hf.div hg fun b ↦ (hg0 b).ne')).bddAbove
    exact ⟨max K 1, by positivity, fun b ↦ ((div_le_iff₀ (hg0 b)).1 (hK ⟨b, rfl⟩)).trans
      (by gcongr; exacts [(hg0 b).le, le_max_left _ _])⟩
  obtain ⟨K, hK, hφK⟩ := key hφ'.1 hφ.1 h
  obtain ⟨ε, hε, hφε⟩ : ∃ ε > 0, ∀ b, ε * φ b ≤ φ' b := by
    obtain ⟨L, hL, h⟩ := key hφ.1 hφ'.1 h'
    exact ⟨L⁻¹, inv_pos.2 hL, fun b ↦ inv_mul_le_of_le_mul₀ hL.le (h' b).le (h b)⟩
  -- the heights in the second collar
  let g (b : V.boundary) (t : ℝ) : ℝ := min (K * t) (ε * t + (φ' b - ε * φ b))
  have hg0 (b) : g b 0 = 0 := by simp [g, hφε]
  have hg1 (b) : g b (φ b) = φ' b := by simp [g, hφK]
  have hg (b) : StrictMono (g b) := fun s t hst ↦ lt_min
    ((min_le_left _ _).trans_lt (by gcongr)) ((min_le_right _ _).trans_lt (by gcongr))
  let c (v : V') : ℝ := if hb : ∃ b, V.incl b = o.proj v then g hb.choose (o.level v) else 0
  have hc {v b} (hb : V.incl b = o.proj v) : c v = g b (o.level v) := by
    have hex : ∃ b, V.incl b = o.proj v := ⟨b, hb⟩
    simp only [c]
    rw [dif_pos hex, V.incl_injective (hex.choose_spec.trans hb.symm)]
  have hc0 (v) (hv : ¬∃ b, V.incl b = o.proj v) : c v = 0 := dif_neg hv
  have hcPL : PL.IsPLMap 𝓘(ℝ, ℝ) c := by
    let B : Set V' := {v | o.proj v ∈ range V.incl}
    have hA := (isCompact_range o.isPL_incl.continuous).image continuous_subtype_val
    have hB := (((isCompact_range V.isPL_incl.continuous).isClosed.preimage
      o.isPL_proj.continuous).isCompact).image continuous_subtype_val
    refine isPL_of_isClosed_union (f := fun v ↦ (⟨c v, trivial⟩ : (univ : Set ℝ)))
      hA.isClosed hB.isClosed (Subtype.coe_image_subset _ _) (Subtype.coe_image_subset _ _)
      (fun v hv ↦ ?_) ?_ ?_
    · by_cases h0 : o.level ⟨v, hv⟩ = 0
      · exact .inl ⟨_, ⟨_, o.ext (o.proj_incl _) ((o.level_incl _).trans h0.symm)⟩, rfl⟩
      · obtain ⟨b, hb, -⟩ := o.exists_incl_eq _ h0
        exact .inr ⟨_, ⟨b, hb⟩, rfl⟩
    · refine (isPL_iff_val (g := fun _ ↦ (⟨0, trivial⟩ : (univ : Set ℝ))) ?_).2
        (isPL_of_affine continuous_const (.const ℝ _ 0) fun _ ↦ rfl)
      rintro ⟨_, _, ⟨v, rfl⟩, rfl⟩
      by_cases hv : ∃ b, V.incl b = o.proj (o.incl v)
      · obtain ⟨b, hb⟩ := hv
        exact (hc hb).trans (o.level_incl v ▸ hg0 b)
      · exact hc0 _ hv
    · let i (x : Subtype.val '' B) : V' := ⟨x, Subtype.coe_image_subset _ _ x.2⟩
      have hi : IsPL i := isPL_inclusion (Subtype.coe_image_subset _ _)
      obtain ⟨β, hβ, hβ'⟩ := exists_lift V.isPL_incl V.incl_injective (o.isPL_proj.comp hi) <| by
        rintro ⟨_, v, hv, rfl⟩
        exact hv
      have h0 : (fun x ↦ c (i x)) = fun x ↦ g (β x) (o.level (i x)) := funext fun x ↦ hc (hβ' x)
      refine (h0 ▸ ?_ : PL.IsPLMap 𝓘(ℝ, ℝ) fun x ↦ c (i x))
      refine isPLMap_comp_isPLOn (g := fun p : ℝ × ℝ × ℝ ↦ min (K * p.1)
        (ε * p.1 + (p.2.2 - ε * p.2.1))) (isPLMap_map₂ .prodMk (isPLMap_comp o.isPL_level hi)
          (isPLMap_map₂ .prodMk (isPLMap_comp hφ hβ) (isPLMap_comp hφ' hβ))) (.min ?_ ?_)
      · exact isPLOn_of_isLinearMap ⟨fun p q ↦ by simp; ring, fun c p ↦ by simp; ring⟩ _
      · exact isPLOn_of_isLinearMap ⟨fun p q ↦ by simp; ring, fun c p ↦ by simp; ring⟩ _
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_lift (P := V'.carrier) (Q := univ)
    (i := fun v ↦ ⟨((o'.proj v : Fin V.ambientDim → ℝ), o'.level v), trivial⟩)
    (f := fun v ↦ ⟨((o.proj v : Fin V.ambientDim → ℝ), c v), trivial⟩)
    (isPLMap_map₂ .prodMk o'.isPL_proj o'.isPL_level) (fun v w hvw ↦ by
      have h := Prod.ext_iff.1 (congrArg Subtype.val hvw)
      exact o'.ext (Subtype.ext h.1) h.2)
    (isPLMap_map₂ .prodMk o.isPL_proj hcPL) fun v ↦ by
      by_cases hv : ∃ b, V.incl b = o.proj v
      · obtain ⟨b, hb⟩ := hv
        obtain ⟨w, hw, hw'⟩ := o'.exists_eq b (c v) <| by
          rw [hc hb]
          exact ⟨(hg0 b).ge.trans ((hg b).monotone (o.level_nonneg v)),
            ((hg b).monotone (o.level_le hb.symm)).trans_eq (hg1 b)⟩
        exact ⟨w, Subtype.ext (Prod.ext (congrArg Subtype.val (hw.trans hb)) hw')⟩
      · exact ⟨o'.incl (o.proj v), Subtype.ext (Prod.ext (congrArg Subtype.val (o'.proj_incl _))
          ((o'.level_incl _).trans (hc0 v hv).symm))⟩
  replace hΦ' (v : V') : o'.proj (Φ v) = o.proj v ∧ o'.level (Φ v) = c v :=
    ⟨Subtype.ext (congrArg (fun p ↦ p.1.1) (hΦ' v)), congrArg (fun p ↦ p.1.2) (hΦ' v)⟩
  have hlevel (v : V') (hv : ¬∃ b, V.incl b = o.proj v) : o.level v = 0 := by
    by_contra h0
    exact hv ((o.exists_incl_eq v h0).imp fun _ hb ↦ hb.1)
  have hbij : Function.Bijective Φ := by
    refine ⟨fun v w hvw ↦ ?_, fun w ↦ ?_⟩
    · have h1 : o.proj v = o.proj w := by rw [← (hΦ' v).1, ← (hΦ' w).1, hvw]
      have h2 : c v = c w := by rw [← (hΦ' v).2, ← (hΦ' w).2, hvw]
      refine o.ext h1 ?_
      by_cases hv : ∃ b, V.incl b = o.proj v
      · obtain ⟨b, hb⟩ := hv
        rw [hc hb, hc (hb.trans h1)] at h2
        exact (hg b).injective h2
      · rw [hlevel v hv, hlevel w (h1 ▸ hv)]
    · by_cases hw : ∃ b, V.incl b = o'.proj w
      · obtain ⟨b, hb⟩ := hw
        have hcont : Continuous (g b) := by fun_prop
        obtain ⟨t, ht, htw⟩ := intermediate_value_Icc (h b).le hcont.continuousOn
          (show o'.level w ∈ Icc (g b 0) (g b (φ b)) by
            rw [hg0, hg1]
            exact ⟨o'.level_nonneg w, o'.level_le hb.symm⟩)
        obtain ⟨v, hv, rfl⟩ := o.exists_eq b t ht
        exact ⟨v, o'.ext ((hΦ' v).1.trans (hv.trans hb)) ((hΦ' v).2.trans ((hc hv.symm).trans htw))⟩
      · refine ⟨o.incl (o'.proj w), o'.ext (by rw [(hΦ' _).1, o.proj_incl]) ?_⟩
        rw [(hΦ' _).2, hc0 _ (by rwa [o.proj_incl])]
        by_contra h0
        exact hw ((o'.exists_incl_eq w (Ne.symm h0)).imp fun _ hb ↦ hb.1)
  obtain ⟨e, rfl⟩ := exists_homeo_of_bijective hΦ hbij
  refine ⟨e, fun v ↦ o'.ext ?_ ?_, fun v ↦ (hΦ' v).1⟩
  · rw [(hΦ' _).1, o.proj_incl, o'.proj_incl]
  · rw [(hΦ' _).2, o'.level_incl]
    by_cases hv : ∃ b, V.incl b = o.proj (o.incl v)
    · obtain ⟨b, hb⟩ := hv
      rw [hc hb, o.level_incl, hg0]
    · exact hc0 _ hv

end CollarEmbedding

end PLTopology

end
