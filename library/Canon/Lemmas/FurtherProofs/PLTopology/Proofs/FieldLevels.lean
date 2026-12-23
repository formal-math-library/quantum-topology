import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.GenericPieces
import Canon.Lemmas.StatementNotions.PLBlobs.Parts
import Canon.Lemmas.Topology.MeagreReal

/-!
# Cutting fields along levels of a function

A field that splits along a gluing decomposition also splits along the levels of a piecewise-linear
function outside a meagre set: there is a gluing decomposition with the parts below and above the
level and with all given parts on either side of it.  So configurations of blobs can be enlarged by
balls whose boundary is a level in a given blob.

## Main results

* `PLTopology.exists_isMeagre_splits_restrict`: the restriction of a gluing decomposition, with its
  parts and fields, to the part below a level.
* `PLTopology.exists_isMeagre_splits_level`, `PLTopology.exists_splits_levels`: gluing
  decompositions with one or several levels.
* `PLTopology.exists_isMeagre_isCut_of_hasPart`, `PLTopology.exists_isMeagre_isCut_insert`:
  configurations with a level.
* `PLTopology.exists_finite_isPart_lift`: parts below a level.
-/

open Set Filter Topology PLBlob
open scoped Manifold

namespace PLTopology

variable {n k : ℕ}

/-- A summand that lies in an embedded manifold of the same dimension is a summand of it. -/
theorem exists_isSum_lift {B R X L : Manifold k} {i : B → X} {j : R → X} (h : Manifold.IsSum i j)
    {a : L → X} {A : Set X} (ha : IsPiece a A) (hA : range i ⊆ A) :
    ∃ (R' : Manifold k) (q : B → L) (j' : R' → L), Manifold.IsSum q j' ∧ ∀ x, a (q x) = i x := by
  obtain ⟨q, hq, hqi⟩ := exists_lift ha.isPL ha.injective h.isPL_left fun x ↦
    ha.range_eq ▸ hA (mem_range_self x)
  have hr : range q = a ⁻¹' range i := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hqi x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, ha.injective ((hqi x).trans hx)⟩
  obtain ⟨R', j', hj⟩ := Manifold.exists_isSum hq (fun x y hxy ↦ h.injective_left
    ((hqi x).symm.trans ((congrArg a hxy).trans (hqi y))))
      (hr ▸ h.isClopen_range.preimage ha.isPL.continuous)
  exact ⟨R', q, j', hj, hqi⟩

/-- **Fields below a level.**  If a field splits along a gluing decomposition, then so does its
restriction to the part below a level of a piecewise-linear function, outside a meagre set of
levels, and the parts of the decomposition that lie below the level are parts of the restricted
decomposition. -/
theorem exists_isMeagre_splits_restrict (S : SystemOfFields n) {M W : Manifold k}
    (s : GluingSequence M W) {w : S.Field W} {m : S.Field M} (hs : S.Splits s w m) {f : W → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) : ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T, ∀ (L : Manifold k) (a : L → W),
      IsPiece a {x | f x ≤ t} → ∃ (L' : Manifold k) (a' : L' → M) (s' : GluingSequence L' L)
        (l : S.Field L) (m' : S.Field L'), IsPiece a' {x | f (s.proj x) ≤ t} ∧
          (∀ x, a (s'.proj x) = s.proj (a' x)) ∧ S.Restricts a w l ∧ S.Restricts a' m m' ∧
            S.Splits s' l m' ∧ ∀ (B : Manifold k) (p : B → W), s.HasPart p →
              (∀ x, f (p x) ≤ t) → ∃ q : B → L, s'.HasPart q ∧ ∀ x, a (q x) = p x := by
  induction s with
  | @homeo k M W e =>
    obtain ⟨T, hT, h⟩ := S.exists_isMeagre_restricts_sublevel f hf w
    refine ⟨T, hT, fun t ht L a ha ↦ ?_⟩
    obtain ⟨l, hl⟩ := h t ht L a ha.isPL ha.injective ha.range_eq
    have ha' : IsPiece (e.symm ∘ a) {x | f (e x) ≤ t} :=
      ⟨e.symm.isPL.comp ha.isPL, (EquivLike.injective e.symm).comp ha.injective, by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          have hy : f (a y) ≤ t := ha.range_eq.subset (mem_range_self y)
          simpa using hy
        · intro hx
          obtain ⟨y, hy⟩ := ha.range_eq.superset hx
          exact ⟨y, (congrArg e.symm hy).trans (e.symm_apply_apply x)⟩⟩
    have he : e ∘ e.symm ∘ a = a := funext fun x ↦ e.apply_symm_apply (a x)
    refine ⟨L, e.symm ∘ a, .homeo (.refl _), l, l, ha', congrFun he.symm, hl,
      S.restricts_of_comp ha'.isPL hs (he.symm ▸ hl), S.restricts_id l, fun B p hp hpt ↦ ?_⟩
    obtain ⟨R, i, j, hi, rfl⟩ := hp
    obtain ⟨R', q, j', hq, hqi⟩ := exists_isSum_lift hi ha' (range_subset_iff.2 hpt)
    exact ⟨q, .first hq rfl, fun x ↦ (e.apply_symm_apply _).symm.trans (congrArg e (hqi x))⟩
  | @glue k M Z W g h ih =>
    obtain ⟨z, hz, hzm⟩ := hs
    obtain ⟨T, hT, h₀⟩ := ih hz hf
    have hp := h.isPL_proj.comp g.isPL_proj
    obtain ⟨T₁, hT₁, h₁⟩ := exists_finite_isPiece _ (isPLMap_comp hf hp)
    obtain ⟨T₂, hT₂, h₂⟩ := exists_finite_isPiece _ (isPLMap_comp hf
      (hp.comp ((Manifold.isPL_incl _).comp g.isPL_fst)))
    obtain ⟨T₃, hT₃, h₃⟩ := S.exists_isMeagre_restricts_sublevel _ (isPLMap_comp hf hp) m
    refine ⟨T ∪ T₁ ∪ T₂ ∪ T₃, ((hT.union hT₁.isMeagre).union hT₂.isMeagre).union hT₃,
      fun t ht L a ha ↦ ?_⟩
    obtain ⟨L₁, a₁, s₁, l, z₁, ha₁, hs₁, hl, hz₁, hlz, hparts⟩ :=
      h₀ t (fun h ↦ ht (.inl (.inl (.inl h)))) L a ha
    obtain ⟨L', a', ha'⟩ := (h₁ t fun h ↦ ht (.inl (.inl (.inr h)))).1
    obtain ⟨N, n, hn⟩ := (h₂ t fun h ↦ ht (.inl (.inr h))).1
    obtain ⟨m', hm'⟩ := h₃ t (fun h ↦ ht (.inr h)) L' a' ha'.isPL ha'.injective ha'.range_eq
    obtain ⟨g', hg'⟩ := exists_gluing_restrict g ha₁ ha' hn
    refine ⟨L', a', .glue g' s₁, l, m', ha', fun x ↦ (hs₁ _).trans (congrArg h.proj (hg' x)), hl,
      hm', ⟨z₁, hlz, S.restricts_of_comp g'.isPL_proj hz₁ ?_⟩, fun B p hp hpt ↦ ?_⟩
    · rw [show a₁ ∘ g'.proj = g.proj ∘ a' from funext hg']
      exact S.restricts_comp hzm hm'
    · obtain ⟨R, i, j, hi, rfl⟩ | hp := hp
      · obtain ⟨R', q, j', hq, hqi⟩ := exists_isSum_lift hi ha' (range_subset_iff.2 hpt)
        exact ⟨_, .first hq rfl, fun x ↦ (hs₁ _).trans
          (congrArg h.proj ((hg' _).trans (congrArg g.proj (hqi x))))⟩
      · obtain ⟨q, hq, hqp⟩ := hparts B p hp hpt
        exact ⟨q, .inr hq, hqp⟩

/-- Two embeddings with the same image differ by a homeomorphism. -/
theorem IsPiece.exists_homeo {L L' X : Manifold k} {a : L → X} {a' : L' → X} {A : Set X}
    (h : IsPiece a A) (h' : IsPiece a' A) : ∃ e : L'.Homeo L, a ∘ e = a' := by
  obtain ⟨u, hu, hua⟩ := exists_lift h.isPL h.injective h'.isPL fun x ↦
    h.range_eq ▸ h'.range_eq ▸ mem_range_self x
  obtain ⟨e, rfl⟩ := exists_homeo_of_bijective hu ⟨fun x y hxy ↦ h'.injective
    ((hua x).symm.trans ((congrArg a hxy).trans (hua y))), fun y ↦ by
      obtain ⟨x, hx⟩ := h'.range_eq.superset (h.range_eq.subset (mem_range_self y))
      exact ⟨x, h.injective ((hua x).trans hx)⟩⟩
  exact ⟨e, funext hua⟩

/-- **Cutting along a level.**  If a field splits along a gluing decomposition, then it also splits
along one that has the parts below and above a given level of a piecewise-linear function, outside a
meagre set of levels, and all parts of the given decomposition on either side of the level. -/
theorem exists_isMeagre_splits_level (S : SystemOfFields n) {M W : Manifold (k + 1)}
    (s : GluingSequence M W) {w : S.Field W} {m : S.Field M} (hs : S.Splits s w m) {f : W → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) : ∃ T : Set ℝ, IsMeagre T ∧ ∀ t ∉ T,
      ∃ (M' : Manifold (k + 1)) (s' : GluingSequence M' W) (m' : S.Field M'), S.Splits s' w m' ∧
        (∀ (L : Manifold (k + 1)) (a : L → W), IsPiece a {x | f x ≤ t} → s'.HasPart a) ∧
          (∀ (L : Manifold (k + 1)) (b : L → W), IsPiece b {x | t ≤ f x} → s'.HasPart b) ∧
            ∀ (B : Manifold (k + 1)) (p : B → W), s.HasPart p →
              (∀ x, f (p x) ≤ t) ∨ (∀ x, t ≤ f (p x)) → s'.HasPart p := by
  have hneg : PL.IsPLMap 𝓘(ℝ, ℝ) fun x ↦ -f x := IsPL.comp (Q := (univ : Set ℝ))
    (R := (univ : Set ℝ)) (g := fun y ↦ ⟨-y.1, mem_univ _⟩) (f := fun x ↦ ⟨f x, mem_univ _⟩)
      (isPL_of_affine (by fun_prop) (-AffineMap.id ℝ ℝ) fun y ↦ by simp) hf
  obtain ⟨T₀, hT₀, h₀⟩ := exists_finite_isCover_level W hf
  obtain ⟨T₁, hT₁, h₁⟩ := exists_isMeagre_splits_restrict S s hs hf
  obtain ⟨T₂, hT₂, h₂⟩ := exists_isMeagre_splits_restrict S s hs hneg
  refine ⟨T₀ ∪ T₁ ∪ Neg.neg ⁻¹' T₂, (hT₀.isMeagre.union hT₁).union
    (hT₂.preimage_of_isOpenMap continuous_neg (Homeomorph.neg ℝ).isOpenMap), fun t ht ↦ ?_⟩
  obtain ⟨E, C, N, a, b, c, c', hab, ha, hb⟩ := h₀ t fun h ↦ ht (.inl (.inl h))
  have ha : IsPiece a {x | f x ≤ t} := ⟨hab.isPL_left, hab.injective_left, ha⟩
  have hb : IsPiece b {x | t ≤ f x} := ⟨hab.isPL_right, hab.injective_right, hb⟩
  obtain ⟨L₁, a₁, s₁, l₁, m₁, ha₁, hs₁, hl₁, -, hsp₁, hp₁⟩ :=
    h₁ t (fun h ↦ ht (.inl (.inr h))) E a ha
  obtain ⟨L₂, a₂, s₂, l₂, m₂, ha₂, hs₂, hl₂, -, hsp₂, hp₂⟩ :=
    h₂ (-t) (fun h ↦ ht (.inr h)) C b (by simpa using hb)
  obtain ⟨Z, i, j, hij⟩ := exists_isSum E C
  obtain ⟨z, hi, hj⟩ := S.exists_sum hij l₁ l₂
  let g := gluingOfCover hij hab
  have hgi : g.proj ∘ i = a := funext (gluingOfCover_proj_left hij hab)
  have hgj : g.proj ∘ j = b := funext (gluingOfCover_proj_right hij hab)
  let s₀ : GluingSequence Z W := .glue g (.homeo (.refl _))
  have hs₀ : S.Splits s₀ w z := ⟨w, S.restricts_id w, S.restricts_sum hij hi hj (hgi ▸ hl₁)
    (hgj ▸ hl₂)⟩
  -- refine the two parts by the restricted decompositions
  obtain ⟨M₁, i₁, j₁, t₁, hij₁, -, htj₁, hr₁, hq₁, hS₁⟩ := exists_refinement s₁ hij s₀
  obtain ⟨n₁, hn₁, -, hj₁⟩ := hS₁ S hs₀ hi hsp₁
  obtain ⟨M₂, i₂, j₂, t₂, -, -, -, hr₂, hq₂, hS₂⟩ := exists_refinement s₂ (IsSum.symm hij₁) t₁
  obtain ⟨n₂, hn₂, -⟩ := hS₂ S hn₁ (hj₁ _ hj) hsp₂
  refine ⟨M₂, t₂, n₂, hn₂, fun L a' ha' ↦ ?_, fun L b' hb' ↦ ?_, fun B p hp h ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := ha.exists_homeo ha'
    exact hasPart_comp_homeo (hq₂ _ (hq₁ _ (.first hij hgi))) e
  · obtain ⟨e, rfl⟩ := hb.exists_homeo hb'
    exact hasPart_comp_homeo (hq₂ _ (hq₁ _ (.first (IsSum.symm hij) hgj))) e
  · rcases h with h | h
    · obtain ⟨q, hq, hqp⟩ := hp₁ B p hp h
      have := hq₂ _ (hr₁ q hq)
      rwa [show s₀.proj ∘ i ∘ q = p from funext fun x ↦ (congrFun hgi _).trans (hqp x)] at this
    · obtain ⟨q, hq, hqp⟩ := hp₂ B p hp fun x ↦ neg_le_neg (h x)
      have := hr₂ q hq
      rwa [show t₁.proj ∘ j₁ ∘ q = p from funext fun x ↦ (htj₁ _).trans
        ((congrFun hgj _).trans (hqp x))] at this

/-- **Cutting configurations along a level.**  If a field splits along a gluing decomposition with a
part `D` and other parts, then it also splits along the part of `D` below a level of a
piecewise-linear function and those of the other parts that do not cross this level, for all levels
outside a meagre set. -/
theorem exists_isMeagre_isCut_of_hasPart (S : SystemOfFields n) {M D X : Manifold (k + 1)}
    {h : GluingSequence M X} {x : S.Field X} {m : S.Field M} (hm : S.Splits h x m)
    {Q : Finset (Blob X)} (hQ : ∀ b ∈ Q, h.HasPart b.map) {p : D → X} (hp : h.HasPart p) {f : D → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) : ∃ N : Set ℝ, IsMeagre N ∧ ∀ t ∉ N, ∀ (E : Blob X)
      (i : E.ball → D), IsPiece i {y | f y ≤ t} → p ∘ i = E.map → ∀ Q', (∀ b ∈ Q', b = E ∨
        b ∈ Q ∧ ((∃ e : b.ball.Homeo D, p ∘ e = b.map) ∨ ∀ s : b.ball → D, IsPart s →
          p ∘ s = b.map → (∀ y, f (s y) ≤ t) ∨ ∀ y, t ≤ f (s y))) → S.IsCut Q' x := by
  obtain ⟨c⟩ := exists_coarsening hp
  obtain ⟨m', d, d₀, r, hm', hd, -, hdd, -, -⟩ := c.splits S hm
  obtain ⟨N, hN, h₁⟩ := exists_isMeagre_splits_level S c.first hdd hf
  refine ⟨N, hN, fun t ht E i hi hiE Q' hQ' ↦ ?_⟩
  obtain ⟨M₁, s₁, m₁, hs₁, hE, -, hp₁⟩ := h₁ t ht
  obtain ⟨M₂, i₂, j₂, s₂, -, -, -, hr₂, hq₂, hS₂⟩ := exists_refinement s₁ c.isSum c.rest
  obtain ⟨m₂, hm₂, -⟩ := hS₂ S hm' hd hs₁
  have hpart : ∀ {B : Manifold (k + 1)} (q : B → D), s₁.HasPart q → s₂.HasPart (p ∘ q) :=
    fun q hq ↦ by
      have := hr₂ q hq
      rwa [← Function.comp_assoc, c.rest_comp_i] at this
  refine ⟨M₂, s₂, m₂, hm₂, fun b hb ↦ ?_⟩
  obtain rfl | ⟨hb, ⟨e, he⟩ | hbt⟩ := hQ' b hb
  · exact hiE ▸ hpart i (hE _ i hi)
  · exact he ▸ hasPart_comp_homeo (hq₂ _ (.first c.isSum c.rest_comp_i)) e
  · rcases c.parts b.map (hQ b hb) with ⟨s, hs, hsb⟩ | hb'
    · exact hsb ▸ hpart s (hp₁ _ s hs (hbt s ⟨_, _, hs⟩ hsb))
    · exact hq₂ _ hb'

/-- If a field splits along a configuration that contains the blob `T`, then it also splits along
the part of `T` below a generic level of a piecewise-linear function and those blobs of the
configuration that contain `T`, lie outside `T` or on one side of the level. -/
theorem exists_isMeagre_isCut_insert (S : SystemOfFields n) {X : Manifold (k + 1)}
    {Q : Finset (Blob X)} {x : S.Field X} (hx : S.IsCut Q x) {T : Blob X} (hT : T ∈ Q)
    {f : T.ball → ℝ} (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) : ∃ N : Set ℝ, IsMeagre N ∧ ∀ t ∉ N,
      ∀ (E : Blob X) (i : E.ball → T.ball), IsPiece i {y | f y ≤ t} → T.map ∘ i = E.map → ∀ Q',
        (∀ b ∈ Q', b = E ∨ b ∈ Q ∧ (b < T → ∀ s : b.ball → T.ball, IsPart s → T.map ∘ s = b.map →
          (∀ y, f (s y) ≤ t) ∨ ∀ y, t ≤ f (s y))) → S.IsCut Q' x := by
  obtain ⟨M, h, m, hm, hQ⟩ := hx
  obtain ⟨N, hN, h₁⟩ := exists_isMeagre_isCut_of_hasPart S hm hQ (hQ T hT) hf
  refine ⟨N, hN, fun t ht E i hi hiE Q' hQ' ↦ h₁ t ht E i hi hiE Q' fun b hb ↦
    (hQ' b hb).imp_right fun ⟨hbQ, hbt⟩ ↦ ⟨hbQ, ?_⟩⟩
  rcases eq_or_ne b T with rfl | hbT
  · exact .inl ⟨.refl _, rfl⟩
  · exact .inr fun s hs hsb ↦ hbt (lt_of_le_of_ne ⟨s, hs, hsb⟩ hbT) s hs hsb

/-- A part of a manifold below a level of a piecewise-linear function is a part of the manifold
below the level, with finitely many exceptions. -/
theorem exists_finite_isPart_lift {D W : Manifold k} {p : D → W} (hp : IsPart p) {f : W → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) : ∃ N : Set ℝ, N.Finite ∧ ∀ t ∉ N, (∀ x, f (p x) ≤ t) →
      ∀ (L : Manifold k) (a : L → W), IsPiece a {x | f x ≤ t} →
        ∃ q : D → L, IsPart q ∧ a ∘ q = p := by
  obtain ⟨M, h, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  obtain ⟨N, hN, h₁⟩ := exists_finite_isAdapted c.rest hf
  refine ⟨N, hN, fun t ht hpt L a ha ↦ ?_⟩
  obtain ⟨L', a', s', ha', hs'⟩ := exists_gluingSequence_restrict c.rest (h₁ t ht).1 ha
  obtain ⟨R', q, j', hq, hqi⟩ := exists_isSum_lift c.isSum ha' (range_subset_iff.2 fun x ↦ by
    rw [mem_preimage, c.rest_i]
    exact hpt x)
  exact ⟨s'.proj ∘ q, ⟨_, s', .first hq rfl⟩, funext fun x ↦ (hs' _).trans
    ((congrArg c.rest.proj (hqi x)).trans (c.rest_i x))⟩

/-- **Cutting along several levels.** Fields that split along given gluing decompositions also split
along the levels with values in given sets that are not meagre, and along the given parts that cross
none of these levels.  Each level can avoid a meagre set that depends on one of the lower levels. -/
theorem exists_splits_levels (S : SystemOfFields n) {W : Manifold (k + 1)} {f : W → ℝ}
    (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) {ι : Type*} [Finite ι] {A : ι → Manifold (k + 1)}
    {s : ∀ a, GluingSequence (A a) W} {w : ι → S.Field W} {m : ∀ a, S.Field (A a)}
    (hs : ∀ a, S.Splits (s a) (w a) (m a)) {N : Set ℝ} (hN : IsMeagre N) {N' : ℝ → Set ℝ}
    (hN' : ∀ t, IsMeagre (N' t)) {e : ℕ} {J : Fin e → Set ℝ} (hJ : ∀ j, ¬IsMeagre (J j))
    (hlt : ∀ i j, i < j → ∀ t ∈ J i, ∀ t' ∈ J j, t ≤ t') :
    ∃ t : Fin e → ℝ, (∀ j, t j ∈ J j ∧ t j ∉ N) ∧ (∀ i j, i < j → t j ∉ N' (t i)) ∧
      ∀ (a : ι) (I : Finset (Fin e)), ∃ (M : Manifold (k + 1)) (s' : GluingSequence M W)
        (m' : S.Field M), S.Splits s' (w a) m' ∧ (∀ j ∈ I, ∀ (L : Manifold (k + 1)) (i : L → W),
          IsPiece i {x | f x ≤ t j} → s'.HasPart i) ∧ ∀ (B : Manifold (k + 1)) (p : B → W),
            (s a).HasPart p → (∀ j ∈ I, (∀ x, f (p x) ≤ t j) ∨ ∀ x, t j ≤ f (p x)) →
              s'.HasPart p := by
  induction e with
  | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun a I ↦
      ⟨A a, s a, m a, hs a, fun j ↦ j.elim0, fun B p hp _ ↦ hp⟩⟩
  | succ e ih =>
    obtain ⟨t, ht, ht', h⟩ := ih (J := fun j ↦ J j.castSucc) (fun j ↦ hJ _) fun i j hij ↦
      hlt _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)
    choose M s' m' hs' hL hp using h
    choose T hT h using fun a I ↦ exists_isMeagre_splits_level S (s' a I) (hs' a I) hf
    obtain ⟨u, hu, huN⟩ := not_subset.1 fun h ↦ hJ (Fin.last e) <|
      ((hN.union (isMeagre_iUnion fun j ↦ hN' (t j))).union
        (isMeagre_iUnion fun a ↦ isMeagre_iUnion fun I ↦ hT a I)).mono h
    have hlast : (Fin.snoc t u : Fin (e + 1) → ℝ) (Fin.last e) = u := Fin.snoc_last _ _
    have hcast (j : Fin e) : (Fin.snoc t u : Fin (e + 1) → ℝ) j.castSucc = t j :=
      Fin.snoc_castSucc _ _ _
    refine ⟨Fin.snoc t u, fun j ↦ ?_, fun i j hij ↦ ?_, fun a I ↦ ?_⟩
    · cases j using Fin.lastCases with
      | last => exact hlast.symm ▸ (⟨hu, fun h ↦ huN (.inl (.inl h))⟩ : u ∈ J (Fin.last e) ∧ u ∉ N)
      | cast j => exact hcast j ▸ ht j
    · cases i using Fin.lastCases with
      | last => exact absurd hij j.le_last.not_gt
      | cast i =>
        rw [hcast]
        cases j using Fin.lastCases with
        | last => exact hlast.symm ▸ fun h ↦ huN (.inl (.inr (mem_iUnion.2 ⟨i, h⟩)))
        | cast j => exact hcast j ▸ ht' i j (Fin.castSucc_lt_castSucc_iff.1 hij)
    let I' := Finset.univ.filter fun j : Fin e ↦ j.castSucc ∈ I
    have hI' {j : Fin e} : j ∈ I' ↔ j.castSucc ∈ I := by simp [I']
    by_cases hI : Fin.last e ∈ I
    · obtain ⟨M₁, s₁, m₁, hs₁, hL₁, -, hp₁⟩ :=
        h a I' u fun h ↦ huN (.inr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨I', h⟩⟩))
      refine ⟨M₁, s₁, m₁, hs₁, fun j hj L i hi ↦ ?_, fun B p hpp hpI ↦ hp₁ B p
        (hp a I' B p hpp fun j hj ↦ hcast j ▸ hpI _ (hI'.1 hj)) (hlast ▸ hpI _ hI)⟩
      cases j using Fin.lastCases with
      | last => exact hL₁ L i (hlast ▸ hi)
      | cast j =>
        rw [hcast] at hi
        have hju := hlt _ _ j.castSucc_lt_last _ (ht j).1 u hu
        exact hp₁ L i (hL a I' j (hI'.2 hj) L i hi) (.inl fun x ↦
          (hi.range_eq.subset (mem_range_self x)).trans hju)
    · refine ⟨M a I', s' a I', m' a I', hs' a I', fun j hj L i hi ↦ ?_, fun B p hpp hpI ↦
        hp a I' B p hpp fun j hj ↦ hcast j ▸ hpI _ (hI'.1 hj)⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj hI
      | cast j => exact hL a I' j (hI'.2 hj) L i (hcast j ▸ hi)

end PLTopology
