/-
The side of a context after a closed manifold is inserted into it.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.Insertion
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The side after an insertion

The side of a context is the product of a surface and an interval, and a closed three-manifold with
the same surface is inserted in its middle.  Then the side is the complement of the surface in that
manifold: the halves of the product are collars of the two copies of the surface.

## Main results

* `FurtherProofs.PropertyP.IsProductContext.insert`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

open InstantonKnot

variable {S Y N Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- The levels of two collars are moved, `-r` of the first to `1` and `r` of the second to `-1`. -/
private theorem exists_slide [CompactSpace S] [Nonempty S] [T2Space Z] {v₁ v₂ : S × ℝ → Z}
    (h₁ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v₁)
    (h₂ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ v₂) (hi : Injective (Sum.elim v₁ v₂))
    {r : ℝ} (hr : 0 < r) :
    ∃ (μ : ℝ → ℝ) (F : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z), StrictMono μ ∧ μ (-r) = 1 ∧
      (∀ s t, F (v₁ (s, t)) = v₁ (s, μ t)) ∧ (∀ s t, F (v₂ (s, t)) = v₂ (s, -μ (-t))) ∧
        ∀ z ∉ range v₁, z ∉ range v₂ → F z = z := by
  obtain ⟨φ, hφ, -, hφ₀, hφ₁, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := -r - 2)
    (b := -r - 1) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := 1 + r) (sub_lt_sub_left one_lt_two _) one_pos
        one_pos
    (by linarith)
  obtain ⟨ψ, hψ, -, hψ₀, hψ₁, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := 2)
    (b := r + 5) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -(1 + r))
        (lt_add_of_nonneg_of_lt hr.le (by norm_num)) one_pos one_pos
    (by linarith)
  let k : (S × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    (Diffeomorph.refl (𝓡 2) S ∞).prodCongr (φ.trans ψ)
  have hk : ∀ z ∉ (univ : Set S) ×ˢ Icc (-r - 2) (r + 5), k z = z := fun z hz => by
    refine Prod.ext rfl ?_
    show ψ (φ z.2) = z.2
    rcases lt_or_ge z.2 (-r - 2) with h | h
    · rw [hφ₀ _ h.le, hψ₀ _ (by linarith)]
      ring
    · have h3 : r + 5 < z.2 := not_le.1 fun h3 => hz ⟨mem_univ _, h, h3⟩
      rw [hφ₁ _ (by linarith), hψ₁ _ (by linarith)]
      ring
  let n : (S × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    (Diffeomorph.refl (𝓡 2) S ∞).prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph
  let q : Bool → S × ℝ → Z := fun i => if i then v₁ else v₂ ∘ n
  have hq : ∀ i, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (q i) := by
    rintro (_ | _)
    · exact fun z => (n.isLocalDiffeomorph z).comp _ _ (h₂ (n z))
    · exact h₁
  have hqi : ∀ i, InjOn (q i) univ := by
    rintro (_ | _)
    · exact ((hi.comp Sum.inr_injective).comp n.injective).injOn
    · exact (hi.comp Sum.inl_injective).injOn
  have hd : Pairwise fun i j => Disjoint (q i '' univ) (q j '' univ) := by
    have h3 : Disjoint (q true '' univ) (q false '' univ) := disjoint_left.2 <| by
      rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
      exact Sum.inr_ne_inl (hi (a₁ := .inr (n y)) (a₂ := .inl x) hy)
    rintro (_ | _) (_ | _) h
    exacts [absurd rfl h, h3.symm, h3, absurd rfl h]
  have hC : IsClosed (⋃ i, q i '' (univ : Set S) ×ˢ Icc (-r - 2) (r + 5)) :=
    (isCompact_iUnion fun i => (isCompact_univ.prod isCompact_Icc).image
      (hq i).contMDiff.continuous).isClosed
  have hb : Bijective (Manifold.implantFamily q univ k) :=
    ⟨Manifold.injective_implantFamily hqi hd k.injective.injOn (mapsTo_univ _ _),
      range_eq_univ.1 (by
        rw [Manifold.range_implantFamily hqi hd, image_univ_of_surjective (EquivLike.surjective k),
          compl_union_self])⟩
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Manifold.implantFamily q univ k) :=
    Manifold.isLocalDiffeomorphAt_implantFamily isOpen_univ (fun i z _ => hq i z) hqi hd
      (subset_univ _) hC (fun z _ => k.isLocalDiffeomorph z) hk (mapsTo_univ _ _)
  refine ⟨ψ ∘ φ, hl.diffeomorphOfBijective hb, hψ.comp hφ, ?_, fun s t =>
    Manifold.implantFamily_apply hqi hd k true (mem_univ (s, t)), fun s t => ?_, fun z h3 h4 =>
      Manifold.implantFamily_of_notMem k fun i => ?_⟩
  · show ψ (φ (-r)) = 1
    rw [hφ₁ _ (sub_le_self _ zero_le_one), hψ₀ _ (by linarith)]
    ring
  · refine Eq.trans ?_ (Manifold.implantFamily_apply hqi hd k false (mem_univ (s, -t)))
    exact congrArg (Manifold.implantFamily q univ k) (congrArg v₂ (Prod.ext rfl (neg_neg t).symm))
  · rintro ⟨x, -, hx⟩
    cases i
    exacts [h4 ⟨n x, hx⟩, h3 ⟨x, hx⟩]

/-- The collar is run through by the line. -/
private theorem exists_squeeze_eq {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-ρ) ρ) :
    ∃ t, squeeze ρ t = θ := by
  have h1 : Real.pi * θ / (2 * ρ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have := Real.pi_pos
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [hθ.1]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [hθ.2]
  refine ⟨Real.tan (Real.pi * θ / (2 * ρ)), ?_⟩
  rw [squeeze, Real.arctan_tan h1.1 h1.2]
  have := Real.pi_ne_zero
  field_simp

variable [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ Z]
  {o₁ : Manifold.Orientation (𝓡 3) Y} {o₂ : Manifold.Orientation (𝓡 3) N}
  {o : Manifold.Orientation (𝓡 3) Z} {J : S × ℝ → Y} {u : S × ℝ → N} {v₁ v₂ : S × ℝ → Z}
  {Ψ : Y ⊕ N ≃ Z} {h : N → ℝ} {a b E : N → ℂ} {F : Y → ℂ} {ρ r : ℝ} {q q' : S → ℝ} {P : Piece Y}

/-- The side after the insertion is the complement of the surface in the inserted manifold. -/
private theorem hasCopiesOf_insert [CompactSpace S] [Nonempty S] [T2Space Y] [CompactSpace Y]
    [T2Space Z] (H : IsProductContext u q q' h a b E) (hP : IsCutPiece P F J r q q')
    (hF : IsCircleMap F) (hJ : IsCollar F J ρ) (hρ : ρ < Real.pi) (hr : r ∈ Ioo 0 ρ)
    (X : IsCrossGluing o₁ o₂ o (fun p => J (p.1, squeeze ρ p.2)) u v₁ v₂ Ψ) :
    HasCopiesOf {⟨Y, P⟩} (Sum.elim (fun _ => 1) h ∘ Ψ.symm)
      (Sum.elim (fun _ => -1) E ∘ Ψ.symm) := by
  obtain ⟨h', hh'⟩ : ∃ h' : Z → ℝ, h' = Sum.elim (fun _ => 1) h ∘ Ψ.symm := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Z → ℂ, E' = Sum.elim (fun _ => -1) E ∘ Ψ.symm := ⟨_, rfl⟩
  rw [← hh', ← hE']
  have hl : ∀ y, h' (Ψ (.inl y)) = 1 := fun y => by simp [hh']
  have hr' : ∀ y, h' (Ψ (.inr y)) = h y ∧ E' (Ψ (.inr y)) = E y := fun y => by simp [hh', hE']
  -- the collar of the surface
  have hm := squeeze_mem hJ.pos
  have hmono := strictMono_squeeze hJ.pos
  have harg : ∀ s t, Complex.arg (F (J (s, squeeze ρ t))) = squeeze ρ t := fun s t =>
    hJ.arg_apply hρ.le s (hm t)
  obtain ⟨t₀, ht₀⟩ := exists_squeeze_eq hJ.pos ⟨neg_lt_iff_pos_add.2 (add_pos hr.1 hJ.pos), hr.2⟩
  have hneg : ∀ t, squeeze ρ (-t) = -squeeze ρ t := fun t => by simp [squeeze, Real.arctan_neg]
  have ht₀' : 0 < t₀ := hmono.lt_iff_lt.1 (by rw [ht₀, InstantonKnot.squeeze_zero]; exact hr.1)
  have hside : ∀ y, (0 ≤ P.height y ↔ r ≤ |Complex.arg (F y)|) ∧
      (P.height y = 0 → |Complex.arg (F y)| = r) := fun y => by
    have h1 : (F y).re = Real.cos |Complex.arg (F y)| := by
      rw [Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.1 (by simp [hF.norm_eq_one])),
        hF.norm_eq_one, div_one]
    have h2 : |Complex.arg (F y)| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
    have h3 : r ∈ Icc 0 Real.pi := ⟨hr.1.le, (hr.2.trans hρ).le⟩
    rw [hP.height_eq, h1, sub_nonneg, sub_eq_zero]
    exact ⟨Real.strictAntiOn_cos.le_iff_ge h2 h3, fun h4 => (Real.injOn_cos h3 h2 h4).symm⟩
  have hcollar : ∀ y, |Complex.arg (F y)| < ρ → ∃ s t, y = J (s, squeeze ρ t) := fun y hy => by
    obtain ⟨s, hs⟩ := hJ.exists_eq y hy
    obtain ⟨t, ht⟩ := exists_squeeze_eq hJ.pos (abs_lt.1 hy)
    exact ⟨s, t, by rw [ht, hs]⟩
  have hside' : ∀ s t, 0 ≤ P.height (J (s, squeeze ρ t)) ↔ t₀ ≤ |t| := fun s t => by
    have h1 : |squeeze ρ t| = squeeze ρ |t| := by
      rcases abs_cases t with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, abs_of_nonneg]
        rw [← InstantonKnot.squeeze_zero ρ]
        exact hmono.monotone h2
      · rw [h1, hneg, abs_of_nonpos]
        rw [← InstantonKnot.squeeze_zero ρ]
        exact hmono.monotone h2.le
    rw [(hside _).1, harg, h1, ← ht₀, hmono.le_iff_le]
  -- the collars of the new manifold
  have hu := H.isOpenEmbedding.injective
  have k1 : ∀ s, ∀ t ≤ 0, v₁ (s, t) = Ψ (.inl (J (s, squeeze ρ t))) := fun s t ht =>
    (X.isReglued.apply_of_nonpos (.inl s) t ht).symm
  have k2 : ∀ s, ∀ t > 0, v₁ (s, t) = Ψ (.inr (u (s, t))) := fun s t ht =>
    (X.isReglued.apply_of_pos (.inr s) t ht).symm
  have k3 : ∀ s, ∀ t ≤ 0, v₂ (s, t) = Ψ (.inr (u (s, t))) := fun s t ht =>
    (X.isReglued.apply_of_nonpos (.inr s) t ht).symm
  have k4 : ∀ s, ∀ t > 0, v₂ (s, t) = Ψ (.inl (J (s, squeeze ρ t))) := fun s t ht =>
    (X.isReglued.apply_of_pos (.inl s) t ht).symm
  have hside₂ : ∀ s t, 0 ≤ h (u (s, t)) ↔ t ∈ Icc (-1) 1 := fun s t =>
    (H.nonneg_iff _).trans ⟨fun ⟨s', t', ht', e⟩ => by cases hu e; exact ht',
      fun ht => ⟨s, t, ht, rfl⟩⟩
  have hv₁ : ∀ s t, 0 ≤ h' (v₁ (s, t)) ↔ t ≤ 1 := fun s t => by
    rcases le_or_gt t 0 with ht | ht
    · rw [k1 s t ht, hl]
      exact iff_of_true zero_le_one (ht.trans zero_le_one)
    · rw [k2 s t ht, (hr' _).1, hside₂]
      exact and_iff_right (le_trans (by norm_num) ht.le)
  have hv₂ : ∀ s t, 0 ≤ h' (v₂ (s, t)) ↔ -1 ≤ t := fun s t => by
    rcases le_or_gt t 0 with ht | ht
    · rw [k3 s t ht, (hr' _).1, hside₂]
      exact and_iff_left (ht.trans zero_le_one)
    · rw [k4 s t ht, hl]
      exact iff_of_true zero_le_one (le_trans (by norm_num) ht.le)
  obtain ⟨μ, f, hμ, hμ₀, hf₁, hf₂, hf⟩ := exists_slide X.isLocalDiffeomorph_fst
    X.isLocalDiffeomorph_snd X.injective.2.2 ht₀'
  have hcut : ∀ y, F y = 1 ↔ ∃ s, J (s, squeeze ρ 0) = y :=
    (hJ.exists_openCollar hρ hF.contMDiff.continuous hF.norm_eq_one).2.2.eq_one_iff
  let W : TopologicalSpace.Opens Y :=
    ⟨{y | F y ≠ 1}, isOpen_ne_fun hF.contMDiff.continuous continuous_const⟩
  have hout : ∀ y, (∀ s t, y ≠ J (s, squeeze ρ t)) → f (Ψ (.inl y)) = Ψ (.inl y) := fun y hy => by
    refine hf _ ?_ ?_
    · rintro ⟨⟨s, t⟩, e⟩
      rcases le_or_gt t 0 with ht | ht
      · exact hy s t (Sum.inl_injective (Ψ.injective (e.symm.trans (k1 s t ht))))
      · exact Sum.inl_ne_inr (Ψ.injective (e.symm.trans (k2 s t ht)))
    · rintro ⟨⟨s, t⟩, e⟩
      rcases le_or_gt t 0 with ht | ht
      · exact Sum.inl_ne_inr (Ψ.injective (e.symm.trans (k3 s t ht)))
      · exact hy s t (Sum.inl_injective (Ψ.injective (e.symm.trans (k4 s t ht))))
  refine fun z hz => ⟨⟨Y, P⟩, rfl, W, fun x => f (Ψ (.inl x)), 1, ⟨fun y hy h1 => ?_, fun x => ?_,
    fun x x' e => ?_, one_pow 2, fun x => ?_, fun x hx => ?_⟩, ?_⟩
  · have h2 := (hside y).1.1 hy
    rw [show F y = 1 from h1, Complex.arg_one, abs_zero] at h2
    exact hr.1.not_ge h2
  · exact ((Manifold.isLocalDiffeomorph_subtype_val W x).comp _ _ (X.isLocalDiffeomorphAt_inl x.1
      fun h1 => x.2 ((hcut _).2 h1))).comp _ _ (f.isLocalDiffeomorph _)
  · exact Subtype.ext (Sum.inl_injective (Ψ.injective (f.injective e)))
  · by_cases h1 : ∃ s t, x.1 = J (s, squeeze ρ t)
    · obtain ⟨s, t, h1⟩ := h1
      refine Iff.trans ?_ (h1 ▸ hside' s t).symm
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [h1, ← k1 s t ht.le, hf₁, hv₁, ← hμ₀, hμ.le_iff_le, abs_of_neg ht, le_neg]
      · exact absurd ((hcut _).2 ⟨s, h1.symm⟩) x.2
      · rw [h1, ← k4 s t ht, hf₂, hv₂, neg_le_neg_iff, ← hμ₀, hμ.le_iff_le, abs_of_pos ht,
          neg_le_neg_iff]
    · rw [hout x fun s t h2 => h1 ⟨s, t, h2⟩, hl]
      refine iff_of_true zero_le_one ((hside _).1.2 (hr.2.le.trans (not_lt.1 fun h2 => h1 ?_)))
      exact hcollar _ h2
  · have h1 := (hside _).2 hx
    obtain ⟨s, hs⟩ := hJ.exists_eq x.1 (h1.trans_lt hr.2)
    rw [one_mul]
    rcases eq_or_eq_neg_of_abs_eq h1 with h2 | h2 <;> rw [h2] at hs
    · have h3 : E' (f (Ψ (.inl x.1))) = E (u (s, -1)) := by
        rw [← hs, ← ht₀, ← k4 s t₀ ht₀', hf₂, hμ₀, k3 s _ (by norm_num), (hr' _).2]
      have h4 := hP.sign_right s
      have h5 := H.sign_left s
      rw [hs] at h4
      rw [h3, h4.1, h4.2]
      refine ⟨?_, h5.2⟩
      rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, h5.1, eq_comm, h5.2,
        eq_comm (a := (0 : ℝ))]
    · have h3 : E' (f (Ψ (.inl x.1))) = E (u (s, 1)) := by
        rw [← hs, ← ht₀, ← hneg, ← k1 s (-t₀) (neg_nonpos.2 ht₀'.le), hf₁, hμ₀, k2 s _ one_pos,
            (hr' _).2]
      have h4 := hP.sign_left s
      have h5 := H.sign_right s
      rw [hs] at h4
      rw [h3, h4.1, h4.2]
      exact h5
  · obtain ⟨z', rfl⟩ := f.surjective z
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z'
    · refine ⟨⟨y, fun h1 => ?_⟩, rfl⟩
      obtain ⟨s, rfl⟩ := (hcut y).1 h1
      change 0 ≤ h' (f (Ψ (.inl (J (s, squeeze ρ 0))))) at hz
      rw [← k1 s 0 le_rfl, hf₁, hv₁, ← hμ₀, hμ.le_iff_le] at hz
      exact hz.not_gt (neg_lt_zero.2 ht₀')
    · exfalso
      change 0 ≤ h' (f (Ψ (.inr y))) at hz
      by_cases h1 : y ∈ range u
      · obtain ⟨⟨s, t⟩, rfl⟩ := h1
        rcases le_or_gt t 0 with ht | ht
        · rw [← k3 s t ht, hf₂, hv₂, neg_le_neg_iff, ← hμ₀, hμ.le_iff_le] at hz
          exact hz.not_gt (neg_lt_neg (ht.trans_lt ht₀'))
        · rw [← k2 s t ht, hf₁, hv₁, ← hμ₀, hμ.le_iff_le] at hz
          exact hz.not_gt (neg_lt_iff_pos_add.2 (add_pos ht ht₀'))
      · rw [hf, (hr' _).1, H.nonneg_iff] at hz
        · obtain ⟨s, t, -, rfl⟩ := hz
          exact h1 ⟨_, rfl⟩
        · rintro ⟨⟨s, t⟩, e⟩
          rcases le_or_gt t 0 with ht | ht
          · exact Sum.inr_ne_inl (Ψ.injective (e.symm.trans (k1 s t ht)))
          · exact h1 ⟨_, (Sum.inr_injective (Ψ.injective (e.symm.trans (k2 s t ht)))).symm⟩
        · rintro ⟨⟨s, t⟩, e⟩
          rcases le_or_gt t 0 with ht | ht
          · exact h1 ⟨_, (Sum.inr_injective (Ψ.injective (e.symm.trans (k3 s t ht)))).symm⟩
          · exact Sum.inr_ne_inl (Ψ.injective (e.symm.trans (k4 s t ht)))

/-- **A closed manifold is inserted into the side.**  The new side is the complement of the surface
in that manifold. -/
theorem IsProductContext.insert [CompactSpace S] [Nonempty S] [T2Space Y] [CompactSpace Y]
    [CompactSpace N] [T2Space Z] [CompactSpace Z] (H : IsProductContext u q q' h a b E)
    (hP : IsCutPiece P F J r q q') (hF : IsCircleMap F) (hJ : IsCollar F J ρ) (hρ : ρ < Real.pi)
    (hr : r ∈ Ioo 0 ρ)
    (X : IsCrossGluing o₁ o₂ o (fun p => J (p.1, squeeze ρ p.2)) u v₁ v₂ Ψ) :
    IsContext (Sum.elim (fun _ => 1) h ∘ Ψ.symm) (Sum.elim (fun _ => 1) a ∘ Ψ.symm)
        (Sum.elim (fun _ => 1) b ∘ Ψ.symm) (Sum.elim (fun _ => -1) E ∘ Ψ.symm) ∧
      HasCopiesOf {⟨Y, P⟩} (Sum.elim (fun _ => 1) h ∘ Ψ.symm)
        (Sum.elim (fun _ => -1) E ∘ Ψ.symm) := by
  refine ⟨H.toIsContext.insert X fun p => ?_, hasCopiesOf_insert H hP hF hJ hρ hr X⟩
  filter_upwards [H.isOpenEmbedding.isOpenMap.image_mem_nhds (prod_mem_nhds univ_mem
    (Icc_mem_nhds (by norm_num : -(1 / 2) < (0 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)))]
  rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
  exact H.apply_eq s t (abs_le.2 ht)

end FurtherProofs.PropertyP

end
