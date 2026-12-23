import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureHomotopy
import Canon.Lemmas.Links2.Proofs.PetalPath.Picture
import Canon.Lemmas.Skein.LadderGraph

/-!
# Paths with petals as banded graphs

In a surface with a diffeomorphism onto the planar region with `g` holes, the discs and strips of
the picture of a path with petals form an official banded graph.  It has `2 g + 2` vertices along
the path, the two ends being univalent, and a vertex of valence two over each hole, where the two
legs of a petal meet.

## Main definitions

* `Published2.Links.PetalPath.graph`: the path with petals as a `Skein.StripGraph`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real

namespace Published2.Links.PetalPath

open Canon.BHMVPlanar (planarRegion petalCell petalCentre lowBox stripSquare lowBox_subset
  petalCell_subset)

/-! ### From the plane to the surface -/

theorem zero_mem_planarRegion (g : ℕ) : (0 : ℝ × ℝ) ∈ planarRegion g := by
  rw [Canon.BHMVPlanar.mem_planarRegion]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨by simp only [Prod.fst_zero, Prod.snd_zero]; nlinarith, fun i => ?_⟩
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  simp only [Prod.fst_zero, Prod.snd_zero]
  nlinarith

open scoped Classical in
/-- A point of the plane as one of the planar region, if it is one. -/
def toRegion (g : ℕ) (q : ℝ × ℝ) : planarRegion g :=
  if h : q ∈ planarRegion g then ⟨q, h⟩ else ⟨0, zero_mem_planarRegion g⟩

theorem coe_toRegion {g : ℕ} {q : ℝ × ℝ} (h : q ∈ planarRegion g) : (toRegion g q : ℝ × ℝ) = q := by
  rw [toRegion, dif_pos h]

section Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {g : ℕ}
  (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g) {f : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)}

/-- A smooth map into the planar region is smooth into the surface. -/
theorem contMDiffOn_symm (hf : ContDiff ℝ ∞ f) (hs : ∀ q ∈ s, f q ∈ planarRegion g) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => ψ.symm (toRegion g (f q))) s := by
  refine ψ.symm.contMDiff.comp_contMDiffOn fun q hq => ?_
  refine (ContMDiffWithinAt.subtypeVal_comp_iff (planarRegion g)
    (fun q => toRegion g (f q)) s q).1 ?_
  exact (hf.contMDiff q).contMDiffWithinAt.congr (fun p hp => coe_toRegion (hs p hp))
    (coe_toRegion (hs q hq))

/-- A map into the planar region with a smooth left inverse is immersed into the surface. -/
theorem mfderivWithin_symm_injective (hf : ContDiff ℝ ∞ f) (hs : ∀ q ∈ s, f q ∈ planarRegion g)
    {u : ℝ × ℝ → ℝ × ℝ} (hu : ContDiff ℝ ∞ u) (huf : ∀ q ∈ s, u (f q) = q) {q : ℝ × ℝ}
    (hq : q ∈ s) (hsq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) s q) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      (fun q => ψ.symm (toRegion g (f q))) s q) := by
  set φ : ℝ × ℝ → F := fun q => ψ.symm (toRegion g (f q))
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : F => u (ψ p) :=
    hu.contMDiff.comp (contMDiff_subtype_val.comp ψ.contMDiff)
  have h2 : ∀ p ∈ s, ((fun p : F => u (ψ p)) ∘ φ) p = id p := fun p hp => by
    simp [φ, coe_toRegion (hs p hp), huf p hp]
  have h3 := mfderiv_comp_mfderivWithin q ((h1 (φ q)).mdifferentiableAt (by simp))
    ((contMDiffOn_symm ψ hf hs q hq).mdifferentiableWithinAt (by simp)) hsq
  refine Function.Injective.of_comp (f := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun p : F => u (ψ p)) (φ q)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← h3, mfderivWithin_congr h2 (h2 q hq),
    mfderivWithin_id hsq]
  exact fun _ _ h => h

/-- The set of a surface that an embedded rectangle of the planar region gives is a closed disc. -/
theorem nonempty_homeomorph_preimage [T2Space F] {a₀ a₁ b₀ b₁ : ℝ} (ha : a₀ < a₁) (hb : b₀ < b₁)
    (hf : ContinuousOn f (Icc a₀ a₁ ×ˢ Icc b₀ b₁)) (hi : InjOn f (Icc a₀ a₁ ×ˢ Icc b₀ b₁))
    (hs : f '' (Icc a₀ a₁ ×ˢ Icc b₀ b₁) ⊆ planarRegion g) :
    Nonempty ({p : F | (ψ p : ℝ × ℝ) ∈ f '' (Icc a₀ a₁ ×ˢ Icc b₀ b₁)} ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := Skein.LadderGraph.box_homeomorph ha hb
  set R : Set (ℝ × ℝ) := Icc a₀ a₁ ×ˢ Icc b₀ b₁
  have hR : ∀ q : R, f q ∈ planarRegion g := fun q => hs (mem_image_of_mem f q.2)
  have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let k : R → {p : F | (ψ p : ℝ × ℝ) ∈ f '' R} := fun q =>
    ⟨ψ.symm ⟨f q, hR q⟩, by simpa using mem_image_of_mem f q.2⟩
  have hk : Continuous k := (ψ.symm.continuous.comp
    ((hf.comp_continuous continuous_subtype_val fun q => q.2).subtype_mk hR)).subtype_mk _
  have hkb : Function.Bijective k := by
    constructor
    · intro q q' h
      have h := congrArg (fun p => (ψ p.1 : ℝ × ℝ)) h
      simp only [k, Diffeomorph.apply_symm_apply] at h
      exact Subtype.ext (hi q.2 q'.2 h)
    · rintro ⟨p, q, hq, hp⟩
      exact ⟨⟨q, hq⟩, Subtype.ext (ψ.injective (Subtype.ext (by simp [k, hp])))⟩
  let h₁ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hkb) hk
  let h₂ : R ≃ₜ Skein.LadderGraph.box a₀ a₁ b₀ b₁ :=
    { toFun := fun q => ⟨!₂[q.1.1, q.1.2], by
        simpa [Skein.LadderGraph.box, mem_prod] using mem_prod.1 q.2⟩
      invFun := fun x => ⟨(x.1 0, x.1 1), x.2⟩
      left_inv := fun q => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by ext i; fin_cases i <;> simp)
      continuous_toFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => ?_)) _
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun :=
        (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).prodMk
          ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val)).subtype_mk _ }
  exact ⟨h₁.symm.trans (h₂.trans e)⟩

end Surface

/-! ### The graph -/

/-- The ends of the edges. -/
def ends (g : ℕ) : Fin (2 * g + 1 + 2 * g) → Bool → Fin (2 * g + 2 + g) :=
  Fin.addCases (fun t b => Fin.castAdd g (if b then t.castSucc else t.succ))
    fun t b => if b then Fin.natAdd (2 * g + 2) ⟨t / 2, by omega⟩ else Fin.castAdd g t.succ.castSucc

/-- The discs of the vertices in the plane. -/
def planeDisc (g : ℕ) : Fin (2 * g + 2 + g) → Set (ℝ × ℝ) :=
  Fin.addCases (fun t => box g t) fun j => archPoint (3 * ((j : ℕ) + 1)) '' archSquare

/-- The strips of the edges in the plane. -/
def planeStrip (g : ℕ) : Fin (2 * g + 1 + 2 * g) → ℝ × ℝ → ℝ × ℝ :=
  Fin.addCases (fun t => pathBar t) fun t => legBar t

variable {g : ℕ}

theorem box_subset (t : Fin (2 * g + 2)) : box g t ⊆ lowBox g := by
  intro q hq
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := mem_windowBox (level_lt (by omega)) hq
  have h5 := column_mono (Nat.zero_le ((t : ℕ) - 1))
  have h6 := column_mono (Nat.min_le_right (t : ℕ) (2 * g))
  have h7 : column 0 = 9 / 8 := by norm_num [column]
  have h8 : column (2 * g) = 3 * g + 9 / 8 := by simp [column]
  have h9 := lt_level (2 * t + 2)
  have h10 := level_lt (show 0 < 2 * (t : ℕ) + 1 by omega)
  rw [level_zero] at h10
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem strip_mem_lowBox (e : Fin (2 * g + 1 + 2 * g)) {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    planeStrip g e q ∈ lowBox g := by
  have key : ∀ {t m n : ℕ}, t ≤ 2 * g → n < m →
      bar (column t) (level m) (level n) q ∈ lowBox g := by
    intro t m n ht hmn
    obtain ⟨h1, ⟨h2, h3⟩, -⟩ := bar_mem (x := column t) (level_lt hmn) hq
    obtain ⟨h8, h9⟩ := abs_le.1 h1
    have h5 := column_mono (Nat.zero_le t)
    have h6 := column_mono ht
    have h7 : column 0 = 9 / 8 := by norm_num [column]
    have h8 : column (2 * g) = 3 * g + 9 / 8 := by simp [column]
    have h9 := lt_level m
    have h10 := level_le (Nat.zero_le n)
    rw [level_zero] at h10
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  induction e using Fin.addCases with
  | left t =>
    rw [planeStrip, Fin.addCases_left]
    exact key (by omega) (by omega)
  | right t =>
    rw [planeStrip, Fin.addCases_right]
    exact key (by omega) (by omega)

theorem arch_subset (j : Fin g) :
    archPoint (3 * ((j : ℕ) + 1)) '' archSquare ⊆ petalCell (petalCentre j) := by
  rintro _ ⟨q, hq, rfl⟩
  exact (archPoint_mem _ hq).1

theorem pathBar_notMem_arch {t : ℕ} {c : ℝ} {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    pathBar t q ∉ archPoint c '' archSquare := by
  rintro ⟨p, hp, e⟩
  obtain ⟨⟨-, ⟨h, -⟩, -⟩, -⟩ := archPoint_mem c hp
  obtain ⟨-, ⟨-, h3⟩, -⟩ :=
    bar_mem (x := column t) (level_lt (show 2 * t + 2 < 2 * t + 3 by omega)) hq
  have := level_lt (show 0 < 2 * t + 2 by omega)
  rw [e, ← level_zero] at h
  exact absurd (h.trans h3) (not_le.2 this)

theorem planeStrip_mem_planeDisc (e : Fin (2 * g + 1 + 2 * g)) (v : Fin (2 * g + 2 + g))
    {q : ℝ × ℝ} (hq : q ∈ stripSquare) :
    planeStrip g e q ∈ planeDisc g v ↔ ∃ b, ends g e b = v ∧ q.1 = if b then 1 else 0 := by
  induction e using Fin.addCases with
  | left t =>
    induction v using Fin.addCases with
    | left s =>
      simp only [planeStrip, planeDisc, ends, Fin.addCases_left]
      rw [pathBar_mem_box (by omega) hq]
      simp [Fin.ext_iff]
      tauto
    | right j =>
      simp only [planeStrip, planeDisc, ends, Fin.addCases_left, Fin.addCases_right]
      refine iff_of_false (pathBar_notMem_arch hq) ?_
      rintro ⟨b, hb, -⟩
      have := congrArg Fin.val hb
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  | right t =>
    have ht : (t : ℕ) / 2 < g := by omega
    induction v using Fin.addCases with
    | left s =>
      simp only [planeStrip, planeDisc, ends, Fin.addCases_left, Fin.addCases_right]
      rw [legBar_mem_box (by omega) hq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨false, Fin.ext (by simp [h1]), h2⟩
      · rintro ⟨_ | _, hb, h⟩ <;> have := congrArg Fin.val hb <;> simp at this h
        · exact ⟨this.symm, h⟩
        · omega
    | right j =>
      simp only [planeStrip, planeDisc, ends, Fin.addCases_right]
      rw [legBar_mem_arch hq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨true, Fin.ext (by simp [h1]), h2⟩
      · rintro ⟨_ | _, hb, h⟩ <;> have := congrArg Fin.val hb <;> simp at this h
        · omega
        · exact ⟨this.symm, h⟩

theorem planeStrip_injective {e e' : Fin (2 * g + 1 + 2 * g)} {q q' : ℝ × ℝ} (hq : q ∈ stripSquare)
    (hq' : q' ∈ stripSquare) (h : planeStrip g e q = planeStrip g e' q') : e = e' ∧ q = q' := by
  have hinj : ∀ {x lo hi}, lo < hi → bar x lo hi q = bar x lo hi q' → q = q' := fun h e => by
    rw [← bar_inverse h q, e, bar_inverse h q']
  have hp : ∀ t : ℕ, level (2 * t + 3) < level (2 * t + 2) := fun t => level_lt (by omega)
  have hl : ∀ t : ℕ, level (2 * t + 3) < level 0 := fun t => level_lt (by omega)
  have key : ∀ (t s : ℕ) {p p' : ℝ × ℝ}, p ∈ stripSquare → p' ∈ stripSquare →
      pathBar t p ≠ legBar s p' := by
    intro t s p p' hp' hs' e
    obtain ⟨h1, ⟨-, h3⟩, -⟩ := bar_mem (x := column t) (hp t) hp'
    obtain ⟨h1', ⟨h2', -⟩, -⟩ := bar_mem (x := column (s + 1)) (hl s) hs'
    rw [show bar (column t) (level (2 * t + 3)) (level (2 * t + 2)) p = legBar s p' from e] at h1 h3
    change |(legBar s p').1 - column (s + 1)| ≤ 1 / 20 at h1'
    change level (2 * s + 3) ≤ (legBar s p').2 at h2'
    obtain ⟨h4, h5⟩ := abs_le.1 h1
    obtain ⟨h4', h5'⟩ := abs_le.1 h1'
    rcases lt_trichotomy t (s + 1) with h | rfl | h
    · have := column_add_le h
      linarith
    · have := level_lt (show 2 * s + 3 < 2 * (s + 1) + 2 by omega)
      linarith
    · have := column_add_le h
      linarith
  induction e using Fin.addCases with
  | left t =>
    induction e' using Fin.addCases with
    | left s =>
      simp only [planeStrip, Fin.addCases_left] at h
      obtain ⟨-, ⟨h2, h3⟩, -⟩ := bar_mem (x := column t) (hp t) hq
      obtain ⟨-, ⟨h2', h3'⟩, -⟩ := bar_mem (x := column s) (hp s) hq'
      rw [← show pathBar t q = bar (column s) (level (2 * s + 3)) (level (2 * s + 2)) q' from h]
        at h2' h3'
      change level (2 * t + 3) ≤ (pathBar t q).2 at h2
      change (pathBar t q).2 ≤ level (2 * t + 2) at h3
      obtain rfl : t = s := by
        rcases lt_trichotomy t s with h | h | h
        · have := level_lt (show 2 * (t : ℕ) + 3 < 2 * s + 2 by omega)
          linarith
        · exact h
        · have := level_lt (show 2 * (s : ℕ) + 3 < 2 * t + 2 by omega)
          linarith
      exact ⟨rfl, hinj (hp t) h⟩
    | right s =>
      simp only [planeStrip, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd h (key t s hq hq')
  | right t =>
    induction e' using Fin.addCases with
    | left s =>
      simp only [planeStrip, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd h.symm (key s t hq' hq)
    | right s =>
      simp only [planeStrip, Fin.addCases_right] at h
      obtain ⟨h1, -⟩ := bar_mem (x := column (t + 1)) (hl t) hq
      obtain ⟨h1', -⟩ := bar_mem (x := column (s + 1)) (hl s) hq'
      rw [← show legBar t q = bar (column (s + 1)) (level (2 * s + 3)) (level 0) q' from h] at h1'
      change |(legBar t q).1 - column (t + 1)| ≤ 1 / 20 at h1
      obtain ⟨h4, h5⟩ := abs_le.1 h1
      obtain ⟨h4', h5'⟩ := abs_le.1 h1'
      obtain rfl : t = s := by
        rcases lt_trichotomy t s with h | h | h
        · have := column_add_le (show (t : ℕ) + 1 < s + 1 by omega)
          linarith
        · exact h
        · have := column_add_le (show (s : ℕ) + 1 < t + 1 by omega)
          linarith
      exact ⟨rfl, hinj (hl t) h⟩

/-- The strips are smooth with smooth left inverses. -/
theorem contDiff_planeStrip (e : Fin (2 * g + 1 + 2 * g)) : ContDiff ℝ ∞ (planeStrip g e) ∧
    ∃ u : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ u ∧ ∀ q, u (planeStrip g e q) = q := by
  have key : ∀ {x lo hi : ℝ}, lo < hi → ContDiff ℝ ∞ (bar x lo hi) ∧
      ∃ u : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ u ∧ ∀ q, u (bar x lo hi q) = q :=
    fun {x lo hi} h => ⟨contDiff_bar _ _ _, fun p => ((p.2 - lo) * (hi - lo)⁻¹, 20 * (p.1 - x)),
      by fun_prop, bar_inverse h⟩
  induction e using Fin.addCases with
  | left t =>
    rw [planeStrip, Fin.addCases_left]
    exact key (level_lt (by omega))
  | right t =>
    rw [planeStrip, Fin.addCases_right]
    exact key (level_lt (by omega))

theorem planeDisc_subset (hg : 1 ≤ g) (v : Fin (2 * g + 2 + g)) :
    planeDisc g v ⊆ planarRegion g := by
  induction v using Fin.addCases with
  | left t =>
    rw [planeDisc, Fin.addCases_left]
    exact (box_subset t).trans (lowBox_subset hg)
  | right j =>
    rw [planeDisc, Fin.addCases_right]
    exact (arch_subset j).trans (petalCell_subset j)

theorem strip_mem_planarRegion (hg : 1 ≤ g) (e : Fin (2 * g + 1 + 2 * g)) {q : ℝ × ℝ}
    (hq : q ∈ stripSquare) : planeStrip g e q ∈ planarRegion g :=
  lowBox_subset hg (strip_mem_lowBox e hq)

theorem disjoint_planeDisc {v w : Fin (2 * g + 2 + g)} (h : v ≠ w) :
    Disjoint (planeDisc g v) (planeDisc g w) := by
  have hb : ∀ (t : ℕ) {q}, q ∈ box g t → q.2 ∈ Icc (level (2 * t + 2)) (level (2 * t + 1)) :=
    fun t q hq => (mem_windowBox (level_lt (by omega)) hq).2.1
  have h1 : ∀ t s : ℕ, t < s → Disjoint (box g t) (box g s) := fun t s h =>
    Set.disjoint_left.2 fun q hq hq' => by
      have := level_lt (show 2 * t + 2 < 2 * s + 1 by omega)
      exact absurd ((hb t hq).1.trans (hb s hq').2) (not_le.2 this)
  have h2 : ∀ (t : ℕ) (j : Fin g),
      Disjoint (box g t) (archPoint (3 * ((j : ℕ) + 1)) '' archSquare) := fun t j =>
    Set.disjoint_left.2 fun q hq hq' => by
      have := level_lt (show 0 < 2 * t + 1 by omega)
      rw [level_zero] at this
      exact absurd ((arch_subset j hq').2.1.1.trans (hb t hq).2) (not_le.2 this)
  induction v using Fin.addCases with
  | left t =>
    induction w using Fin.addCases with
    | left s =>
      simp only [planeDisc, Fin.addCases_left]
      rcases lt_or_gt_of_ne (fun e => h (congrArg _ e) : t ≠ s) with h | h
      exacts [h1 t s h, (h1 s t h).symm]
    | right j =>
      simp only [planeDisc, Fin.addCases_left, Fin.addCases_right]
      exact h2 t j
  | right i =>
    induction w using Fin.addCases with
    | left s =>
      simp only [planeDisc, Fin.addCases_left, Fin.addCases_right]
      exact (h2 s i).symm
    | right j =>
      simp only [planeDisc, Fin.addCases_right]
      exact Set.disjoint_left.2 fun q hq hq' => h (congrArg _
        (Canon.BHMVPlanar.eq_of_mem_petalCell (arch_subset i hq) (arch_subset j hq')))

/-- At most three edges end at a vertex. -/
theorem card_ends_le (v : Fin (2 * g + 2 + g)) :
    (Finset.univ.filter fun h : Fin (2 * g + 1 + 2 * g) × Bool => ends g h.1 h.2 = v).card ≤ 3 := by
  let slot : Fin (2 * g + 1 + 2 * g) × Bool → Fin 3 := fun h =>
    Fin.addCases (fun _ => if h.2 then 1 else 0)
      (fun t => if h.2 then (if (t : ℕ) % 2 = 0 then 0 else 1) else 2) h.1
  refine (Finset.card_le_card_of_injOn slot (fun _ _ => Finset.mem_univ _) ?_).trans_eq
    (by simp : (Finset.univ : Finset (Fin 3)).card = 3)
  rintro ⟨e, b⟩ he ⟨e', b'⟩ he' h
  replace he : ends g e b = v := by simpa using he
  replace he' : ends g e' b' = v := by simpa using he'
  have he := congrArg Fin.val (he.trans he'.symm)
  clear he'
  induction e using Fin.addCases <;> induction e' using Fin.addCases <;> cases b <;> cases b' <;>
    simp only [ends, slot, Fin.addCases_left, Fin.addCases_right, if_true, if_false,
      Bool.false_eq_true] at he h <;>
    simp [Fin.ext_iff] at he h ⊢ <;> first | omega | (split_ifs at h <;> simp at h <;> omega)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)

/-- **The path with petals** as a banded graph. -/
def graph (hg : 1 ≤ g) : Skein.StripGraph F (2 * g + 2 + g) (2 * g + 1 + 2 * g) where
  ends := ends g
  disc v := {p | (ψ p : ℝ × ℝ) ∈ planeDisc g v}
  strip e q := ψ.symm (toRegion g (planeStrip g e q))
  valence_le := card_ends_le
  disc_homeomorph v := by
    induction v using Fin.addCases with
    | left t =>
      obtain ⟨h1, h2⟩ := column_le_column_min (g := g) (show (t : ℕ) ≤ 2 * g + 1 by omega)
      obtain ⟨f, hf, hfi, hfb⟩ := exists_windowBox_eq_image h2
        (level_lt (show 2 * (t : ℕ) + 1 < 2 * t + 2 by omega))
      have hft : f '' _ = box g t := hfb
      rw [planeDisc, Fin.addCases_left, ← hft]
      exact nonempty_homeomorph_preimage ψ (by linarith) one_pos hf.continuousOn hfi (by
        rw [hft]
        exact (box_subset t).trans (lowBox_subset hg))
    | right j =>
      rw [planeDisc, Fin.addCases_right]
      exact nonempty_homeomorph_preimage ψ (by norm_num) (by linarith [pi_pos])
        (continuous_archPoint _).continuousOn (archPoint_injOn _)
        ((arch_subset j).trans (petalCell_subset j))
  disjoint_disc v w h := Set.disjoint_left.2 fun p hp hp' =>
    Set.disjoint_left.1 (disjoint_planeDisc h) hp hp'
  contMDiffOn_strip e :=
    contMDiffOn_symm ψ (contDiff_planeStrip e).1 fun _ => strip_mem_planarRegion hg e
  mfderivWithin_strip_injective e q hq := by
    obtain ⟨hf, u, hu, huf⟩ := contDiff_planeStrip e
    exact mfderivWithin_symm_injective ψ hf (fun _ => strip_mem_planarRegion hg e) hu
      (fun q _ => huf q) hq ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q
        hq).uniqueMDiffWithinAt
  strip_injective e e' q hq q' hq' h := by
    have h := congrArg (fun p => (ψ p : ℝ × ℝ)) h
    simp only [Diffeomorph.apply_symm_apply] at h
    rw [coe_toRegion (strip_mem_planarRegion hg e hq),
      coe_toRegion (strip_mem_planarRegion hg e' hq')] at h
    exact planeStrip_injective hq hq' h
  strip_inter_disc e v := by
    have hψ : ∀ {q}, q ∈ stripSquare →
        (ψ (ψ.symm (toRegion g (planeStrip g e q))) : ℝ × ℝ) = planeStrip g e q := fun hq => by
      rw [Diffeomorph.apply_symm_apply, coe_toRegion (strip_mem_planarRegion hg e hq)]
    ext p
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      rw [mem_ofPred_eq, hψ hq] at hp
      obtain ⟨b, hb, e⟩ := (planeStrip_mem_planeDisc e v hq).1 hp
      exact ⟨b, hb, q.2, hq.2, by rw [← e]⟩
    · rintro ⟨b, hb, s, hs, rfl⟩
      have hq : ((if b then 1 else 0 : ℝ), s) ∈ stripSquare := ⟨by cases b <;> simp, hs⟩
      refine ⟨⟨_, hq, rfl⟩, ?_⟩
      rw [mem_ofPred_eq, hψ hq]
      exact (planeStrip_mem_planeDisc e v hq).2 ⟨b, hb, rfl⟩

end Published2.Links.PetalPath
