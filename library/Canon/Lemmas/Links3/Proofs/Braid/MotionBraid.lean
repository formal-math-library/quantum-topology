import Canon.Bridge.Proofs.Clasper.BraidBallStrand
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Checks.GeometricBraid.Class
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Brunnian
import Canon.Published3.Braid.BrunnianBraid
import Canon.Published3.Braid.SmoothIsotopy

/-!
# The braids of the clasp motions and the Brunnian motions

Some proofs move the points `1, …, m` of the plane by motions that bring every point back: twists of
two neighbouring points, and the motion `Canon.PlaneMotion.brunnian`, an iterated commutator of
twists.  The paths of the points, drawn downwards, are the strands of the official full twist of two
neighbouring strands and of the official Brunnian braid: they can be deformed into the strands of a
word exactly when the word represents this braid.

## Main results

* `Published3.Links.MotionBraid.isotopic_wordStrands_iff`: two words have isotopic strands exactly
  when they represent the same braid.
* `Published3.Links.MotionBraid.isotopic_claspMotion_iff`: the twists of two points.
* `Published3.Links.MotionBraid.isotopic_brunnian_iff`: the Brunnian motion.
-/

open Set Checks.GeometricBraid Clasper.BraidBall
open Canon.PlaneMotion (slotPoint slots rect layerTracks IsTracks)
open scoped ContDiff commutatorElement unitInterval

noncomputable section

namespace Published3.Links.MotionBraid

/-! ### Smooth isotopies of braids -/

section Isotopy

variable {ι : Type*} {U : Set ℂ} {γ γ' γ'' : ι → ℝ → ℂ}

/-- Isotopic braids have the same end points. -/
theorem isotopic_ends (h : SmoothBraidIsotopic U γ γ') (i : ι) :
    γ' i 0 = γ i 0 ∧ γ' i 1 = γ i 1 := by
  obtain ⟨Γ, -, h1, h2⟩ := h
  have h3 := h1 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨(h2 i 0 ⟨le_rfl, zero_le_one⟩).2.symm.trans (h3.apply_zero i),
    (h2 i 1 ⟨zero_le_one, le_rfl⟩).2.symm.trans (h3.apply_one i)⟩

/-- Isotopy is symmetric. -/
theorem isotopic_symm (h : SmoothBraidIsotopic U γ γ') : SmoothBraidIsotopic U γ' γ := by
  have he := isotopic_ends h
  obtain ⟨Γ, h0, h1, h2⟩ := h
  refine ⟨fun v => Γ (1 - v), fun i => (h0 i).comp
    (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd), fun v hv => ?_,
      fun i t ht => ?_⟩
  · have h3 := h1 (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    exact ⟨h3.contDiff, fun i => (h3.apply_zero i).trans (he i).1.symm,
      fun i => (h3.apply_one i).trans (he i).2.symm, h3.injective, h3.mem⟩
  · simpa using (h2 i t ht).symm

/-- Isotopy is transitive. -/
theorem isotopic_trans (h : SmoothBraidIsotopic U γ γ') (h' : SmoothBraidIsotopic U γ' γ'') :
    SmoothBraidIsotopic U γ γ'' := by
  have he := isotopic_ends h
  obtain ⟨Γ, hΓ, hb, hg⟩ := h
  obtain ⟨Δ, hΔ, hb', hd⟩ := h'
  set φ := Real.smoothTransition
  have hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  set Θ : ℝ → ι → ℝ → ℂ := fun v i t => Γ (φ (2 * v)) i t + Δ (φ (2 * v - 1)) i t - Γ 1 i t with hΘ
  have h₁ : ∀ v ≤ 1 / 2, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Θ v i t = Γ (φ (2 * v)) i t :=
    fun v hv i t ht => by
      simp only [hΘ, φ]
      rw [Real.smoothTransition.zero_of_nonpos (x := 2 * v - 1) (by linarith), (hd i t ht).1,
        (hg i t ht).2, add_sub_cancel_right]
  have h₂ : ∀ v, 1 / 2 ≤ v → ∀ i t, Θ v i t = Δ (φ (2 * v - 1)) i t := fun v hv i t => by
    simp only [hΘ, φ]
    rw [Real.smoothTransition.one_of_one_le (x := 2 * v) (by linarith), add_sub_cancel_left]
  have hs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ p.1 i p.2 := fun i => by
    have e : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ (2 * p.1) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
    have e' : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ (2 * p.1 - 1) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    exact (((hΓ i).comp (e.prodMk contDiff_snd)).add ((hΔ i).comp (e'.prodMk contDiff_snd))).sub
      ((hΓ i).comp (contDiff_const.prodMk contDiff_snd))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Θ, hs, fun v _ => ?_, fun i t ht => ⟨?_, ?_⟩⟩
  · have hsv : ∀ i, ContDiff ℝ ∞ (Θ v i) := fun i =>
      (hs i).comp (contDiff_const.prodMk contDiff_id)
    rcases le_total v (1 / 2) with hv | hv
    · have hB := hb _ (hφ (2 * v))
      refine ⟨hsv, fun i => ?_, fun i => ?_, fun t ht => ?_, fun t ht i => ?_⟩
      · rw [h₁ v hv i 0 h01, hB.apply_zero]
      · rw [h₁ v hv i 1 h11, hB.apply_one]
      · simp only [h₁ v hv _ t ht]
        exact hB.injective t ht
      · rw [h₁ v hv i t ht]
        exact hB.mem t ht i
    · have hB := hb' _ (hφ (2 * v - 1))
      refine ⟨hsv, fun i => ?_, fun i => ?_, fun t ht => ?_, fun t ht i => ?_⟩
      · rw [h₂ v hv, hB.apply_zero, (he i).1]
      · rw [h₂ v hv, hB.apply_one, (he i).2]
      · simp only [h₂ v hv]
        exact hB.injective t ht
      · rw [h₂ v hv]
        exact hB.mem t ht i
  · rw [h₁ 0 (by norm_num) i t ht, mul_zero, show φ 0 = 0 from Real.smoothTransition.zero,
      (hg i t ht).1]
  · rw [h₂ 1 (by norm_num), show φ (2 * 1 - 1) = 1 from
      Real.smoothTransition.one_of_one_le (by norm_num), (hd i t ht).2]

end Isotopy

/-! ### Words -/

variable {m : ℕ}

/-- The strands of the official picture of a word, over the depths from `0` to `1`. -/
def wordStrands (w : List (Fin (m - 1) × Bool)) (k : Fin m) (s : ℝ) : ℂ :=
  Braid.strand w k (w.length * s)

/-- **Words of a braid.**  The strands of two words are isotopic in the plane exactly when the words
represent the same element of the braid group. -/
theorem isotopic_wordStrands_iff (w w' : List (Fin (m - 1) × Bool)) :
    SmoothBraidIsotopic univ (wordStrands w) (wordStrands w') ↔
      Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w') := by
  constructor
  · rintro ⟨Γ, hs, hb, he⟩
    obtain ⟨φ, hφ, hw⟩ := exists_hom_wordLoop m
    refine hφ.1 ?_
    rw [hw, hw]
    refine congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q))
      (Path.Homotopic.Quotient.eq.2 ?_)
    let F : C(I × I, TopCat.configurationSpace (Fin m) ℂ) :=
      UnorderedConfigurationSpace.strandTuples (fun k => ⟨fun z => place (Γ z.1 k z.2),
        continuous_place.comp ((hs k).continuous.comp ((continuous_subtype_val.comp
          continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))⟩)
        fun z => place_injective.comp ((hb z.1 z.1.2).injective z.2 z.2.2)
    refine ⟨{
      toFun := fun z => UnorderedConfigurationSpace.mk (F z)
      continuous_toFun := UnorderedConfigurationSpace.continuous_mk.comp F.continuous
      map_zero_left := fun t => ?_
      map_one_left := fun t => ?_
      prop' := fun v t ht => ?_ }⟩
    · exact congrArg UnorderedConfigurationSpace.mk
        (Subtype.ext (funext fun k => congrArg place (he k t t.2).1))
    · exact congrArg UnorderedConfigurationSpace.mk
        (Subtype.ext (funext fun k => congrArg place (he k t t.2).2))
    · refine congrArg UnorderedConfigurationSpace.mk
        (Subtype.ext (funext fun k => congrArg place ?_))
      rcases ht with rfl | rfl
      · exact (hb v v.2).apply_zero k
      · exact (hb v v.2).apply_one k
  · intro e
    obtain ⟨Γ, hΓ, h₀, h₁⟩ := (exists_isGeometricBraidOf_iff (isStrands_word w)
      (isStrands_word w')).1 ⟨_, Braid.isGeometricBraidOf_geometricBraid w,
        e ▸ Braid.isGeometricBraidOf_geometricBraid w'⟩
    refine ⟨Γ, hΓ.contDiff, fun v hv => ⟨(hΓ.isStrands v hv).contDiff, fun k => ?_, fun k => ?_,
      fun t ht => ((hΓ.isStrands v hv).mem t ht).1, fun _ _ _ => mem_univ _⟩, fun k t _ => ?_⟩
    · rw [(hΓ.isStrands v hv).top, wordStrands, mul_zero, Braid.strand_zero]
    · rw [hΓ.bottom v hv, h₀]
      rfl
    · rw [h₀, h₁]
      exact ⟨rfl, rfl⟩

/-! ### Tracks -/

/-- The paths of the points `1, …, m` as strands: read downwards, from the time `1` to the time `0`,
and moved by one, to the end points `0, …, m - 1`. -/
def trackStrands (γ : ℂ → ℝ → ℂ) (k : Fin m) (s : ℝ) : ℂ := γ ((k : ℕ) + 1) (1 - s) - 1

/-- The slots of the proofs are the points `1, …, m`. -/
theorem slotPoint_eq (p : ℕ) : slotPoint p = (p : ℂ) + 1 := by
  apply Complex.ext <;> simp [slotPoint]

/-- Homotopic tracks are isotopic braids. -/
theorem isotopic_trackStrands {C : Set ℂ} {γ δ : ℂ → ℝ → ℂ}
    (h : Canon.PlaneMotion.Homotopic C (slots m) γ δ) :
    SmoothBraidIsotopic univ (trackStrands (m := m) γ) (trackStrands δ) := by
  have hk : ∀ k : Fin m, ((k : ℕ) + 1 : ℂ) ∈ slots m := fun k => ⟨k, slotPoint_eq k⟩
  have step : ∀ {γ δ : ℂ → ℝ → ℂ}, Canon.PlaneMotion.IsHomotopyStep C (slots m) γ δ →
      SmoothBraidIsotopic univ (trackStrands (m := m) γ) (trackStrands δ) := by
    rintro γ δ ⟨Γ, hs, hΓ, h₀, h₁⟩
    have hsm : ∀ k : Fin m, ContDiff ℝ ∞ fun p : ℝ × ℝ => trackStrands (m := m) (Γ p.1) k p.2 :=
      fun k => ((hs _ (hk k)).comp (contDiff_fst.prodMk
        (contDiff_const.sub contDiff_snd))).sub contDiff_const
    refine ⟨fun v => trackStrands (Γ v), hsm, fun v _ =>
      ⟨fun k => (hsm k).comp (contDiff_const.prodMk contDiff_id), fun k => ?_, fun k => ?_,
        fun t _ k l e => ?_, fun _ _ _ => mem_univ _⟩, fun k t _ => ?_⟩
    · simp only [trackStrands, ← h₀ _ (hk k)]
      rw [(hΓ v).ends _ (hk k) _ (by simp), (hΓ 0).ends _ (hk k) _ (by simp)]
    · simp only [trackStrands, ← h₀ _ (hk k)]
      rw [(hΓ v).ends _ (hk k) _ (by simp), (hΓ 0).ends _ (hk k) _ (by simp)]
    · exact Fin.ext (Nat.cast_injective (R := ℂ) (add_left_injective 1
        ((hΓ v).injective _ (hk k) _ (hk l) _ (sub_left_injective e))))
    · simp only [trackStrands, h₀ _ (hk k), h₁ _ (hk k), and_self]
  induction h with
  | single h => exact step h
  | tail _ h ih => exact isotopic_trans ih (step h)

/-- The tracks drawn by a word are isotopic to its official strands. -/
theorem isotopic_layerTracks (w : Canon.BraidWord m) : SmoothBraidIsotopic univ (wordStrands w)
    (trackStrands (layerTracks (Canon.BraidWord.Layer.ofWord w))) := by
  have hend : ∀ (u : ℝ) (k : Fin m) {t : ℝ}, (t ≤ 0 ∨ (w.length : ℝ) ≤ t) →
      blend w u k t = Braid.strand w k t := fun u k t ht => by
    obtain ⟨h₀, h₁⟩ := blend_re_im w u k t
    obtain ⟨h₀', h₁'⟩ := blend_re_im w 1 k t
    have h : Braid.ClosedBraid.blendPoint w u k t = Braid.ClosedBraid.blendPoint w 1 k t := by
      rcases ht with ht | ht
      · rw [Braid.ClosedBraid.blendPoint_before w u k ht,
          Braid.ClosedBraid.blendPoint_before w 1 k ht]
      · rw [Braid.ClosedBraid.blendPoint_after w u k ht,
          Braid.ClosedBraid.blendPoint_after w 1 k ht]
    rw [← blend_one]
    exact Complex.ext (by rw [h₀, h₀', h]) (by rw [h₁, h₁', h])
  have hs : ∀ k : Fin m, ContDiff ℝ ∞ fun p : ℝ × ℝ => blend w (1 - p.1) k (w.length * p.2) :=
    fun k => (contDiff_blend w k).comp
      ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  refine ⟨fun v k s => blend w (1 - v) k (w.length * s), hs, fun v hv =>
    ⟨fun k => (hs k).comp (contDiff_const.prodMk contDiff_id), fun k => ?_, fun k => ?_,
      fun t _ => blend_injective w ⟨by linarith [hv.2], by linarith [hv.1]⟩ _,
      fun _ _ _ => mem_univ _⟩, fun k t _ => ⟨?_, ?_⟩⟩
  · exact hend _ k (Or.inl (by simp))
  · exact hend _ k (Or.inr (by simp))
  · beta_reduce
    rw [sub_zero, blend_one, wordStrands]
  · have hl : (Canon.BraidWord.Layer.ofWord w).length = w.length := by
      simp [Canon.BraidWord.Layer.ofWord]
    rw [trackStrands, ← slotPoint_eq, Canon.PlaneMotion.layerTracks_slot,
      Canon.BraidWord.Layer.x_ofWord, Canon.BraidWord.Layer.y_ofWord, hl]
    apply Complex.ext <;> simp [blend]

/-- The tracks that can be deformed into those drawn by a word trace the braid of the word. -/
theorem isotopic_trackStrands_iff {C : Set ℂ} {γ : ℂ → ℝ → ℂ} {w₀ : Canon.BraidWord m}
    (h : Canon.PlaneMotion.Homotopic C (slots m) (layerTracks (Canon.BraidWord.Layer.ofWord w₀)) γ)
    (w : List (Fin (m - 1) × Bool)) :
    SmoothBraidIsotopic univ (wordStrands w) (trackStrands γ) ↔
      Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w₀) := by
  have h₀ := isotopic_trans (isotopic_layerTracks w₀) (isotopic_trackStrands h)
  rw [← isotopic_wordStrands_iff]
  exact ⟨fun h => isotopic_trans h (isotopic_symm h₀), fun h => isotopic_trans h h₀⟩

/-- **Clasps.**  The twist of the points `i + 1` and `i + 2` traces the full twist of the strands
`i` and `i + 1`: its tracks are isotopic to the strands of a word exactly when the word represents
this pure braid. -/
theorem isotopic_claspMotion_iff (i : Fin (m - 1)) (w : List (Fin (m - 1) × Bool)) :
    SmoothBraidIsotopic univ (wordStrands w)
        (trackStrands (Canon.PlaneMotion.claspMotion i).tracks) ↔
      Braid.BraidGroup.mk m (FreeGroup.mk w) =
        Braid.PureBraidGroup.A ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  rw [isotopic_trackStrands_iff (w₀ := [(i, true), (i, true)])
    (Canon.PlaneMotion.homotopic_clasp i), Braid.PureBraidGroup.A_adjacent i]
  rfl

/-- The word of the Brunnian motion represents the official Brunnian braid. -/
theorem mk_brunnianWord (n : ℕ) :
    Braid.BraidGroup.mk (n + 2) (FreeGroup.mk (Canon.BraidWord.brunnianWord n)) =
      brunnianBraid n := by
  induction n with
  | zero => exact (Braid.PureBraidGroup.A_adjacent (n := 2) 0).symm
  | succ n ih =>
    have h : (Braid.BraidGroup.mk (n + 3)).comp (FreeGroup.map
        fun i : Fin (n + 2 - 1) => (⟨i.val, by omega⟩ : Fin (n + 3 - 1))) =
        (Braid.BraidGroup.inclSucc (n + 2)).comp (Braid.BraidGroup.mk (n + 2)) := by
      ext i
      simp only [MonoidHom.comp_apply, FreeGroup.map.of, Braid.BraidGroup.mk_of,
        Braid.BraidGroup.inclSucc_σ]
    have hx := DFunLike.congr_fun h (FreeGroup.mk (Canon.BraidWord.brunnianWord n))
    simp only [MonoidHom.comp_apply, FreeGroup.map.mk, ih] at hx
    have ha : Braid.BraidGroup.mk (n + 3) (FreeGroup.mk
        [((⟨n + 1, by omega⟩ : Fin (n + 3 - 1)), true), (⟨n + 1, by omega⟩, true)]) =
        Braid.PureBraidGroup.A (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) :=
      (Braid.PureBraidGroup.A_adjacent (n := n + 3) ⟨n + 1, by omega⟩).symm
    rw [brunnianBraid, commutatorElement_def, ← ha, ← hx]
    simp only [← map_inv, ← map_mul, FreeGroup.inv_mk, FreeGroup.mul_mk]
    rfl

/-- **The Brunnian motion** traces the official Brunnian braid: its tracks are isotopic to the
strands of a word exactly when the word represents this braid. -/
theorem isotopic_brunnian_iff (n : ℕ) (w : List (Fin (n + 2 - 1) × Bool)) :
    SmoothBraidIsotopic univ (wordStrands w)
        (trackStrands (Canon.PlaneMotion.brunnian n).tracks) ↔
      Braid.BraidGroup.mk (n + 2) (FreeGroup.mk w) = brunnianBraid n := by
  have h := Canon.PlaneMotion.homotopic_brunnian n le_rfl
  rw [show Canon.BraidWord.Layer.widen le_rfl (Canon.BraidWord.brunnianWord n) =
    Canon.BraidWord.Layer.ofWord (Canon.BraidWord.brunnianWord n) by
      simp [Canon.BraidWord.Layer.widen]] at h
  rw [isotopic_trackStrands_iff h, mk_brunnianWord]

end Published3.Links.MotionBraid
