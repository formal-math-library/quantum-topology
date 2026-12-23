/-
Lemmas only: the side of a sheet is constant off the slab.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.NegativeSides
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Stars
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegions
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.SampledFacts

/-!
# The side of a sheet off the slab

Between the centres of two neighbouring fine cubes with no sheet between them lies a segment of
the open region.  If a placed sheet never takes the value `-1` there, a change of the sign of its
imaginary part along the segment gives a zero of the sheet, and fine cubes off the slab have
none.  So in fine samplings the sign is constant on every region off the slab, also outside the
radius, where the tilt is not small, and it is the same at every point of such a region.

## Main results

* `FloerLinks.Lattice.segment_mem_openRegion`
* `FloerLinks.Lattice.mem_openRegion_of_fine`
* `FloerLinks.Lattice.IsPlacedSheet.sign_on_cube`
* `FloerLinks.Lattice.IsPlacedSheet.sign_off_slab`
* `FloerLinks.Lattice.IsGoodSampling.sheetAbove_eq_sign`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open FloerLinks.Sampling (point tilt)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ} {L : Layout} {c₀ c c' : Vertex} {g : Space → ℂ}

/-- The coordinates of the two cubes of a square differ only along its normal, by one. -/
theorem abs_normalCoord_cubeOn_sub_le (s : Square) (up : Bool) (q : Plane) :
    |normalCoord q (s.cubeOn (!up)) - normalCoord q (s.cubeOn up)| ≤
      if q = s.plane then 1 else 0 := by
  obtain ⟨b, p⟩ := s
  cases p <;> cases q <;> cases up <;> simp [Square.cubeOn, Plane.normal, normalCoord]

/-- A point between two centres of fine cubes that differ by at most a step along one axis is in
no coarse cube other than theirs. -/
theorem eq_coarseCube_of_segment_mem (hM : 0 < M) {p : Plane}
    (hd : ∀ q, |normalCoord q c' - normalCoord q c| ≤ if q = p then 1 else 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {C : Vertex}
    (hC : (1 - t) • point (M : ℝ)⁻¹ c + t • point (M : ℝ)⁻¹ c' ∈ closedCube C) :
    C = coarseCube M c ∨ C = coarseCube M c' := by
  have key : ∀ q, normalCoord q C = normalCoord q (coarseCube M c) ∨
      normalCoord q C = normalCoord q (coarseCube M c') := fun q => by
    obtain ⟨h₁, h₂⟩ := hC q
    have e : pointCoord q ((1 - t) • point (M : ℝ)⁻¹ c + t • point (M : ℝ)⁻¹ c') =
        (1 - t) * pointCoord q (point (M : ℝ)⁻¹ c) + t * pointCoord q (point (M : ℝ)⁻¹ c') := by
      cases q <;> simp [pointCoord]
    rw [e] at h₁ h₂
    obtain ⟨k₁, k₂⟩ := lt_pointCoord_point hM c q
    obtain ⟨k₃, k₄⟩ := lt_pointCoord_point hM c' q
    set a := normalCoord q (coarseCube M c)
    set b := normalCoord q (coarseCube M c')
    have hab : |b - a| ≤ 1 := by
      have hM' : (0 : ℤ) < M := by exact_mod_cast hM
      have hq : |normalCoord q c' - normalCoord q c| ≤ 1 := (hd q).trans (by split <;> norm_num)
      rw [abs_le] at hq ⊢
      simp only [a, b, normalCoord_coarseCube]
      constructor
      · have : normalCoord q c / M ≤ (normalCoord q c' + M) / M :=
          Int.ediv_le_ediv hM' (by linarith)
        rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hM'.ne'] at this
        linarith
      · have : normalCoord q c' / M ≤ (normalCoord q c + M) / M :=
          Int.ediv_le_ediv hM' (by linarith)
        rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hM'.ne'] at this
        linarith
    have hmin : (min a b : ℤ) ≤ normalCoord q C := by
      have : ((min a b : ℤ) : ℝ) < normalCoord q C + 1 := by
        rw [Int.cast_min]
        rcases le_or_gt t (1 / 2) with htle | htgt <;>
          nlinarith [min_le_left (a : ℝ) b, min_le_right (a : ℝ) b, ht.1, ht.2]
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    have hmax : normalCoord q C ≤ max a b := by
      have : (normalCoord q C : ℝ) < ((max a b : ℤ) : ℝ) + 1 := by
        rw [Int.cast_max]
        rcases le_or_gt t (1 / 2) with htle | htgt <;>
          nlinarith [le_max_left (a : ℝ) b, le_max_right (a : ℝ) b, ht.1, ht.2]
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    rw [abs_le] at hab
    omega
  have hq : ∀ q, q ≠ p → normalCoord q (coarseCube M c') = normalCoord q (coarseCube M c) :=
    fun q hqp => by
      have := hd q
      rw [if_neg hqp] at this
      rw [normalCoord_coarseCube, normalCoord_coarseCube,
        sub_eq_zero.1 (abs_nonpos_iff.1 this)]
  rcases key p with e | e
  · refine .inl (ext_normalCoord fun q => ?_)
    rcases eq_or_ne q p with rfl | hqp
    exacts [e, (key q).elim id fun h => h.trans (hq q hqp)]
  · refine .inr (ext_normalCoord fun q => ?_)
    rcases eq_or_ne q p with rfl | hqp
    exacts [e, (key q).elim (fun h => h.trans (hq q hqp).symm) id]

/-- **The segment between neighbouring centres is in the open region** if no sheet is between
the two cubes. -/
theorem segment_mem_openRegion (hN : 0 < N) (hM : 0 < M)
    (hc : SameRegion L.sheets c₀ (coarseCube M c))
    (hstep : IsRegionStep (L.refined M).sheets c c') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    latticeSpace N ((1 - t) • point (M : ℝ)⁻¹ c + t • point (M : ℝ)⁻¹ c') ∈
      openRegion N L.sheets c₀ := by
  obtain ⟨f, hf, up, rfl, rfl⟩ := hstep
  intro v o ho
  have hmem : ∀ {a}, latticeSpace N ((1 - t) • point (M : ℝ)⁻¹ (f.cubeOn up) +
      t • point (M : ℝ)⁻¹ (f.cubeOn (!up))) ∈ octantBox N v a →
        octantCube v a = coarseCube M (f.cubeOn up) ∨
          octantCube v a = coarseCube M (f.cubeOn (!up)) := fun ha =>
    eq_coarseCube_of_segment_mem hM (abs_normalCoord_cubeOn_sub_le f up) ht
      ((latticeSpace_mem_octantBox_iff hN).1 ha)
  rcases exists_isSubsquare_or_coarseCube_eq hM f with ⟨s, hs⟩ | he
  · have hns : s ∉ L.sheets := fun h => hf ((Layout.mem_refined hM f).2 ⟨s, h, hs⟩)
    rw [hs.coarseCube_cubeOn hM] at hc hmem
    rw [hs.coarseCube_cubeOn hM] at hmem
    refine ⟨?_, fun o' ho' => ?_⟩
    · rcases hmem ho with e | e
      exacts [e ▸ hc, e ▸ hc.tail ⟨s, hns, up, rfl, rfl⟩]
    have key : ∀ {a b}, octantCube v a = s.cubeOn up → octantCube v b = s.cubeOn (!up) →
        SameSector L.sheets v a b := fun {a b} ea eb => by
      obtain ⟨a', hface, hside, ha'⟩ := exists_octantFace_of_cubeOn (v := v) (s := s) (fun w => by
        rcases Bool.eq_or_eq_not w up with rfl | rfl
        exacts [⟨a, ea.symm⟩, ⟨b, eb.symm⟩]) up
      obtain rfl : a' = a := octantCube_injective v (ha'.symm.trans ea.symm)
      obtain rfl : b = a'.flip s.plane := octantCube_injective v (by
        rw [eb, ← cubeOn_octantFace_not, ← hface, hside])
      exact SameSector.flip (show octantFace v a' s.plane ∉ L.sheets from hface ▸ hns)
    rcases hmem ho with e | e <;> rcases hmem ho' with e' | e'
    exacts [octantCube_injective v (e.trans e'.symm) ▸ .refl, key e e', (key e' e).symm,
      octantCube_injective v (e.trans e'.symm) ▸ .refl]
  · have he' : coarseCube M (f.cubeOn (!up)) = coarseCube M (f.cubeOn up) := by
      cases up
      exacts [he, he.symm]
    rw [he'] at hmem
    refine ⟨?_, fun o' ho' => ?_⟩
    · rcases hmem ho with e | e <;> exact e ▸ hc
    · rw [octantCube_injective v (((hmem ho).elim id id).trans ((hmem ho').elim id id).symm)]
      exact .refl

/-- The point between two neighbouring centres is in the open region and in both fine cubes. -/
theorem midpoint_mem (hN : 0 < N) (hM : 0 < M) (hc : SameRegion L.sheets c₀ (coarseCube M c))
    (hstep : IsRegionStep (L.refined M).sheets c c') :
    let y := latticeSpace N
      ((1 - 1 / 2 : ℝ) • point (M : ℝ)⁻¹ c + (1 / 2 : ℝ) • point (M : ℝ)⁻¹ c')
    y ∈ openRegion N L.sheets c₀ ∧ latticeCoords (N * M) y ∈ closedCube c ∧
      latticeCoords (N * M) y ∈ closedCube c' := by
  refine ⟨segment_mem_openRegion hN hM hc hstep ⟨by norm_num, by norm_num⟩, ?_⟩
  obtain ⟨f, -, up, rfl, rfl⟩ := hstep
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [latticeCoords_mul, latticeCoords_latticeSpace hN]
  have key : ∀ q, pointCoord q ((M : ℝ) • ((1 - 1 / 2 : ℝ) • point (M : ℝ)⁻¹ (f.cubeOn up) +
      (1 / 2 : ℝ) • point (M : ℝ)⁻¹ (f.cubeOn (!up)))) =
      ((normalCoord q (f.cubeOn up) : ℝ) + normalCoord q (f.cubeOn (!up)) + 1) / 2 := fun q => by
    have := pointCoord_point (M := M) (f.cubeOn up) q
    have := pointCoord_point (M := M) (f.cubeOn (!up)) q
    cases q <;> simp only [pointCoord, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, smul_eq_mul] at * <;> simp only [*] <;> field_simp <;> ring
  have hd : ∀ q,
      |(normalCoord q (f.cubeOn (!up)) : ℝ) - normalCoord q (f.cubeOn up)| ≤ 1 := fun q => by
    exact_mod_cast (abs_normalCoord_cubeOn_sub_le f up q).trans (by split <;> norm_num)
  refine ⟨fun q => ?_, fun q => ?_⟩ <;> rw [key] <;> have := abs_le.1 (hd q) <;>
    constructor <;> linarith

/-- The open region of finer sheets over a region is in its open region. -/
theorem mem_openRegion_of_fine (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    {sheets : Set Square} (hsub : (L.refined M).sheets ⊆ sheets)
    (hac' : ∀ w, IsAcuteAt sheets w) (hc : SameRegion L.sheets c₀ (coarseCube M c)) {y : Space}
    (hy : y ∈ openRegion (N * M) sheets c) : y ∈ openRegion N L.sheets c₀ := by
  rw [openRegion_eq hac', mem_preimage, latticeCoords_mul] at hy
  rw [openRegion_eq hac, mem_preimage]
  set p := latticeCoords N y
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlift : ∀ C ∈ cubesAt p, ∃ d ∈ cubesAt ((M : ℝ) • p), coarseCube M d = C := fun C hC => by
    let f : ℤ → ℝ → ℤ := fun a x => min ⌊x * M⌋ (M * a + M - 1)
    have hf : ∀ (a : ℤ) (x : ℝ), (a : ℝ) ≤ x → x ≤ a + 1 →
        ((f a x : ℝ) ≤ x * M ∧ x * M ≤ f a x + 1) ∧ f a x / (M : ℤ) = a := fun a x h₁ h₂ => by
      have hlo : (M : ℤ) * a ≤ ⌊x * M⌋ := Int.le_floor.2 (by push_cast; nlinarith)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
      · simp only [f, Int.cast_min]
        rcases min_choice (⌊x * M⌋ : ℝ) (((M : ℤ) * a + M - 1 : ℤ) : ℝ) with e | e <;> rw [e]
        · exact (Int.lt_floor_add_one _).le
        · push_cast; nlinarith
      · rw [Int.ediv_eq_iff_of_pos hM']
        simp only [f]
        constructor <;> rcases min_choice ⌊x * M⌋ ((M : ℤ) * a + M - 1) with e | e <;>
          rw [e] <;> nlinarith [min_le_right ⌊x * M⌋ ((M : ℤ) * a + M - 1)]
    refine ⟨⟨f C.x p.1, f C.y p.2.1, f C.z p.2.2⟩, ?_, ?_⟩
    · intro q
      obtain ⟨h₁, h₂⟩ := hC q
      cases q <;> simpa [pointCoord, normalCoord, mul_comm] using (hf _ _ h₁ h₂).1
    · simp only [coarseCube, Vertex.ext_iff]
      exact ⟨(hf _ _ (hC .yz).1 (hC .yz).2).2, (hf _ _ (hC .xz).1 (hC .xz).2).2,
        (hf _ _ (hC .xy).1 (hC .xy).2).2⟩
  refine ⟨fun C hC => ?_, fun C hC C' hC' _ => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := hlift C hC
    exact hc.trans ((Layout.sameRegion_refined_iff hM).1
      (Relation.ReflTransGen.mono (fun _ _ ⟨s, hs, h⟩ => ⟨s, fun hm => hs (hsub hm), h⟩) _ _
        (hy.1 hd)))
  · obtain ⟨d, hd, rfl⟩ := hlift C hC
    obtain ⟨d', hd', rfl⟩ := hlift C' hC'
    rcases eq_or_ne d d' with rfl | hne
    · exact inSector_refl _ _
    obtain ⟨v, o, o', rfl, rfl, hs⟩ := hy.2 hd hd' hne
    refine ⟨_, _, _, (coarseCube_octantCube hM).symm, (coarseCube_octantCube hM).symm,
      SameSector.coarseOctant hM (Layout.mem_refined hM) ?_⟩
    exact Relation.ReflTransGen.mono (fun _ _ ⟨q, hq, h⟩ => ⟨q, fun hm => hq (hsub hm), h⟩) _ _ hs

variable {R δ : ℝ} {l : ℝ × (Fin 3 → ℝ)}

/-- Inside the radius, off the slab and where the real part is positive, the colour is the sign
of the imaginary part. -/
theorem IsGoodSampling.sheetAbove_eq_sign (h : IsGoodSampling N M L c₀ g R δ l)
    (hc : SameRegion L.sheets c₀ (coarseCube M c)) (hR : ‖point (M : ℝ)⁻¹ c‖ ≤ R)
    (hre : 0 < (g (centrePoint N M c)).re) (hs : c ∉ slabCubes N M L c₀ g R δ l) :
    sheetAbove N M g l c = decide (0 < (g (centrePoint N M c)).im) := by
  rw [mem_slabCubes h.pos] at hs
  have hv : δ ≤ |sheetValue N M g l c| := not_lt.1 fun hlt => hs ⟨hc, hR, hlt, hre⟩
  have ht := abs_le.1 (h.tilt_le _ hR)
  rw [sheetValue, le_abs] at hv
  rw [sheetAbove, sheetValue, decide_eq_decide]
  constructor <;> intro hp <;> rcases hv with hv | hv <;> linarith

variable {κ : ℝ} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- **The sign on a cube off the slab** is that at its centre, at every point of the open region,
if a placed sheet never takes the value `-1`. -/
theorem IsPlacedSheet.sign_on_cube (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) (hne : ∀ y ∈ openRegion N L.sheets c₀, g y ≠ -1) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ c,
      SameRegion L.sheets c₀ (coarseCube M c) → c ∉ slabCubes N M L c₀ g R δ l →
        ∀ y ∈ openRegion N L.sheets c₀, latticeCoords (N * M) y ∈ closedCube c →
          (0 < (g (centrePoint N M c)).im ↔ 0 < (g y).im) := by
  obtain ⟨R₀, hg⟩ := h.gauge_off_slab hN hac
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨δ₀, hδ₀, hg⟩ := hg R hR
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hg⟩ := hg δ hδ
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨M₀, hg⟩ := hg ε hε
  refine ⟨M₀, fun M hMM l h₁ h₂ hl c hc hcs y hy hyc => ?_⟩
  have hM := hl.pos
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  set X := point (M : ℝ)⁻¹ c
  set Y := latticeCoords N y
  let p : ℝ → ℝ × ℝ × ℝ := fun t => (1 - t) • X + t • Y
  have hcube : ∀ q, (normalCoord q c : ℝ) ≤ pointCoord q Y * M ∧
      pointCoord q Y * M ≤ normalCoord q c + 1 := fun q => by
    have := hyc q
    rw [latticeCoords_mul] at this
    cases q <;> simpa [pointCoord, Y, mul_comm] using this
  have hp : ∀ t ∈ Icc (0 : ℝ) 1,
      latticeSpace N (p t) ∈ openRegion N L.sheets c₀ ∧
        latticeCoords (N * M) (latticeSpace N (p t)) ∈ closedCube c := by
    intro t ht
    have hcoord : ∀ q, pointCoord q (p t) * M =
        (1 - t) * (normalCoord q c + 1 / 2) + t * (pointCoord q Y * M) := fun q => by
      have := pointCoord_point (M := M) c q
      cases q <;> simp only [pointCoord, p, X, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul] at * <;> simp only [*] <;> field_simp
    constructor
    · rcases ht.2.eq_or_lt with rfl | hlt
      · simpa [p, Y, latticeSpace_latticeCoords hN] using hy
      rw [openRegion_eq hac, mem_preimage, latticeCoords_latticeSpace hN]
      refine openCube_subset_openCells (R := {c | SameRegion L.sheets c₀ c}) hc fun q => ?_
      obtain ⟨h₁, h₂⟩ := hcube q
      have hpos : (0 : ℝ) < M := by exact_mod_cast hM
      have hM'' : (0 : ℤ) < M := by exact_mod_cast hM
      have k₁ : ((M : ℤ) : ℝ) * ((normalCoord q c / M : ℤ) : ℝ) ≤ normalCoord q c := by
        exact_mod_cast Int.mul_ediv_self_le hM''.ne'
      have k₂ : (normalCoord q c : ℝ) + 1 ≤ (M : ℤ) * ((normalCoord q c / M : ℤ) : ℝ) + M := by
        exact_mod_cast Int.lt_mul_ediv_self_add hM''
      rw [Int.cast_natCast] at k₁ k₂
      have := hcoord q
      rw [normalCoord_coarseCube]
      constructor <;> nlinarith [ht.1]
    · rw [latticeCoords_mul, latticeCoords_latticeSpace hN]
      intro q
      obtain ⟨h₁, h₂⟩ := hcube q
      have e : pointCoord q ((M : ℝ) • p t) = pointCoord q (p t) * M := by
        cases q <;> simp [pointCoord, mul_comm]
      rw [e, hcoord]
      constructor <;> nlinarith [ht.1, ht.2]
  have hnz : ∀ t ∈ Icc (0 : ℝ) 1, (g (latticeSpace N (p t))).im ≠ 0 := fun t ht hz => by
    obtain ⟨hmem, hcl⟩ := hp t ht
    have hpos := hg M hMM l h₁ h₂ hl _ hmem c hcl hcs
    have hn := h.norm_eq_one _ hmem
    rw [← Complex.abs_re_eq_norm.2 hz] at hn
    rcases eq_or_eq_neg_of_abs_eq hn with e₁ | e₁
    · rw [show g (latticeSpace N (p t)) = 1 from Complex.ext e₁ (hz.trans (by simp))] at hpos
      simp at hpos
      nlinarith [hδ.1]
    · exact hne _ hmem (Complex.ext e₁ (hz.trans (by simp)))
  have hcont : ContinuousOn (fun t => (g (latticeSpace N (p t))).im) (Icc 0 1) :=
    h.contDiffOn_im.continuousOn.comp (contDiff_latticeSpace.continuous.comp (by fun_prop)
      ).continuousOn fun t ht => (hp t ht).1
  have e₀ : latticeSpace N (p 0) = centrePoint N M c := by simp [p, X, centrePoint]
  have e₁ : latticeSpace N (p 1) = y := by simp [p, Y, latticeSpace_latticeCoords hN]
  rw [← e₀, ← e₁]
  constructor <;> intro hpos <;> by_contra hn
  · obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hcont
      ⟨not_lt.1 hn, hpos.le⟩
    exact hnz t ht hz
  · obtain ⟨t, ht, hz⟩ := intermediate_value_Icc zero_le_one hcont
      ⟨not_lt.1 hn, hpos.le⟩
    exact hnz t ht hz

/-- **The sign off the slab.**  If a placed sheet never takes the value `-1`, then in fine
samplings the sign of its imaginary part is constant on each region off the slab. -/
theorem IsPlacedSheet.sign_off_slab (hN : 0 < N) (hac : ∀ w, IsAcuteAt L.sheets w)
    (h : IsPlacedSheet N κ L c₀ P φ e g) (hne : ∀ y ∈ openRegion N L.sheets c₀, g y ≠ -1) :
    HoldsForFineSamplings N L c₀ g fun M R δ l => ∀ c c',
      SameRegion L.sheets c₀ (coarseCube M c) → c ∉ slabCubes N M L c₀ g R δ l →
        SameRegion (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets c c' →
          ∀ y ∈ openRegion N L.sheets c₀, latticeCoords (N * M) y ∈ closedCube c' →
            (0 < (g (centrePoint N M c)).im ↔ 0 < (g y).im) := by
  obtain ⟨R₀, hs⟩ := h.sign_on_cube hN hac hne
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨δ₀, hδ₀, hs⟩ := hs R hR
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hs⟩ := hs δ hδ
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨M₀, hs⟩ := hs ε hε
  refine ⟨M₀, fun M hMM l h₁ h₂ hl c c' hc hcs hpath y hy hyc => ?_⟩
  have hM := hl.pos
  have hs' := hs M hMM l h₁ h₂ hl
  suffices (SameRegion L.sheets c₀ (coarseCube M c') ∧ c' ∉ slabCubes N M L c₀ g R δ l) ∧
      (0 < (g (centrePoint N M c)).im ↔ 0 < (g (centrePoint N M c')).im) from
    this.2.trans (hs' c' this.1.1 this.1.2 y hy hyc)
  clear hyc
  induction hpath with
  | refl => exact ⟨⟨hc, hcs⟩, .rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨⟨ha, has⟩, hiff⟩ := ih
    obtain ⟨hstep, hmem⟩ := Layout.isRegionStep_split_iff.1 hab
    have hb : SameRegion L.sheets c₀ (coarseCube M b) :=
      ha.trans ((Layout.sameRegion_refined_iff hM).1 (.single hstep))
    have hbs : b ∉ slabCubes N M L c₀ g R δ l := fun h₁ => has (hmem.2 h₁)
    obtain ⟨hq, hqa, hqb⟩ := midpoint_mem hN hM ha hstep
    exact ⟨⟨hb, hbs⟩, hiff.trans ((hs' a ha has _ hq hqa).trans (hs' b hb hbs _ hq hqb).symm)⟩

end FloerLinks.Lattice

end
