/-
The straightened part cut by the lower slabs and the bands over the cores.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CutFace
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.LowerFace

/-!
# Slabs of the straightened part

The slabs of the saddles below and the columns up to the middle level over bands about the cores
cut the straightened part into the columns over a disc, a ball, and leave its face connected.  So
it is a handlebody with as many handles as slabs, and that is `n + k`.

These are lemmas of `Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.AlphaSlabs`, over fewer
files.

## Main definitions

* `BorderedFloer.coreBand`: the slab over a band.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_straightBody`: **the straightened part is a handlebody** with
  discs at the ascending circles and over the cores.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Topology
open FurtherProofs.ImmersedCurves BorderedFloer BorderedFloer.IsMiddleFlow

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace BorderedFloer

open _root_.Canon PointedMatchedCircle

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ low high c : ℝ} {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}
  {ψ : Z.Surface ≃ₜ M.carrier}

/-- The columns up to the middle level over the band of half width `ε` across the side `p`, the
disc read in the square by `τ`. -/
def coreBand (W : BordismB M N) (f : W.carrier → ℝ) (δ c : ℝ) (Θ : ℝ → W.carrier → W.carrier)
    (ψ : Z.Surface ≃ₜ M.carrier)
    (τ : closedBall (0 : E2) 1 ≃ₜ ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (p : Fin (4 * k)) (ε : ℝ)
    (w : Sutured.SlabPoint) : W.carrier :=
  column W f δ c Θ (c * (τ w.1 : ℝ × ℝ).2) (ψ (Z.bandPoint p ε ((τ w.1 : ℝ × ℝ).1, w.2)))

/-- A band times an interval meets a set in the middle disc, the image of the middle of the disc
parameter. -/
theorem exists_middleDisc {X : Type*} [TopologicalSpace X]
    {e : Sutured.SlabPoint → X} (he : IsEmbedding e) {U F : Set X} (hU : range e ⊆ U)
    (hF : ∀ w, e w ∈ F ↔ ‖(w.1 : E2)‖ = 1) :
    ∃ D : closedBall (0 : ℂ) 1 → X, IsEmbedding D ∧ range D ⊆ U ∧
      range D = e '' {w | (w.2 : ℝ) = 0} ∧
      (∀ z, D z ∈ F ↔ ‖(z : ℂ)‖ = 1) ∧
      D '' {z | ‖(z : ℂ)‖ = 1} = e '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} := by
  let L := Complex.orthonormalBasisOneI.repr
  let J : closedBall (0 : ℂ) 1 → Sutured.SlabPoint := fun z =>
    (⟨L z, mem_closedBall_zero_iff.2 ((L.norm_map _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩,
      ⟨0, by norm_num⟩)
  have hJ : IsEmbedding J := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    refine (Continuous.isClosedEmbedding (by fun_prop) fun z z' h => ?_).isEmbedding
    exact Subtype.ext (L.injective (congrArg Subtype.val (Prod.ext_iff.1 h).1))
  have hsurj : ∀ w : Sutured.SlabPoint, (w.2 : ℝ) = 0 →
      ∃ z : closedBall (0 : ℂ) 1, J z = w ∧ ‖(z : ℂ)‖ = ‖(w.1 : E2)‖ := fun w hw => by
    refine ⟨⟨L.symm w.1, mem_closedBall_zero_iff.2
      ((L.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 w.1.2))⟩, ?_, L.symm.norm_map _⟩
    exact Prod.ext (Subtype.ext (L.apply_symm_apply _)) (Subtype.ext hw.symm)
  refine ⟨e ∘ J, he.comp hJ, (range_comp_subset_range _ _).trans hU, ?_,
    fun z => (hF _).trans (by simp [J]), ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨J z, rfl, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, rfl, -⟩ := hsurj w hw
      exact ⟨z, rfl⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨J z, ⟨(L.norm_map _).trans hz, rfl⟩, rfl⟩
    · rintro _ ⟨w, ⟨hn, hw⟩, rfl⟩
      obtain ⟨z, rfl, hz⟩ := hsurj w hw
      exact ⟨z, hz.trans hn, rfl⟩

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  {n : ℕ} {e : Fin n → Sutured.SlabPoint → W.carrier} {b : Fin n → Circle → W.carrier}
  (hs : IsUpperSlabs W f high c Θ e b) (hψ : IsLanded W f v δ low high c Θ ψ)

include F hψ

/-- The columns over a band are an embedded slab of the straightened part, meeting the face in
its rim, and its middle is the columns over the core. -/
theorem coreBand_props
    {τ : closedBall (0 : E2) 1 ≃ₜ ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)}
    (hτ : ∀ z : closedBall (0 : E2) 1, ‖(z : E2)‖ = 1 ↔
      |(τ z : ℝ × ℝ).1| = 1 ∨ (τ z : ℝ × ℝ).2 = 0 ∨ (τ z : ℝ × ℝ).2 = 1)
    (p : Fin (4 * k)) {ε : ℝ} (hε : ε ∈ Ioo 0 (Real.pi / (4 * k)))
    (hfeet : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ψ (Z.bandPoint p ε x) ∉ columnFeet W f δ low Θ) :
    IsEmbedding (coreBand W f δ c Θ ψ τ p ε) ∧
      range (coreBand W f δ c Θ ψ τ p ε) ⊆ straightPart W f δ high c Θ ψ ∧
      (∀ w, coreBand W f δ c Θ ψ τ p ε w ∈ straightFace W f δ c Θ ψ ↔ ‖(w.1 : E2)‖ = 1) ∧
      coreBand W f δ c Θ ψ τ p ε '' {w | (w.2 : ℝ) = 0} =
        coreColumns W f δ c Θ ψ (Z.matching p) := by
  have hc := F.middle_pos
  have hch := F.mem.2
  set B := coreBand W f δ c Θ ψ τ p ε
  have hsq : ∀ w : Sutured.SlabPoint, ((τ w.1 : ℝ × ℝ).1, (w.2 : ℝ)) ∈
      Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun w => ⟨(τ w.1).2.1, w.2.2⟩
  have hh : ∀ w : Sutured.SlabPoint, c * (τ w.1 : ℝ × ℝ).2 ∈ Icc 0 c := fun w =>
    ⟨mul_nonneg hc.le (τ w.1).2.2.1, mul_le_of_le_one_right hc.le (τ w.1).2.2.2⟩
  have hd : ∀ w : Sutured.SlabPoint, (c * (τ w.1 : ℝ × ℝ).2,
      ψ (Z.bandPoint p ε ((τ w.1 : ℝ × ℝ).1, w.2))) ∈ columnDomain W f δ low high Θ := fun w =>
    F.middle_mem_domain (hfeet _ (hsq w)) (hh w)
  have hfB : ∀ w, f (B w) = c * (τ w.1 : ℝ × ℝ).2 := fun w => F.f_column (hd w)
  have hinj : Injective B := fun w w' h => by
    have h1 := F.injOn_column (hd w) (hd w') h
    simp only [Prod.mk.injEq] at h1
    have h2 := (Z.bandPoint_eq hε (hsq w) (hsq w') (ψ.injective h1.2)).2 rfl
    simp only [Prod.mk.injEq] at h2
    exact Prod.ext (τ.injective (Subtype.ext (Prod.ext h2.1 (mul_left_cancel₀ hc.ne' h1.1))))
      (Subtype.ext h2.2)
  have hcont : Continuous B := F.continuousOn_column.comp_continuous
    (f := fun w : Sutured.SlabPoint => (c * (τ w.1 : ℝ × ℝ).2,
      ψ (Z.bandPoint p ε ((τ w.1 : ℝ × ℝ).1, w.2))))
    ((by fun_prop : Continuous fun w : Sutured.SlabPoint => c * (τ w.1 : ℝ × ℝ).2).prodMk
      (ψ.continuous.comp ((Z.continuousOn_bandPoint p hε).comp_continuous (by fun_prop) hsq))) hd
  have hbm := fun w : Sutured.SlabPoint =>
    Z.bandPoint_mem_iff p ε (b := ((τ w.1 : ℝ × ℝ).1, (w.2 : ℝ))) (τ w.1).2.1
  -- a column over a band is over the disc only at its ends
  have hball : ∀ w, ∀ a ∈ Ico 0 high, ∀ z : ℂ, ‖z‖ < 1 / 2 →
      polygonColumn W f δ c Θ ψ (a, z) ≠ B w := fun w a ha z hz he => by
    have h1 := F.injOn_column (polygonColumn_mem_domain hψ (a := (a, z)) ha
      (hz.le.trans (by norm_num))) (hd w) he
    exact (hbm w).1
      ⟨z, mem_ball_zero_iff.2 hz, ψ.injective (congrArg Prod.snd h1 :)⟩
  have hmem : ∀ w, B w ∈ straightPart W f δ high c Θ ψ := fun w =>
    ⟨(hfB w).trans_le (hh w).2, fun ⟨⟨a, z⟩, ⟨ha, hz⟩, he⟩ =>
      hball w a ha z (mem_ball_zero_iff.1 hz) he⟩
  refine ⟨(hcont.isClosedEmbedding hinj).isEmbedding, range_subset_iff.2 hmem, fun w => ?_, ?_⟩
  · rw [hτ]
    constructor
    · rintro ((⟨hq, -⟩ | ⟨y, -, he⟩) | ⟨⟨a, z⟩, ⟨ha, hz⟩, he⟩)
      · refine .inr (.inr (mul_left_cancel₀ hc.ne' ?_))
        rw [mul_one]
        exact (hfB w).symm.trans hq
      · refine .inr (.inl (mul_left_cancel₀ hc.ne' ?_))
        rw [mul_zero]
        refine (hfB w).symm.trans ((congrArg f he.symm).trans ?_)
        exact F.f_column (a := (0, y)) (.inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩)
      · rw [mem_sphere_zero_iff_norm] at hz
        have h1 := F.injOn_column (polygonColumn_mem_domain hψ (a := (a, z))
          ⟨ha.1, ha.2.trans_lt hch⟩ (by rw [hz]; norm_num)) (hd w) he
        exact .inl ((hbm w).2.1
          ⟨z, mem_sphere_zero_iff_norm.2 hz, ψ.injective (congrArg Prod.snd h1 :)⟩)
    · rintro (h | h | h)
      · obtain ⟨z, hz, hzx⟩ := (hbm w).2.2 h
        refine .inr ⟨(_, z), ⟨hh w, hz⟩, ?_⟩
        show column W f δ c Θ _ (ψ (Z.planePoint z)) = _
        rw [hzx]
        rfl
      · refine .inl (.inr ⟨ψ (Z.bandPoint p ε ((τ w.1 : ℝ × ℝ).1, w.2)), ?_, ?_⟩)
        · rintro ⟨z, hz, he⟩
          exact (hbm w).1 ⟨z, hz, ψ.injective he⟩
        · show column W f δ c Θ 0 _ = column W f δ c Θ _ _
          rw [h, mul_zero]
      · refine .inl (.inl ⟨(hfB w).trans (by rw [h, mul_one]), ?_⟩)
        rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
        exact hball w c ⟨hc.le, hch⟩ z (mem_ball_zero_iff.1 hz) he
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨_, (Z.mem_handleCore_iff_bandPoint p ε).2 ⟨_, (τ w.1).2.1, rfl⟩, _, hh w, ?_⟩
      show column W f δ c Θ _ _ = column W f δ c Θ _ (ψ (Z.bandPoint p ε (_, (w.2 : ℝ))))
      rw [show (w.2 : ℝ) = 0 from hw]
    · rintro _ ⟨x, hx, a, ha, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (Z.mem_handleCore_iff_bandPoint p ε).1 hx
      refine ⟨(τ.symm ⟨(u, a / c), hu, div_nonneg ha.1 hc.le, (div_le_one hc).2 ha.2⟩,
        ⟨0, by norm_num⟩), rfl, ?_⟩
      show column W f δ c Θ _ (ψ (Z.bandPoint p ε _)) = _
      simp only [τ.apply_symm_apply, mul_div_cancel₀ _ hc.ne']

include hs

/-- **The straightened part is a handlebody.**  It has discs at the ascending circles and over
the cores of the handles. -/
theorem exists_straightBody :
    ∃ (m : ℕ) (a : Fin m → Circle → W.carrier), n = m + k ∧
      (∀ i, ContMDiff (𝓡 1) (𝓡∂ 3) ∞ (a i) ∧ Injective (a i) ∧
        ∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 3) (a i) z)) ∧
      Pairwise (Disjoint on fun i => range (a i)) ∧
      (⋃ i, range (a i)) = ascendingSet W f low c Θ ∧
      (∀ i, Disjoint (range (a i))
        (polygonColumn W f δ c Θ ψ '' (Icc 0 c ×ˢ closedBall 0 (3 / 4)))) ∧
      (∃ Φ : straightPart W f δ high c Θ ψ ≃ₜ Manifold3.handlebody (m + 2 * k),
        ∀ x : straightPart W f δ high c Θ ψ, (x : W.carrier) ∈ straightFace W f δ c Θ ψ ↔
          (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (m + 2 * k))) ∧
      (∀ i, ∃ D : closedBall (0 : ℂ) 1 → W.carrier, IsEmbedding D ∧
        range D ⊆ straightPart W f δ high c Θ ψ ∧
        (∀ z, D z ∈ straightFace W f δ c Θ ψ ↔ ‖(z : ℂ)‖ = 1) ∧
        D '' {z | ‖(z : ℂ)‖ = 1} = range (a i)) ∧
      ∀ i : Fin (2 * k), ∃ D : closedBall (0 : ℂ) 1 → W.carrier, IsEmbedding D ∧
        range D ⊆ straightPart W f δ high c Θ ψ ∧
        (∀ z, D z ∈ straightFace W f δ c Θ ψ ↔ ‖(z : ℂ)‖ = 1) ∧
        range D = coreColumns W f δ c Θ ψ i := by
  classical
  have hc := F.middle_pos
  have hch := F.mem.2
  choose rep hrep using Z.exists_matching_eq
  obtain ⟨α, hα, hfeet⟩ := F.exists_bandWidth hψ rep
  set ε := bandWidth k α with hεdef
  have hεi : ∀ _i : Fin (2 * k), ε ∈ Ioo 0 (Real.pi / (4 * k)) := fun i =>
    bandWidth_lt (by have := i.2; omega) hα
  set sq : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
  -- the closed landed disc and the closed bands
  set K : Set M.carrier := fingerSet ψ (closedBall 0 (3 / 4)) ∪
    ⋃ i, (fun x => ψ (Z.bandPoint (rep i) ε x)) '' sq
  have hK : IsCompact K := (isCompact_fingerSet ψ (isCompact_closedBall _ _)
      (closedBall_subset_closedBall (by norm_num))).union (isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (ψ.continuous.comp_continuousOn (Z.continuousOn_bandPoint _ (hεi i))))
  have hKfeet : ∀ x ∈ K, x ∉ columnFeet W f δ low Θ := by
    rintro x (⟨z, hz, rfl⟩ | hx)
    · exact hψ.disc_notMem z (mem_closedBall_zero_iff.1 hz)
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      exact hfeet i y hy
  obtain ⟨m, el, a, T, hl⟩ := F.exists_isLowerSlabs hK.isClosed.isOpen_compl
    fun x hx hxK => hKfeet x hxK hx
  have hTK : ∀ x ∈ K, T x = c := fun x hx => hl.top_eq x (fun h => h hx)
  have hdisc : ∀ {z : ℂ}, ‖z‖ ≤ 3 / 4 → ψ (Z.planePoint z) ∈ K := fun {z} hz =>
    .inl ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  have hband : ∀ i, ∀ {y}, y ∈ sq → ψ (Z.bandPoint (rep i) ε y) ∈ K := fun i {y} hy =>
    .inr (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  -- the lower slabs stay off the columns over the compact set
  have hoff : ∀ i w {h : ℝ} {x : M.carrier}, h ∈ Icc 0 c → x ∈ K →
      column W f δ c Θ h x ≠ el i w := fun i w {h x} hh hx he =>
    hl.notMem_range_column i x (fun h => h hx) h hh ⟨w, he.symm⟩
  have helS : ∀ i w, el i w ∈ straightPart W f δ high c Θ ψ := fun i w => by
    refine ⟨(hl.height i w).2, ?_⟩
    rintro ⟨⟨b, z⟩, ⟨hb, hz⟩, he⟩
    have hz' := (mem_ball_zero_iff.1 hz).le.trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    have hfb := F.f_polygonColumn hψ (a := (b, z)) hb hz'
    rw [he] at hfb
    exact hoff i w ⟨hb.1, (show f (el i w) = b from hfb) ▸ (hl.height i w).2⟩ (hdisc hz') he
  have helF : ∀ i w, el i w ∈ straightFace W f δ c Θ ψ ↔ ‖(w.1 : E2)‖ = 1 := fun i w => by
    rw [← hl.height_eq_iff]
    constructor
    · rintro ((⟨hq, -⟩ | ⟨y, -, he⟩) | ⟨⟨b, z⟩, ⟨hb, hz⟩, he⟩)
      · exact hq
      · have h0 := (hl.height i w).1
        rw [← he, F.f_column (a := (0, y))
          (.inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩)] at h0
        exact absurd h0 (lt_irrefl _)
      · rw [mem_sphere_zero_iff_norm] at hz
        exact absurd he (hoff i w hb (hdisc (by rw [hz]; norm_num)))
    · refine fun hq => .inl (.inl ⟨hq, ?_⟩)
      rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
      exact hoff i w ⟨hc.le, le_rfl⟩
        (hdisc ((mem_ball_zero_iff.1 hz).le.trans (by norm_num))) he
  obtain ⟨τ, hτ⟩ := HandlebodyModel.exists_squareMap
  set bd : Fin (2 * k) → Sutured.SlabPoint → W.carrier := fun i =>
    coreBand W f δ c Θ ψ τ (rep i) ε
  have hbd : ∀ i, IsEmbedding (bd i) ∧ range (bd i) ⊆ straightPart W f δ high c Θ ψ ∧
      (∀ w, bd i w ∈ straightFace W f δ c Θ ψ ↔ ‖(w.1 : E2)‖ = 1) ∧
      bd i '' {w | (w.2 : ℝ) = 0} = coreColumns W f δ c Θ ψ i := fun i => by
    have := F.coreBand_props hψ hτ (rep i) (hεi i) (hfeet i)
    rwa [hrep i] at this
  have hsqw : ∀ w : Sutured.SlabPoint, ((τ w.1 : ℝ × ℝ).1, (w.2 : ℝ)) ∈ sq := fun w =>
    ⟨(τ w.1).2.1, w.2.2⟩
  have hhw : ∀ w : Sutured.SlabPoint, c * (τ w.1 : ℝ × ℝ).2 ∈ Icc 0 c := fun w =>
    ⟨mul_nonneg hc.le (τ w.1).2.2.1, mul_le_of_le_one_right hc.le (τ w.1).2.2.2⟩
  -- all slabs
  set E : Fin (m + 2 * k) → Sutured.SlabPoint → W.carrier := Fin.append el bd
  have hEl : ∀ i, E (Fin.castAdd (2 * k) i) = el i := Fin.append_left el bd
  have hEr : ∀ i, E (Fin.natAdd m i) = bd i := Fin.append_right el bd
  have hlb : ∀ i j, Disjoint (range (el i)) (range (bd j)) := fun i j => disjoint_left.2 <| by
    rintro q ⟨w, rfl⟩ ⟨w', he⟩
    exact hoff i w (hhw w') (hband j (hsqw w')) he
  have hbb : Pairwise (Disjoint on fun i => range (bd i)) := fun i j hij => disjoint_left.2 <| by
    rintro q ⟨w, rfl⟩ ⟨w', he⟩
    have h1 := F.injOn_column (F.middle_mem_domain (hfeet j _ (hsqw w')) (hhw w'))
      (F.middle_mem_domain (hfeet i _ (hsqw w)) (hhw w)) he
    have h2 := (Z.bandPoint_eq (hεi i) (hsqw w') (hsqw w)
      (ψ.injective (congrArg Prod.snd h1 :))).1
    rw [hrep, hrep] at h2
    exact hij h2.symm
  have hbody : SlabsInBody E (straightPart W f δ high c Θ ψ) (straightFace W f δ c Θ ψ) := by
    obtain ⟨hM, hbdy⟩ := F.isManifold_straightPart hψ
    refine ⟨hM, F.isCompact_straightPart hψ, hbdy, ?_, ?_, ?_, ?_⟩
    · exact Fin.addCases (fun i => by rw [hEl]; exact hl.isEmbedding i)
        (fun i => by rw [hEr]; exact (hbd i).1)
    · exact Fin.addCases (fun i => by rw [hEl]; exact range_subset_iff.2 (helS i))
        (fun i => by rw [hEr]; exact (hbd i).2.1)
    · exact Fin.addCases (fun i => by rw [hEl]; exact helF i)
        (fun i => by rw [hEr]; exact (hbd i).2.2.1)
    · intro i j hij
      show Disjoint (range (E i)) (range (E j))
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => rw [hEl, hEl]; exact hl.disjoint fun h => hij (h ▸ rfl)
        | right j => rw [hEl, hEr]; exact hlb i j
      | right i =>
        induction j using Fin.addCases with
        | left j => rw [hEl, hEr]; exact (hlb j i).symm
        | right j => rw [hEr, hEr]; exact hbb fun h => hij (h ▸ rfl)
  -- what is left are the columns over a disc
  set B : Set Z.Surface := Z.bandRest rep ε
  have hdomT : ∀ x, ∀ h ∈ Icc 0 (T x), (h, x) ∈ columnDomain W f δ low high Θ := hl.top_mem_domain
  have hcompl : slabComplement E (straightPart W f δ high c Θ ψ) =
      {q | ∃ x ∈ B, ∃ h ∈ Icc 0 (T (ψ x)), column W f δ c Θ h (ψ x) = q} := by
    ext q
    constructor
    · rintro ⟨hqS, hout⟩
      simp only [mem_iUnion, not_exists] at hout
      have hq : q ∈ slabComplement el {q | f q ≤ c} := ⟨hqS.1, fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact hout (Fin.castAdd _ i) (by rw [slabInterior, hEl]; exact hi)⟩
      rw [hl.complement_eq] at hq
      obtain ⟨y, h, hh, rfl⟩ := hq
      obtain ⟨x, rfl⟩ := ψ.surjective y
      refine ⟨x, ⟨?_, fun i hi => ?_⟩, h, hh, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact hqS.2 ⟨(h, z), ⟨⟨hh.1, (hh.2.trans (hl.top_mem _).2).trans_lt hch⟩, hz⟩, rfl⟩
      · obtain ⟨y, hy1, hy2, rfl⟩ := (Z.mem_bandStrip_iff_bandPoint _ (hεi i).1).1 hi
        have hh1 : h ≤ c := hh.2.trans (hl.top_mem _).2
        refine hout (Fin.natAdd m i) ?_
        rw [slabInterior, hEr]
        refine ⟨(τ.symm ⟨(y.1, h / c), hy1, div_nonneg hh.1 hc.le, (div_le_one hc).2 hh1⟩,
          ⟨y.2, abs_le.1 hy2.le⟩), hy2, ?_⟩
        show column W f δ c Θ _ (ψ (Z.bandPoint (rep i) ε _)) = _
        simp only [τ.apply_symm_apply, mul_div_cancel₀ _ hc.ne']
    · rintro ⟨x, hx, h, hh, rfl⟩
      have hq : column W f δ c Θ h (ψ x) ∈ slabComplement el {q | f q ≤ c} := by
        rw [hl.complement_eq]
        exact ⟨_, h, hh, rfl⟩
      refine ⟨⟨hq.1, ?_⟩, fun hm => ?_⟩
      · rintro ⟨⟨b, z⟩, ⟨hb, hz⟩, he⟩
        have h1 := F.injOn_column (polygonColumn_mem_domain hψ (a := (b, z)) hb
          ((mem_ball_zero_iff.1 hz).le.trans (by norm_num))) (hdomT _ h hh) he
        exact hx.1 ⟨z, hz, ψ.injective (congrArg Prod.snd h1 :)⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      induction j using Fin.addCases with
      | left i =>
        rw [slabInterior, hEl] at hj
        exact hq.2 (mem_iUnion.2 ⟨i, hj⟩)
      | right i =>
        rw [slabInterior, hEr] at hj
        obtain ⟨w, hw, he⟩ := hj
        have h1 := F.injOn_column (F.middle_mem_domain (hfeet i _ (hsqw w)) (hhw w))
          (hdomT _ h hh) he
        exact hx.2 i ((Z.mem_bandStrip_iff_bandPoint _ (hεi i).1).2
          ⟨((τ w.1 : ℝ × ℝ).1, (w.2 : ℝ)), (τ w.1).2.1, hw,
            ψ.injective (congrArg Prod.snd h1 :)⟩)
  have hball : Nonempty (slabComplement E (straightPart W f δ high c Θ ψ) ≃ₜ
      closedBall (0 : E3) 1) := by
    obtain ⟨ρ⟩ := Z.exists_homeomorph_bandRest_prod hrep hα
    have : CompactSpace (closedBall (0 : E3) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have : CompactSpace (B × Icc (0 : ℝ) 1) := ρ.symm.compactSpace
    let g : B × Icc (0 : ℝ) 1 → slabComplement E (straightPart W f δ high c Θ ψ) := fun z =>
      ⟨column W f δ c Θ ((z.2 : ℝ) * T (ψ z.1)) (ψ z.1), by
        rw [hcompl]
        exact ⟨_, z.1.2, _, ⟨mul_nonneg z.2.2.1 (hl.top_mem _).1.le,
          mul_le_of_le_one_left (hl.top_mem _).1.le z.2.2.2⟩, rfl⟩⟩
    have hg : Continuous g := (F.continuousOn_column.comp_continuous
      (f := fun z : B × Icc (0 : ℝ) 1 => ((z.2 : ℝ) * T (ψ z.1), ψ z.1))
      (((continuous_subtype_val.comp continuous_snd).mul (hl.continuous_top.comp
        (ψ.continuous.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
        (ψ.continuous.comp (continuous_subtype_val.comp continuous_fst)))
      fun z => hdomT _ _ ⟨mul_nonneg z.2.2.1 (hl.top_mem _).1.le,
        mul_le_of_le_one_left (hl.top_mem _).1.le z.2.2.2⟩).subtype_mk _
    have hgi : Injective g := fun z z' hz => by
      have h1 := F.injOn_column
        (hdomT _ _ ⟨mul_nonneg z.2.2.1 (hl.top_mem _).1.le,
          mul_le_of_le_one_left (hl.top_mem _).1.le z.2.2.2⟩)
        (hdomT _ _ ⟨mul_nonneg z'.2.2.1 (hl.top_mem _).1.le,
          mul_le_of_le_one_left (hl.top_mem _).1.le z'.2.2.2⟩) (congrArg Subtype.val hz)
      simp only [Prod.mk.injEq] at h1
      have h2 : (z.1 : Z.Surface) = z'.1 := ψ.injective h1.2
      rw [h2] at h1
      exact Prod.ext (Subtype.ext h2)
        (Subtype.ext (mul_right_cancel₀ (hl.top_mem _).1.ne' h1.1))
    have hgs : Surjective g := fun ⟨q, hq⟩ => by
      obtain ⟨x, hx, h, hh, rfl⟩ := hcompl.le hq
      refine ⟨(⟨x, hx⟩, ⟨h / T (ψ x), div_nonneg hh.1 (hl.top_mem _).1.le,
        (div_le_one (hl.top_mem _).1).2 hh.2⟩), Subtype.ext ?_⟩
      show column W f δ c Θ _ (ψ x) = _
      rw [div_mul_cancel₀ _ (hl.top_mem _).1.ne']
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hg).symm.trans
      ρ⟩
  obtain ⟨ρ⟩ := hball
  have hpre : IsPreconnected (slabComplement E (straightPart W f δ high c Θ ψ)) := by
    have : PreconnectedSpace (closedBall (0 : E3) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.2
      ⟨by simpa using isPreconnected_univ.image _ ρ.symm.continuous.continuousOn⟩
  have hcomp : ∀ z ∈ slabComplement E (straightPart W f δ high c Θ ψ),
      Nonempty (connectedComponentIn (slabComplement E (straightPart W f δ high c Θ ψ)) z ≃ₜ
        closedBall (0 : E3) 1) := fun z hz =>
    ⟨(Homeomorph.setCongr (subset_antisymm (connectedComponentIn_subset _ _)
      (hpre.subset_connectedComponentIn hz Subset.rfl))).trans ρ⟩
  -- the rims
  have hlr : ∀ i, middleRim E (Fin.castAdd (2 * k) i) = range (a i) := fun i => by
    rw [middleRim, hEl, hl.range_circle i]
    rfl
  have hbr : ∀ i, middleRim E (Fin.natAdd m i) =
      straightFace W f δ c Θ ψ ∩ coreColumns W f δ c Θ ψ i := fun i => by
    rw [middleRim, hEr, ← (hbd i).2.2.2]
    ext q
    constructor
    · rintro ⟨w, ⟨hn, hw⟩, rfl⟩
      exact ⟨((hbd i).2.2.1 w).2 hn, w, hw, rfl⟩
    · rintro ⟨hq, w, hw, rfl⟩
      exact ⟨w, ⟨((hbd i).2.2.1 w).1 hq, hw⟩, rfl⟩
  have hunion : straightFace W f δ c Θ ψ \ ⋃ j, middleRim E j =
      straightFace W f δ c Θ ψ \
        (ascendingSet W f low c Θ ∪ ⋃ i, coreColumns W f δ c Θ ψ i) := by
    have hasc : (⋃ i, range (a i)) = ascendingSet W f low c Θ := hl.iUnion_range_circle
    ext q
    simp only [Set.mem_sdiff, ← hasc, mem_union, mem_iUnion, not_or, not_exists]
    refine and_congr_right fun hq => ⟨fun h => ⟨fun i hi => h (Fin.castAdd _ i) (hlr i ▸ hi),
      fun i hi => h (Fin.natAdd m i) (hbr i ▸ ⟨hq, hi⟩)⟩, fun h j => ?_⟩
    induction j using Fin.addCases with
    | left i => rw [hlr]; exact h.1 i
    | right i => rw [hbr]; exact fun hi => h.2 i hi.2
  obtain ⟨hgen, Φ, hΦ⟩ := hbody.exists_homeomorph_handlebody_of_isOfType hcomp
    (hunion ▸ F.isConnected_straightFace_diff hψ) (F.isOfType_straightFace hs hψ)
  refine ⟨m, a, by omega, fun i => ⟨hl.contMDiff_circle i, hl.injective_circle i,
    hl.injective_mfderiv_circle i⟩, fun i j hij => ?_, hl.iUnion_range_circle, fun i => ?_,
    ⟨Φ, hΦ⟩, fun i => ?_, fun i => ?_⟩
  · show Disjoint (range (a i)) (range (a j))
    rw [hl.range_circle, hl.range_circle]
    exact (hl.disjoint hij).mono (image_subset_range _ _) (image_subset_range _ _)
  · rw [hl.range_circle]
    refine disjoint_left.2 ?_
    rintro _ ⟨w, -, rfl⟩ ⟨⟨b, z⟩, ⟨hb, hz⟩, he⟩
    exact hoff i w hb (hdisc (mem_closedBall_zero_iff.1 hz)) he
  · obtain ⟨D, h1, h2, -, h4, h5⟩ := exists_middleDisc (hl.isEmbedding i)
      (U := straightPart W f δ high c Θ ψ) (range_subset_iff.2 (helS i)) (helF i)
    exact ⟨D, h1, h2, h4, h5.trans (hl.range_circle i).symm⟩
  · obtain ⟨D, h1, h2, h3, h4, -⟩ :=
      exists_middleDisc (hbd i).1 (hbd i).2.1 (hbd i).2.2.1
    exact ⟨D, h1, h2, h4, h3.trans (hbd i).2.2.2⟩

end IsMiddleFlow

end BorderedFloer

end FurtherProofs.ImmersedCurves
