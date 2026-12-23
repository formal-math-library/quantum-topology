/-
Seifert blocks are fillings of pants times the circle.
-/
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SeifertFillingThree
import Canon.Lemmas.Manifold3.SeifertIsotopy.BlocksFibration

/-!
# Seifert blocks as fillings

A compact manifold with Seifert blocks of positive multiplicities `β i` is the Seifert manifold
`M(0, 0; α 0/β 0, α 1/β 1, α 2/β 2)`: the part of the pants over the annulus with one hole is
filled by the closed unit solid tori of the blocks.

## Main results

* `FurtherTheory.isSeifertManifold_of_seifertBlocks`
-/

open Manifold3 Manifold3.SeifertBlocks Metric Set Topology
open scoped Manifold

noncomputable section

namespace FurtherTheory

/-- The centre of the hole of the annulus with one hole. -/
private theorem holeCentre_one (j : Fin 1) : holeCentre 1 j = ((3 / 4 : ℝ) : ℂ) := by
  rw [Subsingleton.elim j 0, holeCentre,
    show (1 / 2 : ℝ) + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2 = (3 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  simp

/-- The points of the annulus with one hole. -/
private theorem mem_holedAnnulus {z : ℂ} :
    z ∈ holedAnnulus 1 ↔ ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - ((3 / 4 : ℝ) : ℂ)‖ := by
  simp [holedAnnulus, holeCentre_one, and_assoc, dist_eq_norm]

/-- The boundary circles of the annulus with one hole are the circles of parameter zero. -/
private theorem coe_boundaryCircle (i : Fin 3) (χ : ℝ) :
    (boundaryCircle 1 i (Circle.exp χ) : ℂ) = ring i 0 χ := by
  fin_cases i
  · simp [boundaryCircle, ring, outerRadius_zero]
  · show ((1 / 4 : ℝ) : ℂ) * (((Circle.exp χ)⁻¹ : Circle) : ℂ) = _
    simp [ring, innerRadius_zero, Complex.exp_neg]
  · show holeCentre 1 0 + ((1 / (4 * ((1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      (((Circle.exp χ)⁻¹ : Circle) : ℂ) = _
    simp [ring, innerRadius_zero, Complex.exp_neg, holeCentre_one]

/-- The annulus with one hole lies in the pants. -/
private theorem holedAnnulus_subset : holedAnnulus 1 ⊆ domain := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_holedAnnulus.1 hz
  refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
  rintro (rfl | rfl)
  · norm_num at h2
  · norm_num at h3

/-- A circle in the annulus with one hole has parameter at least zero. -/
private theorem nonneg_of_ring_mem {i : Fin 3} {u χ : ℝ} (h : ring i u χ ∈ holedAnnulus 1) :
    0 ≤ u := by
  by_contra! hu
  have h0 := Real.exp_pos u
  have h1 := Real.exp_lt_one_iff.2 hu
  have hR : 2 < outerRadius u := by
    have : 1 / 2 < √((1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2)) := by
      rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
      nlinarith
    rw [outerRadius]
    linarith
  have hr : innerRadius u < 1 / 4 := by
    have : 2 * Real.exp u < √(2 * (1 + Real.exp u ^ 2)) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith
    rw [innerRadius, div_lt_iff₀ (by positivity)]
    linarith
  have hout := norm_mul_exp (show 0 ≤ outerRadius u by linarith) χ
  have hin := norm_mul_exp (innerRadius_mem u).1.le (-χ)
  push_cast at hin
  obtain ⟨g1, g2, g3⟩ := mem_holedAnnulus.1 h
  fin_cases i
  · change ‖(outerRadius u : ℂ) * _‖ ≤ 2 at g1
    rw [hout] at g1
    linarith
  · change 1 / 4 ≤ ‖(innerRadius u : ℂ) * _‖ at g2
    rw [hin] at g2
    linarith
  · change 1 / 4 ≤ ‖_ + (innerRadius u : ℂ) * _ - _‖ at g3
    rw [add_sub_cancel_left, hin] at g3
    linarith

/-- A point of the pants outside the annulus with one hole is on a circle with negative
parameter. -/
private theorem exists_ring_eq {z : ℂ} (hz : z ∈ domain) (h : z ∉ holedAnnulus 1) :
    ∃ i u χ, u < 0 ∧ ring i u χ = z := by
  have hexp : ∀ a : ℝ, 0 < a → a < 1 → ∃ u < 0, Real.exp u ^ 2 = a := fun a h0 h1 =>
    ⟨Real.log a / 2, by linarith [Real.log_neg h0 h1], by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.exp_log h0]⟩
  have hin : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / 4 →
      ∃ u χ : ℝ, u < 0 ∧ (innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) = w := by
    intro w hw hn
    have hp := norm_pos_iff.2 hw
    have hd : 0 < 1 - 8 * ‖w‖ ^ 2 := by nlinarith
    obtain ⟨u, hu, he⟩ := hexp (8 * ‖w‖ ^ 2 / (1 - 8 * ‖w‖ ^ 2)) (by positivity)
      (by rw [div_lt_one hd]; nlinarith)
    refine ⟨u, -Complex.arg w, hu, ?_⟩
    have : innerRadius u = ‖w‖ := by
      refine (sq_eq_sq₀ (innerRadius_mem u).1.le hp.le).1 ?_
      rw [innerRadius, div_pow, mul_pow, Real.sq_sqrt (by positivity), he]
      field_simp
      ring
    rw [this]
    push_cast
    rw [neg_neg, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨hz4, hne⟩ := hz
  rw [mem_ball_zero_iff] at hz4
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  simp only [mem_holedAnnulus, not_and_or, not_le] at h
  rcases h with hn | hn | hn
  · have hd : 0 < 7 * ‖z‖ ^ 2 - 16 := by nlinarith
    have hd0 := hd.ne'
    obtain ⟨u, hu, he⟩ := hexp ((16 - ‖z‖ ^ 2) / (7 * ‖z‖ ^ 2 - 16))
      (div_pos (by nlinarith) hd) (by rw [div_lt_one hd]; nlinarith)
    refine ⟨0, u, Complex.arg z, hu, ?_⟩
    have : outerRadius u = ‖z‖ := by
      rw [outerRadius, he, show 1 + (16 - ‖z‖ ^ 2) / (7 * ‖z‖ ^ 2 - 16) =
          6 * ‖z‖ ^ 2 / (7 * ‖z‖ ^ 2 - 16) by
          rw [eq_div_iff hd0, add_mul, div_mul_cancel₀ _ hd0]; ring,
        show 1 + 7 * ((16 - ‖z‖ ^ 2) / (7 * ‖z‖ ^ 2 - 16)) = 96 / (7 * ‖z‖ ^ 2 - 16) by
          rw [eq_div_iff hd0, add_mul, mul_assoc, div_mul_cancel₀ _ hd0]; ring,
        div_div_div_cancel_right₀ hd0,
        show 6 * ‖z‖ ^ 2 / 96 = (‖z‖ / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      ring
    simp [ring, this, Complex.norm_mul_exp_arg_mul_I]
  · obtain ⟨u, χ, hu, hw⟩ := hin z hne.1 hn
    exact ⟨1, u, χ, hu, hw⟩
  · obtain ⟨u, χ, hu, hw⟩ := hin (z - ((3 / 4 : ℝ) : ℂ)) (sub_ne_zero.2 hne.2) hn
    exact ⟨2, u, χ, hu, by rw [eq_sub_iff_add_eq'] at hw; exact hw⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- **Blocks as a filling.** A compact manifold with Seifert blocks of positive multiplicities is
the Seifert manifold over the sphere with the slopes of the blocks. -/
theorem isSeifertManifold_of_seifertBlocks [T2Space M] [CompactSpace M]
    (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) :
    IsSeifertManifold 0 0 [(α 0 : ℚ) / β 0, (α 1 : ℚ) / β 1, (α 2 : ℚ) / β 2] M := by
  let j : holedAnnulus 1 × Circle → M := fun x => B.pants (Complex.arg (x.2 : ℂ), x.1)
  let G : Fin 3 → closedBall (0 : ℂ) 1 × Circle → M := fun i x => B.openTorus i (x.1, x.2)
  have hjexp : ∀ (t : ℝ) (z : holedAnnulus 1), j (z, Circle.exp t) = B.pants (t, z) := fun t z => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact (B.pants_eq_iff _ _ _ _ (holedAnnulus_subset z.2) (holedAnnulus_subset z.2)).2
      ⟨rfl, k, by simp only [hk]; ring⟩
  -- the two linear coordinates of a solid torus near its boundary
  have hGj : ∀ i (t u θ : ℝ) (h : Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) ∈
      closedBall (0 : ℂ) 1), G i (⟨_, h⟩, Circle.exp t) =
        B.pants ((α i : ℝ) * θ + (a i : ℝ) * t, ring i u ((β i : ℝ) * θ + (b i : ℝ) * t)) :=
    fun i t u θ h => (B.openTorus_exp i _ t).trans (B.torus_exp i t u θ)
  have hjG : ∀ i (φ u χ : ℝ), u ≤ 0 → ∃ x, ‖(x.1 : ℂ)‖ = Real.exp u ∧
      G i x = B.pants (φ, ring i u χ) := fun i φ u χ hu => by
    have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
    have hn : ‖Complex.exp ((u : ℂ) + ((b i * φ - a i * χ : ℝ) : ℂ) * Complex.I)‖ = Real.exp u := by
      simp [Complex.norm_exp]
    refine ⟨(⟨_, mem_closedBall_zero_iff.2 (hn.trans_le (Real.exp_le_one_iff.2 hu))⟩,
      Circle.exp (α i * χ - β i * φ)), hn, ?_⟩
    rw [hGj]
    congr 2
    · linear_combination φ * hdet
    · congr 1
      linear_combination χ * hdet
  have hbd : ∀ i, G i '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | x.1 ∈ range (boundaryCircle 1 i)} := by
    refine fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨d, hd⟩, w⟩, hd1, rfl⟩
      obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = d :=
        (Complex.norm_eq_one_iff d).1 hd1
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      have h := hGj i t 0 θ (by simp [Complex.norm_exp_ofReal_mul_I])
      simp only [Complex.ofReal_zero, zero_add, ← coe_boundaryCircle] at h
      exact ⟨(boundaryCircle 1 i _, Circle.exp _), mem_range_self _, (hjexp _ _).trans h.symm⟩
    · rintro _ ⟨⟨_, v⟩, ⟨s, rfl⟩, rfl⟩
      obtain ⟨χ, rfl⟩ := Circle.exp_surjective s
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
      obtain ⟨x, hx, h⟩ := hjG i φ 0 χ le_rfl
      exact ⟨x, hx.trans Real.exp_zero, by rw [h, hjexp, coe_boundaryCircle]⟩
  have hmeet : ∀ i x y, j x = G i y → ‖(y.1 : ℂ)‖ = 1 := by
    rintro i ⟨⟨z, hz⟩, v⟩ ⟨⟨d, hd⟩, w⟩ h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rcases eq_or_ne d 0 with rfl | hd0
    · exact absurd ((B.openTorus_exp i 0 t).symm.trans h.symm)
        (B.torus_zero_ne _ _ _ z (holedAnnulus_subset hz))
    obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hd0
    rw [hGj] at h
    obtain ⟨h1, -⟩ :=
      (B.pants_eq_iff _ _ _ _ (holedAnnulus_subset hz) (ring_mem_domain _ _ _)).1 h
    have hu : 0 ≤ u := nonneg_of_ring_mem (h1 ▸ hz)
    have hu' : Real.exp u ≤ 1 := by simpa [Complex.norm_exp] using hd
    simp [Complex.norm_exp, le_antisymm (Real.exp_le_one_iff.1 hu') hu]
  have : Small.{0} M :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  refine isSeifertManifold_three_of_gluing (j := j) (G := G) (r := fun i => (α i : ℚ) / β i)
    ⟨?_, fun i => ?_, fun i k hik => ?_, ?_, fun i => ?_, hbd, fun i u => ?_⟩
  · have : CompactSpace (holedAnnulus 1) := isCompact_iff_compactSpace.1
      (((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball).diff
        (isOpen_iUnion fun _ => isOpen_ball))
    refine (?_ : Continuous j).isClosedEmbedding ?_
    · have hq : IsOpenQuotientMap (Prod.map (id : holedAnnulus 1 → _) Circle.exp) :=
        IsOpenQuotientMap.id.prodMap
          ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
      refine hq.isQuotientMap.continuous_iff.2 (Continuous.congr
        (f := fun x : holedAnnulus 1 × ℝ => B.pants (x.2, x.1)) ?_ fun x => (hjexp x.2 x.1).symm)
      exact B.contMDiffOn_pants.continuousOn.comp_continuous (by fun_prop)
        fun x => ⟨mem_univ _, holedAnnulus_subset x.1.2⟩
    · rintro ⟨z, v⟩ ⟨z', v'⟩ h
      obtain ⟨h1, k, hk⟩ := (B.pants_eq_iff _ _ _ _ (holedAnnulus_subset z.2)
        (holedAnnulus_subset z'.2)).1 h
      refine Prod.ext (Subtype.ext h1) ?_
      rw [← Circle.exp_arg v, ← Circle.exp_arg v', Circle.exp_eq_exp]
      exact ⟨k, by linarith⟩
  · have h := (B.isOpenEmbedding_openTorus i).isEmbedding.comp
      ((IsEmbedding.subtypeVal (p := (· ∈ closedBall (0 : ℂ) 1))).prodMap (.id (X := Circle)))
    exact h.continuous.isClosedEmbedding h.injective
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hik ((B.torus_eq_iff _ _ _ _ _ _).1 hy.symm).1
  · refine eq_univ_of_forall fun x => ?_
    rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · by_cases h : z ∈ holedAnnulus 1
      · exact Or.inl ⟨(⟨z, h⟩, Circle.exp φ), hjexp φ ⟨z, h⟩⟩
      · obtain ⟨i, u, χ, hu, rfl⟩ := exists_ring_eq hz h
        obtain ⟨x, -, hx⟩ := hjG i φ u χ hu.le
        exact Or.inr (mem_iUnion.2 ⟨i, x, hx⟩)
    · exact Or.inr (mem_iUnion.2 ⟨i, (⟨0, mem_closedBall_self zero_le_one⟩, Circle.exp t),
        B.openTorus_exp i 0 t⟩)
  · refine Subset.antisymm ?_ (subset_inter (image_subset_range _ _)
      ((hbd i).symm.subset.trans (image_subset_range _ _)))
    rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    exact (hbd i).subset ⟨y, hmeet i x y hy.symm, hy⟩
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hc := Int.isCoprime_iff_nat_coprime.1 (B.isCoprime i)
    have hnum : ((α i : ℚ) / β i).num = α i := Rat.num_div_eq_of_coprime (hβ i) hc
    have hden : (((α i : ℚ) / β i).den : ℤ) = β i := Rat.den_div_eq_of_coprime (hβ i) hc
    have h1 : Circle.exp θ ^ ((α i : ℚ) / β i).den = Circle.exp ((β i : ℝ) * θ) := by
      rw [← zpow_natCast, hden, ← Circle.exp_zsmul, zsmul_eq_mul]
    show _ = j (boundaryCircle 1 i (Circle.exp θ ^ ((α i : ℚ) / β i).den),
      Circle.exp θ ^ ((α i : ℚ) / β i).num)
    rw [hnum, h1, ← Circle.exp_zsmul, zsmul_eq_mul, hjexp, coe_boundaryCircle]
    have h := hGj i 0 0 θ (by simp [Complex.norm_exp_ofReal_mul_I])
    simpa [solidTorusMeridian, Circle.coe_exp] using h

end FurtherTheory
