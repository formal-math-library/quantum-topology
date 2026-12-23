/-
Surgery of a locally flat surface in a 4-manifold along framed embedded discs: the local model.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Lemmas.TopManifold.FlatChart

/-!
# Compressing a surface along framed discs: the local model

A *tube* for a surface `F` in `M` is a parametrised open set `e : ball 0 2 × ℝ × ℝ → M` meeting
`F` exactly in the annulus `S¹ × ℝ × 0`.  Its disc is `D² × 0 × 0`.  Compressing `F` along the
disc deletes the band `S¹ × (-1, 1) × 0` and inserts the two caps `D² × {±1} × 0`; both lie in
the slab `D² × [-1, 1] × 0`.

## Main results

* `TopManifold.Compression.exists_chart_modelCompressed`: the compressed annulus is flat at each
  of its points, the two corner circles included.
* `TopManifold.Compression.isProperSubmanifold_compressed`: compressing a proper surface along
  finitely many disjoint tubes gives a proper surface.
-/

open Set Metric
open scoped Real

namespace TopManifold.Compression

/-- The coordinates `(z, s, t)` of a tube: the disc direction `z` and the two normal coordinates,
`s` along the surface and `t` across it. -/
abbrev Coords : Type := EuclideanSpace ℝ (Fin 2) × ℝ × ℝ

/-- The domain `ball 0 2 × ℝ × ℝ` of a tube. -/
def tubeDomain : Set Coords := ball 0 2 ×ˢ univ

/-- The trace `S¹ × ℝ × 0` of the surface in a tube. -/
def modelAnnulus : Set Coords := {p | ‖p.1‖ = 1 ∧ p.2.2 = 0}

/-- The band `S¹ × (-1, 1) × 0` that a compression deletes. -/
def modelBand : Set Coords := {p | ‖p.1‖ = 1 ∧ p.2.1 ∈ Ioo (-1) 1 ∧ p.2.2 = 0}

/-- The two caps `D² × {±1} × 0` that a compression inserts. -/
def modelCaps : Set Coords := {p | ‖p.1‖ ≤ 1 ∧ (p.2.1 = 1 ∨ p.2.1 = -1) ∧ p.2.2 = 0}

/-- The slab `D² × [-1, 1] × 0` swept out between the two caps. -/
def modelSlab : Set Coords := {p | ‖p.1‖ ≤ 1 ∧ p.2.1 ∈ Icc (-1) 1 ∧ p.2.2 = 0}

/-- The annulus after compression: the band is replaced by the two caps. -/
def modelCompressed : Set Coords := (modelAnnulus \ modelBand) ∪ modelCaps

/-- The tube domain is open. -/
theorem isOpen_tubeDomain : IsOpen tubeDomain := isOpen_ball.prod isOpen_univ

/-- Membership in the tube domain is a bound on the disc coordinate. -/
theorem mem_tubeDomain_iff {p : Coords} : p ∈ tubeDomain ↔ ‖p.1‖ < 2 := by
  simp [tubeDomain]

/-- The band lies in the slab. -/
theorem modelBand_subset_modelSlab : modelBand ⊆ modelSlab :=
  fun _ hp => ⟨hp.1.le, Ioo_subset_Icc_self hp.2.1, hp.2.2⟩

/-- The caps lie in the slab. -/
theorem modelCaps_subset_modelSlab : modelCaps ⊆ modelSlab := by
  rintro p ⟨hz, hs | hs, ht⟩ <;> exact ⟨hz, by simp [hs], ht⟩

/-- The slab lies in the tube domain. -/
theorem modelSlab_subset_tubeDomain : modelSlab ⊆ tubeDomain :=
  fun _ hp => mem_tubeDomain_iff.2 (by linarith [hp.1])

/-- The slab is compact. -/
theorem isCompact_modelSlab : IsCompact modelSlab := by
  have h : modelSlab =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := by
    ext p
    simp [modelSlab]
  rw [h]
  exact (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_singleton)

/-- The caps are compact. -/
theorem isCompact_modelCaps : IsCompact modelCaps := by
  have h : modelCaps =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({1, -1} : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    ext p
    simp [modelCaps]
  rw [h]
  exact (isCompact_closedBall _ _).prod ((toFinite _).isCompact.prod isCompact_singleton)

/-- The band is the trace of the annulus in the open set `-1 < s < 1`. -/
theorem modelBand_eq : modelBand = modelAnnulus ∩ {p | p.2.1 ∈ Ioo (-1) 1} := by
  ext p
  simp only [modelBand, modelAnnulus, mem_inter_iff, mem_ofPred_eq]
  tauto

/-! ### Straightening the corner circles -/

/-- In the variables `a = ‖z‖ - 1`, `b = 1 - σ s` the bent line `max a b = 0` is straightened by
`(max a b, a - b)`; the second new variable is stored as the logarithm of the norm of the disc
coordinate. -/
noncomputable def bend (σ : ℝ) (p : Coords) : Coords :=
  ((Real.exp (‖p.1‖ - 1 - (1 - σ * p.2.1)) / ‖p.1‖) • p.1,
    max (‖p.1‖ - 1) (1 - σ * p.2.1), p.2.2)

/-- The inverse of `bend`. -/
noncomputable def unbend (σ : ℝ) (p : Coords) : Coords :=
  (((1 + p.2.1 + min (Real.log ‖p.1‖) 0) / ‖p.1‖) • p.1,
    σ * (1 - (p.2.1 + min (-Real.log ‖p.1‖) 0)), p.2.2)

/-- The norm of the disc coordinate of a straightened point. -/
theorem norm_bend_fst (σ : ℝ) {p : Coords} (hp : p.1 ≠ 0) :
    ‖(bend σ p).1‖ = Real.exp (‖p.1‖ - 1 - (1 - σ * p.2.1)) := by
  have h : 0 < ‖p.1‖ := norm_pos_iff.2 hp
  rw [bend, norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le h.le),
    div_mul_cancel₀ _ h.ne']

/-- The maximum of two numbers and the negative part of their difference restore the first. -/
theorem max_add_min_sub (a b : ℝ) : max a b + min (a - b) 0 = a := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right (by linarith)]
    ring

/-- Straightening the corner, as an open partial homeomorphism defined off the axis `z = 0`. -/
noncomputable def bendHomeomorph (σ : ℝ) (hσ : σ * σ = 1) :
    OpenPartialHomeomorph Coords Coords where
  toFun := bend σ
  invFun := unbend σ
  source := {p | p.1 ≠ 0}
  target := {p | p.1 ≠ 0 ∧ 0 < 1 + p.2.1 + min (Real.log ‖p.1‖) 0}
  map_source' p hp := by
    have hp' : p.1 ≠ 0 := hp
    have hn := norm_bend_fst σ hp'
    refine ⟨fun h => (Real.exp_pos _).ne' (hn ▸ norm_eq_zero.2 h), ?_⟩
    rw [hn, Real.log_exp]
    change 0 < 1 + max (‖p.1‖ - 1) (1 - σ * p.2.1) + _
    rw [add_assoc, max_add_min_sub]
    have h : 0 < ‖p.1‖ := norm_pos_iff.2 hp'
    linarith
  map_target' p hp := by
    have h : 0 < ‖p.1‖ := norm_pos_iff.2 hp.1
    exact smul_ne_zero (div_pos hp.2 h).ne' hp.1
  left_inv' p hp := by
    have hp' : p.1 ≠ 0 := hp
    have h : 0 < ‖p.1‖ := norm_pos_iff.2 hp'
    have hn := norm_bend_fst σ hp'
    have ha : 1 + (bend σ p).2.1 + min (Real.log ‖(bend σ p).1‖) 0 = ‖p.1‖ := by
      rw [hn, Real.log_exp, add_assoc]
      change 1 + (max (‖p.1‖ - 1) (1 - σ * p.2.1) + _) = _
      rw [max_add_min_sub]
      ring
    have hb : (bend σ p).2.1 + min (-Real.log ‖(bend σ p).1‖) 0 = 1 - σ * p.2.1 := by
      rw [hn, Real.log_exp, neg_sub]
      change max (‖p.1‖ - 1) (1 - σ * p.2.1) + _ = _
      rw [max_comm, max_add_min_sub]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (_ / ‖(bend σ p).1‖) • (bend σ p).1 = p.1
      rw [ha, hn]
      change (_ / _) • (_ • p.1) = p.1
      rw [smul_smul, div_mul_div_cancel₀ (Real.exp_pos _).ne', div_self h.ne', one_smul]
    · change σ * (1 - ((bend σ p).2.1 + _)) = p.2.1
      rw [hb, sub_sub_cancel, ← mul_assoc, hσ, one_mul]
  right_inv' p hp := by
    have h : 0 < ‖p.1‖ := norm_pos_iff.2 hp.1
    set w := Real.log ‖p.1‖ with hw
    have hr : ‖(unbend σ p).1‖ = 1 + p.2.1 + min w 0 := by
      rw [unbend, norm_smul, Real.norm_of_nonneg (div_nonneg hp.2.le h.le),
        div_mul_cancel₀ _ h.ne']
    have hs : 1 - σ * (unbend σ p).2.1 = p.2.1 + min (-w) 0 := by
      change 1 - σ * (σ * (1 - (p.2.1 + min (-w) 0))) = _
      rw [← mul_assoc, hσ, one_mul, sub_sub_cancel]
    have hmin : min w 0 - min (-w) 0 = w := by
      rcases le_total w 0 with hw0 | hw0
      · rw [min_eq_left hw0, min_eq_right (neg_nonneg.2 hw0), sub_zero]
      · rw [min_eq_right hw0, min_eq_left (neg_nonpos.2 hw0), zero_sub, neg_neg]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (Real.exp (‖(unbend σ p).1‖ - 1 - (1 - σ * (unbend σ p).2.1)) /
        ‖(unbend σ p).1‖) • (unbend σ p).1 = p.1
      rw [hr, hs, show 1 + p.2.1 + min w 0 - 1 - (p.2.1 + min (-w) 0) = w by linarith, hw,
        Real.exp_log h, ← hw]
      change (_ / _) • (_ • p.1) = p.1
      rw [smul_smul, div_mul_div_cancel₀ hp.2.ne', div_self h.ne', one_smul]
    · change max (‖(unbend σ p).1‖ - 1) (1 - σ * (unbend σ p).2.1) = p.2.1
      rw [hr, hs, show 1 + p.2.1 + min w 0 - 1 = p.2.1 + min w 0 by ring, max_add_add_left]
      rcases le_total w 0 with hw0 | hw0
      · rw [min_eq_left hw0, min_eq_right (neg_nonneg.2 hw0), max_eq_right hw0, add_zero]
      · rw [min_eq_right hw0, min_eq_left (neg_nonpos.2 hw0), max_eq_left (neg_nonpos.2 hw0),
          add_zero]
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := by
    have h1 : IsOpen {p : Coords | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
    have hc : ContinuousOn (fun p : Coords => 1 + p.2.1 + min (Real.log ‖p.1‖) 0)
        {p | p.1 ≠ 0} := by
      refine ContinuousOn.add (by fun_prop) ?_
      exact (ContinuousOn.log (by fun_prop) fun p hp => norm_ne_zero_iff.2 hp).inf continuousOn_const
    exact hc.isOpen_inter_preimage h1 isOpen_Ioi
  continuousOn_toFun := by
    refine ContinuousOn.prodMk (ContinuousOn.smul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun p hp => norm_ne_zero_iff.2 hp) (by fun_prop)) (by fun_prop)
  continuousOn_invFun := by
    have hl : ContinuousOn (fun p : Coords => Real.log ‖p.1‖)
        {p | p.1 ≠ 0 ∧ 0 < 1 + p.2.1 + min (Real.log ‖p.1‖) 0} :=
      ContinuousOn.log (by fun_prop) fun p hp => norm_ne_zero_iff.2 hp.1
    refine ContinuousOn.prodMk (ContinuousOn.smul (ContinuousOn.div ?_ (by fun_prop)
      fun p hp => norm_ne_zero_iff.2 hp.1) (by fun_prop)) (ContinuousOn.prodMk ?_ (by fun_prop))
    · exact (ContinuousOn.add (by fun_prop) (hl.inf continuousOn_const))
    · exact continuousOn_const.mul (continuousOn_const.sub
        (ContinuousOn.add (by fun_prop) ((hl.neg).inf continuousOn_const)))

/-- The linear chart of a tube into `ℝ⁴`: `(z, u, t) ↦ (z₀, z₁, u, t)`. -/
noncomputable def toEuclidean : Coords ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 ![p.1 0, p.1 1, p.2.1, p.2.2]
  invFun y := (WithLp.toLp 2 ![y 0, y 1], y 2, y 3)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i
      fin_cases i <;> rfl
    · rfl
    · rfl
  right_inv y := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).prodMk (by fun_prop)
    fin_cases i <;> simp <;> fun_prop

/-- The linear chart carries exactly the points `u = t = 0` into the model plane. -/
theorem toEuclidean_mem_coordPlane {p : Coords} :
    toEuclidean p ∈ coordPlane 4 2 ↔ p.2.1 = 0 ∧ p.2.2 = 0 := by
  rw [mem_coordPlane_four_two_iff]
  rfl

/-- The compressed annulus is a flat surface at each of its points: at interior points of the caps
because it is a plane there, elsewhere, corner circles included, by straightening the bend. -/
theorem exists_chart_modelCompressed {p : Coords} (hp : p ∈ modelCompressed) :
    ∃ Φ : OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4)),
      p ∈ Φ.source ∧ ∀ q ∈ Φ.source, (q ∈ modelCompressed ↔ Φ q ∈ coordPlane 4 2) := by
  obtain ⟨σ, hσ, hσp, hz⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * p.2.1 ∧
      (‖p.1‖ < 1 ∨ p.1 ≠ 0) := by
    have hz : ‖p.1‖ < 1 ∨ p.1 ≠ 0 := by
      rcases eq_or_ne p.1 0 with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr h
    rcases hp with ⟨hA, hB⟩ | ⟨-, hs | hs, -⟩
    · rcases lt_trichotomy 0 p.2.1 with h | h | h
      · exact ⟨1, Or.inl rfl, by simpa using h, hz⟩
      · exact absurd ⟨hA.1, by simp [← h], hA.2⟩ hB
      · exact ⟨-1, Or.inr rfl, by simpa using h, hz⟩
    · exact ⟨1, Or.inl rfl, by simp [hs], hz⟩
    · exact ⟨-1, Or.inr rfl, by simp [hs], hz⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcap : ∀ q : Coords, 0 < σ * q.2.1 →
      ((q.2.1 = 1 ∨ q.2.1 = -1) ↔ σ * q.2.1 = 1) := by
    intro q hq
    rcases hσ with rfl | rfl
    · constructor
      · rintro (h | h) <;> simp [h] at hq ⊢
        linarith
      · intro h; exact Or.inl (by simpa using h)
    · constructor
      · rintro (h | h) <;> simp [h] at hq ⊢
        linarith
      · intro h; exact Or.inr (by linarith)
  rcases hz with hz | hz
  · -- an interior point of a cap
    let T : Coords ≃ₜ Coords :=
      (Homeomorph.refl _).prodCongr ((Homeomorph.addRight (-σ)).prodCongr (Homeomorph.refl ℝ))
    have h1 : IsOpen {q : Coords | ‖q.1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {q : Coords | 0 < σ * q.2.1} := isOpen_lt continuous_const (by fun_prop)
    have hO : IsOpen {q : Coords | ‖q.1‖ < 1 ∧ 0 < σ * q.2.1} := h1.inter h2
    refine ⟨(T.trans toEuclidean).toOpenPartialHomeomorph.restrOpen _ hO,
      ⟨trivial, hz, hσp⟩, fun q hq => ?_⟩
    obtain ⟨-, hq1, hq2⟩ := hq
    change _ ↔ toEuclidean (q.1, q.2.1 + -σ, q.2.2) ∈ coordPlane 4 2
    rw [toEuclidean_mem_coordPlane]
    constructor
    · rintro (⟨hA, -⟩ | ⟨-, hs, ht⟩)
      · exact absurd hA.1 hq1.ne
      · have hs1 := (hcap q hq2).1 hs
        exact ⟨by linear_combination σ * hs1 - q.2.1 * hσ2, ht⟩
    · rintro ⟨hs, ht⟩
      refine Or.inr ⟨hq1.le, (hcap q hq2).2 ?_, ht⟩
      linear_combination σ * hs + hσ2
  · -- off the axis: straighten the bend
    have hO : IsOpen {q : Coords | 0 < σ * q.2.1} := isOpen_lt continuous_const (by fun_prop)
    refine ⟨((bendHomeomorph σ hσ2).restrOpen _ hO).trans toEuclidean.toOpenPartialHomeomorph,
      ⟨⟨hz, hσp⟩, trivial⟩, fun q hq => ?_⟩
    obtain ⟨⟨hq1, hq2⟩, -⟩ := hq
    change _ ↔ toEuclidean (bend σ q) ∈ coordPlane 4 2
    rw [toEuclidean_mem_coordPlane]
    constructor
    · rintro (⟨⟨hA1, hA2⟩, hB⟩ | ⟨hz', hs, ht⟩)
      · refine ⟨?_, hA2⟩
        change max (‖q.1‖ - 1) (1 - σ * q.2.1) = 0
        rw [hA1, sub_self, max_eq_left]
        by_contra hlt
        refine hB ⟨hA1, ?_, hA2⟩
        have hq2' : 0 < σ * q.2.1 := hq2
        rcases hσ with rfl | rfl <;> constructor <;> linarith
      · refine ⟨?_, ht⟩
        change max (‖q.1‖ - 1) (1 - σ * q.2.1) = 0
        rw [(hcap q hq2).1 hs, sub_self, max_eq_right (by linarith)]
    · rintro ⟨hu, ht⟩
      have hu' : max (‖q.1‖ - 1) (1 - σ * q.2.1) = 0 := hu
      rcases le_total (1 - σ * q.2.1) (‖q.1‖ - 1) with h | h
      · rw [max_eq_left h] at hu'
        refine Or.inl ⟨⟨by linarith, ht⟩, fun hB => ?_⟩
        obtain ⟨hlo, hhi⟩ := hB.2.1
        rcases hσ with rfl | rfl <;> linarith
      · rw [max_eq_right h] at hu'
        exact Or.inr ⟨by linarith, (hcap q hq2).2 (by linarith), ht⟩

/-! ### Compressing a surface -/

variable {M : Type*} [TopologicalSpace M]

/-- A tube for the surface `F`: an open parametrised copy of `ball 0 2 × ℝ × ℝ` in which `F` is
the annulus `S¹ × ℝ × 0`. -/
structure IsTube (e : OpenPartialHomeomorph Coords M) (F : Set M) : Prop where
  /-- The tube is parametrised by the whole model domain. -/
  source_eq : e.source = tubeDomain
  /-- The surface meets the tube exactly in the model annulus. -/
  mem_iff : ∀ p ∈ tubeDomain, (e p ∈ F ↔ p ∈ modelAnnulus)

/-- The surface `F` compressed along the tubes `e i`: their bands are deleted and their caps
inserted. -/
def compressed {ι : Type*} (e : ι → OpenPartialHomeomorph Coords M) (F : Set M) : Set M :=
  (F \ ⋃ i, e i '' modelBand) ∪ ⋃ i, e i '' modelCaps

/-- The union of the slabs of a family of tubes. -/
def slabs {ι : Type*} (e : ι → OpenPartialHomeomorph Coords M) : Set M :=
  ⋃ i, e i '' modelSlab

variable {ι : Type*} {e : ι → OpenPartialHomeomorph Coords M} {F : Set M}

/-- The image of a subset of the tube domain lies in the tube. -/
theorem IsTube.image_subset_target {f : OpenPartialHomeomorph Coords M} (hf : IsTube f F)
    {A : Set Coords} (hA : A ⊆ tubeDomain) : f '' A ⊆ f.target := by
  rintro _ ⟨p, hp, rfl⟩
  exact f.map_source (hf.source_eq.symm ▸ hA hp)

/-- Inside one of disjoint tubes the compressed surface is the compressed model annulus. -/
theorem mem_compressed_iff (he : ∀ i, IsTube (e i) F)
    (hd : Pairwise fun i j => Disjoint (e i).target (e j).target) {i : ι} {p : Coords}
    (hp : p ∈ tubeDomain) : e i p ∈ compressed e F ↔ p ∈ modelCompressed := by
  have key : ∀ A ⊆ tubeDomain, (e i p ∈ ⋃ j, e j '' A ↔ p ∈ A) := by
    intro A hA
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, h, rfl⟩⟩
    obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 h
    have hi : e i p ∈ (e i).target := (e i).map_source ((he i).source_eq.symm ▸ hp)
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne)
        ((he j).image_subset_target hA ⟨q, hq, hqp⟩) hi
    subst hji
    have := (e j).injOn ((he j).source_eq.symm ▸ hA hq) ((he j).source_eq.symm ▸ hp) hqp
    exact this ▸ hq
  simp only [compressed, modelCompressed, mem_union, mem_sdiff]
  rw [key _ (modelBand_subset_modelSlab.trans modelSlab_subset_tubeDomain),
    key _ (modelCaps_subset_modelSlab.trans modelSlab_subset_tubeDomain), (he i).mem_iff p hp]

/-- Off the slabs the compressed surface agrees with the surface. -/
theorem mem_compressed_iff_of_notMem_slabs {x : M} (hx : x ∉ slabs e) :
    x ∈ compressed e F ↔ x ∈ F := by
  have h : ∀ {A : Set Coords}, A ⊆ modelSlab → x ∉ ⋃ i, e i '' A := fun hA h =>
    hx (iUnion_mono (fun i => image_mono hA) h)
  simp only [compressed, mem_union, mem_sdiff]
  exact ⟨fun h' => h'.elim (fun h1 => h1.1) fun h1 => absurd h1 (h modelCaps_subset_modelSlab),
    fun h' => Or.inl ⟨h', h modelBand_subset_modelSlab⟩⟩

/-- The image of a compact subset of the tube domain in the tube is compact. -/
theorem IsTube.isCompact_image {f : OpenPartialHomeomorph Coords M} (hf : IsTube f F)
    {A : Set Coords} (hA : IsCompact A) (hAs : A ⊆ tubeDomain) : IsCompact (f '' A) :=
  hA.image_of_continuousOn (f.continuousOn.mono (hf.source_eq.symm ▸ hAs))

/-- The union of the slabs of finitely many tubes is closed. -/
theorem isClosed_slabs [T2Space M] [Finite ι] (he : ∀ i, IsTube (e i) F) : IsClosed (slabs e) :=
  isClosed_iUnion_of_finite fun i =>
    ((he i).isCompact_image isCompact_modelSlab modelSlab_subset_tubeDomain).isClosed

/-- A compressed closed surface is closed. -/
theorem isClosed_compressed [T2Space M] [Finite ι] (he : ∀ i, IsTube (e i) F) (hF : IsClosed F) :
    IsClosed (compressed e F) := by
  let O : Set M := ⋃ i, e i '' (tubeDomain ∩ {p | p.2.1 ∈ Ioo (-1) 1})
  have hO : IsOpen O := isOpen_iUnion fun i =>
    (e i).isOpen_image_of_subset_source
      (isOpen_tubeDomain.inter (isOpen_Ioo.preimage (by fun_prop)))
      ((he i).source_eq.symm ▸ inter_subset_left)
  have hband : F \ ⋃ i, e i '' modelBand = F \ O := by
    ext x
    refine and_congr_right fun hxF => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, p, ⟨modelSlab_subset_tubeDomain (modelBand_subset_modelSlab hp),
        hp.2.1⟩, rfl⟩
    · obtain ⟨i, p, ⟨hp, hps⟩, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, p, modelBand_eq ▸ ⟨((he i).mem_iff p hp).1 hxF, hps⟩, rfl⟩
  rw [compressed, hband]
  exact (hF.sdiff hO).union (isClosed_iUnion_of_finite fun i =>
    ((he i).isCompact_image isCompact_modelCaps
      (modelCaps_subset_modelSlab.trans modelSlab_subset_tubeDomain)).isClosed)

/-- **Compression keeps local flatness.**  A proper surface compressed along finitely many
disjoint tubes is a proper surface. -/
theorem isProperSubmanifold_compressed [T2Space M] [Finite ι] (he : ∀ i, IsTube (e i) F)
    (hd : Pairwise fun i j => Disjoint (e i).target (e j).target)
    (hF : IsProperSubmanifold 4 2 F) : IsProperSubmanifold 4 2 (compressed e F) := by
  refine ⟨hF.1, isClosed_compressed he hF.2.1, fun x hx => ?_⟩
  by_cases hxs : x ∈ slabs e
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hxs
    have hpT := modelSlab_subset_tubeDomain hp
    obtain ⟨Φ, hΦp, hΦ⟩ := exists_chart_modelCompressed ((mem_compressed_iff he hd hpT).1 hx)
    have hps : p ∈ (e i).source := (he i).source_eq.symm ▸ hpT
    refine Or.inl ⟨(e i).symm.trans Φ, ⟨(e i).map_source hps, ?_⟩,
      image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
    · change (e i).symm (e i p) ∈ Φ.source
      rwa [(e i).left_inv hps]
    · obtain ⟨hy1, hy2⟩ := hy
      have hyT : (e i).symm y ∈ tubeDomain := (he i).source_eq ▸ (e i).map_target hy1
      have h := (mem_compressed_iff he hd (i := i) hyT).trans (hΦ _ hy2)
      rwa [(e i).right_inv hy1] at h
  · have hO : IsOpen (slabs e)ᶜ := (isClosed_slabs he).isOpen_compl
    have hxF := (mem_compressed_iff_of_notMem_slabs hxs).1 hx
    rcases hF.2.2 x hxF with h | h
    · obtain ⟨Φ, hΦs, hΦ⟩ := h
      refine Or.inl ⟨Φ.restrOpen _ hO, ⟨hΦs, hxs⟩,
        image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
      have hy' : y ∈ Φ.source ∧ y ∈ (slabs e)ᶜ := hy
      rw [mem_compressed_iff_of_notMem_slabs hy'.2]
      exact mem_iff_of_image_source_inter_eq Φ hΦ hy'.1
    · obtain ⟨hk, Φ, hΦs, hΦ0, hΦ⟩ := h
      refine Or.inr ⟨hk, Φ.restrOpen _ hO, ⟨hΦs, hxs⟩, hΦ0,
        image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
      have hy' : y ∈ Φ.source ∧ y ∈ (slabs e)ᶜ := hy
      rw [mem_compressed_iff_of_notMem_slabs hy'.2]
      exact mem_iff_of_image_source_inter_eq Φ hΦ hy'.1

end TopManifold.Compression
