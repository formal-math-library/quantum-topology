/-
Lemmas only: the conditions that small turns of an extended sheet keep.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.SectorCells
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Transversal
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.TurnedPath

/-!
# Small turns of an extended sheet

An extended sheet that is straight where faces of both signs meet keeps at all small turns the
regularity in the open region, the transversality to the faces and the straightness.  So on every
small rounding the values near one are turnable.

## Main results

* `FloerLinks.Lattice.eventually_regular_turned`
* `FloerLinks.Lattice.eventually_face_turned`, `FloerLinks.Lattice.eventually_straight_turned`
* `FloerLinks.Lattice.exists_hasTurnableValue`
-/

noncomputable section

open Set Function Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {φ : SphereThree → ℂ} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ}
  {G : Space → ℂ} {v : Vertex} {o a b : Octant} {p q : Plane} {y₀ : Space}

/-- A map that is not one at a point takes no turned value near it at small turns. -/
theorem eventually_ne_exp (hG : Continuous G) (h : G y₀ ≠ 1) :
    ∀ᶠ i : ℝ × Space in 𝓝 (0, y₀), G i.2 ≠ Complex.exp ((i.1 : ℂ) * Complex.I) := by
  refine IsOpen.mem_nhds (isOpen_ne_fun (hG.comp continuous_snd) (by fun_prop)) ?_
  simpa using h

/-- A derivative with an imaginary part keeps one near the point at small turns. -/
theorem eventually_im_turned_ne_zero (hG : ContDiff ℝ ∞ G) {w : Space}
    (h : (fderiv ℝ G y₀ w).im ≠ 0) : ∀ᶠ i : ℝ × Space in 𝓝 (0, y₀),
      (Complex.exp (-(i.1 : ℂ) * Complex.I) * fderiv ℝ G i.2 w).im ≠ 0 := by
  have hd : Continuous fun z => fderiv ℝ G z w :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  refine IsOpen.mem_nhds (isOpen_ne_fun (Complex.continuous_im.comp
    ((Continuous.mul (by fun_prop) (hd.comp continuous_snd)))) continuous_const) ?_
  simpa using h

/-- The points within a step of a vertex are compact. -/
theorem isCompact_nearVertex (hN : 0 < N) (v : Vertex) :
    IsCompact {y : Space | ∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 1} := by
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  refine (congrArg IsCompact (Set.ext fun y => ?_)).mp (T.toHomeomorph.isCompact_preimage.2
    (isCompact_closedBall ((v.x : ℝ), (v.y : ℝ), (v.z : ℝ)) 1))
  simp only [mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph, hT, Metric.mem_closedBall,
    Prod.dist_eq, Real.dist_eq, max_le_iff, Set.mem_ofPred_eq]
  exact ⟨fun h q => by cases q <;> [exact h.2.2; exact h.2.1; exact h.1],
    fun h => ⟨h .yz, h .xz, h .xy⟩⟩

/-- A closed octant is within a step of the vertex. -/
theorem abs_sub_le_one_of_mem_octantBox {y : Space} (hy : y ∈ octantBox N v a) (q : Plane) :
    |y (axisIndex q) * N - normalCoord q v| ≤ 1 := by
  have h := hy q
  split_ifs at h <;> rw [abs_le] <;> constructor <;> linarith [h.1, h.2]

/-- The closed faces are compact. -/
theorem isCompact_faceBox (hN : 0 < N) : IsCompact (faceBox N v a p) :=
  (isCompact_nearVertex hN v).of_isClosed_subset
    (isClosed_octantBox.inter (isClosed_eq (by fun_prop) continuous_const))
    fun _ hy => abs_sub_le_one_of_mem_octantBox hy.1

/-- Finitely many squares are exposed at finitely many vertices. -/
theorem finite_exposedVertices {sheets : Set Square} (hfin : sheets.Finite) :
    {v | ∃ a p, IsExposed sheets v a p}.Finite := by
  refine ((finite_iUnion fun a : Octant => planes.finite_toSet.biUnion fun p _ =>
    hfin.preimage (f := fun v => octantFace v a p) fun x _ y _ e => ?_)).subset
    fun v ⟨a, p, he⟩ => mem_iUnion.2 ⟨a, mem_biUnion (mem_planes p) he⟩
  obtain ⟨_, _, _⟩ := a
  cases p <;> simp [octantFace, Square.ext_iff, Vertex.ext_iff] at e ⊢ <;> omega

/-- **Small turns keep the values regular.** -/
theorem eventually_regular_turned (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsExtendedSheet N κ L c₀ P φ e g) : ∀ᶠ t : ℝ in 𝓝 0,
      ∀ y ∈ openRegion N L.sheets c₀, g y = Complex.exp ((t : ℂ) * Complex.I) →
        fderiv ℝ (turnedIm t g) y ≠ 0 := by
  set U := openRegion N L.sheets c₀
  obtain ⟨r, γ, hγ, hb⟩ := h.bounded
  have hball : ∀ y₀ ∈ Metric.closedBall (0 : Space) r, ∀ᶠ i : ℝ × Space in 𝓝 (0, y₀),
      i.2 ∈ U → g i.2 = Complex.exp ((i.1 : ℂ) * Complex.I) →
        fderiv ℝ (turnedIm i.1 g) i.2 ≠ 0 := by
    intro y₀ _
    set v := vertexNear N y₀
    have hv : IsNear v (latticeCoords N y₀) := isNear_nearestVertex _
    have key : ∀ a, ∀ᶠ i : ℝ × Space in 𝓝 (0, y₀), i.2 ∈ U → i.2 ∈ octantBox N v a →
        IsNear v (latticeCoords N i.2) → g i.2 = Complex.exp ((i.1 : ℂ) * Complex.I) →
        fderiv ℝ (turnedIm i.1 g) i.2 ≠ 0 := by
      intro a
      by_cases ha : y₀ ∈ octantBox N v a
      swap
      · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), y₀)).eventually
          (isClosed_octantBox.isOpen_compl.mem_nhds ha)] with i hi _ hia using absurd hia hi
      by_cases hra : SameRegion L.sheets c₀ (octantCube v a)
      swap
      · exact Eventually.of_forall fun i hU hia => absurd (hU v a hia).1 hra
      obtain ⟨G, hG, hGe, -, hGf, -⟩ := h.sector v a hra
      have hread : ∀ y ∈ U, y ∈ octantBox N v a → IsNear v (latticeCoords N y) → G =ᶠ[𝓝 y] g :=
        fun y hy hya hyv => eventuallyEq_of_eqOn_sectorBox hac hy hyv hya .refl hGe
      by_cases hG1 : G y₀ = 1
      swap
      · filter_upwards [eventually_ne_exp hG.continuous hG1] with i hi hU hia hiv hgi
        exact absurd ((hread _ hU hia hiv).self_of_nhds.trans hgi) hi
      obtain ⟨w, hw⟩ : ∃ w, (fderiv ℝ G y₀ w).im ≠ 0 := by
        by_cases hU : y₀ ∈ U
        · have he := hread y₀ hU ha hv
          obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 (h.regular y₀ hU (he.self_of_nhds ▸ hG1))
          refine ⟨w, ?_⟩
          have e₁ : (fun z => (G z).im) =ᶠ[𝓝 y₀] fun z => (g z).im := he.mono fun z hz =>
            congrArg Complex.im hz
          rw [← e₁.fderiv_eq] at hw
          rwa [← fderiv_im_eq_im_fderiv (hG.differentiable (by simp) y₀)]
        · obtain ⟨b, p, hs, hp, hy⟩ := exists_exposed_faceBox hac hra hv ha hU
          obtain ⟨w, -, hw⟩ := hGf b p hs hp y₀ hy hG1
          exact ⟨w, by rwa [← fderiv_im_eq_im_fderiv (hG.differentiable (by simp) y₀)]⟩
      filter_upwards [eventually_im_turned_ne_zero hG hw] with i hi hU hia hiv _ h0
      have he := hread _ hU hia hiv
      refine hi ?_
      rw [he.fderiv_eq, ← fderiv_turnedIm ((h.contDiffOn.contDiffAt
        ((isOpen_openRegion hac).mem_nhds hU)).differentiableAt (by simp)), h0]
      rfl
    filter_upwards [eventually_all.2 key, (continuous_snd.tendsto ((0 : ℝ), y₀)).eventually
      (eventually_isNear_latticeCoords hv)] with i hi hiv hU hgi
    obtain ⟨a, ha⟩ := exists_octantCube_mem hiv
    exact hi a hU (mem_octantBox_iff.2 ha) hiv hgi
  filter_upwards [(isCompact_closedBall (0 : Space) r).eventually_forall_of_forall_eventually
    (P := fun (t : ℝ) y => y ∈ U → g y = Complex.exp ((t : ℂ) * Complex.I) →
      fderiv ℝ (turnedIm t g) y ≠ 0) hball, Metric.ball_mem_nhds (0 : ℝ) hγ]
    with t ht htγ y hy hgy
  refine ht y ?_ hy hgy
  rw [mem_closedBall_zero_iff]
  by_contra! hr
  have := hb y hy hr
  rw [hgy] at this
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at htγ
  linarith [norm_exp_mul_I_sub_one_le t]

/-- **Small turns keep the transversality to a face.** -/
theorem eventually_face_turned (hN : 0 < N) (hG : ContDiff ℝ ∞ G)
    (hf : ∀ y ∈ faceBox N v a p, G y = 1 →
      ∃ w : Space, w (axisIndex p) = 0 ∧ fderiv ℝ (fun z => (G z).im) y w ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ faceBox N v a p, G y = Complex.exp ((t : ℂ) * Complex.I) →
      ∃ w : Space, w (axisIndex p) = 0 ∧
        (Complex.exp (-(t : ℂ) * Complex.I) * fderiv ℝ G y w).im ≠ 0 := by
  refine (isCompact_faceBox hN).eventually_forall_of_forall_eventually fun y hy => ?_
  by_cases h1 : G y = 1
  · obtain ⟨w, hw, hw'⟩ := hf y hy h1
    rw [fderiv_im_eq_im_fderiv (hG.differentiable (by simp) y)] at hw'
    filter_upwards [eventually_im_turned_ne_zero hG hw'] with i hi _ using ⟨w, hw, hi⟩
  · filter_upwards [eventually_ne_exp hG.continuous h1] with i hi hgi using absurd hgi hi

/-- The projection onto the line along an axis through a point. -/
theorem hasFDerivAt_lineProjection (y₀ z : Space) (r : Plane) :
    HasFDerivAt (fun z : Space => y₀ + (z (axisIndex r) - y₀ (axisIndex r)) •
        EuclideanSpace.single (axisIndex r) (1 : ℝ))
      ((EuclideanSpace.proj (axisIndex r) : Space →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (axisIndex r) (1 : ℝ))) z :=
  ((((EuclideanSpace.proj (axisIndex r) : Space →L[ℝ] ℝ).hasFDerivAt).sub_const
    (y₀ (axisIndex r))).smul_const (EuclideanSpace.single (axisIndex r) (1 : ℝ))).const_add y₀

/-- **Small turns keep a sheet straight where both signs meet.** -/
theorem eventually_straight_turned (hN : 0 < N) (hG : Continuous G)
    (hr : SameRegion L.sheets c₀ (octantCube v o))
    (hGe : EqOn G g (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀))
    (hst : IsStraightAtMixed N L c₀ g)
    (hsa : SameSector L.sheets v o a) (hea : IsExposed L.sheets v a p)
    (hna : IsNegFace L.sheets L.neg v a p) (hsb : SameSector L.sheets v o b)
    (heb : IsExposed L.sheets v b q) (hnb : ¬IsNegFace L.sheets L.neg v b q) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ faceBox N v a p ∩ faceBox N v b q,
      G y = Complex.exp ((t : ℂ) * Complex.I) →
      ∃ r, (∀ n : ℤ, y (axisIndex r) * N ≠ n) ∧ ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets v o →
        (y + (z (axisIndex r) - y (axisIndex r)) • EuclideanSpace.single (axisIndex r) (1 : ℝ))
            ∈ sectorBox N L.sheets v o ∧
          G z = G (y + (z (axisIndex r) - y (axisIndex r)) •
            EuclideanSpace.single (axisIndex r) (1 : ℝ)) := by
  refine ((((isCompact_faceBox hN).inter_right
    (isCompact_faceBox hN).isClosed)).eventually_forall_of_forall_eventually
    (P := fun (t : ℝ) y => y ∈ faceBox N v a p ∩ faceBox N v b q →
      G y = Complex.exp ((t : ℂ) * Complex.I) →
      ∃ r, (∀ n : ℤ, y (axisIndex r) * N ≠ n) ∧ ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets v o →
        (y + (z (axisIndex r) - y (axisIndex r)) • EuclideanSpace.single (axisIndex r) (1 : ℝ))
            ∈ sectorBox N L.sheets v o ∧
          G z = G (y + (z (axisIndex r) - y (axisIndex r)) •
            EuclideanSpace.single (axisIndex r) (1 : ℝ))) fun y₀ hy₀ => ?_).mono
    fun t ht y hy => ht y hy hy
  by_cases h1 : G y₀ = 1
  swap
  · filter_upwards [eventually_ne_exp hG h1] with i hi _ hgi using absurd hgi hi
  obtain ⟨r, hr₀, hev⟩ := hst v o G hr hG hGe a p b q hsa hea hna hsb heb hnb y₀ hy₀ h1
  have hop : IsOpen {y : Space | ∀ n : ℤ, y (axisIndex r) * N ≠ n} := by
    have e : {y : Space | ∀ n : ℤ, y (axisIndex r) * N ≠ n} =
        (fun y : Space => y (axisIndex r) * N) ⁻¹' (range ((↑) : ℤ → ℝ))ᶜ := by
      ext y
      simp [eq_comm]
    rw [e]
    exact Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.preimage (by fun_prop)
  have hstrict : ∀ᶠ y in 𝓝 y₀, y ∈ octantBox N v a → ∀ᶠ z in 𝓝 y,
      y + (z (axisIndex r) - y (axisIndex r)) • EuclideanSpace.single (axisIndex r) (1 : ℝ)
        ∈ octantBox N v a := by
    filter_upwards [hop.mem_nhds hr₀] with y hy hya
    have hI : ∀ᶠ z : Space in 𝓝 y, z (axisIndex r) * N - normalCoord r v ∈
        if a.side r then Icc (0 : ℝ) 1 else Icc (-1) 0 := by
      refine ((show Continuous fun z : Space => z (axisIndex r) * N - normalCoord r v by
        fun_prop).tendsto y).eventually ?_
      have hb := hya r
      have h₀ := hy (normalCoord r v)
      have h₁ := hy (normalCoord r v + 1)
      have h₂ := hy (normalCoord r v - 1)
      push_cast at h₁ h₂
      cases hs : a.side r <;> simp only [hs, if_true, Bool.false_eq_true, if_false] at hb ⊢
      · exact Icc_mem_nhds (lt_of_le_of_ne hb.1 fun he => h₂ (by linarith))
          (lt_of_le_of_ne hb.2 fun he => h₀ (by linarith))
      · exact Icc_mem_nhds (lt_of_le_of_ne hb.1 fun he => h₀ (by linarith))
          (lt_of_le_of_ne hb.2 fun he => h₁ (by linarith))
    filter_upwards [hI] with z hz
    intro s
    dsimp only
    rw [add_smul_single_apply]
    rcases eq_or_ne s r with rfl | hs
    · rw [if_pos rfl, add_sub_cancel]
      split_ifs with hs <;> simpa [hs] using hz
    · rw [if_neg hs, add_zero]
      exact hya s
  filter_upwards [(continuous_snd.tendsto ((0 : ℝ), y₀)).eventually
    ((Filter.Eventually.and (p := fun y : Space => ∀ n : ℤ, y (axisIndex r) * N ≠ n)
      (hop.mem_nhds hr₀)) (hstrict.and hev.eventually_nhds))] with i hi hy hgi
  obtain ⟨hn, hs, he⟩ := hi
  refine ⟨r, hn, ?_⟩
  set π : Space → Space := fun z =>
    i.2 + (z (axisIndex r) - i.2 (axisIndex r)) • EuclideanSpace.single (axisIndex r) (1 : ℝ)
  have hπ : Tendsto π (𝓝 i.2) (𝓝 i.2) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [π])
  filter_upwards [he, hπ.eventually he, hs hy.1.1] with z h₁ h₂ h₃ hz
  have hm : π z ∈ sectorBox N L.sheets v o := mem_iUnion₂.2 ⟨a, hsa, h₃⟩
  refine ⟨hm, (h₁ hz).trans ?_⟩
  rw [h₂ hm, add_smul_single_apply, if_pos rfl, add_sub_cancel]

/-- A positive weight keeps a point from the other side. -/
theorem lt_of_octantWeight_pos (hκ : 0 < κ) {y : Space}
    (h : 0 < octantWeight v a (magnified N κ v y)) (q : Plane) :
    -(κ / 4) < sideSgn (a.side q) * (y (axisIndex q) * N - normalCoord q v) := by
  by_contra! hle
  exact h.ne' ((octantWeight_magnify_eq_zero_iff hκ (p := latticeCoords N y)).2
    ⟨q, by rwa [pointCoord_latticeCoords]⟩)

/-- Off a closed face, at small overlaps not both octants of the face have weights. -/
theorem eventually_not_both_weights (hy : ∀ q, |y₀ (axisIndex q) * N - normalCoord q v| ≤ 1)
    (hn : y₀ ∉ faceBox N v a p) : ∀ᶠ i : (ℝ × ℝ) × Space in 𝓝 ((0, 0), y₀),
      0 < i.1.1 → ¬(0 < octantWeight v a (magnified N i.1.1 v i.2) ∧
        0 < octantWeight v (a.flip p) (magnified N i.1.1 v i.2)) := by
  obtain ⟨a', ha', q, hq⟩ : ∃ a', (a' = a ∨ a' = a.flip p) ∧
      ∃ q, sideSgn (a'.side q) * (y₀ (axisIndex q) * N - normalCoord q v) < 0 := by
    by_contra! hall
    refine hn ⟨fun q => ?_, ?_⟩
    · have h₁ := hall a (.inl rfl) q
      obtain ⟨h₂, h₃⟩ := abs_le.1 (hy q)
      cases hs : a.side q <;>
        simp only [sideSgn, hs, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul]
          at h₁ ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    · have h₁ := hall a (.inl rfl) p
      have h₂ := hall _ (.inr rfl) p
      rw [Octant.side_flip_self] at h₂
      cases hs : a.side p <;>
        simp only [sideSgn, hs, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true,
          if_false, one_mul, neg_one_mul] at h₁ h₂ <;>
        linarith
  filter_upwards [(ContinuousAt.eventually_lt (f := fun i : (ℝ × ℝ) × Space =>
    sideSgn (a'.side q) * (i.2 (axisIndex q) * N - normalCoord q v))
    (g := fun i => -(i.1.1 / 4)) (by fun_prop) (by fun_prop) (by simpa using hq))]
    with i hi hκ hw
  rcases ha' with rfl | rfl
  exacts [(lt_of_octantWeight_pos hκ hw.1 q).not_gt hi,
    (lt_of_octantWeight_pos hκ hw.2 q).not_gt hi]

/-- **Next to both signs small turns at small overlaps see the map straight.** -/
theorem eventually_straight_of_weights (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsExtendedSheet N κ L c₀ P φ e g) (hst : IsStraightAtMixed N L c₀ g)
    (hea : IsExposed L.sheets v a p) (hna : IsNegFace L.sheets L.neg v a p)
    (hab : SameSector L.sheets v a b) (heb : IsExposed L.sheets v b q)
    (hnb : ¬IsNegFace L.sheets L.neg v b q) :
    ∀ᶠ i : ℝ × ℝ in 𝓝 (0, 0), 0 < i.1 → ∀ y ∈ openRegion N L.sheets c₀,
      vertexNear N y = v → SameSector L.sheets v (octantOf N y) a →
      0 < octantWeight v a (magnified N i.1 v y) →
      0 < octantWeight v (a.flip p) (magnified N i.1 v y) →
      0 < octantWeight v b (magnified N i.1 v y) →
      0 < octantWeight v (b.flip q) (magnified N i.1 v y) →
      g y = Complex.exp ((i.2 : ℂ) * Complex.I) → ∃ r, ¬IsInOverlap N i.1 y r ∧
        fderiv ℝ (turnedIm i.2 g) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
        ∀ w : Space, w (axisIndex r) = 0 → fderiv ℝ g y w = 0 := by
  set U := openRegion N L.sheets c₀
  by_cases hr : SameRegion L.sheets c₀ (octantCube v a)
  swap
  · refine Eventually.of_forall fun i _ y hy hv hs => absurd ?_ hr
    exact (hy v (octantOf N y) (hv ▸ mem_octantBox_iff.2 (mem_closedCube_cubeOf N y))).1.trans
      hs.sameRegion
  obtain ⟨G, hG, hGe, -, hGf, -⟩ := h.sector v a hr
  refine ((isCompact_nearVertex hN v).eventually_forall_of_forall_eventually
    (P := fun (i : ℝ × ℝ) y => 0 < i.1 → y ∈ U → vertexNear N y = v →
      SameSector L.sheets v (octantOf N y) a →
      0 < octantWeight v a (magnified N i.1 v y) →
      0 < octantWeight v (a.flip p) (magnified N i.1 v y) →
      0 < octantWeight v b (magnified N i.1 v y) →
      0 < octantWeight v (b.flip q) (magnified N i.1 v y) →
      g y = Complex.exp ((i.2 : ℂ) * Complex.I) → ∃ r, ¬IsInOverlap N i.1 y r ∧
        fderiv ℝ (turnedIm i.2 g) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
        ∀ w : Space, w (axisIndex r) = 0 → fderiv ℝ g y w = 0) fun y₀ hy₀ => ?_).mono
    fun i hi hκ y hy hv => hi y (fun q => ?_) hκ hy hv
  swap
  · subst hv
    exact abs_sub_le_one_of_mem_octantBox (mem_octantBox_iff.2 (mem_closedCube_cubeOf N y)) q
  by_cases hfa : y₀ ∈ faceBox N v a p
  swap
  · filter_upwards [eventually_not_both_weights hy₀ hfa] with i hi hκ _ _ _ h₁ h₂
    exact absurd ⟨h₁, h₂⟩ (hi hκ)
  by_cases hfb : y₀ ∈ faceBox N v b q
  swap
  · filter_upwards [eventually_not_both_weights hy₀ hfb] with i hi hκ _ _ _ _ _ h₁ h₂
    exact absurd ⟨h₁, h₂⟩ (hi hκ)
  have hread : ∀ y ∈ U, vertexNear N y = v → SameSector L.sheets v (octantOf N y) a →
      G =ᶠ[𝓝 y] g ∧ ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets v a := fun y hy hv hs => by
    subst hv
    have hn := isNear_nearestVertex (latticeCoords N y)
    have hm := mem_octantBox_iff.2 (mem_closedCube_cubeOf N y)
    exact ⟨eventuallyEq_of_eqOn_sectorBox hac hy hn hm hs.symm hGe,
      (eventually_mem_sectorBox hac hy hn hm hs.symm).mono fun z hz => hz.1⟩
  have hproj : Tendsto (fun i : (ℝ × ℝ) × Space => (i.1.2, i.2)) (𝓝 ((0, 0), y₀))
      (𝓝 ((0 : ℝ), y₀)) := Continuous.tendsto' (by fun_prop) _ _ rfl
  by_cases h1 : G y₀ = 1
  swap
  · filter_upwards [hproj.eventually (eventually_ne_exp hG.continuous h1)]
      with i hi _ hy hv hs _ _ _ _ hgi
    exact absurd ((hread _ hy hv hs).1.self_of_nhds.trans hgi) hi
  obtain ⟨r, hn, hev⟩ :=
    hst v a G hr hG.continuous hGe a p b q .refl hea hna hab heb hnb y₀ ⟨hfa, hfb⟩ h1
  set er : Space := EuclideanSpace.single (axisIndex r) 1
  set π : Space → Space := fun z => y₀ + (z (axisIndex r) - y₀ (axisIndex r)) • er
  have hπ : ∀ z w, fderiv ℝ (G ∘ π) z w = w (axisIndex r) • fderiv ℝ G (π z) er := fun z w => by
    rw [((hG.differentiable (by simp) (π z)).hasFDerivAt.comp z
      (hasFDerivAt_lineProjection y₀ z r)).fderiv]
    simp [er]
  -- at the point the axis alone moves the map
  have hw : (fderiv ℝ G y₀ er).im ≠ 0 := by
    obtain ⟨w, -, hw⟩ := hGf a p .refl hea y₀ hfa h1
    have hd : fderiv ℝ G y₀ = fderiv ℝ (G ∘ π) y₀ :=
      fderiv_eq_of_eventually_eq_octantBox hN hfa.1 hG (hG.comp (contDiff_const.add
        (((EuclideanSpace.proj (axisIndex r) : Space →L[ℝ] ℝ).contDiff.sub
          (contDiff_const (c := y₀ (axisIndex r)))).smul (contDiff_const (c := er)))))
        (hev.mono fun z hz hza => hz (mem_iUnion₂.2 ⟨a, Relation.ReflTransGen.refl, hza⟩))
    rw [fderiv_im_eq_im_fderiv (hG.differentiable (by simp) y₀), hd, hπ,
      show π y₀ = y₀ by simp [π]] at hw
    exact fun h0 => hw (by simp [h0])
  have hout : ∀ᶠ i : (ℝ × ℝ) × Space in 𝓝 ((0, 0), y₀),
      i.1.1 / 4 ≤ |i.2 (axisIndex r) * N - normalCoord r v| := by
    filter_upwards [ContinuousAt.eventually_lt (f := fun i : (ℝ × ℝ) × Space => i.1.1 / 4)
      (g := fun i => |i.2 (axisIndex r) * N - normalCoord r v|) (by fun_prop) (by fun_prop)
      (by simpa [sub_eq_zero] using hn (normalCoord r v))] with i hi using hi.le
  filter_upwards [hproj.eventually (eventually_im_turned_ne_zero hG hw), hout,
    (continuous_snd.tendsto (((0, 0) : ℝ × ℝ), y₀)).eventually hev.eventually_nhds]
    with i hi hio hie hκ hy hv hs _ _ _ _ hgi
  obtain ⟨hGg, hbox⟩ := hread _ hy hv hs
  refine ⟨r, ?_, ?_, fun w hw => ?_⟩
  · rw [IsInOverlap, hv, show magnified N i.1.1 v i.2 = magnify i.1.1 v (latticeCoords N i.2)
      from rfl, pointCoord_magnify, pointCoord_latticeCoords, abs_div, abs_of_pos hκ, not_lt,
      le_div_iff₀ hκ]
    linarith
  · rwa [fderiv_turnedIm ((h.contDiffOn.contDiffAt
      ((isOpen_openRegion hac).mem_nhds hy)).differentiableAt (by simp)), ← hGg.fderiv_eq]
  · have heq : g =ᶠ[𝓝 i.2] G ∘ π := by
      filter_upwards [hGg, hbox, hie] with z h₁ h₂ h₃
      rw [← h₁]
      exact h₃ h₂
    rw [heq.fderiv_eq, hπ, hw, zero_smul]

/-- **On small roundings an extended sheet is invariant along the field.** -/
theorem eventually_invariant (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsExtendedSheet N κ L c₀ P φ e g) : ∀ᶠ κ' : ℝ in 𝓝 0, 0 < κ' →
      ∀ y ∈ openRegion N L.sheets c₀, spaceValue N κ' L.sheets y = 15 / 16 →
        fderiv ℝ g y (collarSpaceField N L.sheets y) = 0 := by
  set U := openRegion N L.sheets c₀
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  obtain ⟨ρ, -, hρ⟩ := exists_radius L.squares.finite_toSet
  refine ((T.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall (0 : ℝ × ℝ × ℝ) ρ))
    |>.eventually_forall_of_forall_eventually (P := fun (κ' : ℝ) y => 0 < κ' → y ∈ U →
      spaceValue N κ' L.sheets y = 15 / 16 → fderiv ℝ g y (collarSpaceField N L.sheets y) = 0)
      fun y₀ _ => ?_).mono fun κ' hκ' h0 y hy hv => hκ' y ?_ h0 hy hv
  swap
  · refine mem_closedBall_zero_iff.2 (le_of_not_gt fun hlt => ?_)
    have := (far_from_sheets (κ := κ') (hρ (T y) hlt)).2
    rw [hT] at this
    replace this : spaceValue N κ' L.sheets y = 1 := this
    norm_num [hv] at this
  by_cases hU : y₀ ∈ U
  · -- in the open region the value is one at small overlaps
    rw [show y₀ ∈ U ↔ T y₀ ∈ openCells L.sheets {c | SameRegion L.sheets c₀ c} by
      simp [U, openRegion_eq hac, hT]] at hU
    obtain ⟨η, hη, hev⟩ := eventually_cellValue_eq_one hac hU
    filter_upwards [(continuous_fst.tendsto ((0 : ℝ), y₀)).eventually (eventually_le_nhds hη),
      (continuous_snd.tendsto ((0 : ℝ), y₀)).eventually ((T.continuous.tendsto y₀).eventually hev)]
      with i hi hi' hκ _ hv
    have := hi' i.1 hκ hi
    rw [hT, show cellValue _ i.1 (latticeCoords N i.2) = spaceValue N i.1 L.sheets i.2 from rfl,
      hv] at this
    norm_num at this
  set v := vertexNear N y₀
  have hv : IsNear v (latticeCoords N y₀) := isNear_nearestVertex _
  have key : ∀ a, ∀ᶠ i : ℝ × Space in 𝓝 (0, y₀), i.2 ∈ U → i.2 ∈ octantBox N v a →
      IsNear v (latticeCoords N i.2) →
        fderiv ℝ g i.2 (collarSpaceField N L.sheets i.2) = 0 := by
    intro a
    by_cases ha : y₀ ∈ octantBox N v a
    swap
    · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), y₀)).eventually
        (isClosed_octantBox.isOpen_compl.mem_nhds ha)] with i hi _ hia using absurd hia hi
    by_cases hra : SameRegion L.sheets c₀ (octantCube v a)
    swap
    · exact Eventually.of_forall fun i hi hia => absurd (hi v a hia).1 hra
    obtain ⟨G, -, hGe, -, -, hGi⟩ := h.sector v a hra
    have hbox : ∀ {z}, z ∈ octantBox N v a → z ∈ sectorBox N L.sheets v a := fun hz =>
      mem_iUnion₂.2 ⟨a, Relation.ReflTransGen.refl, hz⟩
    filter_upwards [(continuous_snd.tendsto ((0 : ℝ), y₀)).eventually (hGi y₀ (hbox ha) hU)]
      with i hi hy hia hiv
    have hsub : cubesAt (latticeCoords N i.2) ⊆ sectorCubes L.sheets v a := fun c hc => by
      obtain ⟨b, rfl⟩ := exists_octant_of_isNear hiv hc
      exact ⟨b, (hy v a hia).2 b (mem_octantBox_iff.2 hc), rfl⟩
    have hW : collarSpaceField N L.sheets i.2 = spaceField N L.sheets v a i.2 := by
      simp only [collarSpaceField, spaceField,
        collarField_eq_mixedField hac (pairwise_sectorCubes hac) hsub]
    rw [hW, ← (eventuallyEq_of_eqOn_sectorBox hac hy hiv hia .refl hGe).fderiv_eq]
    exact hi (hbox hia)
  filter_upwards [eventually_all.2 key, (continuous_snd.tendsto ((0 : ℝ), y₀)).eventually
    (eventually_isNear_latticeCoords hv)] with i hi hiv _ hy _
  obtain ⟨a, ha⟩ := exists_octantCube_mem hiv
  exact hi a hy (mem_octantBox_iff.2 ha) hiv

/-- **On small roundings the values near one are turnable.** -/
theorem exists_hasTurnableValue (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsExtendedSheet N κ L c₀ P φ e g) (hst : IsStraightAtMixed N L c₀ g) :
    ∃ δ > 0, ∀ κ' ∈ Ioc 0 δ, ∀ t, |t| ≤ δ → HasTurnableValue N κ' L c₀ g t := by
  classical
  obtain ⟨η, hη, hinv⟩ := Metric.eventually_nhds_iff.1 (eventually_invariant hN hac h)
  have : Fintype Plane := ⟨planes, mem_planes⟩
  set V := {v | ∃ a p, IsExposed L.sheets v a p}
  have hV : V.Finite := finite_exposedVertices L.squares.finite_toSet
  have hst' : ∀ᶠ i : ℝ × ℝ in 𝓝 (0, 0), ∀ v ∈ V, ∀ a p b q, IsExposed L.sheets v a p →
      IsNegFace L.sheets L.neg v a p → SameSector L.sheets v a b → IsExposed L.sheets v b q →
      ¬IsNegFace L.sheets L.neg v b q → 0 < i.1 → ∀ y ∈ openRegion N L.sheets c₀,
      vertexNear N y = v → SameSector L.sheets v (octantOf N y) a →
      0 < octantWeight v a (magnified N i.1 v y) →
      0 < octantWeight v (a.flip p) (magnified N i.1 v y) →
      0 < octantWeight v b (magnified N i.1 v y) →
      0 < octantWeight v (b.flip q) (magnified N i.1 v y) →
      g y = Complex.exp ((i.2 : ℂ) * Complex.I) → ∃ r, ¬IsInOverlap N i.1 y r ∧
        fderiv ℝ (turnedIm i.2 g) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
        ∀ w : Space, w (axisIndex r) = 0 → fderiv ℝ g y w = 0 := by
    refine hV.eventually_all.2 fun v _ => eventually_all.2 fun a => eventually_all.2 fun p =>
      eventually_all.2 fun b => eventually_all.2 fun q => ?_
    by_cases hc : IsExposed L.sheets v a p ∧ IsNegFace L.sheets L.neg v a p ∧
        SameSector L.sheets v a b ∧ IsExposed L.sheets v b q ∧
          ¬IsNegFace L.sheets L.neg v b q
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hc
      filter_upwards [eventually_straight_of_weights hN hac h hst h₁ h₂ h₃ h₄ h₅]
        with i hi _ _ _ _ _ using hi
    · exact Eventually.of_forall fun i h₁ h₂ h₃ h₄ h₅ => absurd ⟨h₁, h₂, h₃, h₄, h₅⟩ hc
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 hst'
  obtain ⟨ρ, hρ, hreg⟩ := Metric.eventually_nhds_iff.1 (eventually_regular_turned hac h)
  refine ⟨min (η / 2) (min (ε / 2) (ρ / 2)), by positivity, fun κ' hκ' t ht => ?_⟩
  simp only [mem_Ioc, le_min_iff] at hκ' ht
  have hrt := hreg (y := t) (by rw [Real.dist_eq, sub_zero]; linarith [ht.2.2])
  refine ⟨hrt, fun y hy hv _ => hinv (y := κ')
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hκ'.1]; linarith [hκ'.2.1]) hκ'.1 y hy hv,
    fun y hy _ hnt hnf hgy => ?_⟩
  simp only [IsPureAt, iff_true, not_forall] at hnt
  simp only [IsPureAt, Bool.false_eq_true, iff_false, not_forall, not_not] at hnf
  obtain ⟨b, q, hsb, heb, hwb, hwb', hnb⟩ := hnt
  obtain ⟨a, p, hsa, hea, hwa, hwa', hna⟩ := hnf
  exact hall (y := (κ', t))
    (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hκ'.1]
      exact max_lt (by linarith [hκ'.2.2.1]) (by linarith [ht.2.1]))
    _ ⟨a, p, hea⟩ a p b q hea hna (hsa.symm.trans hsb) heb hnb hκ'.1 y hy rfl hsa hwa hwa' hwb
    hwb' hgy

end FloerLinks.Lattice

end
