/-
Two lifts with monodromy -1 around curves and a double cover, up to common signs.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.CurveComplement
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Anchor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Sheets

/-!
# Two marked lifts near the curves

Near a point of its curve a marked lift has no frame all round the curve: the frame changes its
sign.  Take two such lifts and a double cover which is branched along the difference of the curves.
Near each point two of the three change their signs together or none does, so triples of frames and
sheets up to common signs exist there.  They give the homomorphisms from one lift to the other,
twisted by the cover, frames which extend over the curves.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.IsPairFrame`: pairs of frames up to a common sign.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isPairFrame`: they exist near each point.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two continuous signs on a union of two connected sets have a constant product, unless one of
them is constant. -/
theorem exists_mul_eq_of_not_const {X : Type*} [TopologicalSpace X] {C : Bool → Set X}
    (hC : ∀ b, IsPreconnected (C b)) {ε ε' : X → ℝ} (h : ContinuousOn ε (⋃ b, C b))
    (h' : ContinuousOn ε' (⋃ b, C b)) (h1 : ∀ x ∈ ⋃ b, C b, ε x = 1 ∨ ε x = -1)
    (h1' : ∀ x ∈ ⋃ b, C b, ε' x = 1 ∨ ε' x = -1)
    (hne : ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ ⋃ b, C b, ε x ≠ e)
    (hne' : ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ ⋃ b, C b, ε' x ≠ e) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x ∈ ⋃ b, C b, ε x * ε' x = e := by
  have hc : ∀ b, ∀ x ∈ C b, ∀ y ∈ C b, ε x = ε y ∧ ε' x = ε' y := fun b x hx y hy =>
    ⟨sign_eq_of_isPreconnected (hC b) (h.mono (subset_iUnion _ b))
      (fun z hz => h1 z (mem_iUnion.2 ⟨b, hz⟩)) hx hy,
    sign_eq_of_isPreconnected (hC b) (h'.mono (subset_iUnion _ b))
      (fun z hz => h1' z (mem_iUnion.2 ⟨b, hz⟩)) hx hy⟩
  obtain ⟨x₀, hx₀, -⟩ := hne 1 (Or.inl rfl)
  obtain ⟨b₀, hb₀⟩ := mem_iUnion.1 hx₀
  have hsgn : ∀ u v : ℝ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → u ≠ v → u = -v := by
    rintro u v (rfl | rfl) (rfl | rfl) h <;> simp_all
  -- both signs change between the two sets
  have flip : ∀ y ∈ ⋃ b, C b, y ∉ C b₀ → ε y = -ε x₀ ∧ ε' y = -ε' x₀ := fun y hy hyb => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    have hbb : ∀ b', b' ≠ b₀ → b' = b := fun b' h0 =>
      (Bool.eq_not_iff.2 h0).trans (Bool.eq_not_iff.2 fun e : b = b₀ => hyb (e ▸ hb)).symm
    obtain ⟨z, hz, hze⟩ := hne _ (h1 x₀ hx₀)
    obtain ⟨z', hz', hze'⟩ := hne' _ (h1' x₀ hx₀)
    obtain ⟨b₁, hb₁⟩ := mem_iUnion.1 hz
    obtain ⟨b₂, hb₂⟩ := mem_iUnion.1 hz'
    have e₁ := hbb b₁ fun e => hze (hc _ _ (e ▸ hb₁) _ hb₀).1
    have e₂ := hbb b₂ fun e => hze' (hc _ _ (e ▸ hb₂) _ hb₀).2
    exact ⟨((hc _ _ hb _ (e₁ ▸ hb₁)).1).trans (hsgn _ _ (h1 z hz) (h1 x₀ hx₀) hze),
      ((hc _ _ hb _ (e₂ ▸ hb₂)).2).trans (hsgn _ _ (h1' z' hz') (h1' x₀ hx₀) hze')⟩
  refine ⟨ε x₀ * ε' x₀, ?_, fun y hy => ?_⟩
  · rcases h1 x₀ hx₀ with e | e <;> rcases h1' x₀ hx₀ with e' | e' <;> rw [e, e'] <;> norm_num
  · by_cases hyb : y ∈ C b₀
    · rw [(hc _ _ hyb _ hb₀).1, (hc _ _ hyb _ hb₀).2]
    · rw [(flip y hy hyb).1, (flip y hy hyb).2, neg_mul_neg]

section

variable {M : Type*} [TopologicalSpace M] {w : Set M}

/-- **Slits.**  Near each of its points the complement of a locally straight set is the union of
two simply connected sets whose intersection is the union of two connected ones. -/
theorem exists_slits (hs : IsLocallyStraight w F) {m : M} (hm : m ∈ w) {N : Set M} (hN : N ∈ 𝓝 m) :
    ∃ (O : Set M) (S C : Bool → Set M), IsOpen O ∧ m ∈ O ∧ O ⊆ N ∧ (∀ b, IsOpen (S b)) ∧
      (∀ b, SimplyConnectedSpace (S b) ∧ LocallyPathConnectedSpace (S b)) ∧
        (∀ b, IsPreconnected (C b)) ∧ O \ w = S true ∪ S false ∧
          S true ∩ S false = ⋃ b, C b := by
  obtain ⟨φ, hmφ, hφ0, hφw⟩ := hs m hm
  obtain ⟨N', hN'N, hN'o, hmN'⟩ := mem_nhds_iff.1 hN
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ((φ.symm.isOpen_inter_preimage hN'o).mem_nhds
    (show (0 : F × ℝ × ℝ) ∈ φ.target ∩ φ.symm ⁻¹' N' from hφ0 ▸
      ⟨φ.map_source hmφ, by simpa [φ.left_inv hmφ] using hmN'⟩))
  let σ : Bool → ℝ := fun b => if b then 1 else -1
  have hσ : ∀ b, |σ b| = 1 := fun b => by cases b <;> simp [σ]
  have hσ' : ∀ b, σ b ≠ 0 := fun b h => by simpa [h] using hσ b
  have himg : ∀ X Y : Set (F × ℝ × ℝ), φ.symm '' (Metric.ball 0 r ∩ X) ∩
      φ.symm '' (Metric.ball 0 r ∩ Y) = φ.symm '' (Metric.ball 0 r ∩ (X ∩ Y)) := fun X Y => by
    rw [inter_inter_distrib_left]
    exact (φ.symm.injOn.image_inter (fun p hp => (hrt hp.1).1) fun p hp => (hrt hp.1).1).symm
  refine ⟨φ.symm '' Metric.ball 0 r, fun b => φ.symm '' (Metric.ball 0 r ∩ slit (σ b)),
    fun b => φ.symm '' (Metric.ball 0 r ∩ {p | 0 < σ b * p.2.1}),
    φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball fun p hp => (hrt hp).1,
    ⟨0, Metric.mem_ball_self hr, by rw [← hφ0, φ.left_inv hmφ]⟩,
    image_subset_iff.2 fun p hp => hN'N (hrt hp).2,
    fun b => φ.isOpen_image_symm_of_subset_target (Metric.isOpen_ball.inter (isOpen_slit _))
      fun p hp => (hrt hp.1).1, fun b => ?_, fun b => ?_, ?_, ?_⟩
  · have hc : slitCentre (r / 2) (σ b) ∈ Metric.ball (0 : F × ℝ × ℝ) r := by
      rw [mem_ball_zero_iff]
      simp [slitCentre, Prod.norm_def, hσ, abs_of_pos hr]
      linarith
    exact simplyConnected_chart_preimage φ
      (starConvex_slit (convex_ball 0 r) (half_pos hr) (hσ' b) hc)
      ⟨_, hc, slitCentre_mem (half_pos hr) (hσ' b)⟩ (Metric.isOpen_ball.inter (isOpen_slit _))
      fun p hp => (hrt hp.1).1
  · refine (((convex_ball 0 r).inter ?_).isPreconnected).image _
      (φ.continuousOn_symm.mono fun p hp => (hrt hp.1).1)
    exact convex_halfSpace_gt ⟨fun _ _ => by simp [mul_add], fun _ _ => by simp; ring⟩ 0
  · rw [← image_union, ← inter_union_distrib_left,
      show slit (σ true) ∪ slit (σ false) = {p : F × ℝ × ℝ | p.2 ≠ 0} from slit_union]
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      exact ⟨p, ⟨hp, fun h => hz ((hφw _ (φ.map_target (hrt hp).1)).2
        (by rw [φ.right_inv (hrt hp).1]; exact h))⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, fun h =>
        hp' (φ.right_inv (hrt hp).1 ▸ (hφw _ (φ.map_target (hrt hp).1)).1 h)⟩
  · rw [himg, ← image_iUnion, ← inter_iUnion]
    congr 2
    ext p
    simp only [slit, mem_inter_iff, mem_ofPred_eq, mem_iUnion, Bool.exists_bool, σ]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : p.2.1 ≠ 0 := fun h0 => by simp [h0] at h1 h2; linarith
      rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    · intro h
      have h0 : p.2.1 ≠ 0 := fun h0 => by simp [h0] at h
      exact ⟨Or.inl h0, Or.inl h0⟩

end

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {P Q : BifoldBundle A} {R R' w w' : Set M}
  {L : SpinLift P R} {K : SpinLift Q R'} {ε : M → M → ℤˣ}

/-- A section on a smaller set. -/
def restrictSection (σ : ChartSection A) {N : Set M} (hN : IsOpen N) : ChartSection A where
  index := σ.index
  baseSet := σ.baseSet ∩ N
  toFun := σ.toFun
  isOpen_baseSet := σ.isOpen_baseSet.inter hN
  mapsTo := σ.mapsTo.mono_left inter_subset_left
  chart_toFun p hp := σ.chart_toFun p hp.1
  contMDiffOn_toFun := σ.contMDiffOn_toFun.mono inter_subset_left

/-- A sign as a real number. -/
def realSign (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

theorem realSign_one : realSign 1 = 1 := by simp [realSign]

theorem realSign_mul (u v : ℤˣ) : realSign (u * v) = realSign u * realSign v := by simp [realSign]

theorem realSign_mul_self (u : ℤˣ) : realSign u * realSign u = 1 := by
  rw [← realSign_mul, Int.units_mul_self, realSign_one]

theorem realSign_injective : Function.Injective realSign := fun _ _ h =>
  Units.ext (Int.cast_injective h)

theorem realSign_eq_or (u : ℤˣ) : realSign u = 1 ∨ realSign u = -1 :=
  mul_self_eq_one_iff.1 (realSign_mul_self u)

/-- A quaternion over a rotation may change its sign. -/
theorem liftsRotation_smul {q : ℍ[ℝ]} {T : End3} (h : LiftsRotation q T) (u : ℤˣ) :
    LiftsRotation (realSign u • q) T := by
  rcases realSign_eq_or u with e | e <;> rw [e]
  · rwa [one_smul]
  · simpa using FarTopology.Excision.ParallelFrame.lifts_mul FlatModel.liftsRotation_neg_one h

/-- The maps `D` are, near each point of `T`, given by frames of the two lifts over one section and
by a sheet of the double cover `ε`.  Two of the three may change their signs together. -/
def IsPairFrame (ε : M → M → ℤˣ) (a : Anchor L) (b : Anchor K) (σ : ChartSection A) (T : Set M)
    (D : M → ℍ[ℝ] → ℍ[ℝ]) : Prop :=
  ∀ m ∈ T, ∃ N, IsOpen N ∧ m ∈ N ∧ ∃ s c d, IsSheet ε (T ∩ N) s ∧ a.IsFrame σ (T ∩ N) c ∧
    b.IsFrame σ (T ∩ N) d ∧ ∀ z ∈ T ∩ N, ∀ q, D z q = realSign (s z) • (d z * q * star (c z))

open scoped Classical in
/-- Frames that agree where both are given are glued. -/
theorem Anchor.IsFrame.glue {a : Anchor L} {σ : ChartSection A} {S S' : Set M} {c c' : M → ℍ[ℝ]}
    (h : a.IsFrame σ S c) (h' : a.IsFrame σ S' c') (hS : IsOpen S) (hS' : IsOpen S')
    (he : ∀ z ∈ S ∩ S', c z = c' z) :
    a.IsFrame σ (S ∪ S') fun z => if z ∈ S then c z else c' z := by
  refine .of_local fun m hm => ?_
  rcases hm with hm | hm
  · exact ⟨S, hS, hm, c, h.mono inter_subset_right, fun z hz => if_pos hz.2⟩
  · refine ⟨S', hS', hm, c', h'.mono inter_subset_right, fun z hz => ?_⟩
    show (if z ∈ S then c z else c' z) = c' z
    split_ifs with hzS
    exacts [he z ⟨hzS, hz.2⟩, rfl]

/-- Between two slits the sheets of a double cover which has none all round a point change their
relative sign. -/
theorem IsSheet.exists_ne {S S' : Set M} {s s' : M → ℤˣ} (h : IsSheet ε S s)
    (h' : IsSheet ε S' s') (hS : IsOpen S) (hS' : IsOpen S')
    (hne : ∀ s, ¬ IsSheet ε (S ∪ S') s) :
    ContinuousOn (fun z => realSign (s z * s' z)) (S ∩ S') ∧
      ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ z ∈ S ∩ S', realSign (s z * s' z) ≠ e := by
  classical
  refine ⟨fun z hz => ?_, fun e he => ?_⟩
  · refine ContinuousAt.continuousWithinAt (continuousAt_const.congr
      (f := fun _ => realSign (s z * s' z)) ?_)
    filter_upwards [(h.mono inter_subset_left).eventually_mul_eq (h'.mono inter_subset_right) hz]
      with y hy
    rw [hy]
  · by_contra! hall
    obtain ⟨u, rfl⟩ : ∃ u : ℤˣ, e = realSign u := by
      rcases he with rfl | rfl
      exacts [⟨1, realSign_one.symm⟩, ⟨-1, by simp [realSign]⟩]
    refine hne (fun z => if z ∈ S then s z else s' z * u) (.of_local fun x hx => ?_)
    rcases hx with hx | hx
    · exact ⟨S, hS, hx, s, h, fun z hz => if_pos hz⟩
    · refine ⟨S', hS', hx, _, h'.mul_const u, fun z hz => ?_⟩
      show (if z ∈ S then s z else s' z * u) = s' z * u
      split_ifs with hzS
      · rw [← realSign_injective (hall z ⟨hzS, hz⟩), mul_comm (s z), ← mul_assoc,
          Int.units_mul_self, one_mul]
      · rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Monodromy.**  A marked lift has no frame all round a point of the curve. -/
theorem Anchor.not_isFrame (a : Anchor L) (hL : L.IsMarking univ w) {σ : ChartSection A} {m : M}
    (hm : m ∈ w) (hmσ : m ∈ σ.baseSet) (c : M → ℍ[ℝ]) : ¬ a.IsFrame σ (σ.baseSet \ w) c :=
  fun h => (hL.2 m ⟨⟨hm, trivial⟩, notMem_empty m⟩).2 σ.baseSet σ.isOpen_baseSet hmσ
    (fun _ _ => ⟨trivial, notMem_empty _⟩) (sectionLift P σ)
      (h.isCompatible fun z hz => by rw [hL.1]; exact ⟨trivial, by simpa using hz.2⟩)

/-- Between two slits the frames of a marked lift change their relative sign. -/
theorem Anchor.exists_sign_ne (a : Anchor L) (hL : L.IsMarking univ w) {σ : ChartSection A} {m : M}
    (hm : m ∈ w) (hmσ : m ∈ σ.baseSet) {S S' : Set M} (hS : IsOpen S) (hS' : IsOpen S')
    (h : σ.baseSet \ w = S ∪ S') {c c' : M → ℍ[ℝ]} (hc : a.IsFrame σ S c)
    (hc' : a.IsFrame σ S' c') : ∃ ε : M → ℝ, ContinuousOn ε (S ∩ S') ∧
      (∀ z ∈ S ∩ S', ε z = 1 ∨ ε z = -1) ∧ (∀ z ∈ S ∩ S', c' z = ε z • c z) ∧
        ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ z ∈ S ∩ S', ε z ≠ e := by
  classical
  have hsub : S ⊆ σ.baseSet \ w := h ▸ subset_union_left
  obtain ⟨ε, h1, h2, h3⟩ := (hc.mono inter_subset_left).exists_sign (hc'.mono inter_subset_right)
    (fun z hz => by rw [hL.1]; exact ⟨trivial, by simpa using (hsub hz.1).2⟩)
    fun z hz => (hsub hz.1).1
  refine ⟨ε, h1, h2, h3, fun e he => ?_⟩
  by_contra! hall
  refine a.not_isFrame hL hm hmσ _ (h ▸ hc.glue (hc'.smul continuousOn_const fun _ _ => he) hS hS'
    fun z hz => ?_)
  rw [h3 z hz, hall z hz, smul_smul]
  rcases he with rfl | rfl <;> simp

/-- A lift has frames near each point of its set. -/
theorem Anchor.exists_isFrame_nhds (a : Anchor L) (hR : IsOpen R) {σ : ChartSection A} {m : M}
    (hmσ : m ∈ σ.baseSet) (hm : m ∈ R) :
    ∃ N, IsOpen N ∧ m ∈ N ∧ N ⊆ R ∧ ∃ c, a.IsFrame σ (σ.baseSet ∩ N) c := by
  obtain ⟨N, u, hN, hmN, hu⟩ := exists_isComparison_nhds (sectionLift P σ) L hmσ hm
  exact ⟨N ∩ R, hN.inter hR, ⟨hmN, hm⟩, inter_subset_right,
    a.exists_isFrame_of_isComparison (hu.mono fun z hz => hz.2.1) (fun z hz => hz.2.2)
      inter_subset_left⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Frames and sheets on two slits whose relative signs have a constant product are a pair of
frames. -/
theorem exists_isPairFrame_of_slits {a : Anchor L} {b : Anchor K} {σ : ChartSection A}
    {S : Bool → Set M} (hS : ∀ β, IsOpen (S β)) {s : Bool → M → ℤˣ} {c d : Bool → M → ℍ[ℝ]}
    (hs : ∀ β, IsSheet ε (S β) (s β)) (hc : ∀ β, a.IsFrame σ (S β) (c β))
    (hd : ∀ β, b.IsFrame σ (S β) (d β)) {η η' : M → ℝ}
    (h : ∀ z ∈ S true ∩ S false, c false z = η z • c true z)
    (h' : ∀ z ∈ S true ∩ S false, d false z = η' z • d true z) {e : ℝ} (he : e = 1 ∨ e = -1)
    (h1 : ∀ z ∈ S true ∩ S false, η z * η' z * realSign (s true z * s false z) = e) :
    ∃ D, IsPairFrame ε a b σ (S true ∪ S false) D := by
  classical
  refine ⟨fun z q => if z ∈ S true then realSign (s true z) • (d true z * q * star (c true z)) else
    realSign (s false z) • (e • d false z * q * star (c false z)), fun z hz => ?_⟩
  rcases hz with hz | hz
  · exact ⟨S true, hS true, hz, s true, c true, d true, (hs true).mono inter_subset_right,
      (hc true).mono inter_subset_right, (hd true).mono inter_subset_right,
      fun y hy q => if_pos hy.2⟩
  · refine ⟨S false, hS false, hz, s false, c false, fun y => e • d false y,
      (hs false).mono inter_subset_right, (hc false).mono inter_subset_right,
      ((hd false).smul continuousOn_const fun _ _ => he).mono inter_subset_right, fun y hy q => ?_⟩
    dsimp only
    split_ifs with hyS
    · have hy' : y ∈ S true ∩ S false := ⟨hyS, hy.2⟩
      have hp : realSign (s true y) = realSign (s false y) * (e * η' y * η y) := by
        have h2 := realSign_mul_self (s true y)
        have h3 := realSign_mul_self (s false y)
        have h4 := h1 y hy'
        rw [realSign_mul] at h4
        have h5 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
        have h6 : η y * η' y * (η y * η' y) = 1 := by
          rw [← h4] at h5
          linear_combination h5 - (η y * η' y) ^ 2 * h2 -
            (η y * η' y) ^ 2 * realSign (s true y) ^ 2 * h3
        rw [← h4]
        linear_combination -realSign (s true y) * h6 -
          (η y * η' y) ^ 2 * realSign (s true y) * h3
      rw [h y hy', h' y hy', hp]
      simp only [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      ring_nf
    · rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The two lifts may be exchanged. -/
theorem IsPairFrame.swap {a : Anchor L} {b : Anchor K} {σ : ChartSection A} {T : Set M}
    {D : M → ℍ[ℝ] → ℍ[ℝ]} (h : IsPairFrame ε b a σ T D) :
    IsPairFrame ε a b σ T fun z q => star (D z (star q)) := fun m hm => by
  obtain ⟨N, hN, hmN, s, c, d, hs, hc, hd, hD⟩ := h m hm
  refine ⟨N, hN, hmN, s, d, c, hs, hd, hc, fun z hz q => ?_⟩
  simp only [hD z hz, Quaternion.star_smul, star_mul, star_star, mul_assoc]

variable (a : Anchor L) (b : Anchor K)

/-- Pairs of frames near a point of the curve of the first lift which is not on that of the second
one. -/
theorem exists_isPairFrame_of_notMem (hw' : IsClosed w') (hs : IsLocallyStraight (w ∪ w') F)
    (hL : L.IsMarking univ w) (hK : K.IsMarking univ w') (hε : IsBranched ε (symmDiff w w')) {m : M}
    (hm : m ∈ w) (hm' : m ∉ w') :
    ∃ σ D, m ∈ σ.baseSet ∧ IsPairFrame ε a b σ (σ.baseSet \ (w ∪ w')) D := by
  obtain ⟨σ₀, hσ₀⟩ := exists_chartSection_mem A m
  have hR : R = wᶜ := by rw [hL.1]; simp [compl_eq_univ_sdiff]
  have hR' : R' = w'ᶜ := by rw [hK.1]; simp [compl_eq_univ_sdiff]
  obtain ⟨N, hN, hmN, hNR, d, hd⟩ := b.exists_isFrame_nhds (hR' ▸ hw'.isOpen_compl) hσ₀
    (hR' ▸ hm')
  obtain ⟨O, S, C, hO, hmO, hON, hSo, hSs, hC, hOw, hSC⟩ :=
    exists_slits hs (Or.inl hm) ((σ₀.isOpen_baseSet.inter hN).mem_nhds ⟨hσ₀, hmN⟩)
  set σ := restrictSection σ₀ hO
  have hOw' : ∀ z ∈ O, z ∉ w' := fun z hz => hR'.subset (hNR (hON hz).2)
  have hδ : ∀ z ∈ O, z ∈ symmDiff w w' ↔ z ∈ w := fun z hz =>
    ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.1 (hOw' z hz), fun h => Or.inl ⟨h, hOw' z hz⟩⟩
  have hbase : σ.baseSet \ w = S true ∪ S false := by
    rw [← hOw]
    ext z
    exact ⟨fun h => ⟨h.1.2, fun h' => h'.elim h.2 (hOw' z h.1.2)⟩,
      fun h => ⟨⟨(hON h.1).1, h.1⟩, fun h' => h.2 (Or.inl h')⟩⟩
  have hSw : ∀ β, S β ⊆ σ.baseSet \ w := fun β => by
    rw [hbase]
    cases β
    exacts [subset_union_right, subset_union_left]
  have hc : ∀ β, ∃ c, a.IsFrame σ (S β) c := fun β =>
    have := (hSs β).1
    have := (hSs β).2
    a.exists_isFrame (hSo β) (fun z hz => hR ▸ (hSw β hz).2) fun z hz => (hSw β hz).1
  have hsh : ∀ β, ∃ s, IsSheet ε (S β) s := fun β =>
    have := (hSs β).1
    have := (hSs β).2
    (hε.isDoubleCover.mono fun z hz h => (hSw β hz).2 ((hδ z (hSw β hz).1.2).1 h)).exists_isSheet
      (hSo β)
  choose c hc using hc
  choose s hsh using hsh
  obtain ⟨η, h1, h2, h3, h4⟩ := a.exists_sign_ne hL hm (σ := σ) ⟨hσ₀, hmO⟩ (hSo true) (hSo false)
    hbase (hc true) (hc false)
  obtain ⟨k1, k4⟩ := (hsh true).exists_ne (hsh false) (hSo true) (hSo false) fun s hs' =>
    hε.not_isSheet m ((hδ m hmO).2 hm) O (hO.mem_nhds hmO) s (hs'.mono fun z hz => by
      rw [← hbase]
      exact ⟨⟨(hON hz.1).1, hz.1⟩, fun h => hz.2 ((hδ z hz.1).2 h)⟩)
  rw [hSC] at h1 h2 h4 k1 k4
  obtain ⟨e, he, hprod⟩ := exists_mul_eq_of_not_const hC h1 k1 h2
    (fun z _ => realSign_eq_or _) h4 k4
  rw [← hSC] at hprod
  have hd' : ∀ β, b.IsFrame σ (S β) d := fun β =>
    have h := hd.mono (T' := S β) fun z hz => hON (hSw β hz).1.2
    ⟨h.1, h.2⟩
  obtain ⟨D, hD⟩ := exists_isPairFrame_of_slits hSo hsh hc hd' (η' := 1) h3
    (fun z _ => (one_smul ℝ _).symm) he fun z hz => by rw [Pi.one_apply, mul_one, hprod z hz]
  rw [← hbase] at hD
  exact ⟨σ, D, ⟨hσ₀, hmO⟩, fun z hz => by
    obtain ⟨N, hN, hzN, s, c, d, h1, h2, h3, h4⟩ := hD z ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
    have hsub : σ.baseSet \ (w ∪ w') ∩ N ⊆ σ.baseSet \ w ∩ N := fun y hy =>
      ⟨⟨hy.1.1, fun h => hy.1.2 (Or.inl h)⟩, hy.2⟩
    exact ⟨N, hN, hzN, s, c, d, h1.mono hsub, h2.mono hsub, h3.mono hsub,
      fun y hy => h4 y (hsub hy)⟩⟩

/-- Pairs of frames near a point of both curves. -/
theorem exists_isPairFrame_of_mem (hs : IsLocallyStraight (w ∪ w') F) (hL : L.IsMarking univ w)
    (hK : K.IsMarking univ w') (hε : IsBranched ε (symmDiff w w')) {m : M} (hm : m ∈ w)
    (hm' : m ∈ w') : ∃ σ D, m ∈ σ.baseSet ∧ IsPairFrame ε a b σ (σ.baseSet \ (w ∪ w')) D := by
  obtain ⟨σ₀, hσ₀⟩ := exists_chartSection_mem A m
  have hR : R = wᶜ := by rw [hL.1]; simp [compl_eq_univ_sdiff]
  have hR' : R' = w'ᶜ := by rw [hK.1]; simp [compl_eq_univ_sdiff]
  have hmδ : m ∈ (symmDiff w w')ᶜ := fun h => h.elim (fun h => h.2 hm') fun h => h.2 hm
  obtain ⟨N, hN, hmN, s, hsh⟩ := hε.isDoubleCover.exists_isSheet_nhds hmδ
  obtain ⟨O, S, C, hO, hmO, hON, hSo, hSs, hC, hOw, hSC⟩ :=
    exists_slits hs (Or.inl hm) (inter_mem ((σ₀.isOpen_baseSet.inter hN).mem_nhds ⟨hσ₀, hmN⟩)
      (hε.isClosed.isOpen_compl.mem_nhds hmδ))
  set σ := restrictSection σ₀ hO
  have hww : ∀ z ∈ O, z ∈ w ↔ z ∈ w' := fun z hz =>
    ⟨fun h => by_contra fun h' => (hON hz).2 (Or.inl ⟨h, h'⟩),
      fun h => by_contra fun h' => (hON hz).2 (Or.inr ⟨h, h'⟩)⟩
  have hbase : σ.baseSet \ (w ∪ w') = S true ∪ S false := by
    rw [← hOw]
    exact congrArg (· \ (w ∪ w')) (inter_eq_right.2 fun z hz => (hON hz).1.1)
  have hbase1 : σ.baseSet \ w = S true ∪ S false := by
    rw [← hbase]
    ext z
    exact ⟨fun h => ⟨h.1, fun h' => h.2 (h'.elim id (hww z h.1.2).2)⟩,
      fun h => ⟨h.1, fun h' => h.2 (Or.inl h')⟩⟩
  have hbase2 : σ.baseSet \ w' = S true ∪ S false := by
    rw [← hbase]
    ext z
    exact ⟨fun h => ⟨h.1, fun h' => h.2 (h'.elim (hww z h.1.2).1 id)⟩,
      fun h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩⟩
  have hSw : ∀ β, S β ⊆ σ.baseSet \ (w ∪ w') := fun β => by
    rw [hbase]
    cases β
    exacts [subset_union_right, subset_union_left]
  have hc : ∀ β, ∃ c, a.IsFrame σ (S β) c := fun β =>
    have := (hSs β).1
    have := (hSs β).2
    a.exists_isFrame (hSo β) (fun z hz => hR ▸ fun h => (hSw β hz).2 (Or.inl h))
      fun z hz => (hSw β hz).1
  have hd : ∀ β, ∃ d, b.IsFrame σ (S β) d := fun β =>
    have := (hSs β).1
    have := (hSs β).2
    b.exists_isFrame (hSo β) (fun z hz => hR' ▸ fun h => (hSw β hz).2 (Or.inr h))
      fun z hz => (hSw β hz).1
  choose c hc using hc
  choose d hd using hd
  obtain ⟨η, h1, h2, h3, h4⟩ := a.exists_sign_ne hL hm (σ := σ) ⟨hσ₀, hmO⟩ (hSo true) (hSo false)
    hbase1 (hc true) (hc false)
  obtain ⟨ζ, k1, k2, k3, k4⟩ := b.exists_sign_ne hK hm' (σ := σ) ⟨hσ₀, hmO⟩ (hSo true) (hSo false)
    hbase2 (hd true) (hd false)
  rw [hSC] at h1 h2 h4 k1 k2 k4
  obtain ⟨e, he, hprod⟩ := exists_mul_eq_of_not_const hC h1 k1 h2 k2 h4 k4
  rw [← hSC] at hprod
  obtain ⟨D, hD⟩ := exists_isPairFrame_of_slits hSo
    (fun β => hsh.mono fun z hz => (hON (hSw β hz).1.2).1.2) hc hd h3 k3 he fun z hz => by
      rw [Int.units_mul_self, realSign_one, mul_one, hprod z hz]
  exact ⟨σ, D, ⟨hσ₀, hmO⟩, hbase ▸ hD⟩

/-- **Pairs of frames** of two lifts that are marked by curves exist near each point, if there is a
double cover which is branched along the difference of the curves. -/
theorem exists_isPairFrame (hw : IsClosed w) (hw' : IsClosed w') (hs : IsLocallyStraight (w ∪ w') F)
    (hL : L.IsMarking univ w) (hK : K.IsMarking univ w') (hε : IsBranched ε (symmDiff w w'))
    (m : M) : ∃ σ D, m ∈ σ.baseSet ∧ IsPairFrame ε a b σ (σ.baseSet \ (w ∪ w')) D := by
  by_cases hm : m ∈ w
  · by_cases hm' : m ∈ w'
    · exact exists_isPairFrame_of_mem a b hs hL hK hε hm hm'
    · exact exists_isPairFrame_of_notMem a b hw' hs hL hK hε hm hm'
  by_cases hm' : m ∈ w'
  · obtain ⟨σ, D, hmσ, hD⟩ := exists_isPairFrame_of_notMem b a hw (union_comm w w' ▸ hs) hK hL
      (symmDiff_comm w w' ▸ hε) hm' hm
    exact ⟨σ, _, hmσ, union_comm w w' ▸ hD.swap⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_chartSection_mem A m
  have hR : R = wᶜ := by rw [hL.1]; simp [compl_eq_univ_sdiff]
  have hR' : R' = w'ᶜ := by rw [hK.1]; simp [compl_eq_univ_sdiff]
  obtain ⟨N, hN, hmN, -, c, hc⟩ := a.exists_isFrame_nhds (hR ▸ hw.isOpen_compl) hσ₀ (hR ▸ hm)
  obtain ⟨N', hN', hmN', -, d, hd⟩ := b.exists_isFrame_nhds (hR' ▸ hw'.isOpen_compl) hσ₀ (hR' ▸ hm')
  obtain ⟨O, hO, hmO, s, hsh⟩ := hε.isDoubleCover.exists_isSheet_nhds
    (show m ∈ (symmDiff w w')ᶜ from fun h => h.elim (fun h => hm h.1) fun h => hm' h.1)
  have hU := (hN.inter hN').inter hO
  refine ⟨restrictSection σ₀ hU, fun z q => realSign (s z) • (d z * q * star (c z)),
    ⟨hσ₀, ⟨hmN, hmN'⟩, hmO⟩, fun z hz => ⟨univ, isOpen_univ, trivial, s, c, d,
      hsh.mono fun y hy => hy.1.1.2.2, ?_, ?_, fun _ _ _ => rfl⟩⟩
  · have h := hc.mono (T' := (restrictSection σ₀ hU).baseSet \ (w ∪ w') ∩ univ) fun z hz =>
      ⟨hz.1.1.1, hz.1.1.2.1.1⟩
    exact ⟨h.1, h.2⟩
  · have h := hd.mono (T' := (restrictSection σ₀ hU).baseSet \ (w ∪ w') ∩ univ) fun z hz =>
      ⟨hz.1.1.1, hz.1.1.2.1.2⟩
    exact ⟨h.1, h.2⟩

end FurtherProofs.InstantonKnot.Official
