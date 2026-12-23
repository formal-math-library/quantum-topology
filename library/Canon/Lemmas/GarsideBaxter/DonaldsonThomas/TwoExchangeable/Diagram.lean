import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Lemmas.Cluster.QuantumPentagon
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Disconnected

/-!
# The cluster diagram of a seed with two exchangeable indices joined by one arrow

With two exchangeable indices `e`, `f` and `B f e = 1`, and any frozen indices, the two initial
walls and the half hyperplane of `e + f` on the side where the coordinate of `e` is non-negative
form a cluster diagram: the consistency is the pentagon identity.

## Main definitions and statements

* `GarsideBaxter.TwoExchangeable.IsArrow`: the hypotheses on the matrix.
* `GarsideBaxter.TwoExchangeable.diagram`: the three walls.
* `GarsideBaxter.TwoExchangeable.isClusterDiagram_diagram`: they form a cluster diagram.
-/

open Matrix Finset

noncomputable section

namespace GarsideBaxter.TwoExchangeable

open Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {e f : ex}

/-- The exchangeable indices are `e` and `f`, and there is one arrow between them: `B f e = 1`. -/
structure IsArrow (B : Matrix ι ex ℤ) (e f : ex) : Prop where
  /-- There are no other exchangeable indices. -/
  cover : ∀ j : ex, j = e ∨ j = f
  /-- The two indices differ. -/
  ne : e ≠ f
  /-- The exchangeable block is skew-symmetric. -/
  skew : ∀ i j : ex, B i j = -B j i
  /-- The arrow. -/
  apply_eq_one : B f e = 1
  /-- The Injectivity Assumption. -/
  injective : Function.Injective B.mulVec

/-- The degree of the wall between the two initial ones. -/
def rayNormal (e f : ex) : ex →₀ ℕ :=
  Finsupp.single e 1 + Finsupp.single f 1

omit [Fintype ι] in
/-- A degree has two coordinates. -/
theorem IsArrow.eq_add_single (h : IsArrow B e f) (ν : ex →₀ ℕ) :
    ν = Finsupp.single e (ν e) + Finsupp.single f (ν f) := by
  ext j
  rcases h.cover j with rfl | rfl
  · simp [h.ne]
  · simp [h.ne.symm]

omit [Fintype ι] in
/-- Degrees with the same two coordinates are equal. -/
theorem IsArrow.ext (h : IsArrow B e f) {ν μ : ex →₀ ℕ} (he : ν e = μ e) (hf : ν f = μ f) :
    ν = μ := by
  rw [h.eq_add_single ν, h.eq_add_single μ, he, hf]

omit [Fintype ι] in
/-- The sum over the exchangeable indices has two terms. -/
theorem IsArrow.sum_eq {R : Type*} [AddCommMonoid R] (h : IsArrow B e f) (g : ex → R) :
    ∑ j, g j = g e + g f := by
  classical
  rw [show (Finset.univ : Finset ex) = {e, f} by ext j; simpa using h.cover j,
    Finset.sum_pair h.ne]

omit [Fintype ι] in
/-- The exponent of a degree at the two indices. -/
theorem IsArrow.wallExponent_apply (h : IsArrow B e f) (ν : ex →₀ ℕ) :
    wallExponent B ν e = -(ν f : ℤ) ∧ wallExponent B ν f = (ν e : ℤ) := by
  have hee : B e e = 0 := by
    have := h.skew e e
    omega
  have hff : B f f = 0 := by
    have := h.skew f f
    omega
  have hef : B e f = -1 := by rw [h.skew, h.apply_eq_one]
  constructor <;>
  · simp only [wallExponent, mulVec, dotProduct, Function.comp_apply]
    rw [h.sum_eq]
    simp [hee, hff, hef, h.apply_eq_one]

omit [Fintype ι] in
/-- The covector of a sum of degrees. -/
theorem wallNormal_add (n n' : ex →₀ ℕ) :
    wallNormal (n + n') = wallNormal n + wallNormal n' := by
  funext i
  by_cases hi : i ∈ ex
  · lift i to ex using hi
    simp [wallNormal_coe]
  · simp [wallNormal_of_notMem _ hi]

omit [Fintype ι] in
/-- The degree of the middle wall is primitive. -/
theorem gcd_rayNormal (hne : e ≠ f) : Finset.univ.gcd (rayNormal e f) = 1 :=
  Nat.eq_one_of_dvd_one (by
    have h := Finset.gcd_dvd (f := ((rayNormal e f : ex →₀ ℕ) : ex → ℕ)) (Finset.mem_univ e)
    rwa [show rayNormal e f e = 1 by simp [rayNormal, hne]] at h)

/-- The middle covector reads the sum of the two coordinates. -/
theorem intPairing_rayNormal (x : ι → ℝ) :
    intPairing (wallNormal (rayNormal e f)) x = x e + x f := by
  rw [← intPairing_wallNormal_single e x, ← intPairing_wallNormal_single f x, rayNormal,
    wallNormal_add]
  simp [intPairing, dotProduct, add_mul, Finset.sum_add_distrib]

/-- The middle height reads the sum of the two coordinates. -/
theorem wallHeight_rayNormal (m : ι → ℤ) : wallHeight (rayNormal e f) m = m e + m f := by
  rw [← wallHeight_single e m, ← wallHeight_single f m, wallHeight, wallHeight, wallHeight,
    rayNormal, wallNormal_add, dotProduct_add]

variable [DecidableEq ι]

/-- The initial wall of an index. -/
def lineWall (h : IsArrow B e f) (i : ex) : Wall B ℚ where
  support := wallHyperplane (Finsupp.single i 1)
  normal := Finsupp.single i 1
  series := 1 + PowerSeries.X
  skew := h.skew
  injective := h.injective
  normal_primitive := gcd_single_one i
  series_constantCoeff := by simp
  support_polyhedral := ⟨∅, by simp⟩
  support_dim := by
    rw [show wallHyperplane (Finsupp.single i 1) = {x : ι → ℝ |
        (Int.cast ∘ wallNormal (Finsupp.single i 1 : ex →₀ ℕ) : ι → ℝ) ⬝ᵥ x = 0 ∧
          ∀ a ∈ (∅ : Finset (ι → ℝ)), 0 ≤ a ⬝ᵥ x} by ext x; simp [wallHyperplane, intPairing]]
    refine finrank_span_polyhedralCone ?_ _ (p := 0) (by simp) (by simp)
    intro h0
    have h1 := congrFun h0 i
    simp [wallNormal_coe] at h1

/-- The middle wall: half of the hyperplane of `e + f`. -/
def rayWall (h : IsArrow B e f) : Wall B ℚ where
  support := wallHyperplane (rayNormal e f) ∩ {x | 0 ≤ x e}
  normal := rayNormal e f
  series := 1 + PowerSeries.X
  skew := h.skew
  injective := h.injective
  normal_primitive := gcd_rayNormal h.ne
  series_constantCoeff := by simp
  support_polyhedral := ⟨{Pi.single (e : ι) 1}, by
    ext x
    simp [intPairing, dotProduct, Pi.single_apply]⟩
  support_dim := by
    rw [show wallHyperplane (rayNormal e f) ∩ {x : ι → ℝ | 0 ≤ x e} = {x : ι → ℝ |
        (Int.cast ∘ wallNormal (rayNormal e f) : ι → ℝ) ⬝ᵥ x = 0 ∧
          ∀ a ∈ ({Pi.single (e : ι) 1} : Finset (ι → ℝ)), 0 ≤ a ⬝ᵥ x} by
      ext x; simp [wallHyperplane, intPairing]]
    have hef : (e : ι) ≠ f := fun he => h.ne (Subtype.ext he)
    refine finrank_span_polyhedralCone ?_ _
      (p := Pi.single (e : ι) 1 - Pi.single (f : ι) 1) ?_ ?_
    · intro h0
      have h1 := congrFun h0 e
      simp [wallNormal_coe, rayNormal, h.ne] at h1
    · change intPairing _ _ = 0
      simp [intPairing_rayNormal, hef, hef.symm]
    · simp [hef]

/-- The diagram of the three walls. -/
def diagram (h : IsArrow B e f) : ScatteringDiagram B ℚ :=
  ⟨{lineWall h e, lineWall h f, rayWall h}, fun _ => (Set.toFinite _).subset fun _ hW => hW.1⟩

variable (h : IsArrow B e f)

omit [DecidableEq ι] in
/-- The support of an initial wall. -/
theorem mem_lineWall_support {i : ex} {x : ι → ℝ} : x ∈ (lineWall h i).support ↔ x i = 0 := by
  simp [lineWall, wallHyperplane, intPairing_wallNormal_single]

/-- The support of the middle wall. -/
theorem mem_rayWall_support {x : ι → ℝ} :
    x ∈ (rayWall h).support ↔ x e + x f = 0 ∧ 0 ≤ x e := by
  simp [rayWall, wallHyperplane, intPairing_rayNormal]

/-- The points at which both coordinates vanish are singular. -/
theorem mem_singularLocus {x : ι → ℝ} (he : x e = 0) (hf : x f = 0) :
    x ∈ (diagram h).singularLocus := by
  refine Or.inr ?_
  simp only [Set.mem_iUnion]
  refine ⟨lineWall h e, Or.inl rfl, lineWall h f, Or.inr (Or.inl rfl),
    ⟨(mem_lineWall_support h).2 he, (mem_lineWall_support h).2 hf⟩, ?_⟩
  rw [show (lineWall h e).support = {x : ι → ℝ | x e = 0} from
      Set.ext fun x => mem_lineWall_support h,
    show (lineWall h f).support = {x : ι → ℝ | x f = 0} from
      Set.ext fun x => mem_lineWall_support h]
  exact Disconnected.finrank_inter fun hef => h.ne (Subtype.ext hef)

omit [DecidableEq ι] in
/-- An initial wall is non-trivial in every positive order. -/
theorem nontrivialAt_lineWall (i : ex) {N : ℕ} (hN : 0 < N) :
    (lineWall h i).NontrivialAt N :=
  ⟨1, one_pos, by simp [lineWall]; omega, by simp [lineWall]⟩

/-- The middle wall is non-trivial from the order two on. -/
theorem nontrivialAt_rayWall {N : ℕ} (hN : 2 ≤ N) : (rayWall h).NontrivialAt N :=
  ⟨1, one_pos, by simp [rayWall, rayNormal, map_add]; omega, by simp [rayWall]⟩

/-! ### The pentagon -/

/-- The crossings of the wall of `f` and of the middle wall. -/
theorem coeff_rayWall_comp (v : ℚˣ) (m : ι → ℤ) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν
        (crossingComp B ((rayWall h).crossing v (-1)) ((lineWall h f).crossing v (-1)) m) =
      crossingCoeff v (m f) ((ν f : ℤ) - ν e) *
        crossingCoeff v (m e + m f - ν f + ν e) (ν e) := by
  rw [coeff_crossingComp_crossing_left]
  have hr : ∀ r : ℕ, r • (rayWall h).normal = Finsupp.single e r + Finsupp.single f r := by
    intro r
    simp [rayWall, rayNormal, smul_add]
  have hzero : ∀ r : ℕ, r • (rayWall h).normal ≤ ν → r ≠ ν e →
      MvPowerSeries.coeff (ν - r • (rayWall h).normal) ((lineWall h f).crossing v (-1) m) = 0 := by
    intro r hle hne
    refine (lineWall h f).coeff_crossing_eq_zero v _ m fun j hj => hne ?_
    have h1 : r ≤ ν e := by simpa [hr, h.ne, h.ne.symm] using hle e
    have h2 := DFunLike.congr_fun hj e
    simp [hr, lineWall, h.ne] at h2
    omega
  by_cases hef : ν e ≤ ν f
  swap
  · rw [crossingCoeff_of_neg v _ (by omega : (ν f : ℤ) - ν e < 0), zero_mul]
    refine Finset.sum_eq_zero fun r hr' => ?_
    have hle := (Finset.mem_filter.1 hr').2
    have h2 : r ≤ ν f := by simpa [hr, h.ne, h.ne.symm] using hle f
    rw [hzero r hle (by omega), zero_mul]
  have hle : ν e • (rayWall h).normal ≤ ν := fun j => by
    rcases h.cover j with rfl | rfl <;> simp [hr, h.ne, h.ne.symm, hef]
  rw [Finset.sum_eq_single (ν e)]
  · have hsub : ν - ν e • (rayWall h).normal = (ν f - ν e) • (lineWall h f).normal :=
      h.ext (by simp [hr, lineWall, h.ne]) (by simp [hr, lineWall, h.ne.symm])
    rw [hsub, (lineWall h f).coeff_crossing_nsmul_of_series rfl,
      (rayWall h).coeff_crossing_nsmul_of_series rfl]
    obtain ⟨h1, h2⟩ := h.wallExponent_apply ((ν f - ν e) • (lineWall h f).normal)
    rw [show (lineWall h f).normal = Finsupp.single f 1 from rfl] at h1 h2 ⊢
    rw [show (rayWall h).normal = rayNormal e f from rfl, wallHeight_single, wallHeight_rayNormal,
      Pi.add_apply, Pi.add_apply, h1, h2, Nat.cast_sub hef]
    congr 1
    simp [h.ne, Nat.cast_sub hef]
    ring_nf
  · exact fun r hr' hne => by rw [hzero r (Finset.mem_filter.1 hr').2 hne, zero_mul]
  · intro hnot
    refine absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hle⟩) hnot
    exact Nat.lt_succ_of_le (Finsupp.le_degree e ν)

/-- **The pentagon identity** of the three walls. -/
theorem pentagon (v : ℚˣ) :
    crossingComp B ((lineWall h e).crossing v (-1))
        (crossingComp B ((rayWall h).crossing v (-1)) ((lineWall h f).crossing v (-1))) =
      crossingComp B ((lineWall h f).crossing v (-1)) ((lineWall h e).crossing v (-1)) := by
  funext m
  ext ν
  have hse : ∀ r : ℕ, r • (lineWall h e).normal = Finsupp.single e r := fun r => by
    simp [lineWall]
  have hsf : ∀ r : ℕ, r • (lineWall h f).normal = Finsupp.single f r := fun r => by
    simp [lineWall]
  have hR : MvPowerSeries.coeff ν
      (crossingComp B ((lineWall h f).crossing v (-1)) ((lineWall h e).crossing v (-1)) m) =
      crossingCoeff v (m e) (ν e) * crossingCoeff v (m f + ν e) (ν f) := by
    have hle : ν f • (lineWall h f).normal ≤ ν := fun j => by
      rcases h.cover j with rfl | rfl <;> simp [hsf, h.ne]
    rw [coeff_crossingComp_crossing_left, Finset.sum_eq_single (ν f)]
    · have hsub : ν - ν f • (lineWall h f).normal = ν e • (lineWall h e).normal :=
        h.ext (by simp [hse, hsf, h.ne]) (by simp [hse, hsf, h.ne.symm])
      rw [hsub, (lineWall h e).coeff_crossing_nsmul_of_series rfl,
        (lineWall h f).coeff_crossing_nsmul_of_series rfl]
      obtain ⟨-, h2⟩ := h.wallExponent_apply (ν e • (lineWall h e).normal)
      rw [show (lineWall h f).normal = Finsupp.single f 1 from rfl, wallHeight_single,
        Pi.add_apply, h2, show (lineWall h e).normal = Finsupp.single e 1 from rfl,
        wallHeight_single]
      simp
    · intro r hr hne
      rw [(lineWall h e).coeff_crossing_eq_zero v _ m, zero_mul]
      intro j hj
      refine hne ?_
      have h1 : r ≤ ν f := by simpa [hsf, h.ne, h.ne.symm] using (Finset.mem_filter.1 hr).2 f
      have h2 := DFunLike.congr_fun hj f
      simp [hse, hsf, h.ne.symm] at h2
      omega
    · intro hnot
      refine absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hle⟩) hnot
      exact Nat.lt_succ_of_le (Finsupp.le_degree f ν)
  rw [hR, ← finsum_pentagonTerm, coeff_crossingComp_crossing_left]
  set S := (Finset.range (ν.degree + 1)).filter
    (fun r => r • (lineWall h e).normal ≤ ν) with hS
  have hmem : ∀ r : ℕ, r ∈ S ↔ r ≤ ν e := by
    intro r
    have hd := Finsupp.le_degree e ν
    rw [hS, Finset.mem_filter, Finset.mem_range, hse, Finsupp.single_le_iff]
    omega
  have hsupp : Function.support (pentagonTerm v (m e) (m f) (ν e) (ν f)) ⊆
      ↑(S.image fun r : ℕ => (ν e : ℤ) - r) := by
    intro t ht
    rw [Function.mem_support] at ht
    have ht0 : 0 ≤ t := le_of_not_gt fun hlt => ht (pentagonTerm_eq_zero v _ _ _ _ (Or.inl hlt))
    have hte : t ≤ ν e := le_of_not_gt fun hlt => ht <| by
      rw [pentagonTerm, crossingCoeff_of_neg v _ (by omega : (ν e : ℤ) - t < 0), mul_zero]
    rw [Finset.coe_image]
    exact ⟨((ν e : ℤ) - t).toNat, (hmem _).2 (by omega), by simp only; omega⟩
  symm
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_image fun r _ r' _ hr => Nat.cast_injective (sub_right_injective hr)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hre : r ≤ ν e := (hmem r).1 hr
  obtain ⟨h1, -⟩ := h.wallExponent_apply (ν - r • (lineWall h e).normal)
  have he' : (ν - r • (lineWall h e).normal) e = ν e - r := by simp [hse]
  have hf' : (ν - r • (lineWall h e).normal) f = ν f := by simp [hse, h.ne.symm]
  rw [coeff_rayWall_comp, (lineWall h e).coeff_crossing_nsmul_of_series rfl,
    show wallHeight (lineWall h e).normal (m + wallExponent B (ν - r • (lineWall h e).normal)) =
      m e - ν f by
        rw [show (lineWall h e).normal = Finsupp.single e 1 from rfl] at h1 hf' ⊢
        rw [wallHeight_single, Pi.add_apply, h1, hf', sub_eq_add_neg],
    he', hf', Nat.cast_sub hre, pentagonTerm]
  simp

/-! ### Consistency -/

open scoped Classical in
/-- The composite of the crossings, towards the negative sides, of the walls that a path from
the positive chamber to the point meets. -/
def potential (v : ℚˣ) (x : ι → ℝ) : (ι → ℤ) → MvPowerSeries ex ℚ :=
  if 0 < x e then
    if 0 < x f then fun _ => 1
    else if 0 < x e + x f then (lineWall h f).crossing v (-1)
    else crossingComp B ((rayWall h).crossing v (-1)) ((lineWall h f).crossing v (-1))
  else if 0 < x f then (lineWall h e).crossing v (-1)
  else crossingComp B ((lineWall h f).crossing v (-1)) ((lineWall h e).crossing v (-1))

/-- The potential is invertible. -/
theorem exists_inverse_potential (v : ℚˣ) (x : ι → ℝ) :
    ∃ G', crossingComp B (potential h v x) G' = fun _ => 1 := by
  have hinv : ∀ W : Wall B ℚ, crossingComp B (W.crossing v (-1)) (W.crossing v 1) = fun _ => 1 :=
    fun W => by simpa using W.crossingComp_crossing_neg v (σ := 1) (by decide)
  have key : ∀ W W' : Wall B ℚ, crossingComp B
      (crossingComp B (W.crossing v (-1)) (W'.crossing v (-1)))
      (crossingComp B (W'.crossing v 1) (W.crossing v 1)) = fun _ => 1 := by
    intro W W'
    rw [← crossingComp_assoc, crossingComp_assoc (W'.crossing v (-1)), hinv,
      crossingComp_one_left, hinv]
  unfold potential
  split_ifs
  · exact ⟨fun _ => 1, crossingComp_one_left _⟩
  · exact ⟨_, hinv _⟩
  · exact ⟨_, key _ _⟩
  · exact ⟨_, hinv _⟩
  · exact ⟨_, key _ _⟩

/-- The potential changes by the crossing of the wall of `e`. -/
theorem potential_lineWall_left (v : ℚˣ) {x y : ι → ℝ} (hx : x e < 0) (hy : 0 < y e)
    (hf : 0 < x f ↔ 0 < y f) (hsum : 0 < y e + y f ↔ 0 < y f) :
    potential h v x = crossingComp B ((lineWall h e).crossing v (-1)) (potential h v y) := by
  unfold potential
  by_cases hq : 0 < y f
  · simp [hx.not_gt, hy, hq, hf, crossingComp_one_right]
  · simp [hx.not_gt, hy, hq, hf, hsum, pentagon h v]

/-- The potential changes by the crossing of the wall of `f`. -/
theorem potential_lineWall_right (v : ℚˣ) {x y : ι → ℝ} (hx : x f < 0) (hy : 0 < y f)
    (he : 0 < x e ↔ 0 < y e) (hsum : 0 < x e + x f ↔ 0 < x e) :
    potential h v x = crossingComp B ((lineWall h f).crossing v (-1)) (potential h v y) := by
  unfold potential
  by_cases hp : 0 < y e <;> simp [hx.not_gt, hy, hp, he, hsum, crossingComp_one_right]

/-- The potential changes by the crossing of the middle wall. -/
theorem potential_rayWall (v : ℚˣ) {x y : ι → ℝ} (hx : x e + x f < 0) (hy : 0 < y e + y f)
    (hxe : 0 < x e) (hye : 0 < y e) (hxf : x f < 0) (hyf : y f < 0) :
    potential h v x = crossingComp B ((rayWall h).crossing v (-1)) (potential h v y) := by
  simp [potential, hx.not_gt, hy, hxe, hye, hxf.not_gt, hyf.not_gt]

/-- An order to which the middle wall is trivial does not see the middle coordinate. -/
theorem agreeTo_potential_of_trivial (v : ℚˣ) {N : ℕ} (hN : ¬ (rayWall h).NontrivialAt N)
    {x y : ι → ℝ} (he : 0 < x e ↔ 0 < y e) (hf : 0 < x f ↔ 0 < y f) :
    AgreeTo N (potential h v x) (potential h v y) := by
  have h3 : AgreeTo N (crossingComp B ((rayWall h).crossing v (-1))
      ((lineWall h f).crossing v (-1))) ((lineWall h f).crossing v (-1)) := by
    have h3 : AgreeTo N ((rayWall h).crossing v (-1)) fun _ => 1 :=
      fun m ν hν => (rayWall h).coeff_crossing_of_not_nontrivialAt v (-1) m hN hν
    have h4 := AgreeTo.crossingComp (B := B) h3 (AgreeTo.refl N ((lineWall h f).crossing v (-1)))
    rwa [crossingComp_one_left] at h4
  unfold potential
  simp only [he, hf]
  split_ifs <;> first | exact AgreeTo.refl N _ | exact h3 | exact h3.symm

/-- **The three walls are consistent.** -/
theorem isQuantumConsistent_diagram (v : ℚˣ) : (diagram h).IsQuantumConsistent v := by
  have hwalls : ∀ W ∈ (diagram h).walls,
      W = lineWall h e ∨ W = lineWall h f ∨ W = rayWall h := fun W hW => hW
  refine (diagram h).isQuantumConsistent_of_potential v ?_ fun N => ?_
  · intro W hW W' hW' hne x hx
    obtain ⟨hx1, hx2⟩ := hx
    rcases hwalls W hW with rfl | rfl | rfl <;> rcases hwalls W' hW' with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hne
      | simp only [mem_lineWall_support, mem_rayWall_support] at hx1 hx2
        exact mem_singularLocus h (by linarith) (by linarith)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ _ => 1, fun _ => ⟨fun _ => 1, crossingComp_one_left _⟩, fun γ _ =>
      ⟨fun _ _ _ _ _ _ => AgreeTo.refl 0 _, fun t _ W _ hW0 _ => ?_⟩⟩
    obtain ⟨j, hj, hjd, -⟩ := hW0
    exact absurd hjd (Nat.not_le.2 (Nat.mul_pos hj W.normal_degree_pos))
  refine ⟨potential h v, exists_inverse_potential h v, fun γ hγ => ⟨?_, ?_⟩⟩
  · intro a b _ hab _ hoff
    have hc : ∀ i : ι, Continuous fun s => γ s i := fun i =>
      (continuous_apply i).comp hγ.1.continuous
    have hI : ∀ w ∈ Set.uIcc a b, w ∈ Set.Icc a b := fun w hw => by
      rwa [Set.uIcc_of_le hab] at hw
    have hsign : ∀ i : ex, (lineWall h i) ∈ (diagram h).walls →
        ∀ t ∈ Set.Icc a b, SignType.sign (γ a i) = SignType.sign (γ t i) := by
      intro i hi t ht
      refine TransversalZeros.sign_eq_of_forall_ne_zero (hc i).continuousOn fun w hw h0 => ?_
      rw [Set.uIcc_of_le ht.1] at hw
      exact hoff w ⟨hw.1, hw.2.trans ht.2⟩ _ hi (nontrivialAt_lineWall h i hN)
        ((mem_lineWall_support h).2 h0)
    have hpos : ∀ i : ex, (lineWall h i) ∈ (diagram h).walls →
        ∀ t ∈ Set.Icc a b, (0 < γ a i ↔ 0 < γ t i) := fun i hi t ht => by
      rw [← sign_eq_one_iff, ← sign_eq_one_iff, hsign i hi t ht]
    have he := hpos e (Or.inl rfl)
    have hf := hpos f (Or.inr (Or.inl rfl))
    have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    by_cases hN3 : (rayWall h).NontrivialAt N
    swap
    · exact agreeTo_potential_of_trivial h v hN3 (he b hb) (hf b hb)
    suffices heq : potential h v (γ a) = potential h v (γ b) from heq ▸ AgreeTo.refl N _
    unfold potential
    simp only [← he b hb, ← hf b hb]
    by_cases hp : 0 < γ a e
    swap
    · simp [hp]
    have hsum : SignType.sign (γ a e + γ a f) = SignType.sign (γ b e + γ b f) := by
      refine TransversalZeros.sign_eq_of_forall_ne_zero ((hc e).add (hc f)).continuousOn
        fun w hw h0 => hoff w (hI w hw) _ (Or.inr (Or.inr rfl)) hN3 ?_
      exact (mem_rayWall_support h).2 ⟨h0, ((he w (hI w hw)).1 hp).le⟩
    have hiff : 0 < γ a e + γ a f ↔ 0 < γ b e + γ b f := by
      rw [← sign_eq_one_iff, ← sign_eq_one_iff, hsum]
    simp [hiff]
  intro t ht W hW _ hsupp
  have htmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hne : ¬ (γ t e = 0 ∧ γ t f = 0) := fun h0 =>
    hγ.2.2.1 t htmem (mem_singularLocus h h0.1 h0.2)
  have hd : ∀ i : ι, HasDerivAt (fun s => γ s i) (deriv γ t i) t := fun i =>
    hasDerivAt_pi.1 (hγ.1.differentiable (by simp) t).hasDerivAt i
  have hd3 : HasDerivAt (fun s => γ s e + γ s f) (deriv γ t e + deriv γ t f) t :=
    (hd e).add (hd f)
  have htrans := hγ.2.2.2.2.2 t htmem W hW hsupp
  have hkeep : ∀ g : ℝ → ℝ, ContinuousAt g t → g t ≠ 0 →
      ∀ᶠ s in nhds t, (0 < g s ↔ 0 < g t) := by
    intro g hg h0
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · filter_upwards [hg.eventually_lt continuousAt_const h0] with s hs
      simp [h0.not_gt, hs.not_gt]
    · filter_upwards [continuousAt_const.eventually_lt hg h0] with s hs
      simp [h0, hs]
  -- the step from the negative side of a wall gives both directions
  have step : ∀ (g : ℝ → ℝ) (d : ℝ), HasDerivAt g d t → g t = 0 → d ≠ 0 →
      intPairing (wallNormal W.normal) (deriv γ t) = d →
      (∀ P : ℝ → Prop, (∀ᶠ s in nhds t, P s) →
        (∀ s s', P s → P s' → g s < 0 → 0 < g s' →
          potential h v (γ s) = crossingComp B (W.crossing v (-1)) (potential h v (γ s'))) →
        ∃ δ > 0, ∀ s s' : ℝ, t - δ < s → s < t → t < s' → s' < t + δ →
          AgreeTo N (potential h v (γ s')) (crossingComp B (W.crossing v (SignType.sign
            (intPairing (wallNormal W.normal) (deriv γ t)))) (potential h v (γ s)))) := by
    intro g d hg hz hd0 hpair P hP hkey
    obtain ⟨δ, hδ, hleft, hright⟩ := exists_delta_of_eventually
      ((TransversalZeros.eventually_sign_eq_left hg hz hd0).and
        (hP.filter_mono nhdsWithin_le_nhds))
      ((TransversalZeros.eventually_sign_eq_right hg hz hd0).and
        (hP.filter_mono nhdsWithin_le_nhds))
    refine ⟨δ, hδ, fun s s' hs1 hs2 hs'1 hs'2 => ?_⟩
    obtain ⟨l, hl⟩ := hleft s hs1 hs2
    obtain ⟨r, hr⟩ := hright s' hs'1 hs'2
    rw [hpair]
    rcases lt_or_gt_of_ne hd0 with hd0 | hd0
    · rw [sign_neg hd0] at l r ⊢
      rw [neg_neg, sign_eq_one_iff] at l
      rw [sign_eq_neg_one_iff] at r
      rw [← hkey s' s hr hl r l]
      exact AgreeTo.refl N _
    · rw [sign_pos hd0] at l r ⊢
      rw [sign_eq_neg_one_iff] at l
      rw [sign_eq_one_iff] at r
      have hinv : crossingComp B (W.crossing v 1) (W.crossing v (-1)) = fun _ => 1 := by
        simpa using W.crossingComp_crossing_neg v (σ := -1) (by decide)
      rw [hkey s s' hl hr l r, crossingComp_assoc, hinv, crossingComp_one_left]
      exact AgreeTo.refl N _
  rcases hwalls W hW with rfl | rfl | rfl
  · have hz : γ t e = 0 := (mem_lineWall_support h).1 hsupp
    have hf : γ t f ≠ 0 := fun h0 => hne ⟨hz, h0⟩
    have hp := intPairing_wallNormal_single e (deriv γ t)
    refine step _ _ (hd e) hz (fun h0 => htrans ?_) hp
      (fun s => (0 < γ s f ↔ 0 < γ t f) ∧ (0 < γ s e + γ s f ↔ 0 < γ t e + γ t f))
      ((hkeep _ (hd f).continuousAt hf).and (hkeep _ hd3.continuousAt (by simpa [hz] using hf)))
      fun s s' hs hs' hl hr => potential_lineWall_left h v hl hr (hs.1.trans hs'.1.symm) ?_
    · exact hp.trans h0
    · rw [hs'.2, hs'.1, hz, zero_add]
  · have hz : γ t f = 0 := (mem_lineWall_support h).1 hsupp
    have he : γ t e ≠ 0 := fun h0 => hne ⟨h0, hz⟩
    have hp := intPairing_wallNormal_single f (deriv γ t)
    refine step _ _ (hd f) hz (fun h0 => htrans ?_) hp
      (fun s => (0 < γ s e ↔ 0 < γ t e) ∧ (0 < γ s e + γ s f ↔ 0 < γ t e + γ t f))
      ((hkeep _ (hd e).continuousAt he).and (hkeep _ hd3.continuousAt (by simpa [hz] using he)))
      fun s s' hs hs' hl hr => potential_lineWall_right h v hl hr (hs.1.trans hs'.1.symm) ?_
    · exact hp.trans h0
    · rw [hs.2, hs.1, hz, add_zero]
  · obtain ⟨hz, hge⟩ := (mem_rayWall_support h).1 hsupp
    have hep : 0 < γ t e := lt_of_le_of_ne hge fun h0 => hne ⟨h0.symm, by linarith⟩
    have hfn : γ t f < 0 := by linarith
    have hp := intPairing_rayNormal (e := e) (f := f) (deriv γ t)
    refine step _ _ hd3 hz (fun h0 => htrans ?_) hp (fun s => 0 < γ s e ∧ γ s f < 0)
      ((continuousAt_const.eventually_lt (hd e).continuousAt hep).and
        ((hd f).continuousAt.eventually_lt continuousAt_const hfn))
      fun s s' hs hs' hl hr => potential_rayWall h v hl hr hs.1 hs'.1 hs.2 hs'.2
    exact hp.trans h0

/-! ### The cluster diagram -/

omit [DecidableEq ι] in
/-- Without multipliers rescaling changes nothing. -/
theorem rescale_const_one (W : Wall B ℚ) : W.rescale (fun _ => 1) = W := by
  have hs : (W.rescale fun _ => 1).series = W.series := by
    rw [Wall.rescale_series, OneExchangeable.rescaleExponent_const_one, ← Nat.cast_one,
      ratPower_natCast W.series_constantCoeff, pow_one]
  cases W
  simp only [Wall.rescale] at hs ⊢
  simp [hs]

/-- **The three walls form a cluster diagram.** -/
theorem isClusterDiagram_diagram : (diagram h).IsClusterDiagram fun _ => 1 := by
  refine ⟨OneExchangeable.hasMultipliers_const_one, ?_, fun j => ?_, ?_⟩
  · refine ScatteringDiagram.isConsistent_of_isQuantumConsistent_rescale
      OneExchangeable.hasMultipliers_const_one ?_
    have heq : (diagram h).rescale (fun _ => 1) = diagram h := by
      have hw : ((diagram h).rescale fun _ => 1).walls = (diagram h).walls := by
        change Wall.rescale (fun _ => 1) '' (diagram h).walls = _
        simp [rescale_const_one]
      revert hw
      generalize (diagram h).rescale (fun _ => 1) = 𝔈
      generalize diagram h = 𝔇
      cases 𝔈
      cases 𝔇
      rintro rfl
      rfl
    rw [heq]
    exact isQuantumConsistent_diagram h 1
  · rcases h.cover j with rfl | rfl
    · exact ⟨lineWall h j, Or.inl rfl, rfl, rfl, rfl⟩
    · exact ⟨lineWall h j, Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
  · rintro W (rfl | rfl | rfl) hW
    · exact absurd ⟨rfl, rfl, rfl⟩ (hW e)
    · exact absurd ⟨rfl, rfl, rfl⟩ (hW f)
    · intro hin
      obtain ⟨-, hge⟩ := (mem_rayWall_support h).1 hin
      have h1 : wallExponent B (rayWall h).normal e = -1 := by
        rw [(h.wallExponent_apply _).1]
        simp [rayWall, rayNormal, h.ne.symm]
      simp [h1] at hge
      linarith

include h in
/-- **A cluster diagram exists** for two exchangeable indices joined by one arrow. -/
theorem exists_isClusterDiagram :
    ∃ 𝔇 : ScatteringDiagram B ℚ, 𝔇.IsClusterDiagram fun _ => 1 :=
  ⟨diagram h, isClusterDiagram_diagram h⟩

end GarsideBaxter.TwoExchangeable

end
