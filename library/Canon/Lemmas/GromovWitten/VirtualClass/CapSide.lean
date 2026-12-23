/-
One side of a curve that is cut along circles is completed by discs.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.SphereDisc
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Cap
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Count
import Canon.Lemmas.StableMappingClass.Moduli.Compact.RingCover

/-!
# One side of a curve that is cut

Let the part of a nodal curve with a map `f` to the sphere that lies over `R⁻¹ < |f| < R` be a union
of annuli with parameters `u` in which `f` is `u ^ (-μ i)`.  The part over `|f| < R` is completed by
the discs that these parameters fill.  This gives a polar map with roots.

## Main definitions

* `GromovWitten.rootRing`: the numbers whose `m`-th power lies in the annulus `R⁻¹ < |z| < R`.
* `GromovWitten.IsRingCover`: the parameters of the annuli over `R⁻¹ < |f| < R`.

## Main results

* `GromovWitten.exists_polarMap`: the part over `|f| < R` is that of a polar map.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ}

/-- The numbers whose `m`-th power has an absolute value between `R⁻¹` and `R`. -/
def rootRing (m : ℕ) (R : ℝ) : Set ℂ :=
  {u | u ∈ rootDisc m R ∧ u⁻¹ ∈ rootDisc m R ∧ u ≠ 0}

/-- The disc of the roots has the radius `R ^ m⁻¹`. -/
theorem mul_mem_rootDisc_iff {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R) {u : ℂ} :
    ((R ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) * u ∈ rootDisc m R ↔ ‖u‖ < 1 := by
  rw [rootDisc, mem_ofPred, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_pow, Real.rpow_inv_natCast_pow hR.le hm.ne', mul_lt_iff_lt_one_right hR,
    pow_lt_one_iff_of_nonneg (norm_nonneg _) hm.ne']

/-- The annulus of the roots has the radii `R ^ (-m⁻¹)` and `R ^ m⁻¹`. -/
theorem mul_mem_rootRing_iff {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R) {u : ℂ} :
    ((R ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) * u ∈ rootRing m R ↔ u ∈ ring ((R ^ 2)⁻¹ ^ ((m : ℝ)⁻¹)) 1 := by
  have h2 := pow_mem_ring_iff_rpow hm (a := (R ^ 2)⁻¹) (by positivity) zero_le_one u
  rw [Real.one_rpow] at h2
  rw [← h2, rootRing, mem_ofPred, mul_mem_rootDisc_iff hm hR, ring, mem_ofPred, norm_pow,
    pow_lt_one_iff_of_nonneg (norm_nonneg _) hm.ne']
  constructor
  · rintro ⟨h1, h3, h4⟩
    refine ⟨?_, h1⟩
    have hu : 0 < ‖u‖ := norm_pos_iff.2 (right_ne_zero_of_mul h4)
    rw [rootDisc, mem_ofPred, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_pow, mul_pow, Real.rpow_inv_natCast_pow hR.le hm.ne',
      inv_lt_comm₀ (by positivity) hR] at h3
    rw [sq, mul_inv, inv_mul_lt_iff₀ hR]
    exact h3
  · rintro ⟨h1, h3⟩
    have hu : 0 < ‖u‖ ^ m := (by positivity : 0 < (R ^ 2)⁻¹).trans h1
    have hu0 : u ≠ 0 := fun h => by simp [h, hm.ne'] at hu
    refine ⟨h3, ?_, mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hR _).ne') hu0⟩
    rw [rootDisc, mem_ofPred, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_pow, mul_pow, Real.rpow_inv_natCast_pow hR.le hm.ne',
      inv_lt_comm₀ (by positivity) hR]
    rwa [sq, mul_inv, inv_mul_lt_iff₀ hR] at h1

/-- Where the map `u ^ (-m)` on a disc has values in a disc. -/
theorem sphereInv_pow_mem_sphereDisc_iff {m : ℕ} (hm : 0 < m) {R : ℝ} {u : ℂ}
    (hu : u ∈ rootDisc m R) :
    sphereInv ((u ^ m : ℂ) : OnePoint ℂ) ∈ sphereDisc R ↔ u ∈ rootRing m R :=
  (sphereInv_coe_pow_mem hm.ne').trans ⟨fun h => ⟨hu, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩

/-- The part of a curve over `R⁻¹ < |f| < R` is a union of disjoint annuli, with parameters in which
the map `f` is `u ^ (-μ i)`. -/
structure IsRingCover {C : NodalCurve 0} (f : C.carrier → OnePoint ℂ) (μ : Fin n → ℕ) (R : ℝ)
    (B : Fin n → ℂ → C.carrier) : Prop where
  isLocalDiffeomorphAt : ∀ i, ∀ u ∈ rootRing (μ i) R, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (B i) u
  injOn : ∀ i, InjOn (B i) (rootRing (μ i) R)
  disjoint : Pairwise (Disjoint on fun i => B i '' rootRing (μ i) R)
  apply : ∀ i, ∀ u ∈ rootRing (μ i) R, f (B i u) = sphereInv ((u ^ μ i : ℂ) : OnePoint ℂ)
  exists_apply_eq : ∀ x, f x ∈ sphereDisc R → sphereInv (f x) ∈ sphereDisc R →
    ∃ i, x ∈ B i '' rootRing (μ i) R
  toFun_branch : ∀ p, f (C.branch p) ∈ sphereDisc R → sphereInv (f (C.branch p)) ∉ sphereDisc R

/-- The value at a point of an annulus. -/
theorem IsRingCover.apply_eq_coe {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {R : ℝ}
    {B : Fin n → ℂ → C.carrier} (hB : IsRingCover f μ R B) {i : Fin n} {u : ℂ}
    (hu : u ∈ rootRing (μ i) R) : f (B i u) = ((u⁻¹ ^ μ i : ℂ) : OnePoint ℂ) := by
  rw [hB.apply i u hu, sphereInv_coe_of_ne (pow_ne_zero _ hu.2.2), inv_pow]

/-- **One side of a curve that is cut.**  If the part of a curve over `R⁻¹ < |f| < R` is a union of
annuli with parameters in which `f` is `u ^ (-μ i)`, the part over `|f| < R` is embedded in a polar
map, whose roots continue these parameters. -/
theorem exists_polarMap {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hn : ∀ k, f (C.node k).1 = f (C.node k).2) {R : ℝ}
    (hR : 1 < R) (hμ : ∀ i, 0 < μ i) {B : Fin n → ℂ → C.carrier} (hB : IsRingCover f μ R B)
    [Nonempty C.carrier] :
    ∃ (P : PolarMap μ) (D : Fin n → ℂ → P.curve.carrier) (j : P.curve.carrier → C.carrier),
      P.IsRoots R D ∧
      (∀ x, P.toFun x ∈ sphereDisc R → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j x) ∧
      BijOn j {x | P.toFun x ∈ sphereDisc R} {y | f y ∈ sphereDisc R} ∧
      (∀ x, P.toFun x ∈ sphereDisc R → f (j x) = P.toFun x) ∧
      (∀ i, ∀ u ∈ rootRing (μ i) R, j (D i u) = B i u) ∧
      Sym2.map j '' P.curve.nodePairs =
        {z | ∃ k, f (C.node k).1 ∈ sphereDisc R ∧ z = s((C.node k).1, (C.node k).2)} := by
  classical
  have hR0 : 0 < R := one_pos.trans hR
  -- the part to be capped
  let Y : TopologicalSpace.Opens C.carrier :=
    ⟨{x | f x ∈ sphereDisc R}, (isOpen_sphereDisc R).preimage hf.continuous⟩
  set a : Fin n → ℝ := fun i => R ^ ((μ i : ℝ)⁻¹) with ha
  set r : Fin n → ℝ := fun i => (R ^ 2)⁻¹ ^ ((μ i : ℝ)⁻¹) with hr
  set s : Fin n → ℝ := fun i => R⁻¹ ^ ((μ i : ℝ)⁻¹) with hs
  have hring : ∀ i (u : ℂ), (a i : ℂ) * u ∈ rootRing (μ i) R ↔ u ∈ ring (r i) 1 := fun i u =>
    mul_mem_rootRing_iff (hμ i) hR0
  have hBY : ∀ i, ∀ u ∈ ring (r i) 1, B i (a i * u) ∈ Y := fun i u hu => by
    have h := (hring i u).2 hu
    change f _ ∈ sphereDisc R
    rw [hB.apply_eq_coe h, coe_mem_sphereDisc, norm_pow]
    exact h.2.1
  have hrs : ∀ i, r i < s i := fun i =>
    Real.rpow_lt_rpow (by positivity) (inv_strictAnti₀ hR0 (lt_self_pow₀ hR one_lt_two))
      (inv_pos.2 (Nat.cast_pos.2 (hμ i)))
  have hs1 : ∀ i, s i < 1 := fun i =>
    Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR) (inv_pos.2 (Nat.cast_pos.2 (hμ i)))
  have hs0 : ∀ i, 0 < s i := fun i => by positivity
  have hΦ : ∀ i (u : ℂ), ∃ y : Y, u ∈ ring (r i) 1 → (y : C.carrier) = B i (a i * u) := by
    intro i u
    by_cases h : u ∈ ring (r i) 1
    · exact ⟨⟨_, hBY i u h⟩, fun _ => rfl⟩
    · refine ⟨⟨_, hBY i (s i) ?_⟩, fun h' => absurd h' h⟩
      simpa [ring, abs_of_pos (hs0 i)] using And.intro (hrs i) (hs1 i)
  choose Φ hΦ using hΦ
  have hsc : ∀ i, (a i : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (Real.rpow_pos_of_pos hR0 _).ne'
  have hΦd : ∀ i, ∀ u ∈ ring (r i) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Φ i) u := by
    intro i u hu
    refine isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val Y _) ?_
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := B i ∘ fun v : ℂ => (a i : ℂ) * v) (IsLocalDiffeomorphAt.comp 𝓘(ℂ) C.carrier
        (isLocalDiffeomorphAt_of_deriv_ne_zero (h := fun v => (a i : ℂ) * v)
          (Eventually.of_forall fun v => contDiffAt_const.mul contDiffAt_id) (by simpa using hsc i))
        (hB.isLocalDiffeomorphAt i _ ((hring i u).2 hu))) ?_
    filter_upwards [(isOpen_ring _ _).mem_nhds hu] with v hv using (hΦ i v hv).symm
  have hΦi : ∀ i, InjOn (Φ i) (ring (r i) 1) := fun i u hu v hv h => by
    have h1 := hΦ i u hu
    rw [h, hΦ i v hv] at h1
    exact mul_left_cancel₀ (hsc i)
      (hB.injOn i ((hring i u).2 hu) ((hring i v).2 hv) h1.symm)
  have hΦdisj : Pairwise (Disjoint on fun i => Φ i '' ring (r i) 1) := fun i k hik => by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
    refine disjoint_left.1 (hB.disjoint hik) ⟨_, (hring i u).2 hu, rfl⟩ ⟨_, (hring k v).2 hv, ?_⟩
    rw [← hΦ k v hv, h, hΦ i u hu]
  have hΦf : ∀ i, ∀ u ∈ ring (r i) 1, f (Φ i u) = ((((a i : ℂ) * u)⁻¹ ^ μ i : ℂ) : OnePoint ℂ) :=
    fun i u hu => by rw [hΦ i u hu, hB.apply_eq_coe ((hring i u).2 hu)]
  have hval : ∀ i (u : ℂ), ‖((a i : ℂ) * u)⁻¹ ^ μ i‖ = (R * ‖u‖ ^ μ i)⁻¹ := fun i u => by
    rw [norm_pow, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_pow, mul_pow, Real.rpow_inv_natCast_pow hR0.le (hμ i).ne']
  have hspow : ∀ i, s i ^ μ i = R⁻¹ := fun i =>
    Real.rpow_inv_natCast_pow (inv_pos.2 hR0).le (hμ i).ne'
  have hone : ∀ i, ∀ u ∈ ring (r i) 1, (‖((a i : ℂ) * u)⁻¹ ^ μ i‖ < 1 ↔ s i < ‖u‖) ∧
      (‖((a i : ℂ) * u)⁻¹ ^ μ i‖ ≤ 1 ↔ s i ≤ ‖u‖) := fun i u hu => by
    have hu0 : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hu.1
    have h1 := pow_lt_pow_iff_left₀ (hs0 i).le hu0.le (hμ i).ne'
    have h2 := pow_le_pow_iff_left₀ (hs0 i).le hu0.le (hμ i).ne'
    rw [hspow, inv_lt_iff_one_lt_mul₀' hR0] at h1
    rw [hspow, inv_le_iff_one_le_mul₀' hR0] at h2
    rw [hval, inv_lt_one₀ (by positivity), inv_le_one₀ (by positivity)]
    exact ⟨h1, h2⟩
  -- what lies over the annulus
  have hann : ∀ y : Y, sphereInv (f y) ∈ sphereDisc R → ∃ i, ∃ u ∈ ring (r i) 1, Φ i u = y :=
    fun y hy => by
      obtain ⟨i, u, hu, hui⟩ := hB.exists_apply_eq y y.2 hy
      have hu' : (a i : ℂ)⁻¹ * u ∈ ring (r i) 1 := by rwa [← hring, mul_inv_cancel_left₀ (hsc i)]
      exact ⟨i, _, hu', Subtype.ext ((hΦ i _ hu').trans (by rwa [mul_inv_cancel_left₀ (hsc i)]))⟩
  have hout : ∀ y : Y, f y ∉ sphereDisc 1 → ∃ i, ∃ u ∈ ring (r i) 1, Φ i u = y := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := y.2
    have hz1 : 1 ≤ ‖z‖ := not_lt.1 fun h => hy (by rw [← hzy, coe_mem_sphereDisc]; exact h)
    refine hann y ?_
    rw [← hzy, sphereInv_coe_of_ne (norm_pos_iff.1 (one_pos.trans_le hz1)), coe_mem_sphereDisc,
      norm_inv]
    exact (inv_le_one_of_one_le₀ hz1).trans_lt hR
  have hΦo : ∀ i, IsOpen (Φ i '' ring (r i) 1) := fun i => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨u, hu, rfl⟩
    have h : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω (Φ i) (ring (r i) 1) := fun v => hΦd i v v.2
    rw [← h.isLocalHomeomorphOn.map_nhds_eq hu]
    exact image_mem_map ((isOpen_ring _ _).mem_nhds hu)
  have hclosed : ∀ i, IsClosed (Φ i '' {u | r i < ‖u‖ ∧ ‖u‖ ≤ s i}) := fun i => by
    have h : Φ i '' {u | r i < ‖u‖ ∧ ‖u‖ ≤ s i} =
        {y : Y | f y ∉ sphereDisc 1} ∩ (⋃ k ∈ ({i}ᶜ : Set (Fin n)), Φ k '' ring (r k) 1)ᶜ := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu1 : u ∈ ring (r i) 1 := ⟨hu.1, hu.2.trans_lt (hs1 i)⟩
        refine ⟨?_, fun h => ?_⟩
        · rw [mem_ofPred, hΦf i u hu1, coe_mem_sphereDisc, (hone i u hu1).1]
          exact hu.2.not_gt
        · obtain ⟨k, hk, hku⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hΦdisj hk) hku ⟨u, hu1, rfl⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨k, u, hu, rfl⟩ := hout y h1
        obtain rfl : k = i := by
          by_contra hk
          exact h2 (mem_iUnion₂.2 ⟨k, hk, u, hu, rfl⟩)
        rw [mem_ofPred, hΦf k u hu, coe_mem_sphereDisc, (hone k u hu).1, not_lt] at h1
        exact ⟨u, ⟨hu.1, h1⟩, rfl⟩
    rw [h]
    exact (((isOpen_sphereDisc 1).preimage (hf.continuous.comp continuous_subtype_val)
      ).isClosed_compl).inter (isOpen_biUnion fun k _ => hΦo k).isClosed_compl
  have hcpt : IsCompact (⋃ i, Φ i '' ring (r i) (s i))ᶜ := by
    have h : (⋃ i, Φ i '' ring (r i) (s i))ᶜ =
        (Subtype.val : Y → C.carrier) ⁻¹' (f ⁻¹' ((↑) '' closedBall (0 : ℂ) 1)) := by
      ext y
      obtain ⟨z, hz, hzy⟩ := y.2
      rw [mem_compl_iff, mem_preimage, mem_preimage, ← hzy, OnePoint.coe_injective.mem_set_image,
        mem_closedBall_zero_iff, not_iff_comm, not_le]
      constructor
      · intro h1
        obtain ⟨i, u, hu, rfl⟩ := hout y (by rw [← hzy, coe_mem_sphereDisc]; exact h1.not_gt)
        rw [hΦf i u hu, OnePoint.coe_eq_coe] at hzy
        rw [hzy, ← not_le, (hone i u hu).2, not_le] at h1
        exact mem_iUnion.2 ⟨i, u, ⟨hu.1, h1⟩, rfl⟩
      · intro h1
        obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 h1
        have hu1 : u ∈ ring (r i) 1 := ⟨hu.1, hu.2.trans (hs1 i)⟩
        rw [hΦf i u hu1, OnePoint.coe_eq_coe] at hzy
        rw [hzy, ← not_le, (hone i u hu1).2, not_le]
        exact hu.2
    rw [h, Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact (((isCompact_closedBall (0 : ℂ) 1).image continuous_coe).isClosed.preimage
        hf.continuous).isCompact
    · rw [Subtype.range_coe]
      exact preimage_mono (image_mono (closedBall_subset_ball hR))
  obtain ⟨X, _, _, _, _, j₀, c, hj₀, hj₀d, hc, hcd, hcΦ, hcov, hcn⟩ :=
    exists_capped r s (fun i => by positivity) hrs hs1 Φ hΦd hΦi hΦdisj hclosed hcpt
  have hrpos : ∀ i, 0 < r i := fun i => by positivity
  have hball : ∀ i (u : ℂ), ‖u‖ < 1 → u ∈ (c i).target := fun i u hu =>
    (hc i).2.symm ▸ mem_ball_zero_iff.2 hu
  have hcases : ∀ i (u : ℂ), ‖u‖ < 1 → u ∈ ring (r i) 1 ∨ (c i).symm u ∉ range j₀ := fun i u hu =>
    (lt_or_ge (r i) ‖u‖).imp (fun h => ⟨h, hu⟩) (hcn i u)
  have hsource : ∀ i, ∀ x ∈ (c i).source, ∃ u : ℂ, ‖u‖ < 1 ∧ (c i).symm u = x := fun i x hx =>
    ⟨c i x, mem_ball_zero_iff.1 ((hc i).2 ▸ (c i).map_source hx), (c i).left_inv hx⟩
  -- the map on the capped surface
  let F : X → OnePoint ℂ := fun x =>
    if h : ∃ y, j₀ y = x then f h.choose else
      if h' : ∃ i, x ∈ (c i).source then
        sphereInv ((((a h'.choose : ℂ) * c h'.choose x) ^ μ h'.choose : ℂ) : OnePoint ℂ) else ∞
  have hF1 : ∀ y, F (j₀ y) = f y := fun y => by
    have h : ∃ y', j₀ y' = j₀ y := ⟨y, rfl⟩
    simp only [F, dif_pos h]
    rw [hj₀.injective h.choose_spec]
  have hF2 : ∀ i (u : ℂ), ‖u‖ < 1 →
      F ((c i).symm u) = sphereInv ((((a i : ℂ) * u) ^ μ i : ℂ) : OnePoint ℂ) := fun i u hu => by
    rcases hcases i u hu with h | h
    · rw [hcΦ i u h, hF1, hΦ i u h, hB.apply i _ ((hring i u).2 h)]
    · have hs : (c i).symm u ∈ (c i).source := (c i).map_target (hball i u hu)
      have h' : ∃ k, (c i).symm u ∈ (c k).source := ⟨i, hs⟩
      have hi : h'.choose = i := by
        by_contra hne
        exact disjoint_left.1 (hcd hne) h'.choose_spec hs
      simp only [F, dif_neg (show ¬ ∃ y, j₀ y = (c i).symm u from h), dif_pos h']
      rw [hi, (c i).right_inv (hball i u hu)]
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := fun x => by
    rcases (hcov.symm.subset (mem_univ x) : x ∈ range j₀ ∪ ⋃ i, (c i).source) with h | h
    · obtain ⟨y, rfl⟩ := h
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => f ((hj₀d y).localInverse z : C.carrier))
          (j₀ y) := by
        refine MDifferentiableAt.comp (I' := 𝓘(ℂ)) (j₀ y) (hf _) ?_
        exact MDifferentiableAt.comp (I' := 𝓘(ℂ)) (j₀ y)
          ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp) _)
          ((hj₀d y).localInverse_contMDiffAt.mdifferentiableAt (by simp))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(hj₀d y).localInverse_eventuallyEq_right] with z hz
      rw [← hF1]
      exact congrArg F hz.symm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (fun z => chartInfty.symm (((a i : ℂ) * c i z) ^ μ i)) x := by
        refine MDifferentiableAt.comp (I' := 𝓘(ℂ)) x
          (((contMDiffOn_symm_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
            (IsManifold.subset_maximalAtlas (Or.inr rfl : chartInfty ∈ atlas ℂ (OnePoint ℂ)))
              ).contMDiffAt ?_).mdifferentiableAt (by simp)) ?_
        · exact (by simp [chartInfty, chartZero_target] : chartInfty.target = univ) ▸ univ_mem
        · exact MDifferentiableAt.comp (I' := 𝓘(ℂ)) (g := fun w : ℂ => ((a i : ℂ) * w) ^ μ i)
            (f := c i) x (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))
              ((contMDiffAt_of_mem_maximalAtlas (n := ω) (hc i).1 hi).mdifferentiableAt (by simp))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(c i).open_source.mem_nhds hi] with z hz
      have hz1 := (c i).map_source hz
      rw [(hc i).2, mem_ball_zero_iff] at hz1
      rw [← (c i).left_inv hz, hF2 i _ hz1, (c i).right_inv (hball i _ hz1)]
      rfl
  -- the nodes over the part
  let K := {k : Fin C.nodes // f (C.node k).1 ∈ sphereDisc R}
  let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  have hK2 : ∀ k : K, f (C.node k).2 ∈ sphereDisc R := fun k => hn k.1 ▸ k.2
  let node : Fin (Fintype.card K) → X × X := fun l =>
    (j₀ ⟨(C.node (e l)).1, (e l).2⟩, j₀ ⟨(C.node (e l)).2, hK2 (e l)⟩)
  have hbranch : ∀ p : Fin (Fintype.card K) × Bool, ∃ h : C.branch ((e p.1 : Fin C.nodes), p.2) ∈ Y,
      (if p.2 then (node p.1).2 else (node p.1).1) = j₀ ⟨_, h⟩ := by
    rintro ⟨l, _ | _⟩
    · exact ⟨(e l).2, rfl⟩
    · exact ⟨hK2 (e l), rfl⟩
  have hmark : ∀ i, (c i).symm 0 ∉ range j₀ := fun i => hcn i 0 (by simpa using (hrpos i).le)
  have hmarks : ∀ i, (c i).symm 0 ∈ (c i).source := fun i => (c i).map_target (hball i 0 (by simp))
  let P : PolarMap μ :=
    { curve :=
        { carrier := X
          nodes := Fintype.card K
          node := node
          mark := fun i => (c i).symm 0
          injective_branch := fun p q hpq => by
            obtain ⟨hp, hp'⟩ := hbranch p
            obtain ⟨hq, hq'⟩ := hbranch q
            have h := congrArg Subtype.val (hj₀.injective (hp'.symm.trans (hpq.trans hq')))
            have h1 := Prod.ext_iff.1 (C.injective_branch h)
            exact Prod.ext (e.injective (Subtype.ext h1.1)) h1.2
          injective_mark := fun i k hik => by
            by_contra hne
            exact disjoint_left.1 (hcd hne) (hmarks i)
              ((show (c i).symm 0 = (c k).symm 0 from hik) ▸ hmarks k)
          mark_ne_branch := fun i p h => by
            obtain ⟨hp, hp'⟩ := hbranch p
            exact hmark i ⟨_, (h.trans hp').symm⟩ }
      toFun := F
      mdifferentiable := hF
      toFun_node := fun l =>
        (hF1 ⟨_, (e l).2⟩).trans ((hn _).trans (hF1 ⟨_, hK2 (e l)⟩).symm)
      toFun_eq_infty_iff := fun x => by
        constructor
        · intro hx
          rcases (hcov.symm.subset (mem_univ x) : x ∈ range j₀ ∪ ⋃ i, (c i).source) with h | h
          · obtain ⟨y, rfl⟩ := h
            rw [hF1] at hx
            have hy : f y ∈ sphereDisc R := y.2
            exact absurd (hx ▸ hy) infty_notMem_sphereDisc
          · obtain ⟨i, hi⟩ := mem_iUnion.1 h
            refine ⟨i, ?_⟩
            obtain ⟨u, hu, rfl⟩ := hsource i x hi
            rw [hF2 i u hu, ← sphereInv_zero] at hx
            have h1 := OnePoint.coe_injective
              ((sphereInvHomeomorph.injective hx : _ = ((0 : ℂ) : OnePoint ℂ)))
            rw [(mul_eq_zero.1 (pow_eq_zero_iff (hμ i).ne' |>.1 h1)).resolve_left (hsc i)]
        · rintro ⟨i, rfl⟩
          rw [hF2 i 0 (by simp), mul_zero, zero_pow (hμ i).ne', sphereInv_zero]
      order_mark := fun i => by
        refine order_eq_of_zpow (hc i).1 (hball i 0 (by simp)) (C := (R : ℂ)) (m := μ i)
          (by exact_mod_cast hR0.ne') ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with u hu
        rw [hF2 i u (mem_ball_zero_iff.1 hu), chartInfty_apply, sphereInv_sphereInv, chartZero_coe,
          mul_pow, zpow_natCast, ← Complex.ofReal_pow,
          Real.rpow_inv_natCast_pow hR0.le (hμ i).ne'] }
  -- the roots
  let D : Fin n → ℂ → X := fun i u => (c i).symm ((a i : ℂ)⁻¹ * u)
  have hDa : ∀ i (u : ℂ), D i (a i * u) = (c i).symm u := fun i u => by
    simp only [D, inv_mul_cancel_left₀ (hsc i)]
  have hrd : ∀ i, ∀ u ∈ rootDisc (μ i) R, ∃ v : ℂ, ‖v‖ < 1 ∧ u = a i * v := fun i u hu =>
    ⟨(a i : ℂ)⁻¹ * u, (mul_mem_rootDisc_iff (hμ i) hR0).1 (by rwa [mul_inv_cancel_left₀ (hsc i)]),
      (mul_inv_cancel_left₀ (hsc i) u).symm⟩
  have hDi : ∀ i, D i '' rootDisc (μ i) R = (c i).source := fun i => by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hrd i u hu
      rw [hDa]
      exact (c i).map_target (hball i v hv)
    · intro hx
      obtain ⟨u, hu, rfl⟩ := hsource i x hx
      exact ⟨a i * u, (mul_mem_rootDisc_iff (hμ i) hR0).2 hu, hDa i u⟩
  have hPD : P.IsRoots R D :=
    { isLocalDiffeomorphAt := fun i u hu => by
        obtain ⟨v, hv, rfl⟩ := hrd i u hu
        refine IsLocalDiffeomorphAt.comp 𝓘(ℂ) X (f := fun w => (a i : ℂ)⁻¹ * w) (g := (c i).symm)
          (isLocalDiffeomorphAt_of_deriv_ne_zero
            (Eventually.of_forall fun v => contDiffAt_const.mul contDiffAt_id)
            (by simpa using hsc i)) (isLocalDiffeomorphAt_coord_symm (hc i).1 ?_)
        rw [inv_mul_cancel_left₀ (hsc i)]
        exact hball i v hv
      injOn := fun i u hu v hv h => by
        obtain ⟨u', hu', rfl⟩ := hrd i u hu
        obtain ⟨v', hv', rfl⟩ := hrd i v hv
        rw [hDa, hDa] at h
        rw [(c i).symm.injOn (hball i u' hu') (hball i v' hv') h]
      disjoint := fun i k hik => by
        simp only [onFun]
        rw [hDi, hDi]
        exact hcd hik
      apply_zero := fun i => by simp only [D, mul_zero]; rfl
      toFun_apply := fun i u hu => by
        obtain ⟨v, hv, rfl⟩ := hrd i u hu
        rw [hDa]
        exact hF2 i v hv
      exists_apply_eq := fun x hx => by
        simp only [hDi]
        rcases (hcov.symm.subset (mem_univ x) : x ∈ range j₀ ∪ ⋃ i, (c i).source) with h | h
        · obtain ⟨y, rfl⟩ := h
          obtain ⟨i, u, hu, rfl⟩ := hann y ((congrArg sphereInv (hF1 y)) ▸ hx)
          exact ⟨i, hcΦ i u hu ▸ (c i).map_target (hball i u hu.2)⟩
        · exact mem_iUnion.1 h
      toFun_branch := fun p => by
        obtain ⟨hp, hp'⟩ := hbranch p
        have h1 : P.toFun (P.curve.branch p) = f (C.branch ((e p.1 : Fin C.nodes), p.2)) :=
          (congrArg F hp').trans (hF1 _)
        rw [h1]
        exact hB.toFun_branch _ hp }
  -- the map back
  let j : X → C.carrier := fun x =>
    if h : ∃ y, j₀ y = x then (h.choose : C.carrier) else Classical.arbitrary _
  have hj : ∀ y, j (j₀ y) = y := fun y => by
    have h : ∃ y', j₀ y' = j₀ y := ⟨y, rfl⟩
    simp only [j, dif_pos h]
    rw [hj₀.injective h.choose_spec]
  have hpart : ∀ x, F x ∈ sphereDisc R → ∃ y, j₀ y = x := fun x hx => by
    rcases (hcov.symm.subset (mem_univ x) : x ∈ range j₀ ∪ ⋃ i, (c i).source) with h | h
    · exact h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨u, hu, rfl⟩ := hsource i x hi
      rw [hF2 i u hu, sphereInv_pow_mem_sphereDisc_iff (hμ i)
        ((mul_mem_rootDisc_iff (hμ i) hR0).2 hu), hring] at hx
      exact ⟨_, (hcΦ i u hx).symm⟩
  refine ⟨P, D, j, hPD, fun x hx => ?_, ⟨fun x hx => ?_, fun x hx x' hx' h => ?_, fun y hy => ?_⟩,
    fun x hx => ?_, fun i u hu => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hpart x hx
    exact isLocalDiffeomorphAt_of_comp_right (hj₀d y) (isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorph_subtype_val Y y) (Eventually.of_forall fun z => (hj z).symm))
  · obtain ⟨y, rfl⟩ := hpart x hx
    rw [mem_ofPred, hj]
    exact y.2
  · obtain ⟨y, rfl⟩ := hpart x hx
    obtain ⟨y', rfl⟩ := hpart x' hx'
    rw [hj, hj] at h
    rw [Subtype.ext h]
  · refine ⟨j₀ ⟨y, hy⟩, ?_, hj _⟩
    change F _ ∈ sphereDisc R
    rw [hF1]
    exact hy
  · obtain ⟨y, rfl⟩ := hpart x hx
    rw [hj]
    exact (hF1 y).symm
  · obtain ⟨v, hv, rfl⟩ := hrd i u hu.1
    rw [hring] at hu
    rw [hDa, hcΦ i v hu, hj, hΦ i v hu]
  · ext z
    constructor
    · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨e l, (e l).2, congrArg₂ (fun a b => s(a, b)) (hj _) (hj _)⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨l, hl⟩ := e.surjective ⟨k, hk⟩
      refine ⟨_, ⟨l, rfl⟩, (congrArg₂ (fun a b => s(a, b)) (hj _) (hj _)).trans ?_⟩
      simp only [hl]

end GromovWitten

end
