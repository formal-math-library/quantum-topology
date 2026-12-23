/-
Maps of a product with the plane which keep the three sectors of a trisection.
-/
import Canon.Lemmas.Trisection.SphereTrisection
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Maps that keep the three sectors

Near a point of its central surface a trisection is the product of a vector space `V` with the
three sectors `Trisection.sector c` of the plane.  A small perturbation `id + g` of the identity
of `V × ℝ²` keeps each of the three products as soon as the plane part of `g` is parallel to the
ray at every point over a ray between two sectors.  This is the criterion by which all cut-off
constructions near the central surface are checked.

## Main results

* `HandleCalculus.KeepsRays`, `HandleCalculus.KeepsSectors`: the two conditions.
* `HandleCalculus.keepsSectors_id_add`: the criterion.
-/

open Set Function Metric Trisection Trisection.SphereTrisection
open scoped NNReal Real Topology

noncomputable section

namespace HandleCalculus

/-- The ray between the sectors `c + 2` and `c`. -/
def ray (c : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) := sector (c + 2) ∩ sector c

/-- The unit vector along the ray `c`. -/
def rayDir (c : Fin 3) : EuclideanSpace ℝ (Fin 2) := polar 1 (startAngle c)

theorem norm_rayDir (c : Fin 3) : ‖rayDir c‖ = 1 := norm_polar zero_le_one _

theorem polar_eq_smul_rayDir (c : Fin 3) (r : ℝ) : polar r (startAngle c) = r • rayDir c := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rayDir, polar]

theorem mem_ray {c : Fin 3} {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ ray c ↔ ∃ r : ℝ, 0 ≤ r ∧ w = r • rayDir c := by
  simp only [← polar_eq_smul_rayDir]
  exact mem_ray_iff c w

theorem smul_rayDir_mem_ray (c : Fin 3) {r : ℝ} (hr : 0 ≤ r) : r • rayDir c ∈ ray c :=
  mem_ray.2 ⟨r, hr, rfl⟩

theorem zero_mem_ray (c : Fin 3) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ray c :=
  mem_ray.2 ⟨0, le_rfl, (zero_smul ℝ _).symm⟩

theorem smul_mem_ray {c : Fin 3} {w : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ ray c) : t • w ∈ ray c := by
  obtain ⟨r, hr, rfl⟩ := mem_ray.1 hw
  exact mem_ray.2 ⟨t * r, mul_nonneg ht hr, smul_smul t r _⟩

theorem continuous_side (c : Fin 3) : Continuous (side c) := by
  unfold side
  fun_prop

/-- A point of a sector on neither of its sides lies inside the sector. -/
theorem side_pos_of_notMem_ray {c : Fin 3} {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ sector c)
    (h₁ : w ∉ ray c) (h₂ : w ∉ ray (c + 1)) : 0 < side c w ∧ side (c + 1) w < 0 := by
  obtain ⟨a, b⟩ := (mem_sector_iff c w).1 hw
  have hsum : side c w + side (c + 1) w + side (c + 2) w = 0 := by
    have := side_sum w
    fin_cases c <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at * <;>
      linarith
  refine ⟨a.lt_of_ne fun h => h₁ ⟨(mem_sector_iff _ w).2 ⟨?_, ?_⟩, hw⟩,
    b.lt_of_ne fun h => h₂ ⟨?_, (mem_sector_iff _ w).2 ⟨?_, ?_⟩⟩⟩
  · linarith
  · rw [show c + 2 + 1 = c by fin_cases c <;> rfl]; exact h.ge
  · rwa [show c + 1 + 2 = c by fin_cases c <;> rfl]
  · exact h.ge
  · rw [show c + 1 + 1 = c + 2 by fin_cases c <;> rfl]; linarith

/-- A connected set of the plane which avoids the rays lies in a sector as soon as it meets it. -/
theorem subset_sector_of_isPreconnected {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsPreconnected A) (hray : ∀ c, ∀ w ∈ A, w ∉ ray c) {c : Fin 3}
    (hne : (A ∩ sector c).Nonempty) : A ⊆ sector c := by
  have hopen : IsOpen {w | 0 < side c w ∧ side (c + 1) w < 0} :=
    (isOpen_lt continuous_const (continuous_side c)).inter
      (isOpen_lt (continuous_side (c + 1)) continuous_const)
  have hclosed : IsClosed (sector c) := by
    rw [show sector c = {w | 0 ≤ side c w ∧ side (c + 1) w ≤ 0} from
      Set.ext fun w => mem_sector_iff c w]
    exact (isClosed_le continuous_const (continuous_side c)).inter
      (isClosed_le (continuous_side (c + 1)) continuous_const)
  by_contra hsub
  obtain ⟨y, hyA, hy⟩ := not_subset.1 hsub
  obtain ⟨x, hxA, hx⟩ := hne
  obtain ⟨z, -, hz, hz'⟩ := hA _ _ hopen hclosed.isOpen_compl
    (fun w hw => (em (w ∈ sector c)).imp
      (fun h => side_pos_of_notMem_ray h (hray c w hw) (hray (c + 1) w hw)) fun h => h)
    ⟨x, hxA, side_pos_of_notMem_ray hx (hray c x hxA) (hray (c + 1) x hxA)⟩ ⟨y, hyA, hy⟩
  exact hz' ((mem_sector_iff c z).2 ⟨hz.1.le, hz.2.le⟩)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Over every ray the plane part of the displacement `g` is parallel to the ray; in particular
it vanishes over the origin of the plane. -/
def KeepsRays (g : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ p c, p.2 ∈ ray c → ∃ a : ℝ, (g p).2 = a • p.2

/-- The map `h` keeps the products with the three sectors and their complements. -/
def KeepsSectors (h : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ c p, (h p).2 ∈ sector c ↔ p.2 ∈ sector c

variable {g : V × EuclideanSpace ℝ (Fin 2) → V × EuclideanSpace ℝ (Fin 2)} {K : ℝ≥0}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem KeepsRays.snd_eq_zero (hg : KeepsRays g) (x : V) : (g (x, 0)).2 = 0 := by
  obtain ⟨a, ha⟩ := hg (x, 0) 0 (zero_mem_ray 0)
  simpa using ha

theorem KeepsRays.smul (hg : KeepsRays g) (t : ℝ) : KeepsRays (t • g) := fun p c hp => by
  obtain ⟨a, ha⟩ := hg p c hp
  exact ⟨t * a, by simp [ha, mul_smul]⟩

omit [NormedSpace ℝ V] in
/-- Over a ray the plane part of a contracting displacement is a small multiple of the point. -/
theorem KeepsRays.exists_abs_mul_le (hg : KeepsRays g) (hK : LipschitzWith K g)
    {p : V × EuclideanSpace ℝ (Fin 2)} {c : Fin 3} (hp : p.2 ∈ ray c) :
    ∃ a : ℝ, (g p).2 = a • p.2 ∧ |a| ≤ K := by
  obtain ⟨a, ha⟩ := hg p c hp
  rcases eq_or_ne p.2 0 with h | h
  · exact ⟨0, by rw [ha, h]; simp, by simp⟩
  · refine ⟨a, ha, ?_⟩
    have h1 : ‖(g p).2 - (g (p.1, 0)).2‖ ≤ K * ‖p.2‖ := by
      refine (norm_snd_le (g p - g (p.1, 0))).trans ((hK.norm_sub_le _ _).trans ?_)
      simp [Prod.norm_def]
    rw [hg.snd_eq_zero, sub_zero, ha, norm_smul, Real.norm_eq_abs] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 h)

omit [NormedSpace ℝ V] in
/-- The perturbed identity carries each ray product onto itself. -/
theorem snd_id_add_mem_ray_iff [CompleteSpace V] (hg : KeepsRays g) (hK : LipschitzWith K g)
    (hK1 : K ≤ 1 / 2) (p : V × EuclideanSpace ℝ (Fin 2)) (c : Fin 3) :
    (p + g p).2 ∈ ray c ↔ p.2 ∈ ray c := by
  have hK' : (K : ℝ) ≤ 1 / 2 := by exact_mod_cast hK1
  constructor
  · intro hy
    obtain ⟨r, hr, hy⟩ := mem_ray.1 hy
    let R : ℝ := 2 * r
    let S : Set (V × EuclideanSpace ℝ (Fin 2)) :=
      univ ×ˢ ((fun s : ℝ => s • rayDir c) '' Icc 0 R)
    have hS : IsClosed S :=
      isClosed_univ.prod (isCompact_Icc.image (by fun_prop)).isClosed
    have hT : MapsTo (fun q => p + g p - g q) S S := by
      rintro q ⟨-, s, hs, hq⟩
      obtain ⟨a, ha, hle⟩ := hg.exists_abs_mul_le hK (p := q) (c := c)
        (by rw [← hq]; exact smul_rayDir_mem_ray c hs.1)
      refine ⟨mem_univ _, r - a * s, ?_, ?_⟩
      · have h1 : |a * s| ≤ r := by
          rw [abs_mul, abs_of_nonneg hs.1]
          calc |a| * s ≤ (1 / 2) * (2 * r) := mul_le_mul (hle.trans hK') hs.2 hs.1 (by norm_num)
            _ = r := by ring
        exact ⟨by linarith [le_abs_self (a * s)], by linarith [neg_abs_le (a * s)]⟩
      · simp only [Prod.snd_sub, hy, ha, ← hq]
        module
    have hS0 : ((0 : V), (0 : EuclideanSpace ℝ (Fin 2))) ∈ S :=
      ⟨mem_univ _, 0, ⟨le_rfl, mul_nonneg zero_le_two hr⟩, zero_smul ℝ _⟩
    have hc : ContractingWith K (hT.restrict (fun q => p + g p - g q) S S) :=
      ⟨hK1.trans_lt (by norm_num), LipschitzWith.of_dist_le_mul fun a b => by
        simp only [Subtype.dist_eq, MapsTo.restrict, Subtype.map, dist_eq_norm]
        rw [sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm, ← dist_eq_norm]
        exact hK.dist_le_mul _ _⟩
    have : CompleteSpace S := hS.completeSpace_coe
    have : Nonempty S := ⟨⟨_, hS0⟩⟩
    obtain ⟨q, hq⟩ : ∃ q : S, IsFixedPt (hT.restrict (fun q => p + g p - g q) S S) q :=
      ⟨hc.fixedPoint, hc.fixedPoint_isFixedPt⟩
    have e : p + g p - g q = (q : V × EuclideanSpace ℝ (Fin 2)) := congrArg Subtype.val hq
    have e' : p = (q : V × EuclideanSpace ℝ (Fin 2)) := by
      by_contra hne
      have h1 : ‖p - q‖ ≤ K * ‖p - q‖ := by
        refine le_trans (le_of_eq ?_) (hK.norm_sub_le p q)
        rw [← norm_neg]
        congr 1
        conv_lhs => rw [← e]
        abel
      nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]
    obtain ⟨-, s, hs, hqs⟩ := q.2
    rw [e', ← hqs]
    exact smul_rayDir_mem_ray c hs.1
  · intro hp
    obtain ⟨a, ha, hle⟩ := hg.exists_abs_mul_le hK hp
    rw [Prod.snd_add, ha, show p.2 + a • p.2 = (1 + a) • p.2 by module]
    exact smul_mem_ray (by linarith [(abs_le.1 hle).1]) hp

/-- **The criterion.**  A perturbation of the identity by a contraction of ratio at most `1/2`
whose plane part is parallel to the rays keeps the three sectors. -/
theorem keepsSectors_id_add [CompleteSpace V] (hg : KeepsRays g) (hK : LipschitzWith K g)
    (hK1 : K ≤ 1 / 2) : KeepsSectors fun p => p + g p := by
  have hK' : (K : ℝ) ≤ 1 / 2 := by exact_mod_cast hK1
  intro c p
  by_cases hp : ∃ d, p.2 ∈ ray d
  · obtain ⟨d, hd⟩ := hp
    obtain ⟨a, ha, hle⟩ := hg.exists_abs_mul_le hK hd
    rw [Prod.snd_add, ha, show p.2 + a • p.2 = (1 + a) • p.2 by module]
    exact smul_mem_sector (by linarith [(abs_le.1 hle).1]) c p.2
  · have hray : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, (p + t • g p).2 ∉ ray d := fun d t ht h => by
      have hlip : LipschitzWith K (t • g) := LipschitzWith.of_dist_le_mul fun a b => by
        rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (hK.dist_le_mul a b)
      exact hp ⟨d, (snd_id_add_mem_ray_iff (hg.smul t) hlip hK1 p d).1 h⟩
    let A : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ => (p + t • g p).2) '' Icc 0 1
    have hA : IsPreconnected A := isPreconnected_Icc.image _ (by fun_prop)
    have h0 : p.2 ∈ A := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have h1 : (p + g p).2 ∈ A := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hAr : ∀ d, ∀ w ∈ A, w ∉ ray d := by
      rintro d _ ⟨t, ht, rfl⟩
      exact hray d t ht
    exact ⟨fun h => subset_sector_of_isPreconnected hA hAr ⟨_, h1, h⟩ h0,
      fun h => subset_sector_of_isPreconnected hA hAr ⟨_, h0, h⟩ h1⟩

end HandleCalculus
