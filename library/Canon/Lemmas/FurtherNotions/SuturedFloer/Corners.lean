/-
The corners of a region with straight ends.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.FirstStageData
import Canon.Sutured.Floer.DecomposedDiagram

/-!
# The corners of a region with straight ends

In collars in which the edges of a region are lines of constant angle, the region consists of half
strips between neighbouring lines.  If neighbouring lines with the region between them are always of
different kinds, and the region contains no whole end, then these half strips are its corners.

## Main results

* `FurtherNotions.hasCorners_of_straightEnds`: the corners.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter Function Topology Sutured FarFloer.Sutured

noncomputable section

namespace FurtherNotions

/-- The part of an open periodic set of angles around one of its points is an interval. -/
theorem exists_gap {I : Set ℝ} (hI : IsOpen I) (hp : ∀ θ, θ + 2 * Real.pi ∈ I ↔ θ ∈ I)
    (hr : interior (closure I) = I) (hu : I ≠ univ) {θ : ℝ} (hθ : θ ∈ I) :
    ∃ a b, a < θ ∧ θ < b ∧ b < a + 2 * Real.pi ∧ Ioo a b ⊆ I ∧ a ∈ frontier I ∧
      b ∈ frontier I := by
  obtain ⟨θ₀, hθ₀⟩ := (ne_univ_iff_exists_notMem I).1 hu
  have hpk : ∀ (k : ℤ) (θ : ℝ), θ + k * (2 * Real.pi) ∈ I ↔ θ ∈ I := fun k θ => by
    have h : Periodic (fun θ => θ ∈ I) (2 * Real.pi) := fun θ => propext (hp θ)
    exact iff_of_eq (h.int_mul k θ)
  have hc : IsClosed Iᶜ := hI.isClosed_compl
  -- points outside on both sides
  have hex : ∀ x : ℝ, ∃ y ∈ Iᶜ, x ≤ y := fun x => by
    obtain ⟨k, hk⟩ := exists_int_ge ((x - θ₀) / (2 * Real.pi))
    refine ⟨θ₀ + k * (2 * Real.pi), fun h => hθ₀ ((hpk k _).1 h), ?_⟩
    rw [div_le_iff₀ Real.two_pi_pos] at hk
    linarith
  have hex' : ∀ x : ℝ, ∃ y ∈ Iᶜ, y ≤ x := fun x => by
    obtain ⟨k, hk⟩ := exists_int_le ((x - θ₀) / (2 * Real.pi))
    refine ⟨θ₀ + k * (2 * Real.pi), fun h => hθ₀ ((hpk k _).1 h), ?_⟩
    rw [le_div_iff₀ Real.two_pi_pos] at hk
    linarith
  set A := Iᶜ ∩ Iic θ
  set B := Iᶜ ∩ Ici θ
  have hA : sSup A ∈ A := (hc.inter isClosed_Iic).csSup_mem
    (let ⟨y, hy, h⟩ := hex' θ; ⟨y, hy, h⟩) ⟨θ, fun _ h => h.2⟩
  have hB : sInf B ∈ B := (hc.inter isClosed_Ici).csInf_mem
    (let ⟨y, hy, h⟩ := hex θ; ⟨y, hy, h⟩) ⟨θ, fun _ h => h.2⟩
  set a := sSup A
  set b := sInf B
  have haθ : a < θ := lt_of_le_of_ne hA.2 fun h => hA.1 (h ▸ hθ)
  have hbθ : θ < b := lt_of_le_of_ne hB.2 fun h => hB.1 (h ▸ hθ)
  have hab : Ioo a b ⊆ I := fun x hx => by
    by_contra h
    rcases le_total x θ with hxθ | hxθ
    · exact hx.1.not_ge (le_csSup ⟨θ, fun _ h => h.2⟩ ⟨h, hxθ⟩)
    · exact hx.2.not_ge (csInf_le ⟨θ, fun _ h => h.2⟩ ⟨h, hxθ⟩)
  have hcl : Icc a b ⊆ closure I := by
    rw [← closure_Ioo (haθ.trans hbθ).ne]
    exact closure_mono hab
  have hle : b ≤ a + 2 * Real.pi := by
    by_contra h
    exact hA.1 ((hp a).1 (hab ⟨by linarith [Real.pi_pos], not_le.1 h⟩))
  refine ⟨a, b, haθ, hbθ, lt_of_le_of_ne hle fun h => hA.1 ?_, hab,
    ⟨hcl (left_mem_Icc.2 (haθ.trans hbθ).le), by rw [hI.interior_eq]; exact hA.1⟩,
    ⟨hcl (right_mem_Icc.2 (haθ.trans hbθ).le), by rw [hI.interior_eq]; exact hB.1⟩⟩
  -- a single line would have the inside on both sides
  rw [← hr, mem_interior_iff_mem_nhds]
  refine mem_of_superset (Ioo_mem_nhds (show a - 2 * Real.pi < a by linarith [Real.pi_pos])
    (haθ.trans hbθ)) fun x hx => ?_
  rcases le_total a x with hax | hax
  · exact hcl ⟨hax, hx.2.le⟩
  · have h1 : x + 2 * Real.pi ∈ Icc a b := ⟨by linarith [hx.1], by linarith⟩
    have h2 : Continuous fun x : ℝ => x - 2 * Real.pi := by fun_prop
    have h3 := map_mem_closure h2 (hcl h1) (t := I) fun y hy => by
      rw [← hp, sub_add_cancel]; exact hy
    simpa using h3

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Angles of one point of the circle that differ by less than a turn are equal. -/
theorem eq_of_exp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) (hxy : |x - y| < 2 * Real.pi) :
    x = y := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hxy
  have hk1 : |(k : ℝ)| < 1 := by
    by_contra h
    nlinarith [not_lt.1 h, Real.two_pi_pos]
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
  rw [hk, hk0, Int.cast_zero, zero_mul, add_zero]

/-- The coordinates in a collar of the half strip over an interval of angles. -/
def gapPoint (a b : ℝ) (p : unitInterval × ℝ≥0) : ℂ := ⟨(2 + (p.2 : ℝ))⁻¹, a + p.1 * (b - a)⟩

theorem gapPoint_mem (a b : ℝ) (p : unitInterval × ℝ≥0) : gapPoint a b p ∈ Surface.collarStrip :=
  ⟨inv_pos.2 (by positivity), inv_lt_one_of_one_lt₀ (by linarith [p.2.2])⟩

theorem continuous_gapPoint (a b : ℝ) : Continuous (gapPoint a b) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((Continuous.inv₀ (by fun_prop) fun p => by positivity).prodMk
      (show Continuous fun p : unitInterval × ℝ≥0 => a + (p.1 : ℝ) * (b - a) by fun_prop))

/-- The half strip of a collar over an interval of angles. -/
def gapStrip {ι : Type} (K : Surface.EndCollars S ι) (i : ι) (a b : ℝ) (p : unitInterval × ℝ≥0) :
    S :=
  K.map i (gapPoint a b p)

/-- It runs into the end. -/
theorem isClosedEmbedding_gapStrip {ι : Type} (K : Surface.EndCollars S ι) (i : ι) {a b : ℝ}
    (hab : a ≠ b) (hb : |b - a| < 2 * Real.pi) : IsClosedEmbedding (gapStrip K i a b) := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hcont : Continuous (gapStrip K i a b) :=
    (K.contMDiffOn i).continuousOn.comp_continuous (continuous_gapPoint a b) (gapPoint_mem a b)
  have hinj : Injective (gapStrip K i a b) := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    obtain ⟨-, hre, him⟩ := (K.eq_iff i i _ (gapPoint_mem a b _) _ (gapPoint_mem a b _)).1 h
    replace hre : (2 + (t : ℝ))⁻¹ = (2 + (t' : ℝ))⁻¹ := hre
    replace him : Circle.exp (a + s * (b - a)) = Circle.exp (a + s' * (b - a)) := him
    have ht : t = t' := NNReal.coe_injective (by linarith [inv_injective hre])
    refine Prod.ext (Subtype.ext ?_) ht
    have h1 : a + s * (b - a) - (a + s' * (b - a)) = ((s : ℝ) - s') * (b - a) := by ring
    have h2 : |((s : ℝ) - s')| ≤ 1 := abs_le.2
      ⟨by linarith [s.2.1, s'.2.2], by linarith [s.2.2, s'.2.1]⟩
    have h3 := eq_of_exp_eq him (by
      rw [h1, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans_lt hb)
    rw [← sub_eq_zero, h1, mul_eq_zero] at h3
    exact sub_eq_zero.1 (h3.resolve_right (sub_ne_zero.2 hab.symm))
  refine .of_continuous_injective_isClosedMap hcont hinj (isProperMap_iff_tendsto_cocompact.2
    ⟨hcont, fun U hU => ?_⟩).isClosedMap
  obtain ⟨Q, hQ, hQU⟩ := mem_cocompact.1 hU
  obtain ⟨d, hd, hdQ⟩ := K.exists_disjoint Q hQ
  refine mem_cocompact.2 ⟨univ ×ˢ Icc 0 ⟨d⁻¹, inv_nonneg.2 hd.1.le⟩,
    isCompact_univ.prod isCompact_Icc, fun p hp => hQU fun hpQ => disjoint_left.1 hdQ ?_ hpQ⟩
  have hpt : d⁻¹ < p.2 := by
    by_contra h
    exact hp ⟨mem_univ _, zero_le, not_lt.1 h⟩
  exact mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨(gapPoint_mem a b p).1,
    inv_lt_of_inv_lt₀ hd.1 (by linarith)⟩⟩

/-- **The corners.**  A region with straight ends that contains no whole end, and in which
neighbouring lines with the region between them are of different kinds, has corners. -/
theorem hasCorners_of_straightEnds {C : SurfaceCut S} {ι : Type} [Finite ι] (G : StraightEnds C ι)
    (hu : ∀ i, G.inside i ≠ univ)
    (hk : ∀ i a b, a < b → b < a + 2 * Real.pi → Ioo a b ⊆ G.inside i → ∀ c,
      (∃ x ∈ G.line c i, Circle.exp a = Circle.exp x) →
      ¬ ∃ x ∈ G.line c i, Circle.exp b = Circle.exp x) :
    HasCorners C.region C.edgeA C.edgeB := by
  classical
  set K := G.collars
  have hne : ∀ i, ∀ θ ∈ G.inside i, ∀ c, ¬ ∃ x ∈ G.line c i, Circle.exp θ = Circle.exp x :=
    fun i θ hθ c h =>
      ((G.frontier_inside i θ).2 ⟨c, h⟩).2 (by rwa [(G.isOpen_inside i).interior_eq])
  have hkind : ∀ i θ, (∃ x ∈ G.line true i, Circle.exp θ = Circle.exp x) →
      ¬ ∃ x ∈ G.line false i, Circle.exp θ = Circle.exp x := by
    rintro i θ ⟨x, hx, h⟩ ⟨y, hy, h'⟩
    have := G.injOn i (Or.inr hx) (Or.inl hy) (h.symm.trans h')
    exact Finset.disjoint_left.1 (G.disjoint_line i) hy (this ▸ hx)
  -- the half strips, from an edge of the first kind to one of the second
  set V : Set (unitInterval × ℝ≥0 → S) := {v | ∃ i, ∃ a ∈ G.line true i, ∃ x ∈ G.line false i,
    ∃ b, Circle.exp b = Circle.exp x ∧ a ≠ b ∧ |b - a| < 2 * Real.pi ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, a + s * (b - a) ∈ G.inside i) ∧ gapStrip K i a b = v}
  have hfin : V.Finite := by
    have h : ∀ a x : ℝ, {b | Circle.exp b = Circle.exp x ∧ |b - a| < 2 * Real.pi}.Finite := by
      intro a x
      refine (Set.Subsingleton.finite (s := {b | Circle.exp b = Circle.exp x ∧
        b ∈ Ioc (a - 2 * Real.pi) a}) ?_).union (Set.Subsingleton.finite
          (s := {b | Circle.exp b = Circle.exp x ∧ b ∈ Ioo a (a + 2 * Real.pi)}) ?_) |>.subset ?_
      · exact fun b hb b' hb' => eq_of_exp_eq (hb.1.trans hb'.1.symm) (abs_lt.2
          ⟨by linarith [hb.2.1, hb'.2.2], by linarith [hb.2.2, hb'.2.1]⟩)
      · exact fun b hb b' hb' => eq_of_exp_eq (hb.1.trans hb'.1.symm) (abs_lt.2
          ⟨by linarith [hb.2.1, hb'.2.2], by linarith [hb.2.2, hb'.2.1]⟩)
      · rintro b ⟨h, hb⟩
        rw [abs_lt] at hb
        rcases le_or_gt b a with hba | hba
        · exact Or.inl ⟨h, by linarith, hba⟩
        · exact Or.inr ⟨h, hba, by linarith⟩
    refine (finite_iUnion fun i => (G.line true i).finite_toSet.biUnion fun a _ =>
      (G.line false i).finite_toSet.biUnion fun x _ =>
        (h a x).image (gapStrip K i a)).subset ?_
    rintro _ ⟨i, a, ha, x, hx, b, hb, -, hab, -, rfl⟩
    exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨a, ha, mem_iUnion₂.2 ⟨x, hx, b, ⟨hb, hab⟩, rfl⟩⟩⟩
  have hV : ∀ v ∈ V, IsClosedEmbedding v ∧ range v ⊆ C.region ∧ v ⁻¹' C.edgeA = {p | p.1 = 0} ∧
      v ⁻¹' C.edgeB = {p | p.1 = 1} := by
    rintro _ ⟨i, a, ha, x, hx, b, hb, hne', hab, hin, rfl⟩
    have hpos : ∀ p : unitInterval × ℝ≥0, p.1 ≠ 0 → p.1 ≠ 1 →
        (gapPoint a b p).im ∈ G.inside i := fun p h0 h1 => hin _
      ⟨lt_of_le_of_ne p.1.2.1 fun h => h0 (Subtype.ext h.symm),
        lt_of_le_of_ne p.1.2.2 fun h => h1 (Subtype.ext h)⟩
    have him0 : ∀ p : unitInterval × ℝ≥0, p.1 = 0 → (gapPoint a b p).im = a := fun p h => by
      simp [gapPoint, h]
    have him1 : ∀ p : unitInterval × ℝ≥0, p.1 = 1 → (gapPoint a b p).im = b := fun p h => by
      simp [gapPoint, h]
    refine ⟨isClosedEmbedding_gapStrip K i hne' hab, ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      refine (G.mem_region i _ (gapPoint_mem a b p)).2 ?_
      have hc : Continuous fun s : ℝ => a + s * (b - a) := by fun_prop
      have h : (p.1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]; exact p.1.2
      have h' := map_mem_closure hc h hin
      exact h'
    · ext p
      refine (G.mem_edge true i _ (gapPoint_mem a b p)).trans ⟨fun h => ?_, fun h => ?_⟩
      · by_contra h0
        by_cases h1 : p.1 = 1
        · rw [him1 p h1] at h
          exact hkind i b h ⟨x, hx, hb⟩
        · exact hne i _ (hpos p h0 h1) true h
      · exact ⟨a, ha, by rw [him0 p h]⟩
    · ext p
      refine (G.mem_edge false i _ (gapPoint_mem a b p)).trans ⟨fun h => ?_, fun h => ?_⟩
      · by_contra h1
        by_cases h0 : p.1 = 0
        · rw [him0 p h0] at h
          exact hkind i a ⟨a, ha, rfl⟩ h
        · exact hne i _ (hpos p h0 h1) false h
      · exact ⟨x, hx, by rw [him1 p h, hb]⟩
  have hcl : IsClosed (⋃ v ∈ V, range v) :=
    hfin.isClosed_biUnion fun v hv => (hV v hv).1.isClosed_range
  refine ⟨V, hfin, hV, (K.isCompact_compl (1 / 2) ⟨by norm_num, by norm_num⟩).closure_of_subset ?_⟩
  rintro y ⟨hy, hyV⟩ hyK
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hyK
  have hz' : z ∈ Surface.collarStrip := ⟨hz.1, hz.2.trans (by norm_num)⟩
  refine hyV ?_
  have hmap : Continuous fun θ : ℝ => K.map i ⟨z.re, θ⟩ :=
    (K.contMDiffOn i).continuousOn.comp_continuous
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
      fun θ => hz'
  refine closure_minimal (fun θ hθ => ?_ : G.inside i ⊆ _) (hcl.preimage hmap)
    ((G.mem_region i z hz').1 hy)
  -- the half strip through a point over an angle inside
  have hpk : ∀ (k : ℤ) (θ : ℝ), θ + k * (2 * Real.pi) ∈ G.inside i ↔ θ ∈ G.inside i := fun k θ => by
    have h : Periodic (fun θ => θ ∈ G.inside i) (2 * Real.pi) := fun θ =>
      propext (G.periodic_inside i θ)
    exact iff_of_eq (h.int_mul k θ)
  have key : ∀ (p q : ℝ) (s₀ : unitInterval), p ≠ q → |q - p| < 2 * Real.pi →
      θ = p + s₀ * (q - p) → (∀ s ∈ Ioo (0 : ℝ) 1, p + s * (q - p) ∈ G.inside i) →
      (∃ x ∈ G.line true i, Circle.exp p = Circle.exp x) →
      (∃ x ∈ G.line false i, Circle.exp q = Circle.exp x) →
      K.map i ⟨z.re, θ⟩ ∈ ⋃ v ∈ V, range v := by
    rintro p q s₀ hpq hlt hs hin ⟨x, hx, hpx⟩ ⟨x', hx', hqx'⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hpx
    set b := q - k * (2 * Real.pi)
    have hbx : b - x = q - p := by simp only [b]; linarith
    have hbq : Circle.exp b = Circle.exp q := Circle.exp_eq_exp.2 ⟨-k, by
      simp only [b]; push_cast; ring⟩
    refine mem_iUnion₂.2 ⟨gapStrip K i x b, ⟨i, x, hx, x', hx', b, hbq.trans hqx', ?_, ?_, ?_, rfl⟩,
      (s₀, ⟨z.re⁻¹ - 2, ?_⟩), ?_⟩
    · intro h
      rw [← h, sub_self] at hbx
      exact hpq (by linarith)
    · rwa [hbx]
    · intro s hs'
      rw [hbx, ← hpk k, show x + s * (q - p) + k * (2 * Real.pi) = p + s * (q - p) by linarith]
      exact hin s hs'
    · rw [sub_nonneg, le_inv_comm₀ two_pos hz.1]
      linarith [hz.2]
    · refine (K.eq_iff i i _ (gapPoint_mem x b _) ⟨z.re, θ⟩ hz').2 ⟨rfl, ?_, ?_⟩
      · show (2 + (z.re⁻¹ - 2))⁻¹ = z.re
        rw [add_sub_cancel, inv_inv]
      · show Circle.exp (x + s₀ * (b - x)) = Circle.exp θ
        rw [hbx, hs]
        exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩
  obtain ⟨a, b, haθ, hθb, hlt, hab, hfa, hfb⟩ := exists_gap (G.isOpen_inside i)
    (G.periodic_inside i) (G.interior_closure_inside i) (hu i) hθ
  have hba : 0 < b - a := by linarith
  obtain ⟨c, hc⟩ := (G.frontier_inside i a).1 hfa
  obtain ⟨c', hc'⟩ := (G.frontier_inside i b).1 hfb
  have hcc : c ≠ c' := fun h => hk i a b (by linarith) hlt hab c hc (h ▸ hc')
  cases c <;> cases c'
  · exact absurd rfl hcc
  · refine key b a ⟨(b - θ) / (b - a), div_nonneg (by linarith) hba.le,
      (div_le_one hba).2 (by linarith)⟩ (by linarith) ?_ ?_ (fun s hs => hab ?_) hc' hc
    · rw [abs_sub_comm, abs_of_pos hba]; linarith
    · show θ = b + (b - θ) / (b - a) * (a - b)
      field_simp; ring
    · constructor <;> nlinarith [hs.1, hs.2]
  · refine key a b ⟨(θ - a) / (b - a), div_nonneg (by linarith) hba.le,
      (div_le_one hba).2 (by linarith)⟩ (by linarith) ?_ ?_ (fun s hs => hab ?_) hc hc'
    · rw [abs_of_pos hba]; linarith
    · show θ = a + (θ - a) / (b - a) * (b - a)
      field_simp; ring
    · constructor <;> nlinarith [hs.1, hs.2]
  · exact absurd rfl hcc

end FurtherNotions
