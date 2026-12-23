/-
A two-handle on a cut body along the band at the bottom of its cylinder.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Lemmas.Port.Manifold.DiscProductRegion

/-!
# A two-handle on a cut cylinder

A body is a cylinder over the rectangle `[0, 2π] × [-1, 1]`, its two end walls glued straight
across and two more discs of its frontier glued, the bottom lying over a band of the surface.
With a two-handle attached along the band it is a ball with two discs of the sphere glued: the
walls close the cylinder up to the shell `1 ≤ ‖z‖ ≤ 2` of `ℂ × [-1, 1]`, and the handle fills the
inside.

## Main results

* `FloerLinks.Greene.exists_ball_of_cylinder`: the ball with two discs glued.
-/

open Set Metric Topology
open scoped Real unitInterval

noncomputable section

namespace FloerLinks.Greene

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The closed unit disc. -/
private abbrev D : Set ℂ := closedBall (0 : ℂ) 1
/-- The cylinder of radius two. -/
private abbrev Cyl : Type :=
  (Subtype fun z : ℂ => z ∈ closedBall (0 : ℂ) 2) × Subtype fun x : ℝ => x ∈ Icc (-1 : ℝ) 1

/-- The parameters of a band cut across. -/
private abbrev BandRect : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * π) ×ˢ Icc (-1 : ℝ) 1

/-- A cylinder of radius two is a ball. -/
theorem exists_homeomorph_wideCylinder :
    ∃ Θ : closedBall (0 : ℂ) 2 × Icc (-1 : ℝ) 1 ≃ₜ closedBall (0 : E3) 1,
      ∀ p, ‖(Θ p : E3)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 2 ∨ |(p.2 : ℝ)| = 1 := by
  obtain ⟨Θ, hΘ⟩ := Port.exists_homeomorph_cylinder_closedBall
  let L := Complex.orthonormalBasisOneI.repr
  let a : closedBall (0 : ℂ) 2 ≃ₜ Port.planeDisc :=
    ((L.toHomeomorph).trans (Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num))).subtype fun z => by
      simp only [mem_closedBall_zero_iff, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply,
        LinearIsometryEquiv.coe_toHomeomorph, norm_smul, LinearIsometryEquiv.norm_map]
      norm_num
      constructor <;> intro h <;> linarith
  have ha : ∀ z : closedBall (0 : ℂ) 2, ‖(a z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ / 2 :=
    fun z => by
      show ‖(2⁻¹ : ℝ) • L (z : ℂ)‖ = _
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      ring
  let b : Icc (-1 : ℝ) 1 ≃ₜ I := iccHomeoI (-1 : ℝ) 1 (by norm_num)
  refine ⟨(a.prodCongr b).trans Θ, fun p => ?_⟩
  rw [Homeomorph.trans_apply, hΘ]
  refine or_congr ?_ ?_
  · show ‖(a p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ↔ _
    rw [ha]
    constructor <;> intro h <;> linarith
  · show b p.2 = 0 ∨ b p.2 = 1 ↔ _
    rw [Subtype.ext_iff, Subtype.ext_iff, abs_eq zero_le_one]
    simp only [b, iccHomeoI_apply_coe, Icc.coe_zero, Icc.coe_one]
    constructor <;> rintro (h | h)
    · exact .inr (by linarith)
    · exact .inl (by linarith)
    · exact .inr (by linarith)
    · exact .inl (by linarith)

/-- Two parameters on one point of the circle are equal or are the two ends. -/
theorem eq_or_ends_of_exp_eq {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (2 * π))
    (ht : t ∈ Icc (0 : ℝ) (2 * π)) (h : Circle.exp s = Circle.exp t) :
    s = t ∨ (s = 0 ∧ t = 2 * π) ∨ (s = 2 * π ∧ t = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.pi_pos
  have h1 : (m : ℝ) ≤ 1 := by nlinarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) ≤ m := by nlinarith [hs.1, ht.2]
  have h1' : m ≤ 1 := by exact_mod_cast h1
  have h2' : -1 ≤ m := by exact_mod_cast h2
  interval_cases m
  · exact .inr (.inl (by push_cast at hm; constructor <;> linarith [hs.1, ht.2]))
  · exact .inl (by simpa using hm)
  · exact .inr (.inr (by push_cast at hm; constructor <;> linarith [hs.2, ht.1]))

variable {Y M : Type*} [TopologicalSpace Y] [TopologicalSpace M] {H : Set Y}
  {a : ℝ → ℝ → Y} {g : H → M} {d : D × Icc (-1 : ℝ) 1 → M}

/-- **A two-handle on a cut cylinder along its bottom gives a ball with two discs glued**, the
new boundary coming from the sphere off the open discs. -/
theorem exists_ball_of_cylinder [T2Space M] (haper : ∀ x, Function.Periodic (a · x) (2 * π))
    (hP : IsHandleAttached H a g d) {Γ : BandRect × I → Y} (hΓ : Continuous Γ)
    (hr : range Γ = H) (hbot : ∀ r : BandRect, Γ (r, 0) = a r.1.1 r.1.2)
    (hside : ∀ (r r' : BandRect) (h : I), r.1.1 = 0 → r'.1.1 = 2 * π → r.1.2 = r'.1.2 →
      Γ (r, h) = Γ (r', h))
    {q : Bool → D → BandRect × I} (hq : ∀ b, IsEmbedding (q b))
    (hqd : Disjoint (range (q true)) (range (q false)))
    (hqpos : ∀ b z, (q b z).2 ≠ 0 ∧ (q b z).1.1.1 ≠ 0 ∧ (q b z).1.1.1 ≠ 2 * π)
    (hqbd : ∀ b z, |(q b z).1.1.2| = 1 ∨ (q b z).2 = 1)
    (hglue : ∀ z, Γ (q true z) = Γ (q false z))
    (honly : ∀ p p', Γ p = Γ p' → p = p' ∨ (∃ b z, p = q b z ∧ p' = q (!b) z) ∨
      (p.2 = p'.2 ∧ p.1.1.2 = p'.1.1.2 ∧
        ((p.1.1.1 = 0 ∧ p'.1.1.1 = 2 * π) ∨ (p.1.1.1 = 2 * π ∧ p'.1.1.1 = 0))))
    (hF : ∀ p, Γ p ∈ frontier H ↔
      (|p.1.1.2| = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧ ∀ b (z : D), ‖(z : ℂ)‖ < 1 → p ≠ q b z) :
    ∃ (Φ : E3 → M) (δ : Bool → D → E3), ContinuousOn Φ (closedBall 0 1) ∧
      (∀ b, IsEmbedding (δ b)) ∧ (∀ b z, δ b z ∈ sphere (0 : E3) 1) ∧
      Disjoint (range (δ true)) (range (δ false)) ∧
      (∀ z, Φ (δ true z) = Φ (δ false z)) ∧
      (∀ x ∈ closedBall (0 : E3) 1, ∀ y ∈ closedBall (0 : E3) 1,
        Φ x = Φ y → x = y ∨ ∃ b z, x = δ b z ∧ y = δ (!b) z) ∧
      Φ '' closedBall 0 1 = range g ∪ range d ∧
      Φ '' (sphere 0 1 \ ⋃ b, δ b '' {z | ‖(z : ℂ)‖ < 1}) = handleBoundary H a g d := by
  classical
  have hπ := Real.pi_pos
  let ρ : BandRect × I → Cyl := fun r =>
    (⟨((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [r.2.2.1])]
      linarith [r.2.2.2]⟩, ⟨r.1.1.2, r.1.2.2⟩)
  have hρc : Continuous ρ := by fun_prop
  have hρn : ∀ r, ‖((ρ r).1 : ℂ)‖ = 1 + r.2 := fun r => by
    show ‖((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [r.2.2.1])]
  -- two parameters on one point of the shell
  have hρeq : ∀ r r', ρ r = ρ r' → r.2 = r'.2 ∧ r.1.1.2 = r'.1.1.2 ∧ (r.1.1.1 = r'.1.1.1 ∨
      (r.1.1.1 = 0 ∧ r'.1.1.1 = 2 * π) ∨ (r.1.1.1 = 2 * π ∧ r'.1.1.1 = 0)) := fun r r' h => by
    have hn : r.2 = r'.2 := Subtype.ext (by
      have := congrArg (fun p : Cyl => ‖(p.1 : ℂ)‖) h
      simp only [hρn] at this
      linarith)
    refine ⟨hn, congrArg (fun p : Cyl => (p.2 : ℝ)) h, eq_or_ends_of_exp_eq r.1.2.1 r'.1.2.1 ?_⟩
    have he := congrArg (fun p : Cyl => (p.1 : ℂ)) h
    simp only [ρ, hn] at he
    exact Subtype.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (by linarith [r'.2.2.1])) he)
  have hρinj : ∀ b z r, ρ r = ρ (q b z) → r = q b z := fun b z r h => by
    obtain ⟨h2, hx, ht | ⟨-, ht⟩ | ⟨-, ht⟩⟩ := hρeq _ _ h
    · exact Prod.ext (Subtype.ext (Prod.ext ht hx)) h2
    · exact absurd ht (hqpos b z).2.2
    · exact absurd ht (hqpos b z).2.1
  -- the map on the shell
  let j : BandRect × I → M := fun r => g ⟨Γ r, hr ▸ mem_range_self r⟩
  have hjc : Continuous j := hP.isClosedEmbedding_piece.continuous.comp (hΓ.subtype_mk _)
  have hjρ : ∀ r r', ρ r = ρ r' → j r = j r' := fun r r' h => by
    refine congrArg g (Subtype.ext ?_)
    obtain ⟨⟨r₀, hr₀⟩, h₀⟩ := r
    obtain ⟨⟨r₁, hr₁⟩, h₁⟩ := r'
    obtain ⟨rfl, hx, ht | ⟨ht, ht'⟩ | ⟨ht, ht'⟩⟩ := hρeq _ _ h
    · obtain rfl : r₀ = r₁ := Prod.ext ht hx
      rfl
    · exact hside _ _ _ ht ht' hx
    · exact (hside _ _ _ ht' ht hx.symm).symm
  -- every point of the shell has parameters, and every angle one at the bottom
  have hangle : ∀ z : Circle, ∃ t ∈ Icc (0 : ℝ) (2 * π), Circle.exp t = z := fun z => by
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨toIcoMod (by positivity : (0 : ℝ) < 2 * π) 0 t, ?_, ?_⟩
    · have := toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 2 * π) 0 t
      exact ⟨this.1, by linarith [this.2]⟩
    · rw [toIcoMod, zsmul_eq_mul]
      exact Circle.periodic_exp.sub_int_mul_eq _
  have hρsurj : ∀ p : Cyl, 1 ≤ ‖(p.1 : ℂ)‖ → ∃ r, ρ r = p := fun p hp => by
    have h0 : (p.1 : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨t, ht, he⟩ := hangle ⟨(p.1 : ℂ) / (‖(p.1 : ℂ)‖ : ℝ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)])⟩
    refine ⟨(⟨(t, p.2), ht, p.2.2⟩, ⟨‖(p.1 : ℂ)‖ - 1, by linarith,
      by linarith [mem_closedBall_zero_iff.1 p.1.2]⟩), Prod.ext (Subtype.ext ?_) rfl⟩
    show ((1 + (‖(p.1 : ℂ)‖ - 1) : ℝ) : ℂ) * Circle.exp t = p.1
    rw [he, add_sub_cancel]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))
  have hband : ∀ (t : ℝ) (x : Icc (-1 : ℝ) 1), ∃ r : BandRect, r.1.2 = x ∧
      Circle.exp r.1.1 = Circle.exp t ∧ Γ (r, 0) = a t x := fun t x => by
    obtain ⟨s, hs, he⟩ := hangle (Circle.exp t)
    refine ⟨⟨(s, x), hs, x.2⟩, rfl, he, (hbot _).trans ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    show a s x = a t x
    rw [hm]
    exact (haper x).int_mul m t
  -- the map
  have hinN : ∀ z : D, (z : ℂ) ∈ closedBall (0 : ℂ) 2 := fun z =>
    closedBall_subset_closedBall one_le_two z.2
  let f : Cyl → M := fun p =>
    if hp : ‖(p.1 : ℂ)‖ ≤ 1 then d (⟨p.1, mem_closedBall_zero_iff.2 hp⟩, p.2)
    else j (hρsurj p (le_of_not_ge hp)).choose
  have hfd : ∀ (z : D) x, f (⟨(z : ℂ), hinN z⟩, x) = d (z, x) := fun z x =>
    dif_pos (mem_closedBall_zero_iff.1 z.2)
  have hfρ : ∀ r, f (ρ r) = j r := fun r => by
    by_cases hp : ‖((ρ r).1 : ℂ)‖ ≤ 1
    · have h0 : r.2 = 0 := Subtype.ext (le_antisymm (by
          rw [Icc.coe_zero]; linarith [hρn r]) r.2.2.1)
      refine (dif_pos hp).trans (hP.glue r.1.1.1 ⟨r.1.1.2, r.1.2.2⟩ ⟨Γ r, hr ▸ mem_range_self r⟩
        ⟨(ρ r).1, mem_closedBall_zero_iff.2 hp⟩ ?_ ?_).symm
      · show Γ r = _
        rw [show r = (r.1, 0) from Prod.ext rfl h0]
        exact hbot r.1
      · show ((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1 = _
        simp [h0]
    · exact (dif_neg hp).trans (hjρ _ _ (hρsurj (ρ r) (le_of_not_ge hp)).choose_spec)
  have hfc : Continuous f := by
    have hin : IsClosed {p : Cyl | ‖(p.1 : ℂ)‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
    have hout : IsClosed {p : Cyl | 1 ≤ ‖(p.1 : ℂ)‖} := isClosed_le continuous_const (by fun_prop)
    refine continuousOn_univ.1 (eq_univ_of_forall (fun p : Cyl => le_total ‖(p.1 : ℂ)‖ 1) ▸
      ContinuousOn.union_of_isClosed (s := {p : Cyl | ‖(p.1 : ℂ)‖ ≤ 1})
        (t := {p : Cyl | 1 ≤ ‖(p.1 : ℂ)‖}) ?_ ?_ hin hout)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hP.isClosedEmbedding_handle.continuous.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          fun p => mem_closedBall_zero_iff.2 p.2).prodMk
              (continuous_snd.comp continuous_subtype_val))).congr
          fun p => by
            simp only [Set.domRestrict_apply, f, dif_pos (show ‖(p.1.1 : ℂ)‖ ≤ 1 from p.2),
              Function.comp_apply]
    · rw [continuousOn_iff_continuous_domRestrict]
      let ρ' : BandRect × I → {p : Cyl | 1 ≤ ‖(p.1 : ℂ)‖} := fun r =>
        ⟨ρ r, show (1 : ℝ) ≤ _ by rw [hρn]; linarith [r.2.2.1]⟩
      have : CompactSpace BandRect :=
        isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
      have hq' : IsQuotientMap ρ' := IsQuotientMap.of_surjective_continuous
        (fun p => (hρsurj p.1 p.2).imp fun _ hr => Subtype.ext hr) (hρc.subtype_mk _)
      refine hq'.continuous_iff.2 ?_
      exact hjc.congr fun r => (hfρ r).symm
  -- the identifications
  have hmix : ∀ r (z : D) x, j r = d (z, x) → (⟨(z : ℂ), hinN z⟩, x) = ρ r := fun r z x h => by
    obtain ⟨t, hy, hz⟩ := hP.meet _ z x h
    obtain ⟨r₀, hx₀, he, hΓ₀⟩ := hband t x
    have hρ₀ : ρ (r₀, 0) = (⟨(z : ℂ), hinN z⟩, x) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext hx₀)
      show ((1 + ((0 : I) : ℝ) : ℝ) : ℂ) * Circle.exp r₀.1.1 = z
      simp [he, hz]
    rcases honly r (r₀, 0) (hy.trans hΓ₀.symm) with e | ⟨b, w, -, e⟩ | ⟨e2, ex, ht⟩
    · rw [e, hρ₀]
    · exact absurd (congrArg Prod.snd e).symm (hqpos (!b) w).1
    · rw [← hρ₀]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ex.symm)
      show ((1 + ((0 : I) : ℝ) : ℝ) : ℂ) * Circle.exp r₀.1.1 =
        ((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1
      obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := ht <;> simp only at e2 hb <;> rw [ha, hb, e2] <;> simp
  have hcases : ∀ p : Cyl, (∃ (z : D) (x : _), p = (⟨(z : ℂ), hinN z⟩, x)) ∨ ∃ r, ρ r = p :=
      fun p => by
    by_cases hp : ‖(p.1 : ℂ)‖ ≤ 1
    · exact .inl ⟨⟨p.1, mem_closedBall_zero_iff.2 hp⟩, p.2, rfl⟩
    · exact .inr (hρsurj p (le_of_not_ge hp))
  have honly' : ∀ p p', f p = f p' → p = p' ∨ ∃ b z, p = ρ (q b z) ∧ p' = ρ (q (!b) z) := by
    intro p p' h
    rcases hcases p with ⟨z, x, rfl⟩ | ⟨r, rfl⟩ <;> rcases hcases p' with ⟨z', x', rfl⟩ | ⟨r', rfl⟩
    · rw [hfd, hfd] at h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hP.isClosedEmbedding_handle.injective h)
      exact .inl rfl
    · rw [hfd, hfρ] at h
      exact .inl (hmix _ _ _ h.symm)
    · rw [hfd, hfρ] at h
      exact .inl (hmix _ _ _ h).symm
    · rw [hfρ, hfρ] at h
      rcases honly r r' (congrArg Subtype.val (hP.isClosedEmbedding_piece.injective h)) with
        rfl | ⟨b, z, rfl, rfl⟩ | ⟨e2, ex, ht⟩
      · exact .inl rfl
      · exact .inr ⟨b, z, rfl, rfl⟩
      · refine .inl (Prod.ext (Subtype.ext ?_) (Subtype.ext ex))
        show ((1 + (r.2 : ℝ) : ℝ) : ℂ) * Circle.exp r.1.1.1 =
          ((1 + (r'.2 : ℝ) : ℝ) : ℂ) * Circle.exp r'.1.1.1
        obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := ht <;> rw [ha, hb, e2] <;> simp
  -- on the ball
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_wideCylinder
  let Φ : E3 → M := fun v =>
    if hv : v ∈ closedBall (0 : E3) 1 then f (Θ.symm ⟨v, hv⟩) else f (Θ.symm ⟨0, by simp⟩)
  have hΦ : ∀ p, Φ (Θ p) = f p := fun p => by
    simp only [Φ, dif_pos (Θ p).2, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  have hball : ∀ v ∈ closedBall (0 : E3) 1, ∃ p, (Θ p : E3) = v := fun v hv =>
    ⟨Θ.symm ⟨v, hv⟩, by simp⟩
  let δ : Bool → D → E3 := fun b z => Θ (ρ (q b z))
  have hδS : ∀ b z, δ b z ∈ sphere (0 : E3) 1 := fun b z =>
    mem_sphere_zero_iff_norm.2 ((hΘ _).2 ((hqbd b z).elim .inr fun h => .inl (by
      rw [hρn, h]; norm_num)))
  have hδinj : ∀ b z b' z', δ b z = δ b' z' → q b z = q b' z' := fun b z b' z' h =>
    hρinj b' z' _ (Θ.injective (Subtype.ext h))
  refine ⟨Φ, δ, ?_, fun b => ?_, hδS, ?_, fun z => ?_, fun x hx y hy h => ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hfc.comp Θ.symm.continuous).congr fun v => by
      simp only [Set.domRestrict_apply, Φ, dif_pos v.2, Subtype.coe_eta, Function.comp_apply]
  · exact ((continuous_subtype_val.comp (Θ.continuous.comp (hρc.comp (hq b).continuous)))
      |>.isClosedEmbedding fun z z' h => (hq b).injective (hδinj b z b z' h)).isEmbedding
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact disjoint_left.1 hqd (mem_range_self z) ⟨z', hδinj _ _ _ _ hz'⟩
  · show Φ (Θ (ρ (q true z))) = Φ (Θ (ρ (q false z)))
    rw [hΦ, hΦ, hfρ, hfρ]
    exact congrArg g (Subtype.ext (hglue z))
  · obtain ⟨p, rfl⟩ := hball x hx
    obtain ⟨p', rfl⟩ := hball y hy
    rw [hΦ, hΦ] at h
    rcases honly' p p' h with rfl | ⟨b, z, rfl, rfl⟩
    exacts [.inl rfl, .inr ⟨b, z, rfl, rfl⟩]
  · refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨p, rfl⟩ := hball v hv
      rw [hΦ]
      rcases hcases p with ⟨z, x, rfl⟩ | ⟨r, rfl⟩
      · exact .inr ⟨_, (hfd z x).symm⟩
      · exact .inl ⟨_, (hfρ r).symm⟩
    · rintro _ ⟨⟨y, hy⟩, rfl⟩
      rw [← hr] at hy
      obtain ⟨r, rfl⟩ := hy
      exact ⟨_, (Θ (ρ r)).2, (hΦ _).trans (hfρ r)⟩
    · rintro _ ⟨⟨z, x⟩, rfl⟩
      exact ⟨_, (Θ (⟨(z : ℂ), hinN z⟩, x)).2, (hΦ _).trans (hfd z x)⟩
  · refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨v, ⟨hv, hoff⟩, rfl⟩
      obtain ⟨p, rfl⟩ := hball v (sphere_subset_closedBall hv)
      rw [hΦ]
      have hp := (hΘ p).1 (mem_sphere_zero_iff_norm.1 hv)
      by_cases hle : ‖(p.1 : ℂ)‖ ≤ 1
      · refine .inr ⟨(⟨p.1, mem_closedBall_zero_iff.2 hle⟩, p.2), ?_,
          (hfd ⟨p.1, mem_closedBall_zero_iff.2 hle⟩ p.2).symm⟩
        exact hp.resolve_left fun h => by linarith
      obtain ⟨r, rfl⟩ := hρsurj p (le_of_not_ge hle)
      rw [hρn] at hle hp
      have hb : |r.1.1.2| = 1 ∨ r.2 = 0 ∨ r.2 = 1 :=
        hp.elim (fun h => .inr (.inr (Subtype.ext (by rw [Icc.coe_one]; linarith))))
          fun h => .inl h
      refine .inl ⟨⟨Γ r, hr ▸ mem_range_self r⟩, ⟨?_, fun t x hx hy => ?_⟩, (hfρ r).symm⟩
      · refine (hF r).2 ⟨hb, fun b z hz e => hoff (mem_iUnion.2 ⟨b, z, hz, ?_⟩)⟩
        rw [e]
      · obtain ⟨r₀, -, -, hΓ₀⟩ := hband t ⟨x, abs_le.1 hx.le⟩
        rcases honly r (r₀, 0) (hy.trans hΓ₀.symm) with e | ⟨b, w, -, e⟩ | ⟨e2, -⟩
        · exact hle (by rw [e]; simp)
        · exact (hqpos (!b) w).1 (congrArg Prod.snd e).symm
        · exact hle (by rw [e2]; simp)
    · rintro _ ⟨⟨y, hy⟩, ⟨hyF, hyband⟩, rfl⟩
      rw [← hr] at hy
      obtain ⟨r, rfl⟩ := hy
      obtain ⟨hb, hoff⟩ := (hF r).1 hyF
      refine ⟨Θ (ρ r), ⟨mem_sphere_zero_iff_norm.2 ((hΘ _).2 ?_), ?_⟩, (hΦ _).trans (hfρ r)⟩
      · rcases hb with h | h | h
        · exact .inr h
        · refine .inr (by_contra fun hne => hyband r.1.1.1 r.1.1.2 ?_ ?_)
          · exact (abs_le.2 r.1.2.2).lt_of_ne hne
          · show Γ r = _
            rw [show r = (r.1, 0) from Prod.ext rfl h]
            exact hbot r.1
        · exact .inl (by rw [hρn, h]; norm_num)
      · rintro hu
        obtain ⟨b, z, hz, he⟩ := mem_iUnion.1 hu
        exact hoff b z hz (hρinj b z r (Θ.injective (Subtype.ext he.symm)))
    · rintro _ ⟨⟨z, x⟩, hx, rfl⟩
      refine ⟨Θ (⟨(z : ℂ), hinN z⟩, x), ⟨mem_sphere_zero_iff_norm.2 ((hΘ _).2 (.inr hx)), ?_⟩,
        (hΦ _).trans (hfd z x)⟩
      rintro hu
      obtain ⟨b, w, -, he⟩ := mem_iUnion.1 hu
      have h := congrArg (fun p : Cyl => ‖(p.1 : ℂ)‖) (Θ.injective (Subtype.ext he))
      simp only [hρn] at h
      exact (hqpos b w).1 (Subtype.ext (le_antisymm
        (by rw [Icc.coe_zero]; linarith [mem_closedBall_zero_iff.1 z.2]) (q b w).2.2.1))

end FloerLinks.Greene
