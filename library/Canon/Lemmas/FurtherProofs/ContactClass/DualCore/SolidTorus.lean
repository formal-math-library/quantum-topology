/-
Solid tori about knots in handlebodies.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.MeridianJoined
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Tube
import Canon.Lemmas.Topology.SphereCone

/-!
# Solid tori about knots in handlebodies

The tube of a knot together with a collar of its boundary torus is a solid torus.  If a handlebody
is such a solid torus with two-handles along all circles but one, which is the meridian, the knot is
the core dual to this circle.

## Main results

* `FurtherProofs.ContactClass.DualCore.exists_solidTorus`
* `FurtherProofs.ContactClass.DualCore.isDualCore_of_solidTorus`
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

section DualCore

variable {Y : Type*} [TopologicalSpace Y]

/-- A disc whose rim is a simple closed curve has a parametrisation that extends that of the
curve. -/
theorem exists_disc_of_rim {F : closedBall (0 : ℂ) 1 → Y} (hF : IsEmbedding F) {β : Circle → Y}
    (hβ : IsEmbedding β) (h : F '' {z | ‖(z : ℂ)‖ = 1} = range β) :
    ∃ F' : closedBall (0 : ℂ) 1 → Y, IsEmbedding F' ∧ range F' = range F ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F' z = β u := by
  let j : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hj : IsEmbedding j := by
    refine IsEmbedding.codRestrict ?_ _ _
    exact IsEmbedding.subtypeVal
  have hr : range (F ∘ j) = range β := by
    rw [← h, range_comp]
    congr 1
    ext z
    exact ⟨by rintro ⟨u, rfl⟩; exact Circle.norm_coe u,
      fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  let f : Circle ≃ₜ Circle :=
    (hβ.toHomeomorph.trans (Homeomorph.setCongr hr.symm)).trans (hF.comp hj).toHomeomorph.symm
  have hf : ∀ u, F (j (f u)) = β u := fun u =>
    congrArg Subtype.val ((hF.comp hj).toHomeomorph.apply_symm_apply _)
  let k := Homeomorph.SphereCone.coneHomeomorph (E := ℂ) f
  refine ⟨F ∘ k, hF.comp k.isEmbedding, k.surjective.range_comp F, fun z u hz => ?_⟩
  rw [← hf]
  refine congrArg F (Subtype.ext ?_)
  have hu : ‖(z : ℂ)‖ = 1 := by rw [hz, Circle.norm_coe]
  refine (Homeomorph.SphereCone.cone_of_norm_eq_one _ hu).trans ?_
  show ((f ⟨z, _⟩ : Circle) : ℂ) = f u
  congr 2
  exact Subtype.ext hz

/-- A solid torus about a knot, off which the handlebody `U` is made of two-handles along all
circles but one, its meridian, exhibits the knot as the core dual to that circle. -/
theorem isDualCore_of_solidTorus {d : ℕ} {U K : Set Y} {β : Fin d → Circle → Y}
    (hβ : ∀ i, IsEmbedding (β i)) {γ : Circle → Y} (hγ : range γ ⊆ frontier U) {i₀ : Fin d}
    {E : Fin d → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → Y}
    {V : Circle × closedBall (0 : ℂ) 1 → Y}
    (hE : ∀ i, i ≠ i₀ → IsEmbedding (E i) ∧ range (E i) ⊆ U ∧
      E i '' {w | ‖(w.1 : ℂ)‖ = 1 ∧ (w.2 : ℝ) = 0} = range (β i))
    (hV : IsEmbedding V) (hVr : range V = U \ ⋃ i, ⋃ (_ : i ≠ i₀), E i '' {w | |(w.2 : ℝ)| < 1})
    (hK : V '' {w | (w.2 : ℂ) = 0} = K)
    (hβV : V '' {w | w.1 = 1 ∧ ‖(w.2 : ℂ)‖ = 1} = range (β i₀))
    (hγV : V '' {w | (w.2 : ℂ) = 1} = range γ)
    (hc : ∃ c, Manifold3.IsCrossingChart (frontier U) (range (β i₀)) (range γ)
      (V (1, ⟨1, by simp⟩)) c) :
    TurnedTwoHandleTriple.IsDualCore U β K := by
  have hVU : range V ⊆ U := hVr ▸ sdiff_subset
  -- the discs
  have hF : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → Y, (IsEmbedding F ∧ range F ⊆ U ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = β i u) ∧
      (i = i₀ → range F = V '' {w | w.1 = 1}) ∧ (i ≠ i₀ → Disjoint (range F) (range V)) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hs : IsEmbedding fun z : closedBall (0 : ℂ) 1 => V (1, z) :=
        hV.comp (isEmbedding_prodMkRight 1)
      obtain ⟨F, hF, hr, hb⟩ := exists_disc_of_rim hs (hβ i) (by
        rw [← hβV]
        ext y
        exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨(1, z), ⟨rfl, hz⟩, rfl⟩,
          by rintro ⟨⟨-, z⟩, ⟨rfl, hz⟩, rfl⟩; exact ⟨z, hz, rfl⟩⟩)
      have hr' : range F = V '' {w | w.1 = 1} := by
        rw [hr]
        ext y
        exact ⟨by rintro ⟨z, rfl⟩; exact ⟨(1, z), rfl, rfl⟩,
          by rintro ⟨⟨-, z⟩, rfl, rfl⟩; exact ⟨z, rfl⟩⟩
      exact ⟨F, ⟨hF, hr' ▸ (image_subset_range _ _).trans hVU, hb⟩, fun _ => hr',
        fun h => absurd rfl h⟩
    · obtain ⟨hEi, hEU, hEb⟩ := hE i hi
      let m : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 :=
        fun z => (z, ⟨0, by simp⟩)
      have hm : IsEmbedding m := isEmbedding_prodMkLeft _
      obtain ⟨F, hF, hr, hb⟩ := exists_disc_of_rim (hEi.comp hm) (hβ i) (by
        rw [← hEb]
        ext y
        exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨m z, ⟨hz, rfl⟩, rfl⟩,
          by
            rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
            exact ⟨z, hz, congrArg (fun t => E i (z, t)) (Subtype.ext ht.symm)⟩⟩)
      refine ⟨F, ⟨hF, hr ▸ (range_comp_subset_range _ _).trans hEU, hb⟩, fun h => absurd h hi,
        fun _ => ?_⟩
      rw [hr, hVr]
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨-, hz⟩
      exact hz (mem_iUnion₂.2 ⟨i, hi, m z, by simp [m], rfl⟩)
  choose F hF hF₀ hF₁ using hF
  -- the annulus
  let a : unitInterval × Circle → Circle × closedBall (0 : ℂ) 1 := fun p =>
    (p.2, ⟨((p.1 : ℝ) : ℂ), by simpa [abs_of_nonneg p.1.2.1] using p.1.2.2⟩)
  have ha : Continuous a := by fun_prop
  have hai : Function.Injective a := fun p q h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun w => (w.2 : ℂ)) h
    exact Prod.ext (Subtype.ext (Complex.ofReal_injective h2)) h1
  refine ⟨F, V ∘ a, hF, hV.comp (ha.isClosedEmbedding hai).isEmbedding,
    (range_comp_subset_range _ _).trans hVU, ?_, ?_, i₀, 1, fun i hi => (hF₁ i hi).mono_right
      (range_comp_subset_range _ _), ?_, ?_⟩
  · rw [← hK]
    ext y
    exact ⟨by rintro ⟨u, rfl⟩; exact ⟨a (0, u), Complex.ofReal_zero, rfl⟩, by
      rintro ⟨⟨u, z⟩, hz, rfl⟩
      have hz : (z : ℂ) = 0 := hz
      exact ⟨u, congrArg (fun z => V (u, z)) (Subtype.ext (by simpa using hz.symm))⟩⟩
  · refine Subset.trans ?_ hγ
    rw [← hγV]
    rintro _ ⟨u, rfl⟩
    exact ⟨a (1, u), Complex.ofReal_one, rfl⟩
  · rw [hF₀ i₀ rfl]
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, ⟨r, u⟩, hru⟩
      have h1 : a (r, u) = w := hV.injective hru
      have h2 : u = 1 := (congrArg Prod.fst h1).trans hw
      exact ⟨r, by rw [← h1, h2]; rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨⟨a (r, 1), rfl, rfl⟩, (r, 1), rfl⟩
  · obtain ⟨c, hc⟩ := hc
    refine ⟨c, ?_⟩
    have hr : (range fun u => (V ∘ a) (1, u)) = range γ := by
      rw [← hγV]
      ext y
      exact ⟨by rintro ⟨u, rfl⟩; exact ⟨a (1, u), Complex.ofReal_one, rfl⟩, by
        rintro ⟨⟨u, z⟩, hz, rfl⟩
        have hz : (z : ℂ) = 1 := hz
        exact ⟨u, congrArg (fun z => V (u, z)) (Subtype.ext (by simpa using hz.symm))⟩⟩
    rw [hr]
    convert hc using 1
    exact congrArg (fun z => V (1, z)) (Subtype.ext Complex.ofReal_one)

end DualCore

/-- Two maps of a compact space with the same fibres differ by an embedding. -/
theorem exists_isEmbedding_comp_eq {A B C : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [T2Space C] {f : A → B} {g : A → C}
    (hf : Continuous f) (hs : Surjective f) (hg : Continuous g) (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ V : B → C, IsEmbedding V ∧ ∀ x, V (f x) = g x := by
  have hq : IsQuotientMap (⟨f, hf⟩ : C(A, B)) := .of_surjective_continuous hs hf
  have : CompactSpace B := hs.compactSpace hf
  have hfac : FactorsThrough (⟨g, hg⟩ : C(A, C)) (⟨f, hf⟩ : C(A, B)) := fun x y hxy => (h x y).1 hxy
  let V : C(B, C) := hq.lift ⟨g, hg⟩ hfac
  have hV : ∀ x, V (f x) = g x := fun x => congrArg (fun k : C(A, C) => k x)
    (hq.lift_comp ⟨g, hg⟩ hfac)
  refine ⟨V, (V.continuous.isClosedEmbedding fun y y' hy => ?_).isEmbedding, hV⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨x', rfl⟩ := hs y'
  rw [hV, hV] at hy
  exact (h x x').2 hy

/-- Every point of the circle is that of a fraction of a turn. -/
theorem exists_fraction (u : Circle) : ∃ y : Icc (0 : ℝ) 1, Circle.exp (2 * π * y) = u := by
  obtain ⟨t, rfl⟩ := exists_exp_two_pi_mul u
  refine ⟨⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
    Circle.exp_eq_exp.2 ⟨-⌊t⌋, ?_⟩⟩
  simp only [Int.fract]
  push_cast
  ring

/-- Polar coordinates of a complex number. -/
theorem exists_polar (w : ℂ) : ∃ y : Icc (0 : ℝ) 1, w = ‖w‖ * Circle.exp (2 * π * y) := by
  obtain ⟨y, hy⟩ := exists_fraction (Circle.exp w.arg)
  exact ⟨y, by rw [hy, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

omit [T2Space M] in
/-- Points of the tube of a knot. -/
theorem tube_eq_iff {s t : ℝ} {w w' : ℂ} :
    T 0 (s, w) = T 0 (t, w') ↔ Circle.exp s = Circle.exp t ∧ w = w' := by
  rw [T.apply_eq_iff, Circle.exp_eq_exp]
  exact ⟨fun ⟨_, hw, k, hk⟩ => ⟨⟨k, by linarith⟩, hw⟩,
    fun ⟨⟨k, hk⟩, hw⟩ => ⟨rfl, hw, k, by linarith⟩⟩

/-- The tube of a knot with a collar of its boundary torus is a solid torus. -/
theorem exists_solidTorus {P : (ℝ × ℝ) × ℝ → M} (hP : ContinuousOn P (univ ×ˢ Icc 0 1))
    (hi : ∀ x y, ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1,
      P (x, r) = P (y, r') ↔ r = r' ∧ tubeTorus T x = tubeTorus T y)
    (h0 : ∀ x, P (x, 0) = tubeTorus T x) (he : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1, P (x, r) ∈ T.exterior) :
    ∃ V : Circle × closedBall (0 : ℂ) 1 → M, IsEmbedding V ∧
      range V = T.closedTube ∪ P '' (univ ×ˢ Icc 0 1) ∧
      (∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ ≤ 1 / 2 →
        V (Circle.exp t, w) = T 0 (t, 2 * w)) ∧
      ∀ (x y : ℝ) (w : closedBall (0 : ℂ) 1), (w : ℂ) = Circle.exp (2 * π * y) →
        V (Circle.exp (2 * π * x), w) = P ((x, y), 1) := by
  have hn : ∀ (ρ : Icc (0 : ℝ) 1) (u : Circle), ‖(ρ : ℂ) * u‖ = ρ := fun ρ u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ρ.2.1]
  let f : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 → Circle × closedBall (0 : ℂ) 1 :=
    fun p => (Circle.exp (2 * π * p.1.1), ⟨(p.2 : ℂ) * Circle.exp (2 * π * p.1.2),
      mem_closedBall_zero_iff.2 ((hn _ _).trans_le p.2.2.2)⟩)
  let g : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × Icc (0 : ℝ) 1 → M := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then T 0 (2 * π * p.1.1, 2 * ((p.2 : ℂ) * Circle.exp (2 * π * p.1.2))) else
      P ((p.1.1, p.1.2), max 0 (2 * p.2 - 1))
  have htt : ∀ x y : ℝ, tubeTorus T (x, y) = T 0 (2 * π * x, Circle.exp (2 * π * y)) :=
    fun _ _ => rfl
  have hmax : ∀ ρ : Icc (0 : ℝ) 1, max 0 (2 * (ρ : ℝ) - 1) ∈ Icc (0 : ℝ) 1 := fun ρ =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [ρ.2.2])⟩
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp => ?_
    · exact (T.continuous 0).comp (by fun_prop)
    · exact hP.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, hmax p.2⟩
    · have h2 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
      rw [hp, show max 0 (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, h0, htt, ← mul_assoc, h2, one_mul]
  have hs : Surjective f := fun ⟨u, w⟩ => by
    obtain ⟨x, rfl⟩ := exists_fraction u
    obtain ⟨y, hy⟩ := exists_polar (w : ℂ)
    exact ⟨((x, y), ⟨‖(w : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩),
      Prod.ext rfl (Subtype.ext hy.symm)⟩
  have hff : ∀ p q, f p = f q ↔ Circle.exp (2 * π * p.1.1) = Circle.exp (2 * π * q.1.1) ∧
      (p.2 : ℂ) * Circle.exp (2 * π * p.1.2) = (q.2 : ℂ) * Circle.exp (2 * π * q.1.2) := by
    intro p q
    rw [Prod.ext_iff, Subtype.ext_iff]
  have hTe : ∀ (s : ℝ) (w : ℂ), T 0 (s, w) ∈ T.exterior → 1 ≤ ‖w‖ := fun s w h => by
    by_contra hw
    exact h (mem_iUnion.2 ⟨0, (s, w), ⟨mem_univ _, mem_ball_zero_iff.2 (not_le.1 hw)⟩, rfl⟩)
  have hmix : ∀ p q, (p.2 : ℝ) ≤ 1 / 2 → 1 / 2 < (q.2 : ℝ) → f p ≠ f q ∧ g p ≠ g q := by
    intro p q hp hq
    constructor
    · intro h
      have := congrArg norm ((hff p q).1 h).2
      rw [hn, hn] at this
      linarith
    · intro h
      simp only [g, if_pos hp, if_neg hq.not_ge] at h
      have h1 := hTe _ _ (h ▸ he _ _ (hmax q.2))
      rw [norm_mul, hn, Complex.norm_ofNat] at h1
      have h2 : (2 : ℂ) * ((p.2 : ℝ) : ℂ) = 1 := by
        rw [show (p.2 : ℝ) = 1 / 2 by linarith]
        norm_num
      rw [← mul_assoc, h2, one_mul, ← htt, ← h0, hi _ _ _ ⟨le_rfl, zero_le_one⟩ _ (hmax _)] at h
      have := h.1.symm ▸ le_max_right 0 (2 * (q.2 : ℝ) - 1)
      linarith
  have hfg : ∀ p q, f p = f q ↔ g p = g q := by
    intro p q
    rcases le_or_gt (p.2 : ℝ) (1 / 2) with hp | hp <;>
      rcases le_or_gt (q.2 : ℝ) (1 / 2) with hq | hq
    · simp only [g, if_pos hp, if_pos hq, hff, tube_eq_iff]
      exact and_congr_right fun _ => (mul_right_inj' two_ne_zero).symm
    · exact iff_of_false (hmix p q hp hq).1 (hmix p q hp hq).2
    · exact iff_of_false (hmix q p hq hp).1.symm (hmix q p hq hp).2.symm
    · simp only [g, if_neg hp.not_ge, if_neg hq.not_ge, hff, hi _ _ _ (hmax _) _ (hmax _), htt,
        tube_eq_iff]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 := congrArg norm h2
        rw [hn, hn] at h3
        exact ⟨by rw [h3], h1, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) (h3 ▸ h2)⟩
      · rintro ⟨h3, h1, h2⟩
        exact ⟨h1, by rw [h2, show (p.2 : ℝ) = q.2 by linarith]⟩
  obtain ⟨V, hV, hVf⟩ := exists_isEmbedding_comp_eq hf hs hg hfg
  have hin : ∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ ≤ 1 / 2 →
      V (Circle.exp t, w) = T 0 (t, 2 * w) := fun t w hw => by
    obtain ⟨⟨⟨x, y⟩, ρ⟩, hp⟩ := hs (Circle.exp t, w)
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg (fun u => (u.2 : ℂ)) hp
    have h3 : (ρ : ℝ) ≤ 1 / 2 := by
      rw [← hn ρ (Circle.exp (2 * π * y))]
      exact (congrArg norm h2).trans_le hw
    rw [← hp, hVf]
    simp only [g, if_pos h3, tube_eq_iff]
    exact ⟨h1, congrArg (2 * ·) h2⟩
  have hout : ∀ (x y : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, ∀ w : closedBall (0 : ℂ) 1,
      (w : ℂ) = ((1 + r) / 2 : ℝ) * Circle.exp (2 * π * y) →
      V (Circle.exp (2 * π * x), w) = P ((x, y), r) := fun x y r hr w hw => by
    obtain ⟨x', hx⟩ := exists_fraction (Circle.exp (2 * π * x))
    obtain ⟨y', hy⟩ := exists_fraction (Circle.exp (2 * π * y))
    have hρ : (1 + r) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hp : f ((x', y'), ⟨_, hρ⟩) = (Circle.exp (2 * π * x), w) :=
      Prod.ext hx (Subtype.ext (by rw [hw, ← hy]))
    rw [← hp, hVf]
    have h1 : tubeTorus T (x', y') = tubeTorus T (x, y) := by
      rw [htt, htt, tube_eq_iff, hx, hy]
      exact ⟨rfl, rfl⟩
    rcases hr.1.eq_or_lt with rfl | h0r
    · rw [h0, ← h1, htt]
      have h2 : (2 : ℂ) * (((1 + 0) / 2 : ℝ) : ℂ) = 1 := by norm_num
      simp only [g]
      rw [if_pos (by norm_num), ← mul_assoc, h2, one_mul]
    · simp only [g]
      rw [if_neg (by linarith), show 2 * ((1 + r) / 2) - 1 = r by ring, max_eq_right hr.1,
        hi _ _ _ hr _ hr]
      exact ⟨rfl, h1⟩
  refine ⟨V, hV, ?_, hin, fun x y w hw => hout x y 1 ⟨zero_le_one, le_rfl⟩ w (by rw [hw]; norm_num)⟩
  apply subset_antisymm
  · rintro _ ⟨u, rfl⟩
    obtain ⟨p, rfl⟩ := hs u
    rw [hVf]
    rcases le_or_gt (p.2 : ℝ) (1 / 2) with hp | hp
    · simp only [g, if_pos hp]
      refine .inl (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩)
      rw [norm_mul, hn, Complex.norm_ofNat]
      linarith
    · simp only [g, if_neg hp.not_ge]
      exact .inr ⟨_, ⟨mem_univ _, hmax p.2⟩, rfl⟩
  · rintro y (hy | ⟨⟨⟨x, y⟩, r⟩, ⟨-, hr⟩, rfl⟩)
    · obtain ⟨i, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      obtain rfl := Subsingleton.elim i 0
      have hw' : ‖w / 2‖ ≤ 1 / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        linarith [mem_closedBall_zero_iff.1 hw]
      refine ⟨(Circle.exp s, ⟨w / 2, mem_closedBall_zero_iff.2 (hw'.trans (by norm_num))⟩), ?_⟩
      rw [hin _ _ hw', mul_div_cancel₀ _ two_ne_zero]
    · have hρ : ‖(((1 + r) / 2 : ℝ) : ℂ) * Circle.exp (2 * π * y)‖ ≤ 1 :=
        (hn ⟨(1 + r) / 2, by linarith [hr.1], by linarith [hr.2]⟩ _).trans_le (by
          show (1 + r) / 2 ≤ 1
          linarith [hr.2])
      exact ⟨_, hout x y r hr ⟨_, mem_closedBall_zero_iff.2 hρ⟩ rfl⟩

end FurtherProofs.ContactClass.DualCore
