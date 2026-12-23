import Canon.Lemmas.BranchedCover.ThreeFold.TubeSheets
import Canon.Published2.SolidTori.Surgery

/-!
# Surgery along open solid tori

For the three-fold covering of the sphere the proofs use surgery along open solid tori whose first
coordinate is a number of turns.  It is the official surgery along these solid tori.

## Main results

* `Published2.Links.BranchedCover.isOpenFilling_iff`: the two kinds of surgery agree.
* `Published2.Links.BranchedCover.exists_isOpenFamily_sphereTube`: the tubes of a link in symmetric
  position, which the proofs use, are disjoint open solid tori.
-/

open Function Real Set Topology

namespace Published2.Links.BranchedCover

open _root_.BranchedCover (IsOpenFilling LiftedLink)

/-- The numbers of turns and the points of the plane cover the open solid torus. -/
theorem isLocalHomeomorph_turn :
    IsLocalHomeomorph fun p : ℝ × ℂ => (Circle.exp (2 * π * p.1), p.2) := fun p => by
  obtain ⟨e, he, h⟩ := isLocalHomeomorph_circleExp.comp
    (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').isLocalHomeomorph p.1
  exact ⟨e.prod (.refl ℂ), ⟨he, trivial⟩, funext fun q => Prod.ext (congrFun h q.1) rfl⟩

/-- Two numbers of turns give the same point of the circle exactly when they differ by an
integer. -/
theorem exp_turn_eq_iff {s t : ℝ} :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ k : ℤ, t = s + k := by
  rw [eq_comm, Circle.exp_eq_exp]
  exact exists_congr fun k => ⟨fun h => mul_left_cancel₀ two_pi_pos.ne' (by linear_combination h),
    fun h => by rw [h]; ring⟩

/-- Every point of the circle is given by a number of turns. -/
theorem exists_turn (z : Circle) : ∃ t : ℝ, Circle.exp (2 * π * t) = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨(2 * π)⁻¹ * t, by rw [mul_inv_cancel_left₀ two_pi_pos.ne']⟩

/-- A complex number other than zero is a positive multiple of a point of the circle. -/
theorem exists_radius_turn {v : ℂ} (hv : v ≠ 0) :
    ∃ r u : ℝ, 0 < r ∧ v = r * Circle.exp (2 * π * u) := by
  obtain ⟨u, hu⟩ := exists_turn (Circle.exp v.arg)
  exact ⟨‖v‖, u, norm_pos_iff.2 hv, by rw [hu, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

variable {X M ι : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- Open continuous maps of `ℝ × ℂ` that are injective and disjoint up to the period `1` of the
first coordinate come from disjoint open solid tori. -/
theorem exists_isOpenFamily {κ : ι → ℝ × ℂ → X} (hc : ∀ i, Continuous (κ i))
    (ho : ∀ i, IsOpenMap (κ i)) (hp : ∀ i t z, κ i (t + 1, z) = κ i (t, z))
    (hκ : ∀ i j p q, κ i p = κ j q → i = j ∧ (∃ k : ℤ, q.1 = p.1 + k) ∧ p.2 = q.2) :
    ∃ T : ι → Circle × ℂ → X, SolidTori.IsOpenFamily T ∧
      ∀ i p, κ i p = T i (Circle.exp (2 * π * p.1), p.2) := by
  choose θ hθ using exists_turn
  let T (i : ι) (p : Circle × ℂ) : X := κ i (θ p.1, p.2)
  have hT (i) (p : ℝ × ℂ) : κ i p = T i (Circle.exp (2 * π * p.1), p.2) := by
    obtain ⟨k, hk⟩ := exp_turn_eq_iff.1 (hθ (Circle.exp (2 * π * p.1))).symm
    show κ i p = κ i (_, _)
    rw [hk]
    simpa using
      ((show Periodic (fun t => κ i (t, p.2)) 1 from fun t => hp i t p.2).int_mul k p.1).symm
  have hi (i j) (p q : Circle × ℂ) (h : T i p = T j q) : i = j ∧ p = q := by
    obtain ⟨h1, h2, h3⟩ := hκ _ _ _ _ h
    have h4 := exp_turn_eq_iff.2 h2
    rw [hθ, hθ] at h4
    exact ⟨h1, Prod.ext h4 h3⟩
  have hq : IsOpenQuotientMap fun p : ℝ × ℂ => (Circle.exp (2 * π * p.1), p.2) :=
    ⟨fun p => ⟨(θ p.1, p.2), Prod.ext (hθ _) rfl⟩, isLocalHomeomorph_turn.continuous,
      isLocalHomeomorph_turn.isOpenMap⟩
  refine ⟨T, ⟨fun i => .of_continuous_injective_isOpenMap ?_ (fun p q h => (hi i i p q h).2) ?_,
    fun i j hij => disjoint_left.2 ?_⟩, hT⟩
  · rw [← hq.continuous_comp_iff]
    exact (hc i).congr (hT i)
  · rw [hq.isOpenMap_iff, ← show κ i = T i ∘ _ from funext (hT i)]
    exact ho i
  · rintro _ ⟨p, rfl⟩ ⟨q, hpq⟩
    exact hij (hi j i q p hpq).1.symm

variable {T : ι → Circle × ℂ → X} {ψ : X → M} {σ : ι → ℝ × ℂ → M}

/-- **Surgery along open solid tori.**  Let `T i` be disjoint open solid tori in a space `X`.  The
maps `ψ` and `σ i` present `M` as the result of surgery along them in the sense of the proofs, with
numbers of turns as first coordinates, exactly when `σ i` comes from maps `T' i` of `S¹ × ℂ` such
that `ψ` and `T' i` present `M` as the result of the official surgery. -/
theorem isOpenFilling_iff (hT : SolidTori.IsOpenFamily T) :
    IsOpenFilling (fun i p => T i (Circle.exp (2 * π * p.1), p.2)) ψ σ ↔
      ∃ T' : ι → Circle × ℂ → M, SolidTori.IsSurgery T (fun x => ψ x) T' ∧
        ∀ i p, σ i p = T' i (Circle.exp (2 * π * p.1), p.2) := by
  have hS : (⋃ i, range fun t : ℝ => T i (Circle.exp (2 * π * t), 0))ᶜ =
      {x | ∀ i z, T i (z, 0) ≠ x} := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists, mem_ofPred_eq]
    refine forall_congr' fun i => ⟨fun h z => ?_, fun h t => h _⟩
    obtain ⟨t, rfl⟩ := exists_turn z
    exact h t
  have himage : ψ '' {x | ∀ i z, T i (z, 0) ≠ x} =
      range fun x : {x : X // ∀ i z, T i (z, 0) ≠ x} => ψ x := image_eq_range _ _
  have hemb : IsOpenEmbedding ((⋃ i, range fun t : ℝ =>
      T i (Circle.exp (2 * π * t), 0))ᶜ.domRestrict ψ) ↔
        IsOpenEmbedding fun x : {x : X // ∀ i z, T i (z, 0) ≠ x} => ψ x := by
    rw [hS]
    rfl
  have hoff (i : ι) (z w : Circle) {r : ℝ} (hr : 0 < r) :
      T i (z, r * w) ∈ {x | ∀ i z, T i (z, 0) ≠ x} := by
    intro j z h
    obtain rfl : j = i := by_contra fun hij => disjoint_left.1 (hT.disjoint hij) ⟨_, h⟩ ⟨_, rfl⟩
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') w.coe_ne_zero
      (congrArg Prod.snd ((hT.isOpenEmbedding j).injective h)).symm
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [hemb] at h1
    simp only [hS, himage] at h6 h7
    simp only [← Circle.coe_exp] at h4
    have hglue (i t) {v : ℂ} (hv : v ≠ 0) : ∃ (u r : ℝ) (hr : 0 < r),
        v = r * Circle.exp (2 * π * u) ∧
          σ i (t, v) = ψ (⟨_, hoff i (Circle.exp (2 * π * u)) (Circle.exp (2 * π * t)) hr⟩ :
            {x : X // ∀ i z, T i (z, 0) ≠ x}) := by
      obtain ⟨r, u, hr, rfl⟩ := exists_radius_turn hv
      exact ⟨u, r, hr, rfl, h4 i t u r hr⟩
    have hinj (i j) (p q : ℝ × ℂ) (h : σ i p = σ j q) :
        i = j ∧ (∃ k : ℤ, q.1 = p.1 + k) ∧ p.2 = q.2 := by
      obtain ⟨s, v⟩ := p
      obtain ⟨t, w⟩ := q
      by_cases hv : v = 0 <;> by_cases hw : w = 0
      · subst hv hw
        exact (h5 i j s t h).imp_right fun hk => ⟨hk, rfl⟩
      · obtain ⟨_, _, _, -, hx⟩ := hglue j t hw
        subst hv
        exact absurd ⟨_, (h.trans hx).symm⟩ (h6 i s)
      · obtain ⟨_, _, _, -, hx⟩ := hglue i s hv
        subst hw
        exact absurd ⟨_, (h.symm.trans hx).symm⟩ (h6 j t)
      · obtain ⟨u, r, hr, rfl, hx⟩ := hglue i s hv
        obtain ⟨u', r', hr', rfl, hy⟩ := hglue j t hw
        have hxy := congrArg Subtype.val (h1.injective ((hx.symm.trans h).trans hy))
        obtain rfl : i = j :=
          by_contra fun hij => disjoint_left.1 (hT.disjoint hij) ⟨_, hxy⟩ ⟨_, rfl⟩
        obtain ⟨h8, h9⟩ := Prod.ext_iff.1 ((hT.isOpenEmbedding i).injective hxy)
        obtain rfl : r = r' := by
          simpa only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            norm_of_nonneg hr.le, norm_of_nonneg hr'.le] using congrArg norm h9
        exact ⟨rfl, exp_turn_eq_iff.1
          (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h9)),
          congrArg (fun z : Circle => (r * z : ℂ)) h8⟩
    obtain ⟨T', hT', hσ⟩ := exists_isOpenFamily (fun i => (h2 i).continuous)
      (fun i => (h2 i).isOpenMap) h3 hinj
    refine ⟨T', ⟨hT, hT', h1, ?_, fun i z w r x hr hx => ?_⟩, hσ⟩
    · ext y
      refine ⟨?_, fun hy => (h7 y).resolve_right fun ⟨i, t, ht⟩ => hy i _ ((hσ i _).symm.trans ht)⟩
      rintro ⟨x, rfl⟩ i w hw
      obtain ⟨t, rfl⟩ := exists_turn w
      exact h6 i t ⟨x, ((hσ i _).trans hw).symm⟩
    · obtain ⟨u, rfl⟩ := exists_turn z
      obtain ⟨t, rfl⟩ := exists_turn w
      rw [hx, ← h4 i t u r hr, hσ]
  · rintro ⟨T', h, hσ⟩
    obtain rfl : σ = fun i p => T' i (Circle.exp (2 * π * p.1), p.2) :=
      funext fun i => funext (hσ i)
    refine ⟨hemb.2 h.isOpenEmbedding, fun i => (h.isOpenFamily_new.isOpenEmbedding
      i).isLocalHomeomorph.comp isLocalHomeomorph_turn, fun i t v => ?_, fun i t u r hr => ?_,
      fun i j s t hst => ?_, fun i t ht => ?_, fun y => ?_⟩
    · exact congrArg (fun z => T' i (z, v)) (exp_turn_eq_iff.2 ⟨1, by simp⟩).symm
    · simpa only [Circle.coe_exp] using (h.exchange i (Circle.exp (2 * π * u))
        (Circle.exp (2 * π * t)) r ⟨_, hoff i _ _ hr⟩ hr rfl).symm
    · obtain rfl : i = j := by_contra fun hij =>
        disjoint_left.1 (h.isOpenFamily_new.disjoint hij) ⟨_, hst⟩ ⟨_, rfl⟩
      exact ⟨rfl, exp_turn_eq_iff.1 (congrArg Prod.fst
        ((h.isOpenFamily_new.isOpenEmbedding i).injective hst))⟩
    · simp only [hS, himage, h.range_eq] at ht
      exact ht i _ rfl
    · simp only [hS, himage, h.range_eq]
      refine or_iff_not_imp_left.2 fun hy => ?_
      simp only [mem_ofPred_eq, not_forall, not_not] at hy
      obtain ⟨i, w, hw⟩ := hy
      obtain ⟨t, rfl⟩ := exists_turn w
      exact ⟨i, t, hw⟩

/-- The tubes of good radius of a link in symmetric position, which the proofs use for surgery, are
disjoint open solid tori. -/
theorem exists_isOpenFamily_sphereTube {L : LiftedLink} {T : L.Tubes} {ρ : ℝ}
    (hρ : T.IsGoodRadius ρ) (n : Fin L.numComponents → ℤ) :
    ∃ U : Fin L.numComponents → Circle × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      SolidTori.IsOpenFamily U ∧
        ∀ i p, T.sphereTube ρ n i p = U i (Circle.exp (2 * π * p.1), p.2) :=
  exists_isOpenFamily (T.continuous_sphereTube ρ n) (fun _ => hρ.isOpenMap_sphereTube)
    (fun i t z => by simpa using T.sphereTube_add_intCast ρ n i t 1 z) fun i j p q h => by
      obtain ⟨hij, k, hk⟩ := hρ.sphereTube_eq_imp h
      exact ⟨hij, ⟨k, congrArg Prod.fst hk⟩, (congrArg Prod.snd hk).symm⟩

end Published2.Links.BranchedCover
