/-
Collars of the boundary torus of the manifolds of a tree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Uniqueness

/-!
# Collars of the boundary torus

A space made of the pieces of a rooted tree is the union of a smaller copy of itself and a collar of
its boundary torus.  So the product of the torus and an interval that is attached to the boundary
torus is absorbed: the union is made of the same pieces.

## Main results

* `GraphManifold.Code.Realises.exists_collar`: the collar.
* `GraphManifold.Code.Realises.absorb`: collars are absorbed.
-/

open Topology Manifold3 Metric Set unitInterval

noncomputable section

universe u v

namespace FurtherProofs.GraphManifold

/-! ### Polar coordinates -/

/-- Every complex number is a multiple of a point of the circle. -/
theorem exists_circle_mul (z : ℂ) : ∃ u : Circle, z = (‖z‖ : ℂ) * u :=
  ⟨Circle.exp z.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

/-- Polar coordinates are unique. -/
theorem eq_of_mul_circle_eq {r s : ℝ} {u v : Circle} (hr : 0 < r) (hs : 0 ≤ s)
    (h : (r : ℂ) * u = s * v) : r = s ∧ u = v := by
  have e := congrArg norm h
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs] at e
  subst e
  exact ⟨rfl, Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)⟩

/-! ### Collars of the pieces -/

/-- The solid torus has a collar. -/
theorem exists_collar_solid : ∃ (a : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle)
    (c : (Circle × Circle) × I → closedBall (0 : ℂ) 1 × Circle),
    IsGluedAlong a c (fun x => (⟨x.1, by simp [x.1.norm_coe]⟩, x.2)) (fun x => (x, 0)) ∧
      ∀ x, c (x, 1) = (⟨x.1, by simp [x.1.norm_coe]⟩, x.2) := by
  have ha : ∀ y : closedBall (0 : ℂ) 1, ((1 / 2 : ℝ) : ℂ) * y ∈ closedBall (0 : ℂ) 1 := fun y => by
    have := mem_closedBall_zero_iff.1 y.2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real]
    norm_num
    linarith
  have hc : ∀ (u : Circle) (t : I), (((1 + t) / 2 : ℝ) : ℂ) * u ∈ closedBall (0 : ℂ) 1 :=
    fun u t => by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [t.2.1])]
      linarith [t.2.2]
  have hp : ∀ t : I, (0 : ℝ) < (1 + t) / 2 := fun t => by linarith [t.2.1]
  refine ⟨fun p => (⟨_, ha p.1⟩, p.2), fun q => (⟨_, hc q.1.1 q.2⟩, q.1.2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Continuous.isClosedEmbedding (by fun_prop) fun p q h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val h1))) h2
  · refine Continuous.isClosedEmbedding (by fun_prop) fun p q h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := eq_of_mul_circle_eq (hp _) (hp _).le (congrArg Subtype.val h1)
    exact Prod.ext (Prod.ext h4 h2) (Subtype.ext (by linarith))
  · refine eq_univ_of_forall fun p => ?_
    have h1 := mem_closedBall_zero_iff.1 p.1.2
    rcases le_total ‖(p.1 : ℂ)‖ (1 / 2) with h | h
    · refine Or.inl ⟨(⟨2 * p.1, ?_⟩, p.2), Prod.ext (Subtype.ext ?_) rfl⟩
      · rw [mem_closedBall_zero_iff, norm_mul]
        norm_num
        linarith
      · push_cast
        ring
    · obtain ⟨u, hu⟩ := exists_circle_mul (p.1 : ℂ)
      refine Or.inr ⟨((u, p.2), ⟨2 * ‖(p.1 : ℂ)‖ - 1, by linarith, by linarith⟩),
        Prod.ext (Subtype.ext ?_) rfl⟩
      conv_rhs => rw [hu]
      push_cast
      ring
  · rintro p ⟨x, t⟩
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h3 : ((1 / 2 : ℝ) : ℂ) * p.1 = (((1 + t) / 2 : ℝ) : ℂ) * x.1 := congrArg Subtype.val h1
      have h4 := congrArg norm h3
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hp t).le, Real.norm_of_nonneg (by norm_num)] at h4
      have h5 : t = 0 := Subtype.ext (by
        have := mem_closedBall_zero_iff.1 p.1.2
        have := t.2.1
        change (t : ℝ) = 0
        linarith)
      subst h5
      refine ⟨x, Prod.ext (Subtype.ext ?_) h2, rfl⟩
      have h6 : ((1 / 2 : ℝ) : ℂ) * p.1 = ((1 / 2 : ℝ) : ℂ) * x.1 := by simpa using h3
      exact mul_left_cancel₀ (by norm_num) h6
    · rintro ⟨y, rfl, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Prod.ext (Subtype.ext (by simp)) rfl
  · exact fun x => Prod.ext (Subtype.ext (by norm_num)) rfl

/-- The points of the pair of pants. -/
theorem mem_pants {z : ℂ} : z ∈ holedAnnulus 1 ↔ 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z - 3 / 4‖ := by
  have hc : ∀ j : Fin 1, holeCentre 1 j = 3 / 4 := fun j => by
    have h : √(1 / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2) = 3 / 4 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    rw [holeCentre, h, Subsingleton.elim j 0]
    simp
  simp only [holedAnnulus, mem_sdiff, mem_closedBall_zero_iff, not_lt, mem_iUnion, mem_ball,
    not_exists, hc, dist_eq_norm]
  norm_num
  tauto

/-- The outer part of the pair of pants is a round annulus. -/
theorem mem_pants_of_one_le {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 2) (u : Circle) :
    (r : ℂ) * u ∈ holedAnnulus 1 := by
  have hn : ‖(r : ℂ) * u‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h3 := norm_sub_norm_le ((r : ℂ) * u) (3 / 4)
  rw [hn] at h3
  norm_num at h3
  rw [mem_pants, hn]
  exact ⟨by linarith, h2, by linarith⟩

/-- The inner boundary circles of the pair of pants lie in the unit disc. -/
theorem norm_pantsCircle_le {i : Fin 3} (hi : i ≠ 0) (u : Circle) :
    ‖(boundaryCircle 1 i u : ℂ)‖ ≤ 1 := by
  induction i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      change ‖((1 / 4 : ℝ) : ℂ) * ((u⁻¹ : Circle) : ℂ)‖ ≤ 1
      rw [norm_mul, Circle.norm_coe, Complex.norm_real]
      norm_num
    | succ j =>
      have h := (norm_holeCentre_bounds 1 j).2
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith

/-- The pair of pants times the circle has a collar at the torus `0`, away from the others. -/
theorem exists_collar_pants : ∃ (a : holedAnnulus 1 × Circle → holedAnnulus 1 × Circle)
    (c : (Circle × Circle) × I → holedAnnulus 1 × Circle),
    IsGluedAlong a c (pantsTorus 0) (fun x => (x, 0)) ∧ (∀ x, c (x, 1) = pantsTorus 0 x) ∧
      ∀ i ≠ 0, ∀ x, a (pantsTorus i x) = pantsTorus i x := by
  let ρ : ℝ → ℝ := fun r => min r (r / 2 + 3 / 4)
  have hρ : ∀ r, r ≤ 3 / 2 → ρ r = r := fun r h => min_eq_left (by linarith)
  have hρ' : ∀ r, 3 / 2 ≤ r → ρ r = r / 2 + 3 / 4 := fun r h => min_eq_right (by linarith)
  have hn : ∀ z : holedAnnulus 1, 1 / 4 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 2 := fun z =>
    ⟨(mem_pants.1 z.2).1, (mem_pants.1 z.2).2.1⟩
  have hmono : StrictMono ρ := fun r s h => min_lt_min h (by linarith)
  have hpos : ∀ z : holedAnnulus 1, 0 < ‖(z : ℂ)‖ := fun z => by linarith [(hn z).1]
  have hρpos : ∀ z : holedAnnulus 1, 0 < ρ ‖(z : ℂ)‖ := fun z =>
    lt_min (hpos z) (by linarith [hpos z])
  have hpolar : ∀ (z : holedAnnulus 1) (u : Circle), (z : ℂ) = (‖(z : ℂ)‖ : ℂ) * u →
      ((ρ ‖(z : ℂ)‖ / ‖(z : ℂ)‖ : ℝ) : ℂ) * z = (ρ ‖(z : ℂ)‖ : ℂ) * u := fun z u h => by
    have h0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos z).ne'
    refine (congrArg (((ρ ‖(z : ℂ)‖ / ‖(z : ℂ)‖ : ℝ) : ℂ) * ·) h).trans ?_
    rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ h0]
  have hfix : ∀ z : holedAnnulus 1, ‖(z : ℂ)‖ ≤ 3 / 2 →
      ((ρ ‖(z : ℂ)‖ / ‖(z : ℂ)‖ : ℝ) : ℂ) * z = z := fun z h => by
    rw [hρ _ h, div_self (hpos z).ne', Complex.ofReal_one, one_mul]
  have ha : ∀ z : holedAnnulus 1, ((ρ ‖(z : ℂ)‖ / ‖(z : ℂ)‖ : ℝ) : ℂ) * z ∈ holedAnnulus 1 :=
    fun z => by
      rcases le_total ‖(z : ℂ)‖ (3 / 2) with h | h
      · rw [hfix z h]
        exact z.2
      · obtain ⟨u, hu⟩ := exists_circle_mul (z : ℂ)
        rw [hpolar z u hu, hρ' _ h]
        exact mem_pants_of_one_le (by linarith) (by linarith [(hn z).2]) u
  have hac : Continuous fun p : holedAnnulus 1 × Circle =>
      ((⟨_, ha p.1⟩, p.2) : holedAnnulus 1 × Circle) := by
    have h1 : Continuous fun p : holedAnnulus 1 × Circle => ‖(p.1 : ℂ)‖ := by fun_prop
    have h2 : Continuous fun p : holedAnnulus 1 × Circle => ρ ‖(p.1 : ℂ)‖ / ‖(p.1 : ℂ)‖ :=
      (h1.min (by fun_prop)).div h1 fun p => (hpos p.1).ne'
    exact (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd
  have hc : ∀ (u : Circle) (t : I), (((7 + t) / 4 : ℝ) : ℂ) * u ∈ holedAnnulus 1 := fun u t =>
    mem_pants_of_one_le (by linarith [t.2.1]) (by linarith [t.2.2]) u
  have hp : ∀ t : I, (0 : ℝ) < (7 + t) / 4 := fun t => by linarith [t.2.1]
  refine ⟨fun p => (⟨_, ha p.1⟩, p.2), fun q => (⟨_, hc q.1.1 q.2⟩, q.1.2),
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine hac.isClosedEmbedding fun p q h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨u, hu⟩ := exists_circle_mul (p.1 : ℂ)
    obtain ⟨v, hv⟩ := exists_circle_mul (q.1 : ℂ)
    have h3 := congrArg Subtype.val h1
    dsimp only at h3
    rw [hpolar _ u hu, hpolar _ v hv] at h3
    obtain ⟨h4, rfl⟩ := eq_of_mul_circle_eq (hρpos _) (hρpos _).le h3
    exact Prod.ext (Subtype.ext (by rw [hu, hv, hmono.injective h4])) h2
  · refine Continuous.isClosedEmbedding (by fun_prop) fun p q h => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := eq_of_mul_circle_eq (hp _) (hp _).le (congrArg Subtype.val h1)
    exact Prod.ext (Prod.ext h4 h2) (Subtype.ext (by linarith))
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨u, hu⟩ := exists_circle_mul (p.1 : ℂ)
    rcases le_total ‖(p.1 : ℂ)‖ (7 / 4) with h | h
    · rcases le_total ‖(p.1 : ℂ)‖ (3 / 2) with h' | h'
      · exact Or.inl ⟨p, Prod.ext (Subtype.ext (hfix _ h')) rfl⟩
      · have hm := mem_pants_of_one_le (r := 2 * ‖(p.1 : ℂ)‖ - 3 / 2) (by linarith) (by linarith) u
        have hnm : ‖((2 * ‖(p.1 : ℂ)‖ - 3 / 2 : ℝ) : ℂ) * u‖ = 2 * ‖(p.1 : ℂ)‖ - 3 / 2 := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
            (by linarith)]
        refine Or.inl ⟨(⟨_, hm⟩, p.2), Prod.ext (Subtype.ext ?_) rfl⟩
        dsimp only
        rw [hpolar ⟨_, hm⟩ u (by rw [hnm])]
        dsimp only
        rw [hnm, hρ' _ (by linarith)]
        conv_rhs => rw [hu]
        push_cast
        ring
    · refine Or.inr ⟨((u, p.2), ⟨4 * ‖(p.1 : ℂ)‖ - 7, by linarith, by linarith [(hn p.1).2]⟩),
        Prod.ext (Subtype.ext ?_) rfl⟩
      conv_rhs => rw [hu]
      push_cast
      ring
  · rintro p ⟨x, t⟩
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨u, hu⟩ := exists_circle_mul (p.1 : ℂ)
      have h3 := congrArg Subtype.val h1
      dsimp only at h3
      rw [hpolar _ u hu] at h3
      obtain ⟨h4, rfl⟩ := eq_of_mul_circle_eq (hρpos _) (hp _).le h3
      have h5 : 3 / 2 ≤ ‖(p.1 : ℂ)‖ := by
        by_contra h5
        rw [hρ _ (by linarith)] at h4
        linarith [t.2.1]
      rw [hρ' _ h5] at h4
      have h6 : ‖(p.1 : ℂ)‖ = 2 := by linarith [t.2.1, (hn p.1).2]
      refine ⟨x, Prod.ext (Subtype.ext ?_) h2, Prod.ext rfl (Subtype.ext ?_)⟩
      · rw [hu, h6]
        rfl
      · change (t : ℝ) = 0
        linarith
    · rintro ⟨y, rfl, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have h6 : ‖((pantsTorus 0 x).1 : ℂ)‖ = 2 := by
        change ‖((2 : ℝ) : ℂ) * x.1‖ = 2
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
        norm_num
      refine Prod.ext (Subtype.ext ?_) rfl
      dsimp only
      rw [hpolar _ x.1 (by rw [h6]; rfl), h6, hρ' _ (by norm_num)]
      norm_num
  · refine fun x => Prod.ext (Subtype.ext ?_) rfl
    change (((7 + (1 : ℝ)) / 4 : ℝ) : ℂ) * x.1 = ((2 : ℝ) : ℂ) * x.1
    norm_num
  · exact fun i hi x => Prod.ext (Subtype.ext (hfix _
      ((norm_pantsCircle_le hi x.1).trans (by norm_num)))) rfl

/-! ### Collars of the spaces of a tree -/

/-- Closed embeddings of the two pieces of a glued space are one closed embedding of the space if
they meet in the seam. -/
theorem IsGluedAlong.exists_isClosedEmbedding {A B N Y M : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace M] {f : A → Y} {g : B → Y}
    {a : N → A} {b : N → B} (h : IsGluedAlong f g a b) {f' : A → M} {g' : B → M}
    (hf : IsClosedEmbedding f') (hg : IsClosedEmbedding g')
    (h' : ∀ x z, f' x = g' z ↔ ∃ y, x = a y ∧ z = b y) :
    ∃ e : Y → M, IsClosedEmbedding e ∧ (∀ x, e (f x) = f' x) ∧ ∀ z, e (g z) = g' z := by
  have hS := (hf.isClosed_range.union hg.isClosed_range).isClosedEmbedding_subtypeVal
  have hf' : IsClosedEmbedding (codRestrict f' (range f' ∪ range g') fun x => Or.inl ⟨x, rfl⟩) :=
    hS.of_comp_iff.1 hf
  have hg' : IsClosedEmbedding (codRestrict g' (range f' ∪ range g') fun x => Or.inr ⟨x, rfl⟩) :=
    hS.of_comp_iff.1 hg
  have h₁ : IsGluedAlong _ _ a b := ⟨hf', hg', eq_univ_of_forall ?_, fun x z =>
    Subtype.ext_iff.trans (h' x z)⟩
  · obtain ⟨e, he, he'⟩ := h.exists_homeomorph h₁ (Homeomorph.refl _) (Homeomorph.refl _)
      (fun _ => rfl) fun _ => rfl
    exact ⟨_, hS.comp e.isClosedEmbedding, fun x => congrArg Subtype.val (he x),
      fun z => congrArg Subtype.val (he' z)⟩
  · rintro ⟨_, ⟨x, rfl⟩ | ⟨x, rfl⟩⟩
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]

/-- A space made of the pieces of a rooted tree is the union of a smaller copy of itself and a
collar of its boundary torus. -/
theorem Code.Realises.exists_collar {s : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (h : s.Realises M φ) :
    ∃ (a : M → M) (c : (Circle × Circle) × I → M),
      IsGluedAlong a c φ (fun x => (x, 0)) ∧ ∀ x, c (x, 1) = φ x := by
  cases s with
  | solid =>
    obtain ⟨e, he⟩ := h
    obtain ⟨a, c, h, h1⟩ := exists_collar_solid
    refine ⟨e ∘ a ∘ e.symm, e ∘ c, ⟨e.isClosedEmbedding.comp (h.left.comp
      e.symm.isClosedEmbedding), e.isClosedEmbedding.comp h.right, ?_, fun m q => ?_⟩, fun x =>
      (congrArg e (h1 x)).trans (he x.1 x.2).symm⟩
    · rw [range_comp, e.symm.surjective.range_comp, range_comp, ← image_union, h.cover, image_univ,
        e.range_coe]
    · refine e.injective.eq_iff.trans ((h.eq_iff _ _).trans (exists_congr fun x => and_congr_left
        fun _ => ?_))
      rw [Homeomorph.symm_apply_eq, ← he]
  | node A s B t =>
    obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ht, hKL, hcov, rfl⟩ := h
    have h := isGluedAlong_of_isAttached hj hK hL hKL hcov
    obtain ⟨a, c, hac, h1, ha⟩ := exists_collar_pants
    have hseam : ∀ y, a (nodeSeam A B y) = nodeSeam A B y := by
      rintro (y | y)
      exacts [ha 1 (by decide) _, ha 2 (by decide) _]
    obtain ⟨k, hk, hkj, hki⟩ := h.exists_isClosedEmbedding (hj.comp hac.left) h.right fun x z =>
      (h.eq_iff _ _).trans (exists_congr fun y => and_congr_left fun _ =>
        ⟨fun e => hac.left.injective (e.trans (hseam y).symm), fun e => e ▸ hseam y⟩)
    refine ⟨k, j ∘ c, ⟨hk, hj.comp hac.right, ?_, fun m q => ?_⟩, fun x => congrArg j (h1 x)⟩
    · refine eq_univ_of_forall fun m => ?_
      rcases h.cover.symm.subset (mem_univ m) with ⟨p, rfl⟩ | ⟨z, rfl⟩
      · rcases hac.cover.symm.subset (mem_univ p) with ⟨p, rfl⟩ | ⟨q, rfl⟩
        exacts [Or.inl ⟨_, hkj p⟩, Or.inr ⟨q, rfl⟩]
      · exact Or.inl ⟨_, hki z⟩
    · have hp : ∀ p, k (j p) = j (c q) ↔ ∃ x, j p = j (pantsTorus 0 x) ∧ q = (x, 0) := fun p => by
        rw [hkj]
        exact hj.injective.eq_iff.trans ((hac.eq_iff p q).trans (exists_congr fun x =>
          and_congr_left fun _ => hj.injective.eq_iff.symm))
      rcases h.cover.symm.subset (mem_univ m) with ⟨p, rfl⟩ | ⟨z, rfl⟩
      · exact hp p
      · constructor
        · intro e
          have e' : Sum.elim Subtype.val Subtype.val z = j (c q) := (hki z).symm.trans e
          rw [e']
          exact (hp _).1 (by rw [← e', hki])
        · rintro ⟨x, e, rfl⟩
          rw [e]
          exact (hp _).2 ⟨x, rfl, rfl⟩

/-- **Collars are absorbed.**  A product of the torus and the interval that is attached to the
boundary torus changes nothing. -/
theorem Code.Realises.absorb {s : Code} {K : Type u} {M : Type v} [TopologicalSpace K]
    [TopologicalSpace M] {f : Circle × Circle → K} (h : s.Realises K f) {i : K → M}
    {c : (Circle × Circle) × I → M} (hc : IsGluedAlong i c f fun x => (x, 0)) :
    s.Realises M fun x => c (x, 1) := by
  obtain ⟨a, b, hab, h1⟩ := h.exists_collar
  obtain ⟨e, -, he⟩ := hab.exists_homeomorph hc (Homeomorph.refl _) (Homeomorph.refl _)
    (fun _ => rfl) fun _ => rfl
  convert h.congr e using 1
  exact funext fun x => (he (x, 1)).symm.trans (congrArg e (h1 x))

end FurtherProofs.GraphManifold
