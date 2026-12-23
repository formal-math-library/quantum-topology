/-
A body cut into an open ball by a collar, singular discs and singular annuli.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.BallExtension

/-!
# Bodies cut into a ball

The piece at the boundary of a bordered diagram, with a collar of its surface pushed into the
handlebody added, is cut into an open ball by the collar, the torus, discs at the circles and
annuli from the loops to the axes.  Only the complement of the ball is described: maps on it are
given piece by piece, and those to the circle extend over the body.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsBallCut`: the cut.

## Main results

* `FloerTheory.BorderedUniqueness.IsBallCut.exists_glue`: maps on the complement of the ball.
* `FloerTheory.BorderedUniqueness.IsBallCut.exists_circle_extension`: the extension.
-/

open Set Metric Topology Function BorderedFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- The collar `K` of the surface `S`, the torus `bd`, the discs `D` and the annuli `G` cut the body
`W` into the open ball `B`; the discs and the annuli start at the inner end of the collar, over the
circles `a` and the loops `l`. -/
structure IsBallCut (bd : Set M) (φ : ℝ × ℝ → M) (W S B : Set M) (a : Fin n → Circle → M)
    (l : Fin 2 → Circle → M) (K : C(↥S × Icc (0 : ℝ) 1, M))
    (D : Fin n → C(closedBall (0 : ℂ) 1, M)) (G : Fin 2 → C(Circle × Icc (0 : ℝ) 1, M)) : Prop where
  /-- The body is compact. -/
  isCompact : IsCompact W
  /-- The ball lies in the body. -/
  ball_subset : B ⊆ W
  /-- It is open there. -/
  isOpen_ball : IsOpen (Subtype.val ⁻¹' B : Set W)
  /-- It is an open ball. -/
  nonempty_homeomorph : Nonempty (↥B ≃ₜ ball (0 : ℂ × ℝ) 1)
  /-- The rest of the body is made of the four pieces. -/
  sdiff_eq : W \ B = range K ∪ bd ∪ (⋃ i, range (D i)) ∪ ⋃ s, range (G s)
  /-- The collar is embedded. -/
  collar_isEmbedding : IsEmbedding K
  /-- Its outer end is the surface. -/
  collar_one : ∀ x : S, K (x, ⟨1, right_mem_Icc.2 zero_le_one⟩) = x
  /-- It misses the torus. -/
  collar_boundary : Disjoint (range K) bd
  /-- The discs are embedded and miss the torus. -/
  disc_isEmbedding : ∀ i, IsEmbedding (D i) ∧ Disjoint (range (D i)) bd
  /-- Their circles are the inner ends over the circles. -/
  disc_boundary : ∀ i (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
    ∀ x : S, (x : M) = a i u → D i z = K (x, ⟨0, left_mem_Icc.2 zero_le_one⟩)
  /-- Only these meet the collar. -/
  disc_mem_iff : ∀ i z, D i z ∈ range K ↔ ‖(z : ℂ)‖ = 1
  /-- The discs are disjoint and miss the annuli. -/
  disc_disjoint : (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
    ∀ i s, Disjoint (range (D i)) (range (G s))
  /-- The annuli are embedded. -/
  annulus_isEmbedding : ∀ s, IsEmbedding (G s)
  /-- They start over the loops. -/
  annulus_zero : ∀ s u (x : S), (x : M) = l s u →
    G s (u, ⟨0, left_mem_Icc.2 zero_le_one⟩) = K (x, ⟨0, left_mem_Icc.2 zero_le_one⟩)
  /-- Only there they meet the collar. -/
  annulus_mem_iff : ∀ s u r, G s (u, r) ∈ range K ↔ (r : ℝ) = 0
  /-- They meet the torus at the other ends. -/
  annulus_boundary_iff : ∀ s u r, G s (u, r) ∈ bd ↔ (r : ℝ) = 1
  /-- These are the axes. -/
  annulus_one : ∀ s (t : ℝ),
    G s (Circle.exp (2 * π * t), ⟨1, right_mem_Icc.2 zero_le_one⟩) = φ (axisPoint s t)
  /-- Two annuli meet in a segment. -/
  annulus_meet : ∀ x y, G 0 x = G 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2

/-- Data on a surjective image of a compact space descend. -/
theorem exists_descend {Z A E : Type*} [TopologicalSpace Z] [TopologicalSpace A]
    [TopologicalSpace E] [CompactSpace Z] [T2Space A] (q : C(Z, A)) (hq : Surjective q)
    (f : C(Z, E)) (h : ∀ z z', q z = q z' → f z = f z') : ∃ F : C(A, E), ∀ z, F (q z) = f z := by
  have hquot : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  exact ⟨hquot.lift f h, fun z => DFunLike.congr_fun (hquot.lift_comp f h) z⟩

namespace IsBallCut

variable [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {W S B : Set M}
  {a : Fin n → Circle → M} {l : Fin 2 → Circle → M} {K : C(↥S × Icc (0 : ℝ) 1, M)}
  {D : Fin n → C(closedBall (0 : ℂ) 1, M)} {G : Fin 2 → C(Circle × Icc (0 : ℝ) 1, M)}

omit [T2Space M] in
/-- The pieces lie in the body off the ball. -/
theorem mem_sdiff (h : IsBallCut bd φ W S B a l K D G) :
    (∀ p, K p ∈ W \ B) ∧ bd ⊆ W \ B ∧ (∀ i z, D i z ∈ W \ B) ∧ ∀ s p, G s p ∈ W \ B := by
  rw [h.sdiff_eq]
  exact ⟨fun p => .inl (.inl (.inl (mem_range_self p))), fun x hx => .inl (.inl (.inr hx)),
    fun i z => .inl (.inr (mem_iUnion.2 ⟨i, mem_range_self z⟩)),
    fun s p => .inr (mem_iUnion.2 ⟨s, mem_range_self p⟩)⟩

omit [T2Space M] in
/-- The surface lies in the body. -/
theorem subset (h : IsBallCut bd φ W S B a l K D G) : S ⊆ W := fun x hx => by
  have := h.mem_sdiff.1 (⟨x, hx⟩, ⟨1, right_mem_Icc.2 zero_le_one⟩)
  rw [h.collar_one ⟨x, hx⟩] at this
  exact this.1

/-- **Maps on the rest of the body**: maps on the collar, on the plane over the torus, on the
discs and on the annuli which agree at the ends descend to one map. -/
theorem exists_glue (h : IsBallCut bd φ W S B a l K D G) [CompactSpace S]
    (hφc : Continuous φ) (hφr : range φ = bd)
    (hφi : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)))
    (ha : ∀ i, range (a i) ⊆ S) (hl : ∀ s, range (l s) ⊆ S)
    {E : Type*} [TopologicalSpace E] (fK : C(↥S × Icc (0 : ℝ) 1, E)) (fB : C(ℝ × ℝ, E))
    (hper : ∀ x y, φ x = φ y → fB x = fB y) (fD : Fin n → C(closedBall (0 : ℂ) 1, E))
    (hfD : ∀ i (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
      ∀ x : S, (x : M) = a i u → fD i z = fK (x, ⟨0, left_mem_Icc.2 zero_le_one⟩))
    (fG : Fin 2 → C(Circle × Icc (0 : ℝ) 1, E))
    (hfG0 : ∀ s u (x : S), (x : M) = l s u →
      fG s (u, ⟨0, left_mem_Icc.2 zero_le_one⟩) = fK (x, ⟨0, left_mem_Icc.2 zero_le_one⟩))
    (hfG1 : ∀ s (t : ℝ),
      fG s (Circle.exp (2 * π * t), ⟨1, right_mem_Icc.2 zero_le_one⟩) = fB (axisPoint s t))
    (hfG : ∀ r, fG 0 (1, r) = fG 1 (1, r)) :
    ∃ F : C(↥(W \ B), E), (∀ p, F ⟨K p, h.mem_sdiff.1 p⟩ = fK p) ∧
      (∀ i z, F ⟨D i z, h.mem_sdiff.2.2.1 i z⟩ = fD i z) ∧
      (∀ s p, F ⟨G s p, h.mem_sdiff.2.2.2 s p⟩ = fG s p) ∧
      ∀ x (hx : φ x ∈ W \ B), F ⟨φ x, hx⟩ = fB x := by
  let sq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have : CompactSpace sq := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hsq : ∀ x, ∃ y ∈ sq, φ y = φ x := fun x => ⟨(Int.fract x.1, Int.fract x.2),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ((hφi _ _).2 ⟨-⌊x.1⌋, -⌊x.2⌋, Prod.ext
      (show Int.fract x.1 = x.1 + ((-⌊x.1⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring)
      (show Int.fract x.2 = x.2 + ((-⌊x.2⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring)⟩)⟩
  let q : C(((↥S × Icc (0 : ℝ) 1) ⊕ sq) ⊕
      ((Fin n × closedBall (0 : ℂ) 1) ⊕ (Fin 2 × (Circle × Icc (0 : ℝ) 1))), ↥(W \ B)) :=
    ⟨Sum.elim (Sum.elim (fun p => ⟨K p, h.mem_sdiff.1 p⟩)
        fun x => ⟨φ x, h.mem_sdiff.2.1 (hφr ▸ mem_range_self _)⟩)
      (Sum.elim (fun p => ⟨D p.1 p.2, h.mem_sdiff.2.2.1 _ _⟩)
        fun p => ⟨G p.1 p.2, h.mem_sdiff.2.2.2 _ _⟩),
    ((K.continuous.subtype_mk _).sumElim ((hφc.comp continuous_subtype_val).subtype_mk _)).sumElim
      (((continuous_prod_of_discrete_left.2 fun i => (D i).continuous).subtype_mk _).sumElim
        ((continuous_prod_of_discrete_left.2 fun s => (G s).continuous).subtype_mk _))⟩
  let f : C(((↥S × Icc (0 : ℝ) 1) ⊕ sq) ⊕
      ((Fin n × closedBall (0 : ℂ) 1) ⊕ (Fin 2 × (Circle × Icc (0 : ℝ) 1))), E) :=
    ⟨Sum.elim (Sum.elim fK (fB ∘ Subtype.val))
      (Sum.elim (fun p => fD p.1 p.2) fun p => fG p.1 p.2),
    (fK.continuous.sumElim (fB.continuous.comp continuous_subtype_val)).sumElim
      ((continuous_prod_of_discrete_left.2 fun i => (fD i).continuous).sumElim
        (continuous_prod_of_discrete_left.2 fun s => (fG s).continuous))⟩
  have hq : Surjective q := fun ⟨y, hy⟩ => by
    have hy' := hy
    rw [h.sdiff_eq, ← hφr] at hy'
    rcases hy' with ((⟨p, rfl⟩ | ⟨x, rfl⟩) | hy') | hy'
    · exact ⟨.inl (.inl p), rfl⟩
    · obtain ⟨z, hz, hzx⟩ := hsq x
      exact ⟨.inl (.inr ⟨z, hz⟩), Subtype.ext hzx⟩
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy'
      exact ⟨.inr (.inl (i, z)), rfl⟩
    · obtain ⟨s, p, rfl⟩ := mem_iUnion.1 hy'
      exact ⟨.inr (.inr (s, p)), rfl⟩
  -- where two pieces meet
  have hKD : ∀ p i z, K p = D i z → fK p = fD i z := fun p i z e => by
    have hn := (h.disc_mem_iff i z).1 ⟨p, e⟩
    let u : Circle := ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hn⟩
    have hb := h.disc_boundary i z u rfl ⟨a i u, ha i (mem_range_self u)⟩ rfl
    rw [hfD i z u rfl ⟨a i u, ha i (mem_range_self u)⟩ rfl,
      h.collar_isEmbedding.injective (e.trans hb)]
  have hKG : ∀ p s u r, K p = G s (u, r) → fK p = fG s (u, r) := fun p s u r e => by
    obtain rfl : r = ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
      Subtype.ext ((h.annulus_mem_iff s u r).1 ⟨p, e⟩)
    have hb := h.annulus_zero s u ⟨l s u, hl s (mem_range_self u)⟩ rfl
    rw [hfG0 s u ⟨l s u, hl s (mem_range_self u)⟩ rfl,
      h.collar_isEmbedding.injective (e.trans hb)]
  have hBG : ∀ (x : ℝ × ℝ) s u r, φ x = G s (u, r) → fB x = fG s (u, r) := fun x s u r e => by
    obtain rfl : r = ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
      Subtype.ext ((h.annulus_boundary_iff s u r).1 (e ▸ hφr ▸ mem_range_self x))
    obtain ⟨t, ht⟩ := Circle.exp_surjective u
    obtain rfl : u = Circle.exp (2 * π * (t / (2 * π))) := by
      rw [← ht, mul_div_cancel₀ t (by positivity)]
    rw [hfG1]
    exact hper _ _ (e.trans (h.annulus_one s _))
  have hbdK : ∀ x p, φ x ≠ K p := fun x p e =>
    disjoint_left.1 h.collar_boundary (mem_range_self p) (e ▸ hφr ▸ mem_range_self x)
  have hbdD : ∀ x i z, φ x ≠ D i z := fun x i z e =>
    disjoint_left.1 (h.disc_isEmbedding i).2 (mem_range_self z) (e ▸ hφr ▸ mem_range_self x)
  have hDD : ∀ i z i' z', D i z = D i' z' → fD i z = fD i' z' := fun i z i' z' e => by
    obtain rfl : i = i' := by_contra fun hne =>
      disjoint_left.1 (h.disc_disjoint.1 hne) (mem_range_self z) ⟨z', e.symm⟩
    rw [(h.disc_isEmbedding i).1.injective e]
  have hDG : ∀ i z s p, D i z ≠ G s p := fun i z s p e =>
    disjoint_left.1 (h.disc_disjoint.2 i s) (mem_range_self z) ⟨p, e.symm⟩
  have hGG : ∀ s p s' p', G s p = G s' p' → fG s p = fG s' p' := by
    intro s p s' p' e
    obtain rfl | hne := eq_or_ne s s'
    · rw [(h.annulus_isEmbedding s).injective e]
    obtain ⟨u, r⟩ := p
    obtain ⟨u', r'⟩ := p'
    fin_cases s <;> fin_cases s'
    · exact absurd rfl hne
    · obtain ⟨h1, h2, h3⟩ := (h.annulus_meet (u, r) (u', r')).1 e
      obtain rfl : u = 1 := h1
      obtain rfl : u' = 1 := h2
      obtain rfl : r = r' := h3
      exact hfG r
    · obtain ⟨h1, h2, h3⟩ := (h.annulus_meet (u', r') (u, r)).1 e.symm
      obtain rfl : u' = 1 := h1
      obtain rfl : u = 1 := h2
      obtain rfl : r' = r := h3
      exact (hfG r').symm
    · exact absurd rfl hne
  obtain ⟨F, hF⟩ := exists_descend q hq f fun z z' e => by
    have e' := congrArg Subtype.val e
    rcases z with ((p | x) | (⟨i, z⟩ | ⟨s, u, r⟩)) <;>
      rcases z' with ((p' | x') | (⟨i', z'⟩ | ⟨s', u', r'⟩))
    · exact congrArg fK (h.collar_isEmbedding.injective e')
    · exact absurd e'.symm (hbdK _ _)
    · exact hKD _ _ _ e'
    · exact hKG _ _ _ _ e'
    · exact absurd e' (hbdK _ _)
    · exact hper _ _ e'
    · exact absurd e' (hbdD _ _ _)
    · exact hBG _ _ _ _ e'
    · exact (hKD _ _ _ e'.symm).symm
    · exact absurd e'.symm (hbdD _ _ _)
    · exact hDD _ _ _ _ e'
    · exact absurd e' (hDG _ _ _ _)
    · exact (hKG _ _ _ _ e'.symm).symm
    · exact (hBG _ _ _ _ e'.symm).symm
    · exact absurd e'.symm (hDG _ _ _ _)
    · exact hGG _ _ _ _ e'
  refine ⟨F, fun p => hF (.inl (.inl p)), fun i z => hF (.inr (.inl (i, z))),
    fun s p => hF (.inr (.inr (s, p))), fun x hx => ?_⟩
  obtain ⟨z, hz, hzx⟩ := hsq x
  rw [← hper z x hzx, show (⟨φ x, hx⟩ : ↥(W \ B)) = q (.inl (.inr ⟨z, hz⟩)) from
    Subtype.ext hzx.symm]
  exact hF (.inl (.inr ⟨z, hz⟩))

/-- A closed curve in the circle has a logarithm over the line, moved by a constant over one
period. -/
theorem exists_logarithm (u : C(Circle, Circle)) :
    ∃ (L : C(ℝ, ℝ)) (c : ℝ), (∀ t, Circle.exp (L t) = u (Circle.exp (2 * π * t))) ∧
      (∀ t, L (t + 1) = L t + c) ∧ Circle.exp c = 1 := by
  let f : C(ℝ, Circle) := ⟨fun t => u (Circle.exp (2 * π * t)), by fun_prop⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (f 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 θ₀ hθ₀
  have hf : ∀ t, Circle.exp (L t) = f t := congrFun hL
  have hfp : ∀ t, f (t + 1) = f t := fun t => by
    show u (Circle.exp _) = u (Circle.exp _)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hconst : ∀ t, Circle.exp (L (t + 1) - L t) = 1 := fun t => by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hf, hf, hfp, mul_inv_cancel]
  refine ⟨L, L 1 - L 0, hf, fun t => ?_, by simpa using hconst 0⟩
  have hc : ∀ t, L (t + 1) - L t = L (0 + 1) - L 0 := fun t =>
    Circle.isCoveringMap_exp.const_of_comp (g := fun t => L (t + 1) - L t) (by fun_prop)
      (fun a b => (hconst a).trans (hconst b).symm) t 0
  have := hc t
  rw [zero_add] at this
  linarith

/-- The circle times the interval is the line times the interval modulo one. -/
theorem exists_descend_circle {E : Type*} [TopologicalSpace E] (f : C(ℝ × Icc (0 : ℝ) 1, E))
    (h : ∀ t r, f (t + 1, r) = f (t, r)) :
    ∃ F : C(Circle × Icc (0 : ℝ) 1, E), ∀ t r, F (Circle.exp (2 * π * t), r) = f (t, r) := by
  let e : ℝ → Circle := fun t => Circle.exp (2 * π * t)
  have hs : Surjective e := fun u => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective u
    exact ⟨t / (2 * π), by show Circle.exp _ = u; rw [mul_div_cancel₀ t (by positivity)]; exact ht⟩
  have he : IsOpenQuotientMap e := ⟨hs, by fun_prop,
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap⟩
  let q : C(ℝ × Icc (0 : ℝ) 1, Circle × Icc (0 : ℝ) 1) := ⟨fun p => (e p.1, p.2), by fun_prop⟩
  have hq : IsQuotientMap q := (he.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hz : ∀ (k : ℤ) t r, f (t + k, r) = f (t, r) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro t r
      rw [Int.cast_add, Int.cast_one, ← add_assoc, h]
      exact ih t r
    | pred i ih =>
      intro t r
      rw [← h]
      rw [show t + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring]
      exact ih t r
  have hf : Function.FactorsThrough f q := by
    rintro ⟨t, r⟩ ⟨t', r'⟩ (hp : (e t, r) = (e t', r'))
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hp
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h1 : Circle.exp (2 * π * t) = Circle.exp (2 * π * t'))
    have : t = t' + k := by
      have h2 : (2 : ℝ) * π ≠ 0 := by positivity
      apply mul_left_cancel₀ h2
      linear_combination hk
    show f (t, r) = f (t', r)
    rw [this, hz]
  exact ⟨hq.lift f hf, fun t r => DFunLike.congr_fun (hq.lift_comp f hf) (t, r)⟩

/-- **Maps to the circle extend**: a map of the surface to the circle with logarithms on the
circles extends over the body. -/
theorem exists_circle_extension (h : IsBallCut bd φ W S B a l K D G) [CompactSpace S]
    (hφc : Continuous φ) (hφr : range φ = bd)
    (hφi : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)))
    (ha : ∀ i, range (a i) ⊆ S) (hl : ∀ s, range (l s) ⊆ S) (hlc : ∀ s, Continuous (l s))
    (hl1 : l 1 1 = l 0 1) (u : C(S, Circle))
    (hu : ∀ i, ∃ θ : C(Circle, ℝ), ∀ (t : Circle) (x : S), (x : M) = a i t →
      u x = Circle.exp (θ t)) :
    ∃ F : C(W, Circle), ∀ x : S, F (inclusion h.subset x) = u x := by
  -- the discs
  choose θ hθ using hu
  have hsph : IsClosedEmbedding fun t : Circle =>
      (⟨(t : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe t).le⟩ : closedBall (0 : ℂ) 1) :=
    (by fun_prop : Continuous fun t : Circle =>
      (⟨(t : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe t).le⟩ : closedBall (0 : ℂ) 1))
      |>.isClosedEmbedding fun s t hst =>
        Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) hst)
  choose Θ hΘ using fun i => ContinuousMap.exists_extension' hsph (θ i)
  -- the annuli
  have hL : ∀ s, ∃ (L : C(ℝ, ℝ)) (c : ℝ),
      (∀ t, Circle.exp (L t) =
        u ⟨l s (Circle.exp (2 * π * t)), hl s (mem_range_self _)⟩) ∧
      (∀ t, L (t + 1) = L t + c) ∧ Circle.exp c = 1 := fun s =>
    exists_logarithm ⟨fun v => u ⟨l s v, hl s (mem_range_self v)⟩,
      u.continuous.comp ((hlc s).subtype_mk _)⟩
  choose L c hLu hLp hc using hL
  have hL0 : Circle.exp (L 1 0) = Circle.exp (L 0 0) := by
    rw [hLu, hLu]
    exact congrArg u (Subtype.ext (by simp [hl1]))
  have hfGs : ∀ s : Fin 2, ∃ f : C(Circle × Icc (0 : ℝ) 1, Circle), ∀ t r,
      f (Circle.exp (2 * π * t), r) =
        Circle.exp ((1 - (r : ℝ)) * (L s t - L s 0) + r * (c s * t)) * Circle.exp (L 0 0) :=
    fun s =>
    exists_descend_circle ⟨fun p =>
      Circle.exp ((1 - (p.2 : ℝ)) * (L s p.1 - L s 0) + p.2 * (c s * p.1)) * Circle.exp (L 0 0),
      by fun_prop⟩ fun t r => by
        show Circle.exp ((1 - (r : ℝ)) * (L s (t + 1) - L s 0) + r * (c s * (t + 1))) * _ =
          Circle.exp ((1 - (r : ℝ)) * (L s t - L s 0) + r * (c s * t)) * _
        rw [hLp, show (1 - (r : ℝ)) * (L s t + c s - L s 0) + r * (c s * (t + 1)) =
          ((1 - (r : ℝ)) * (L s t - L s 0) + r * (c s * t)) + c s by ring,
          Circle.exp_add _ (c s), hc, mul_one]
  choose fG hfG using hfGs
  have hexp0 : Circle.exp (L 0 0) = u ⟨l 0 1, hl 0 (mem_range_self _)⟩ := by
    rw [hLu]
    exact congrArg u (Subtype.ext (by simp))
  have hzc : ∀ s (k : ℤ), Circle.exp (c s * k) = 1 := fun s k => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (hc s)
    exact Circle.exp_eq_one.2 ⟨m * k, by rw [hm]; push_cast; ring⟩
  obtain ⟨F, hFK, -, -, -⟩ := h.exists_glue hφc hφr hφi ha hl
    ⟨fun p => u p.1, by fun_prop⟩
    ⟨fun x => Circle.exp (c 1 * x.1 + c 0 * x.2) * Circle.exp (L 0 0), by fun_prop⟩
    (fun x y hxy => by
      obtain ⟨i, j, rfl⟩ := (hφi x y).1 hxy
      show Circle.exp (c 1 * (y.1 + i) + c 0 * (y.2 + j)) * _ = _
      rw [show c 1 * (y.1 + i) + c 0 * (y.2 + j) = (c 1 * y.1 + c 0 * y.2) + c 1 * i + c 0 * j by
        ring, Circle.exp_add, Circle.exp_add, hzc, hzc, mul_one, mul_one]
      rfl)
    (fun i => ⟨fun z => Circle.exp (Θ i z), by fun_prop⟩)
    (fun i z t hzt x hx => by
      obtain rfl : z = ⟨(t : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe t).le⟩ :=
        Subtype.ext hzt
      show Circle.exp (Θ i _) = u x
      rw [show Θ i _ = θ i t from congrFun (hΘ i) t, hθ i t x hx])
    fG
    (fun s v x hx => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective v
      obtain rfl : v = Circle.exp (2 * π * (t / (2 * π))) := by
        rw [← ht, mul_div_cancel₀ t (by positivity)]
      show fG s _ = u x
      rw [hfG]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, mul_assoc]
      rw [show (Circle.exp (L s 0))⁻¹ * Circle.exp (L 0 0) = 1 by
        fin_cases s
        · exact inv_mul_cancel _
        · exact (congrArg (fun w => w⁻¹ * Circle.exp (L 0 0)) hL0).trans (inv_mul_cancel _),
        mul_one, hLu]
      exact congrArg u (Subtype.ext hx.symm))
    (fun s t => by
      show fG s _ = Circle.exp (c 1 * (axisPoint s t).1 + c 0 * (axisPoint s t).2) * _
      rw [hfG]
      fin_cases s <;> simp [axisPoint])
    (fun r => by
      have h0 := hfG 0 0 r
      have h1 := hfG 1 0 r
      simp only [mul_zero, Circle.exp_zero, sub_self, add_zero, one_mul] at h0 h1
      exact h0.trans h1.symm)
  have : CompactSpace W := isCompact_iff_compactSpace.1 h.isCompact
  let e : (Subtype.val ⁻¹' B : Set W) ≃ₜ B :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, h.ball_subset y.2⟩, y.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨F', hF'⟩ := exists_circle_extension_over_ball h.isOpen_ball
    (h.nonempty_homeomorph.map e.trans)
    (F.comp ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, by fun_prop⟩)
  refine ⟨F', fun x => ?_⟩
  have hx := h.mem_sdiff.1 (x, ⟨1, right_mem_Icc.2 zero_le_one⟩)
  rw [h.collar_one x] at hx
  refine (hF' ⟨inclusion h.subset x, hx.2⟩).trans ?_
  show F ⟨(x : M), hx⟩ = u x
  rw [show (⟨(x : M), hx⟩ : ↥(W \ B)) = ⟨K (x, ⟨1, right_mem_Icc.2 zero_le_one⟩), h.mem_sdiff.1 _⟩
    from Subtype.ext (h.collar_one x).symm]
  exact hFK _

end IsBallCut

end FloerTheory.BorderedUniqueness

end
