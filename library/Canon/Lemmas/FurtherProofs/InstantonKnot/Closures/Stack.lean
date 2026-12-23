/-
The torus round a band in a stack of floors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ClosureFold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Staircase

/-!
# Stacks of floors

A space is made from a product with an interval by gluing top to bottom.  The factor of the product
consists of `k` floors over a surface.  Over a band of the surface the top of each floor is glued to
the bottom of the next one, so the space contains the product of the band and a circle.

## Main definition

* `InstantonKnot.IsStack f g E r ψ k b A`: such a gluing.

## Main result

* `InstantonKnot.IsStack.exists_isTorusRound`: the product of the band and a circle.
-/

open Set Topology Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M S T Z : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace Z] {f : M → ℝ} {g : ℝ → ℝ} {r : M ⊕ Icc (-1 : ℝ) 1 × T → Z}
  {E : M → Icc (-1 : ℝ) 1 × T → Prop} {ψ : T → S × Circle} {k : ℕ} {b : Circle × ℝ → S}
  {A : Set S}

/-- Points of one height that are glued when the points of `M` are glued to those of the product
with an interval by the relation `E` only. -/
def GluedBy (E : M → Icc (-1 : ℝ) 1 × T → Prop) :
    M ⊕ Icc (-1 : ℝ) 1 × T → M ⊕ Icc (-1 : ℝ) 1 × T → Prop
  | .inl x, .inl x' => x = x'
  | .inr p, .inr p' => p = p'
  | .inl x, .inr p => E x p
  | .inr p, .inl x => E x p

/-- The space `T` consists of `k` floors over `S`, numbered by the roots of unity, the lowest one
being `A`.  The map `r` glues top to bottom, over the band `b` each floor to the next one, and it
glues nothing else there. -/
structure IsStack (f : M → ℝ) (g : ℝ → ℝ) (E : M → Icc (-1 : ℝ) 1 × T → Prop)
    (r : M ⊕ Icc (-1 : ℝ) 1 × T → Z) (ψ : T → S × Circle) (k : ℕ) (b : Circle × ℝ → S)
    (A : Set S) : Prop where
  isFolding : IsFolding (piecesHeight f g) r
  apply_eq_iff : ∀ y y', piecesHeight f g y = piecesHeight f g y' → (r y = r y' ↔ GluedBy E y y')
  notMem : ∀ m p, E m p → (ψ p.2).1 ∉ range b
  isEmbedding : IsEmbedding ψ
  range_eq : range ψ = {p | p.2 ^ k = 1 ∧ (p.1 ∈ A ∨ p.2 ≠ 1)}
  next : ∀ x x', (ψ x).1 ∈ range b → (ψ x').1 = (ψ x).1 →
    (ψ x').2 = (ψ x).2 * Circle.exp (2 * Real.pi / k) →
      r (.inr (⟨1, by norm_num⟩, x)) = r (.inr (⟨-1, by norm_num⟩, x'))

/-- The direction of a point of a floor. -/
def heading (k : ℕ) (ζ : Circle) (t : ℝ) : Circle := ζ * Circle.exp (Real.pi * (1 + t) / k)

/-- The torus `w` round the band `b` contains the floors over the band, and nothing else. -/
structure IsTorusRound (r : M ⊕ Icc (-1 : ℝ) 1 × T → Z) (ψ : T → S × Circle) (k : ℕ)
    (b : Circle × ℝ → S) (w : (Circle × Circle) × ℝ → Z) : Prop where
  isOpenEmbedding : IsOpenEmbedding w
  apply_eq : ∀ t x z s, (ψ x).1 = b (z, s) → r (.inr (t, x)) = w ((heading k (ψ x).2 t, z), s)
  exists_of_mem : ∀ y, r y ∈ range w → ∃ t x, y = .inr (t, x) ∧ (ψ x).1 ∈ range b

theorem heading_neg_one (ζ : Circle) : heading k ζ (-1) = ζ := by simp [heading]

theorem heading_one (ζ : Circle) : heading k ζ 1 = ζ * Circle.exp (2 * Real.pi / k) := by
  rw [heading]
  congr 2
  ring

theorem continuous_heading : Continuous fun p : Circle × ℝ => heading k p.1 p.2 := by
  unfold heading
  fun_prop

/-- The power of a direction. -/
theorem heading_pow (hk : 0 < k) (ζ : Circle) (t : ℝ) :
    heading k ζ t ^ k = ζ ^ k * Circle.exp (Real.pi * (1 + t)) := by
  have : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
  rw [heading, mul_pow, ← Circle.exp_nsmul]
  congr 2
  simp [nsmul_eq_mul]
  field_simp

/-- Each end of a floor has the direction of the other end of another floor. -/
theorem exists_heading_eq_heading (hk : 0 < k) (ζ : Circle) {s t : ℝ}
    (h : s = 1 ∧ t = -1 ∨ s = -1 ∧ t = 1) :
    ∃ ξ : Circle, ξ ^ k = ζ ^ k ∧ heading k ξ t = heading k ζ s := by
  refine ⟨heading k ζ (s - t - 1), ?_, ?_⟩
  · rw [heading_pow hk, mul_eq_left]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show Real.pi * (1 + (1 - -1 - 1)) = 2 * Real.pi by ring, Circle.exp_two_pi]
    · rw [show Real.pi * (1 + (-1 - 1 - 1)) = -(2 * Real.pi) by ring, Circle.exp_neg,
        Circle.exp_two_pi, inv_one]
  · rw [heading, heading, heading, mul_assoc, ← Circle.exp_add]
    congr 2
    ring

/-- Two times with one direction. -/
theorem eq_or_of_exp_eq {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (h : Circle.exp (Real.pi * (1 + s)) = Circle.exp (Real.pi * (1 + t))) :
    s = t ∨ (s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  have h1 : s - t = 2 * n := by
    have := Real.pi_pos
    nlinarith [mul_left_cancel₀ this.ne' (show Real.pi * (s - t) = Real.pi * (2 * n) by linarith)]
  have h2 : (n : ℝ) ≤ 1 := by linarith [hs.2, ht.1]
  have h3 : (-1 : ℝ) ≤ n := by linarith [hs.1, ht.2]
  have h4 : n ≤ 1 := by exact_mod_cast h2
  have h5 : -1 ≤ n := by exact_mod_cast h3
  interval_cases n
  · norm_num at h1
    exact .inr (.inr ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩)
  · exact .inl (by norm_num at h1; linarith)
  · norm_num at h1
    exact .inr (.inl ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩)

/-- Every direction is that of a root of unity at some time. -/
theorem exists_heading_eq (hk : 0 < k) (η ζ : Circle) :
    ∃ ξ : Circle, ξ ^ k = ζ ∧ ∃ t ∈ Icc (-1 : ℝ) 1, heading k ξ t = η := by
  obtain ⟨t, ht, h⟩ : ∃ t ∈ Icc (-1 : ℝ) 1, Circle.exp (Real.pi * (1 + t)) = η ^ k * ζ⁻¹ := by
    have h0 := Real.pi_pos
    have h1 := Complex.neg_pi_lt_arg (η ^ k * ζ⁻¹ : Circle)
    have h2 := Complex.arg_le_pi (η ^ k * ζ⁻¹ : Circle)
    rcases le_or_gt 0 (Complex.arg (η ^ k * ζ⁻¹ : Circle)) with h3 | h3
    · refine ⟨Complex.arg (η ^ k * ζ⁻¹ : Circle) / Real.pi - 1, ⟨?_, ?_⟩, ?_⟩
      · have := div_nonneg h3 h0.le
        linarith
      · have := (div_le_one h0).2 h2
        linarith
      · rw [add_sub_cancel, mul_div_cancel₀ _ h0.ne', Circle.exp_arg]
    · refine ⟨Complex.arg (η ^ k * ζ⁻¹ : Circle) / Real.pi + 1, ⟨?_, ?_⟩, ?_⟩
      · have := (lt_div_iff₀ h0).2 (show -1 * Real.pi < _ by linarith)
        linarith
      · have := div_neg_of_neg_of_pos h3 h0
        linarith
      · rw [show Real.pi * (1 + (Complex.arg (η ^ k * ζ⁻¹ : Circle) / Real.pi + 1)) =
          Complex.arg (η ^ k * ζ⁻¹ : Circle) + 2 * Real.pi by field_simp; ring,
          Circle.exp_add_two_pi, Circle.exp_arg]
  refine ⟨heading k η (-1 - (1 + t)), ?_, t, ht, ?_⟩
  · rw [heading_pow hk, show Real.pi * (1 + (-1 - (1 + t))) = -(Real.pi * (1 + t)) by ring,
      Circle.exp_neg, h, mul_inv, inv_inv, mul_inv_cancel_left]
  · rw [heading, heading, mul_assoc, ← Circle.exp_add,
      show Real.pi * (1 + (-1 - (1 + t))) / k + Real.pi * (1 + t) / k = 0 by ring, Circle.exp_zero,
      mul_one]

namespace IsStack

/-- Over the band nothing is glued at one height. -/
theorem eq_of (h : IsStack f g E r ψ k b A) {t : Icc (-1 : ℝ) 1} {x : T}
    {y : M ⊕ Icc (-1 : ℝ) 1 × T} (hx : (ψ x).1 ∈ range b) (he : r (.inr (t, x)) = r y)
    (hy : piecesHeight f g y = g t) : y = .inr (t, x) := by
  have h1 := (h.apply_eq_iff (.inr (t, x)) y hy.symm).1 he
  rcases y with m | p
  · exact absurd hx (h.notMem m _ h1)
  · exact congrArg _ (Eq.symm h1)

/-- **The torus round the band.** -/
theorem exists_isTorusRound [CompactSpace M] [CompactSpace T] [T2Space Z]
    (h : IsStack f g E r ψ k b A) (hk : 0 < k) (hb : IsOpenEmbedding b) (hbA : range b ⊆ A)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, g t = t) : ∃ w, IsTorusRound r ψ k b w := by
  let U : Set Circle := {ζ | ζ ^ k = 1}
  have hU : CompactSpace U := isCompact_iff_compactSpace.1
    (isClosed_eq (continuous_pow k) continuous_const).isCompact
  -- the floors over the band
  have hex : ∀ p : U × Circle × ℝ, ∃ x, ψ x = (b p.2, (p.1 : Circle)) := fun p =>
    h.range_eq.superset (show (b p.2, (p.1 : Circle)) ∈ _ from
      ⟨p.1.2, .inl (hbA (mem_range_self _))⟩)
  choose β hβ using hex
  have hβc : Continuous β := h.isEmbedding.continuous_iff.2 <| by
    rw [show ψ ∘ β = fun p => (b p.2, (p.1 : Circle)) from funext hβ]
    have := hb.continuous
    fun_prop
  have hβb : ∀ p, (ψ (β p)).1 ∈ range b := fun p => by rw [hβ]; exact mem_range_self _
  have hβx : ∀ x z s, (ψ x).1 = b (z, s) → ∃ hx : (ψ x).2 ∈ U, β (⟨_, hx⟩, z, s) = x :=
    fun x z s hx => ⟨(h.range_eq.subset (mem_range_self x)).1,
      h.isEmbedding.injective (by rw [hβ]; exact Prod.ext hx.symm rfl)⟩
  -- the directions
  let κ : U × Icc (-1 : ℝ) 1 → Circle := fun p => heading k p.1 p.2
  have hκ : Continuous κ := continuous_heading.comp
    (f := fun p : U × Icc (-1 : ℝ) 1 => ((p.1 : Circle), (p.2 : ℝ))) (by fun_prop)
  have hκs : Surjective κ := fun η => by
    obtain ⟨ζ, hζ, t, ht, he⟩ := exists_heading_eq hk η 1
    exact ⟨(⟨ζ, hζ⟩, ⟨t, ht⟩), he⟩
  let Q : C((U × Icc (-1 : ℝ) 1) × Circle × ℝ, Circle × Circle × ℝ) :=
    ⟨Prod.map κ id, hκ.prodMap continuous_id⟩
  have hq : IsQuotientMap Q :=
    (hκ.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap Q.continuous
      (hκs.prodMap surjective_id)
  have hend : ∀ (ζ ζ' : U) (p : Circle × ℝ), heading k ζ 1 = ζ' →
      r (.inr (⟨1, by norm_num⟩, β (ζ, p))) = r (.inr (⟨-1, by norm_num⟩, β (ζ', p))) :=
    fun ζ ζ' p he => h.next _ _ (hβb _) (by rw [hβ, hβ]) (by rw [hβ, hβ, ← heading_one, he])
  -- two times and floors with one direction
  have hkey : ∀ p p' : U × Icc (-1 : ℝ) 1, κ p = κ p' → p = p' ∨
      ((p.2 : ℝ) = 1 ∧ (p'.2 : ℝ) = -1 ∧ heading k p.1 1 = p'.1) ∨
        ((p.2 : ℝ) = -1 ∧ (p'.2 : ℝ) = 1 ∧ heading k p'.1 1 = p.1) := by
    rintro ⟨⟨ζ, hζ⟩, s, hs⟩ ⟨⟨ζ', hζ'⟩, t, ht⟩ he
    have he : heading k ζ s = heading k ζ' t := he
    have h1 := congrArg (· ^ k) he
    simp only [heading_pow hk, show ζ ^ k = 1 from hζ, show ζ' ^ k = 1 from hζ', one_mul] at h1
    rcases eq_or_of_exp_eq hs ht h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (Prod.ext (Subtype.ext (mul_right_cancel he)) rfl)
    · exact .inr (.inl ⟨rfl, rfl, by rw [he, heading_neg_one]⟩)
    · exact .inr (.inr ⟨rfl, rfl, by rw [← he, heading_neg_one]⟩)
  let F : C((U × Icc (-1 : ℝ) 1) × Circle × ℝ, Z) :=
    ⟨fun p => r (.inr (p.1.2, β (p.1.1, p.2))), h.isFolding.continuous.comp (by fun_prop)⟩
  have hF : FactorsThrough F Q := by
    rintro ⟨p, x⟩ ⟨p', x'⟩ he
    obtain ⟨h1, rfl : x = x'⟩ := Prod.mk.inj he
    rcases hkey p p' h1 with rfl | h1 | h1
    · rfl
    · have h2 := hend p.1 p'.1 x h1.2.2
      rw [show (⟨1, _⟩ : Icc (-1 : ℝ) 1) = p.2 from Subtype.ext h1.1.symm,
        show (⟨-1, _⟩ : Icc (-1 : ℝ) 1) = p'.2 from Subtype.ext h1.2.1.symm] at h2
      exact h2
    · have h2 := hend p'.1 p.1 x h1.2.2
      rw [show (⟨1, _⟩ : Icc (-1 : ℝ) 1) = p'.2 from Subtype.ext h1.2.1.symm,
        show (⟨-1, _⟩ : Icc (-1 : ℝ) 1) = p.2 from Subtype.ext h1.1.symm] at h2
      exact h2.symm
  let w₀ : C(Circle × Circle × ℝ, Z) := hq.lift F hF
  have hw₀ : ∀ p x, w₀ (κ p, x) = r (.inr (p.2, β (p.1, x))) := fun p x =>
    DFunLike.congr_fun (hq.lift_comp F hF) (p, x)
  -- what is glued over the band
  have hsame : ∀ {ζ ζ' : U} {s t : Icc (-1 : ℝ) 1} {x x' : Circle × ℝ}, (s : ℝ) = t →
      r (.inr (s, β (ζ, x))) = r (.inr (t, β (ζ', x'))) → ζ = ζ' ∧ x = x' := by
    intro ζ ζ' s t x x' hst he
    obtain rfl : s = t := Subtype.ext hst
    have h1 := (Prod.mk.inj (Sum.inr_injective (h.eq_of (hβb _) he rfl))).2
    obtain ⟨h3, h4⟩ := Prod.mk.inj ((hβ _).symm.trans ((congrArg ψ h1.symm).trans (hβ _)))
    exact ⟨Subtype.ext h4, hb.injective h3⟩
  have hcross : ∀ {ζ ζ' : U} {s t : Icc (-1 : ℝ) 1} {x x' : Circle × ℝ}, (s : ℝ) = 1 →
      (t : ℝ) = -1 → r (.inr (s, β (ζ, x))) = r (.inr (t, β (ζ', x'))) →
        heading k ζ s = heading k ζ' t ∧ x = x' := by
    intro ζ ζ' s t x x' hs ht he
    obtain rfl : s = ⟨1, by norm_num⟩ := Subtype.ext hs
    obtain rfl : t = ⟨-1, by norm_num⟩ := Subtype.ext ht
    have h1 : heading k ζ 1 ^ k = 1 := by
      rw [heading_pow hk, show (ζ : Circle) ^ k = 1 from ζ.2, one_mul,
        show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
    obtain ⟨h2, h3⟩ := hsame rfl ((hend ζ ⟨_, h1⟩ x rfl).symm.trans he)
    exact ⟨by rw [heading_neg_one, ← h2], h3⟩
  have hinj : Injective w₀ := by
    rintro ⟨η, x⟩ ⟨η', x'⟩ he
    obtain ⟨p, rfl⟩ := hκs η
    obtain ⟨p', rfl⟩ := hκs η'
    rw [hw₀, hw₀] at he
    have h1 := h.isFolding.height _ _ he
    simp only [piecesHeight, Sum.elim_inr, hg _ p.2.2, hg _ p'.2.2] at h1
    rcases h1 with h1 | h1 | h1
    · obtain ⟨h2, h3⟩ := hsame h1 he
      rw [show p = p' from Prod.ext h2 (Subtype.ext h1), h3]
    · obtain ⟨h2, h3⟩ := hcross h1.1 h1.2 he
      exact Prod.ext h2 h3
    · obtain ⟨h2, h3⟩ := hcross h1.2 h1.1 he.symm
      exact Prod.ext h2.symm h3.symm
  have hform : ∀ t x z s, (ψ x).1 = b (z, s) →
      r (.inr (t, x)) = w₀ (heading k (ψ x).2 t, z, s) := fun t x z s hx => by
    obtain ⟨h1, h2⟩ := hβx x z s hx
    exact (hw₀ (⟨_, h1⟩, t) (z, s)).trans (by rw [h2]) |>.symm
  -- the points over the torus
  have hfib : ∀ y η x, r y = w₀ (η, x) → ∃ p, κ p = η ∧ y = .inr (p.2, β (p.1, x)) := by
    intro y η x he
    -- the height of the point, if need be at the other end
    obtain ⟨p, rfl, hp⟩ : ∃ p, κ p = η ∧ piecesHeight f g y = g p.2 := by
      obtain ⟨p, rfl⟩ := hκs η
      rw [hw₀] at he
      have h2 := h.isFolding.height _ _ he.symm
      simp only [piecesHeight, Sum.elim_inr, hg _ p.2.2] at h2
      rcases h2 with h2 | h2 | h2
      · exact ⟨p, rfl, by rw [hg _ p.2.2]; exact h2.symm⟩
      · obtain ⟨ξ, h3, h4⟩ := exists_heading_eq_heading hk p.1 (.inl ⟨h2.1, rfl⟩)
        exact ⟨(⟨ξ, h3.trans p.1.2⟩, ⟨-1, by norm_num⟩), h4, h2.2.trans (hg _ (by norm_num)).symm⟩
      · obtain ⟨ξ, h3, h4⟩ := exists_heading_eq_heading hk p.1 (.inr ⟨h2.1, rfl⟩)
        exact ⟨(⟨ξ, h3.trans p.1.2⟩, ⟨1, by norm_num⟩), h4, h2.2.trans (hg _ (by norm_num)).symm⟩
    rw [hw₀] at he
    exact ⟨p, rfl, h.eq_of (hβb _) he.symm hp⟩
  have hopen : IsOpenMap w₀ := fun W hW => by
    have : Nonempty (Circle × ℝ) := ⟨(1, 0)⟩
    let B := hb.toOpenPartialHomeomorph b
    have hB : ∀ p, B.symm (b p) = p := fun p => B.left_inv (mem_univ p)
    let O : Set (Icc (-1 : ℝ) 1 × T) := {q | (ψ q.2).1 ∈ range b}
    have hO : IsOpen O := hb.isOpen_range.preimage
      (continuous_fst.comp (h.isEmbedding.continuous.comp continuous_snd))
    have h1 : ContinuousOn (fun q : Icc (-1 : ℝ) 1 × T =>
        (heading k (ψ q.2).2 q.1, B.symm (ψ q.2).1)) O := by
      refine ContinuousOn.prodMk (continuous_heading.comp (f := fun q : Icc (-1 : ℝ) 1 × T =>
        ((ψ q.2).2, (q.1 : ℝ))) ?_).continuousOn (B.continuousOn_symm.comp
          (continuous_fst.comp (h.isEmbedding.continuous.comp continuous_snd)).continuousOn ?_)
      · have := h.isEmbedding.continuous
        fun_prop
      · intro q hq
        exact hb.toOpenPartialHomeomorph_target b ▸ hq
    refine (h.isFolding.continuous.isClosedMap.isQuotientMap h.isFolding.continuous
      h.isFolding.surjective).isOpen_preimage.1 ?_
    convert isOpenMap_inr _ (h1.isOpen_inter_preimage hO hW) using 1
    ext y
    constructor
    · rintro ⟨⟨η, x⟩, hx, he⟩
      obtain ⟨p, rfl, rfl⟩ := hfib y η x he.symm
      refine ⟨(p.2, β (p.1, x)), ⟨hβb _, ?_⟩, rfl⟩
      simpa only [mem_preimage, hβ, hB] using hx
    · rintro ⟨⟨t, x⟩, ⟨⟨p, hp⟩, hx⟩, rfl⟩
      refine ⟨_, hx, ?_⟩
      rw [hform t x p.1 p.2 hp.symm]
      simp only [← hp, hB]
  refine ⟨w₀ ∘ Homeomorph.prodAssoc _ _ _,
    (IsOpenEmbedding.of_continuous_injective_isOpenMap w₀.continuous hinj hopen).comp
      (Homeomorph.prodAssoc _ _ _).isOpenEmbedding, hform, ?_⟩
  rintro y ⟨⟨⟨η, z⟩, s⟩, he⟩
  obtain ⟨p, -, rfl⟩ := hfib y η (z, s) he.symm
  exact ⟨_, _, rfl, hβb _⟩

end IsStack

end FurtherProofs.InstantonKnot
