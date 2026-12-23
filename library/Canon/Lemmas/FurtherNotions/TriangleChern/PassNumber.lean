/-
The number of times that a path of tuples passes through a family of closed paths.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleFieldWinding
import Canon.Lemmas.FurtherNotions.TriangleChern.ClosedGluing

/-!
# Pass numbers

A closed path on a surface turns about the points of a tuple off it a number of times that is only
defined up to a constant, but the change of this number along a path of tuples is defined: it is
the number of times that the tuple passes through the closed path from its right to its left.  The
closed path may move as well.  In a family over a star-shaped set the number depends on the ends
of the path of parameters alone.

## Main definitions

* `FurtherNotions.TriangleChern.turns`: the turns of a closed gluing.
* `FurtherNotions.TriangleChern.passNumber`: the pass number.

## Main results

* `FurtherNotions.TriangleChern.passNumber_comp`: it is the difference of the turns at the ends.
* `FurtherNotions.TriangleChern.passNumber_eq_zero`: it vanishes when nothing is met.
* `FurtherNotions.TriangleChern.passNumber_mk`: it is the sum over the points of the tuple.
* `FurtherNotions.TriangleChern.passNumber_loopAt`: it does not depend on the base point of a curve.
* `FurtherNotions.TriangleChern.passNumber_single_mul`: it is a pair increment.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {E : Type*}

/-- The path `δ` does not meet the points of the tuple `A`. -/
def IsOff (A : SymmetricProductSpace S d) (δ : ℝ → S) : Prop := ∀ t ∈ Icc (0 : ℝ) 1, δ t ∉ points A

/-- The number of turns of the function `F` over the times from `0` to `1` at the parameter `z`. -/
def turns (F : E × ℝ → ℂ) (z : E) : ℤ :=
  round (increment (fun t => F (z, t)) 0 1 / (2 * π * Complex.I)).re

variable [ChartedSpace ℂ S]

open Classical in
/-- The number of times that the path of tuples `T` passes through the closed paths `Δ x`, from
their right to their left. -/
def passNumber (T : ℝ → SymmetricProductSpace S d) (Δ : ℝ → ℝ → S) : ℤ :=
  if h : ∃ F s, IsClosedGluing (Icc 0 1) T Δ s F then turns h.choose 1 - turns h.choose 0 else 0

variable [RiemannSurface S] [Nonempty S] {K : Set E} {f : E → SymmetricProductSpace S d}
  {δ : E → ℝ → S} {s s' : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E × ℝ → ℂ} {F F' : E × ℝ → ℂ}

section Turns

variable [TopologicalSpace E]

/-- The turns are whole where the path is off the tuple. -/
theorem IsClosedGluing.turns_mul (h : IsClosedGluing K f δ s F) {z : E} (hz : z ∈ K)
    (hcl : δ z 0 = δ z 1) (hoff : IsOff (f z) (δ z)) :
    (turns F z : ℂ) * (2 * π * Complex.I) = increment (fun t => F (z, t)) 0 1 := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hc : ContinuousOn (fun t => F (z, t)) (uIcc 0 1) :=
    hI ▸ h.continuousOn.comp (by fun_prop) fun t ht => ⟨hz, ht⟩
  have h0 : ∀ t ∈ uIcc (0 : ℝ) 1, F (z, t) ≠ 0 := fun t ht =>
    h.apply_ne_zero ⟨hz, hI ▸ ht⟩ (hoff t (hI ▸ ht))
  have e := exp_increment hc h0
  rw [h.apply_one hz hcl, div_self (h0 0 (by simp))] at e
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 e
  rw [turns, hm, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
    round_intCast]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Without zeros on a rectangle, and with the same values at both times, a function has the same
increments at both parameters. -/
theorem increment_eq_of_ne_zero {U : E × ℝ → ℂ} (hU : ContinuousOn U (K ×ˢ Icc 0 1)) {c : ℝ → E}
    {a b : ℝ} (hc : ContinuousOn c (uIcc a b)) (hm : MapsTo c (uIcc a b) K)
    (h0 : ∀ x ∈ uIcc a b, ∀ t ∈ Icc (0 : ℝ) 1, U (c x, t) ≠ 0)
    (hcl : ∀ x ∈ uIcc a b, U (c x, 1) = U (c x, 0)) :
    increment (fun t => U (c a, t)) 0 1 = increment (fun t => U (c b, t)) 0 1 := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h := rectIncrement_eq_zero (F := fun z : ℝ × ℝ => U (c z.1, z.2)) (a := a) (b := b) (c := 0)
    (d := 1) (hU.comp ((hc.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk
      continuous_snd.continuousOn) fun z hz => ⟨hm hz.1, hI ▸ hz.2⟩)
    fun z hz => h0 _ hz.1 _ (hI ▸ hz.2)
  simp only [rectIncrement] at h
  rw [increment_congr (f := fun x => U (c x, 1)) (g := fun x => U (c x, 0)) hcl] at h
  linear_combination -h

/-- The turns do not change while the path is off the tuple. -/
theorem IsClosedGluing.turns_eq (hfam : IsClosedFamily K f δ) (h : IsClosedGluing K f δ s F)
    {c : ℝ → E} {a b : ℝ} (hc : ContinuousOn c (uIcc a b)) (hm : MapsTo c (uIcc a b) K)
    (hoff : ∀ x ∈ uIcc a b, IsOff (f (c x)) (δ (c x))) : turns F (c a) = turns F (c b) := by
  rw [turns, turns, increment_eq_of_ne_zero h.continuousOn hc hm
    (fun x hx t ht => h.apply_ne_zero ⟨hm hx, ht⟩ (hoff x hx t ht))
    fun x hx => h.apply_one (hm hx) (hfam.closed _ (hm hx))]

end Turns

variable [NormedAddCommGroup E]

/-- **The change of the turns** is the same for all closed gluings. -/
theorem IsClosedGluing.turns_sub_turns (hfam : IsClosedFamily K f δ) (h : IsClosedGluing K f δ s F)
    (h' : IsClosedGluing K f δ s' F') {c : ℝ → E} {a b : ℝ} (hc : ContinuousOn c (uIcc a b))
    (hm : MapsTo c (uIcc a b) K) (ha : IsOff (f (c a)) (δ (c a))) (hb : IsOff (f (c b)) (δ (c b))) :
    turns F (c b) - turns F (c a) = turns F' (c b) - turns F' (c a) := by
  obtain ⟨U, hU, hU0, hFU, hUcl⟩ := h.exists_unit hfam h'
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have e := increment_eq_of_ne_zero hU hc hm (fun x hx t ht => hU0 _ ⟨hm hx, ht⟩)
    fun x hx => hUcl _ (hm hx)
  have key : ∀ z ∈ K, IsOff (f z) (δ z) → increment (fun t => F' (z, t)) 0 1 =
      increment (fun t => U (z, t)) 0 1 + increment (fun t => F (z, t)) 0 1 := by
    intro z hz hoff
    rw [increment_congr (g := fun t => U (z, t) * F (z, t)) fun t ht => hFU _ ⟨hz, hI ▸ ht⟩]
    exact increment_mul (hI ▸ hU.comp (by fun_prop) fun t ht => ⟨hz, ht⟩)
      (fun t ht => hU0 _ ⟨hz, hI ▸ ht⟩)
      (hI ▸ h.continuousOn.comp (by fun_prop) fun t ht => ⟨hz, ht⟩)
      fun t ht => h.apply_ne_zero ⟨hz, hI ▸ ht⟩ (hoff t (hI ▸ ht))
  have ha' := hm left_mem_uIcc
  have hb' := hm right_mem_uIcc
  have ea := key _ ha' ha
  have eb := key _ hb' hb
  rw [← h.turns_mul ha' (hfam.closed _ ha') ha, ← h'.turns_mul ha' (hfam.closed _ ha') ha] at ea
  rw [← h.turns_mul hb' (hfam.closed _ hb') hb, ← h'.turns_mul hb' (hfam.closed _ hb') hb] at eb
  have : ((turns F (c b) - turns F (c a) : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((turns F' (c b) - turns F' (c a) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    linear_combination ea - eb + e
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero this

/-- **The pass number is the difference of the turns** at the ends of the path of parameters. -/
theorem passNumber_comp (hfam : IsClosedFamily K f δ) (h : IsClosedGluing K f δ s F) {c : ℝ → E}
    (hc : ContinuousOn c (Icc 0 1)) (hm : MapsTo c (Icc 0 1) K) (h₀ : IsOff (f (c 0)) (δ (c 0)))
    (h₁ : IsOff (f (c 1)) (δ (c 1))) :
    passNumber (fun x => f (c x)) (fun x => δ (c x)) = turns F (c 1) - turns F (c 0) := by
  have hcomp := h.comp hc hm
  have hex : ∃ F s, IsClosedGluing (Icc 0 1) (fun x => f (c x)) (fun x => δ (c x)) s F :=
    ⟨_, _, hcomp⟩
  obtain ⟨s', hs'⟩ := hex.choose_spec
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rw [passNumber, dif_pos hex]
  exact hs'.turns_sub_turns (hfam.comp hc hm) hcomp (c := id) continuousOn_id
    (fun x hx => hI ▸ hx) h₀ h₁

section Line

variable {T T' : ℝ → SymmetricProductSpace S d} {Δ Δ' : ℝ → ℝ → S}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The unit interval is star-shaped about zero. -/
theorem smul_mem_unitInterval : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ Icc (0 : ℝ) 1 :=
  fun _ hz _ ht => ⟨mul_nonneg ht.1 hz.1, mul_le_one₀ ht.2 hz.1 hz.2⟩

/-- Any closed gluing on the unit interval computes the pass number. -/
theorem passNumber_eq (hfam : IsClosedFamily (Icc 0 1) T Δ)
    {s : IsManifold.maximalAtlas 𝓘(ℂ) ω S → ℝ × ℝ → ℂ} {F : ℝ × ℝ → ℂ}
    (h : IsClosedGluing (Icc 0 1) T Δ s F) (h₀ : IsOff (T 0) (Δ 0)) (h₁ : IsOff (T 1) (Δ 1)) :
    passNumber T Δ = turns F 1 - turns F 0 :=
  passNumber_comp hfam h continuousOn_id (mapsTo_id _) h₀ h₁

/-- It vanishes when nothing is met. -/
theorem passNumber_eq_zero (hfam : IsClosedFamily (Icc 0 1) T Δ)
    (hoff : ∀ x ∈ Icc (0 : ℝ) 1, IsOff (T x) (Δ x)) : passNumber T Δ = 0 := by
  obtain ⟨s, F, h⟩ := exists_isClosedGluing isCompact_Icc smul_mem_unitInterval hfam
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rw [passNumber_eq hfam h (hoff 0 (by simp)) (hoff 1 (by simp)), sub_eq_zero]
  exact (h.turns_eq hfam (c := id) continuousOn_id (fun x hx => hI ▸ hx)
    fun x hx => hoff x (hI ▸ hx)).symm

/-- It depends only on the values on the unit interval. -/
theorem passNumber_congr (hfam : IsClosedFamily (Icc 0 1) T Δ) (h₀ : IsOff (T 0) (Δ 0))
    (h₁ : IsOff (T 1) (Δ 1)) (hT : ∀ x ∈ Icc (0 : ℝ) 1, T' x = T x)
    (hΔ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Δ' x t = Δ x t) :
    passNumber T' Δ' = passNumber T Δ := by
  obtain ⟨s, F, h⟩ := exists_isClosedGluing isCompact_Icc smul_mem_unitInterval hfam
  have hpt : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Δ' a.1 a.2 = Δ a.1 a.2 := fun a ha =>
    hΔ _ ha.1 _ ha.2
  have hdom : ∀ φ, ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, a ∈ pathDomain T' Δ' φ →
      a ∈ pathDomain T Δ φ := fun φ a ha h => by
    simpa only [pathDomain, chartDomain, mem_ofPred_eq, hT _ ha.1, hpt a ha] using h
  have hfam' : IsClosedFamily (Icc 0 1) T' Δ' := ⟨hfam.tuple.congr hT, hfam.path.congr hpt,
    fun z hz => by rw [hΔ z hz 0 (by simp), hΔ z hz 1 (by simp), hfam.closed z hz]⟩
  have h' : IsClosedGluing (Icc 0 1) T' Δ' s F :=
    ⟨h.continuousOn, fun φ a ha hd => h.continuousWithinAt φ a ha (hdom φ a ha hd),
      fun φ a ha hd => h.ne_zero φ a ha (hdom φ a ha hd),
      fun φ ψ a ha hφ hψ => by
        rw [h.transition φ ψ a ha (hdom φ a ha hφ) (hdom ψ a ha hψ)]
        simp only [pairSlope, hT _ ha.1, hpt a ha],
      fun φ a ha hd => by rw [h.eq_mul φ a ha (hdom φ a ha hd), hT _ ha.1, hpt a ha],
      fun φ z hz hd => h.closed φ z hz (hdom φ _ ⟨hz, by simp⟩ hd)⟩
  have hoff : ∀ x ∈ Icc (0 : ℝ) 1, IsOff (T x) (Δ x) → IsOff (T' x) (Δ' x) := fun x hx h t ht => by
    rw [hT x hx, hΔ x hx t ht]
    exact h t ht
  rw [passNumber_eq hfam h h₀ h₁,
    passNumber_eq hfam' h' (hoff 0 (by simp) h₀) (hoff 1 (by simp) h₁)]

/-- **The pass number is the sum over the points** of the tuple. -/
theorem passNumber_mk {p : Fin d → ℝ → S} (hp : ∀ i, ContinuousOn (p i) (Icc 0 1))
    (hpath : ContinuousOn (fun a : ℝ × ℝ => Δ a.1 a.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hcl : ∀ x ∈ Icc (0 : ℝ) 1, Δ x 0 = Δ x 1)
    (h₀ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Δ 0 t ≠ p i 0) (h₁ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Δ 1 t ≠ p i 1) :
    passNumber (fun x => mk fun i => p i x) Δ = ∑ i, passNumber (fun x => single (p i x)) Δ := by
  have hone : ∀ i, IsClosedFamily (Icc 0 1) (fun x => single (p i x)) Δ := fun i =>
    ⟨(IND.continuous_single continuous_id).comp_continuousOn (hp i), hpath, hcl⟩
  have hall : IsClosedFamily (Icc 0 1) (fun x => mk fun i => p i x) Δ :=
    ⟨mk.continuous.comp_continuousOn (continuousOn_pi.2 hp), hpath, hcl⟩
  choose s F h using fun i => exists_isClosedGluing isCompact_Icc smul_mem_unitInterval (hone i)
  have hdom : ∀ φ a, a ∈ pathDomain (fun x => mk fun i => p i x) Δ φ → ∀ i,
      a ∈ pathDomain (fun x => single (p i x)) Δ φ := fun φ a ha i =>
    ⟨fun q hq => ha.1 q (by rw [mem_points_single.1 hq]; exact mem_points_mk.2 ⟨i, rfl⟩), ha.2⟩
  have hprod : IsClosedGluing (Icc 0 1) (fun x => mk fun i => p i x) Δ
      (fun φ a => ∏ i, s i φ a) fun a => ∏ i, F i a := by
    refine ⟨continuousOn_finsetProd _ fun i _ => (h i).continuousOn,
      fun φ a ha hd =>
        tendsto_finsetProd _ fun i _ => (h i).continuousWithinAt φ a ha (hdom φ a hd i),
      fun φ a ha hd => Finset.prod_ne_zero_iff.2 fun i _ => (h i).ne_zero φ a ha (hdom φ a hd i),
      fun φ ψ a ha hφ hψ => ?_, fun φ a ha hd => ?_,
      fun φ z hz hd => Finset.prod_congr rfl fun i _ => (h i).closed φ z hz (hdom φ _ hd i)⟩
    · simp only [fun i => (h i).transition φ ψ a ha (hdom φ a hφ i) (hdom ψ a hψ i),
        Finset.prod_mul_distrib]
      congr 1
      simp [pairSlope, single, pairProd_mk]
    · simp only [fun i => (h i).eq_mul φ a ha (hdom φ a hd i), Finset.prod_mul_distrib]
      congr 1
      simp [resultant, single, pairProd_mk]
  have hoff : ∀ x ∈ Icc (0 : ℝ) 1, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Δ x t ≠ p i x) →
      (IsOff (mk fun i => p i x) (Δ x) ∧ ∀ i, IsOff (single (p i x)) (Δ x)) ∧
        turns (fun a => ∏ i, F i a) x = ∑ i, turns (F i) x := by
    intro x hx hne
    have ho : IsOff (mk fun i => p i x) (Δ x) := fun t ht hmem => by
      obtain ⟨i, hi⟩ := mem_points_mk.1 hmem
      exact hne i t ht hi.symm
    have ho' : ∀ i, IsOff (single (p i x)) (Δ x) := fun i t ht hmem =>
      hne i t ht (mem_points_single.1 hmem)
    refine ⟨⟨ho, ho'⟩, ?_⟩
    have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have e := increment_prod (Finset.univ : Finset (Fin d)) (f := fun i t => F i (x, t))
      (a := 0) (b := 1) (fun i _ => hI ▸ (h i).continuousOn.comp (by fun_prop) fun t ht => ⟨hx, ht⟩)
      fun i _ t ht => (h i).apply_ne_zero ⟨hx, hI ▸ ht⟩ (ho' i t (hI ▸ ht))
    have e₁ := hprod.turns_mul hx (hcl x hx) ho
    rw [e, Finset.sum_congr rfl fun i _ => ((h i).turns_mul hx (hcl x hx) (ho' i)).symm,
      ← Finset.sum_mul] at e₁
    exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero e₁
  obtain ⟨⟨a₀, b₀⟩, c₀⟩ := hoff 0 (by simp) h₀
  obtain ⟨⟨a₁, b₁⟩, c₁⟩ := hoff 1 (by simp) h₁
  rw [passNumber_eq hall hprod a₀ a₁, c₀, c₁, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (passNumber_eq (hone i) (h i) (b₀ i) (b₁ i)).symm

/-- **Invariance under deformations** that keep the ends apart. -/
theorem passNumber_eq_of_homotopy {H : ℝ × ℝ → SymmetricProductSpace S d} {Δ : ℝ × ℝ → ℝ → S}
    (hfam : IsClosedFamily (Icc 0 1 ×ˢ Icc 0 1) H Δ)
    (h₀ : ∀ r ∈ Icc (0 : ℝ) 1, IsOff (H (0, r)) (Δ (0, r)))
    (h₁ : ∀ r ∈ Icc (0 : ℝ) 1, IsOff (H (1, r)) (Δ (1, r))) :
    passNumber (fun x => H (x, 0)) (fun x => Δ (x, 0)) =
      passNumber (fun x => H (x, 1)) fun x => Δ (x, 1) := by
  obtain ⟨s, F, h⟩ := exists_isClosedGluing (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (isCompact_Icc.prod isCompact_Icc)
    (fun z hz t ht => ⟨smul_mem_unitInterval _ hz.1 t ht, smul_mem_unitInterval _ hz.2 t ht⟩) hfam
  have m₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rw [passNumber_comp hfam h (c := fun x => (x, 0)) (by fun_prop) (fun x hx => ⟨hx, m₀⟩) (h₀ 0 m₀)
      (h₁ 0 m₀),
    passNumber_comp hfam h (c := fun x => (x, 1)) (by fun_prop) (fun x hx => ⟨hx, m₁⟩) (h₀ 1 m₁)
      (h₁ 1 m₁),
    h.turns_eq hfam (c := fun r => (0, r)) (a := 0) (b := 1) (by fun_prop)
      (fun r hr => ⟨m₀, hI ▸ hr⟩) fun r hr => h₀ r (hI ▸ hr),
    h.turns_eq hfam (c := fun r => (1, r)) (a := 0) (b := 1) (by fun_prop)
      (fun r hr => ⟨m₁, hI ▸ hr⟩) fun r hr => h₁ r (hI ▸ hr)]

/-- A closed curve as a path of one turn from the angle `θ`. -/
def loopAt (g : Circle → S) (θ : ℝ) (t : ℝ) : S := g (Circle.exp (θ + t * (2 * π)))

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- It is closed. -/
theorem loopAt_zero_eq (g : Circle → S) (θ : ℝ) : loopAt g θ 0 = loopAt g θ 1 := by
  simp [loopAt, Circle.exp_add]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- It is continuous. -/
theorem continuous_loopAt {g : Circle → S} (hg : Continuous g) (θ : ℝ) : Continuous (loopAt g θ) :=
  hg.comp (Circle.exp.continuous.comp (by fun_prop))

/-- **The pass numbers with one curve have a potential** on a star-shaped set of parameters. -/
theorem exists_passNumber_eq_sub [NormedSpace ℝ E] (hK : IsCompact K)
    (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K) (hf : ContinuousOn f K) {g : Circle → S}
    (hg : Continuous g) : ∃ τ : E → ℤ, ∀ c : ℝ → E, ContinuousOn c (Icc 0 1) →
      MapsTo c (Icc 0 1) K → (∀ u, g u ∉ points (f (c 0))) → (∀ u, g u ∉ points (f (c 1))) →
      passNumber (fun x => f (c x)) (fun _ => loopAt g 0) = τ (c 1) - τ (c 0) := by
  have hfam : IsClosedFamily K f fun _ => loopAt g 0 :=
    ⟨hf, ((continuous_loopAt hg 0).comp continuous_snd).continuousOn, fun _ _ => loopAt_zero_eq g 0⟩
  obtain ⟨s, F, h⟩ := exists_isClosedGluing hK hray hfam
  exact ⟨turns F, fun c hc hm h₀ h₁ =>
    passNumber_comp hfam h hc hm (fun _ _ => h₀ _) fun _ _ => h₁ _⟩

/-- **The base point of a closed curve** does not matter. -/
theorem passNumber_loopAt {g : Circle → S} (hg : Continuous g) (hT : ContinuousOn T (Icc 0 1))
    (h₀ : ∀ u, g u ∉ points (T 0)) (h₁ : ∀ u, g u ∉ points (T 1)) (θ θ' : ℝ) :
    passNumber T (fun _ => loopAt g θ) = passNumber T fun _ => loopAt g θ' := by
  have h := passNumber_eq_of_homotopy (H := fun z => T z.1)
    (Δ := fun z => loopAt g (θ + z.2 * (θ' - θ)))
    ⟨hT.comp continuous_fst.continuousOn fun z hz => hz.1,
      (hg.comp (Circle.exp.continuous.comp (by fun_prop))).continuousOn,
      fun z _ => loopAt_zero_eq g _⟩ (fun r _ t _ => h₀ _) fun r _ t _ => h₁ _
  simpa using h

/-- **The pass number of a path of points** is its pair increment with the closed curve, from a base
point off the path. -/
theorem passNumber_single_mul {p : ℝ → S} (hp : Continuous p) {g : Circle → S} (hg : Continuous g)
    {θ : ℝ} (hbase : ∀ x, p x ≠ g (Circle.exp θ)) (h₀ : ∀ u, p 0 ≠ g u) (h₁ : ∀ u, p 1 ≠ g u) :
    (passNumber (fun x => single (p x)) (fun _ => loopAt g θ) : ℂ) * (2 * π * Complex.I) =
      pairIncrement p (g ∘ Circle.exp) 0 1 θ (θ + 2 * π) := by
  have hβ := continuous_loopAt hg θ
  have hfam : IsClosedFamily (Icc 0 1) (fun x => single (p x)) fun _ => loopAt g θ :=
    ⟨(IND.continuous_single hp).continuousOn, (hβ.comp continuous_snd).continuousOn,
      fun _ _ => loopAt_zero_eq g θ⟩
  obtain ⟨s, F, h⟩ := exists_isClosedGluing isCompact_Icc smul_mem_unitInterval hfam
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have o₀ : IsOff (single (p 0)) (loopAt g θ) := fun t _ ht => h₀ _ (mem_points_single.1 ht).symm
  have o₁ : IsOff (single (p 1)) (loopAt g θ) := fun t _ ht => h₁ _ (mem_points_single.1 ht).symm
  have b₁ : ∀ x, p x ≠ g (Circle.exp (θ + 2 * π)) := fun x => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hbase x
  have hcomp := pairIncrement_comp (γ := p) (δ := g ∘ Circle.exp) (a := 0) (b := 1) (c := 0)
    (d' := 1) hp (hg.comp Circle.exp.continuous) (α := id) (β := fun t => θ + t * (2 * π))
    continuous_id (by fun_prop)
    (fun x => ⟨by simpa using hbase x, by simpa using b₁ x⟩) fun t => ⟨h₀ _, h₁ _⟩
  simp only [Function.comp_id, id, zero_mul, add_zero, one_mul] at hcomp
  rw [← hcomp, show (g ∘ Circle.exp) ∘ (fun t => θ + t * (2 * π)) = loopAt g θ from rfl,
    ← pairIncrement_eq (F := F) hp hβ ?_ (by rw [hI]) h.isGlued]
  · have e₀ := h.turns_mul (z := 0) (by simp) (loopAt_zero_eq g θ) o₀
    have e₁ := h.turns_mul (z := 1) (by simp) (loopAt_zero_eq g θ) o₁
    have e : increment (fun x => F (x, 1)) 0 1 = increment (fun x => F (x, 0)) 0 1 :=
      increment_congr fun x hx => h.apply_one (hI ▸ hx) (loopAt_zero_eq g θ)
    rw [passNumber_eq hfam h o₀ o₁]
    simp only [rectIncrement, e]
    push_cast
    linear_combination e₁ - e₀
  · rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    · simpa [loopAt] using hbase x
    · simpa [loopAt] using b₁ x
    exacts [h₀ _, h₁ _]

end Line

end FurtherNotions.TriangleChern

end
