/-
The values of periodic lifts about the tip of a wound longitude.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CrossingFamily
import Canon.Lemmas.FloerAnalysis.ISO.Winding
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.CutSigns
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Generators
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Tips

/-!
# Values about the tip of a wound longitude

The longitude of a winding frame makes one turn forth and back along the meridian.  Let the
basepoint be in its tip, in a sector without lower circles.  Then a periodic lift has above the
basepoint one value on the right of the longitude and its double on the left.  Round the meridian
the lower circles make up for the difference, and the tips of fingers on the left bound the
coefficients of the circles with fingers.

## Main results

* `FurtherProofs.ContactClass.crossing_eq_of_family`: crossing numbers in families of paths.
* `FurtherProofs.ContactClass.liftValue_left_eq`: the values beside the longitude.
* `FurtherProofs.ContactClass.sum_mul_crossing_core`: the coefficients round the meridian.
* `FurtherProofs.ContactClass.mul_abs_coeff_le`: the bound from tips.
-/

open Set Function Filter Topology unitInterval FloerAnalysis.Isotopy FloerAnalysis.Surgery
open Manifold3 (circleSet)
open scoped Real Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Family

variable {X : Type*} [TopologicalSpace X] {C : Set X} {c : X → ℝ}

/-- **Crossing numbers in a family of paths** do not change while the cut function is continuous
along the ends, or takes the same value at both. -/
theorem crossing_eq_of_family (h : IsCutFunction C c) (K : C(I × I, X))
    (hc : Continuous fun t => c (K (t, 1)) - c (K (t, 0))) {x y x' y' : X} {γ : Path x y}
    {γ' : Path x' y'} (hγ : ∀ r, γ r = K (0, r)) (hγ' : ∀ r, γ' r = K (1, r)) :
    crossing h γ = crossing h γ' := by
  obtain ⟨L, hL⟩ := exists_lift_square h.circleMap K
  have hrow : ∀ (t : I) {x y : X} (γ : Path x y), (∀ r, γ r = K (t, r)) →
      crossing h γ = L (t, 1) - L (t, 0) - (c (K (t, 1)) - c (K (t, 0))) := fun t x y γ hγ => by
    rw [crossing, change_eq_sub h.circleMap γ (L.comp ⟨fun r => (t, r), by fun_prop⟩)
      fun r => (hL (t, r)).trans (by rw [hγ]), ← hγ, ← hγ, γ.source, γ.target]
    rfl
  rw [hrow 0 γ hγ, hrow 1 γ' hγ']
  refine eq_of_forall_exists_int (v := fun t : I =>
    L (t, 1) - L (t, 0) - (c (K (t, 1)) - c (K (t, 0)))) (by fun_prop) (fun t => ?_) 0 1
  have h0 : ((L (t, 1) - L (t, 0) - (c (K (t, 1)) - c (K (t, 0))) : ℝ) :
      AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_sub, hL, hL, h.circleMap_apply,
      h.circleMap_apply, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  exact ⟨k, by simpa using hk.symm⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {F : CutFamily X ι} {G : CutFamily X κ} {b : Set X}
  {n : ι → ℤ} {m : κ → ℤ} {L : C(X, ℝ)}

/-- The value of a periodic lift is the same at points joined off the cuts. -/
theorem liftValue_eq_of_joinedIn (hL : IsPeriodicLift F G b n m L) {x y : X}
    (h : JoinedIn (F.union ∪ G.union)ᶜ x y) : liftValue F G n m L y = liftValue F G n m L x := by
  have h1 := hL.value_sub_value h.somePath fun t ht => h.somePath_mem t (Or.inr ht)
  rw [Finset.sum_eq_zero fun i _ => ?_, sub_eq_zero] at h1
  · exact h1
  · rw [crossing_eq_zero _ _ fun t ht => h.somePath_mem t (Or.inl (F.mem_union.2 ⟨i, ht⟩)),
      mul_zero]

/-- In a family of paths whose ends are off the second family, two paths off the first family see
the same change of a periodic lift. -/
theorem liftValue_sub_eq_of_family (hL : IsPeriodicLift F G b n m L) (K : C(I × I, X))
    (h₀ : ∀ t, K (t, 0) ∉ G.union) (h₁ : ∀ t, K (t, 1) ∉ G.union) (h : ∀ r, K (0, r) ∉ F.union)
    (h' : ∀ r, K (1, r) ∉ F.union) :
    liftValue F G n m L (K (0, 1)) - liftValue F G n m L (K (0, 0)) =
      liftValue F G n m L (K (1, 1)) - liftValue F G n m L (K (1, 0)) := by
  let γ : ∀ t : I, Path (K (t, 0)) (K (t, 1)) := fun t =>
    ⟨K.comp ⟨fun r => (t, r), by fun_prop⟩, rfl, rfl⟩
  have e := hL.swap.value_sub_value (γ 0) h
  have e' := hL.swap.value_sub_value (γ 1) h'
  rw [liftValue_swap n m, liftValue_swap n m] at e e'
  rw [e, e']
  have hoff : ∀ j, ∀ e : I, (∀ t, K (t, e) ∉ G.union) → Continuous fun t => G.cut j (K (t, e)) :=
    fun j e he => (G.isCut j).continuousOn.comp_continuous (by fun_prop) fun t ht =>
      he t (G.mem_union.2 ⟨j, ht⟩)
  exact Finset.sum_congr rfl fun j _ => by
    rw [crossing_eq_of_family (G.isCut j) K ((hoff j 1 h₁).sub (hoff j 0 h₀)) (γ := γ 0)
      (γ' := γ 1) (fun _ => rfl) fun _ => rfl]

end Family

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}
  {C W : CutFamily S (Fin d)}

/-- Between two turns of the wound longitude there are no points of the wound family. -/
theorem band_notMem_wound (hW : ∀ i, W.curve i = range (F.wound (bumpShift 1) i)) {p : ℝ × ℝ}
    (hp : |p.2| < 1) {k : ℤ} (h₁ : F.s₀ + bumpShift 1 p.2 + k * (2 * π) < p.1)
    (h₂ : p.1 < F.s₀ + bumpShift 1 p.2 + (k + 1) * (2 * π)) : F.band F.μ p ∉ W.union := fun h => by
  obtain ⟨i, hi⟩ := W.mem_union.1 h
  obtain ⟨l, hl⟩ := (F.band_mem_wound_iff (isShift_bumpShift 1) hp).1
    (mem_iUnion.2 ⟨i, hW i ▸ hi⟩)
  have hπ := Real.two_pi_pos
  have h3 : (k : ℝ) < l := by nlinarith
  have h4 : (l : ℝ) < k + 1 := by nlinarith
  have h3' : k < l := by exact_mod_cast h3
  have h4' : l < k + 1 := by exact_mod_cast h4
  omega

variable {v u : Fin d → ℤ} {L : C(S, ℝ)} {s x : ℝ}

/-- **The value beside the longitude.**  Let the basepoint be in the tip of the wound longitude.
Then above it the value left of the longitude is twice the value right of it. -/
theorem liftValue_left_eq (hC : ∀ i, C.curve i = range (F.lower i))
    (hW : ∀ i, W.curve i = range (F.wound (bumpShift 1) i)) (hs : s < F.s₀) (hx : F.s₀ < x)
    (hxs : x < s + 2 * π) (hfree : ∀ i, ∀ q ∈ Icc s x, q ∉ F.level F.μ i)
    (hL : IsPeriodicLift C W {F.band F.μ (x, 1 / 2)} v u L) :
    liftValue C W v u L (F.band F.μ (s, 15 / 16)) =
      2 * liftValue C W v u L (F.band F.μ (x, 15 / 16)) := by
  have hπ := Real.two_pi_pos
  have hG := F.isBand F.μ
  have hGc := hG.contMDiff.continuous
  have hf : Continuous (bumpShift 1) := (isShift_bumpShift 1).contDiff.continuous
  have hhalf : bumpShift 1 (1 / 2) = -(2 * π) := by
    rw [bumpShift, bumpTurns_half]
    simp
  have htop : bumpShift 1 (15 / 16) = 0 := by
    rw [bumpShift, bumpTurns_of_seven_eighths_le 1 (by norm_num)]
    simp
  -- the lower circles
  have hlow : ∀ q ∈ Icc s x, ∀ t : ℝ, |t| < 1 → F.band F.μ (q, t) ∉ C.union := fun q hq t ht h => by
    obtain ⟨i, hi⟩ := C.mem_union.1 h
    exact hfree i q hq (((F.isRadial F.μ).mem_iff i (q, t) ht).1 (hC i ▸ hi))
  -- the transversals of the returning longitude
  let τ : I → ℝ := fun t => 1 / 2 + t * (7 / 16)
  have hτ : ∀ t, τ t ∈ Icc (1 / 2) (15 / 16) := fun t =>
    ⟨by simp only [τ]; linarith [t.2.1], by simp only [τ]; linarith [t.2.2]⟩
  have hτ1 : ∀ t, |τ t| < 1 := fun t => abs_lt.2 ⟨by linarith [(hτ t).1], by linarith [(hτ t).2]⟩
  have hτ₀ : τ 0 = 1 / 2 := by simp [τ]
  have hτ₁ : τ 1 = 15 / 16 := by norm_num [τ]
  let K : C(I × I, S) := ⟨fun p => F.band F.μ (x + bumpShift 1 (τ p.1) - p.2 * (x - s), τ p.1),
    hGc.comp (by fun_prop)⟩
  have hrow : ∀ r : I, x - r * (x - s) ∈ Icc s x := fun r =>
    ⟨by nlinarith [r.2.2], by nlinarith [r.2.1]⟩
  have hK₀ : ∀ r : I, K (0, r) = F.band F.μ (x - r * (x - s), 1 / 2) := fun r => by
    show F.band F.μ (x + bumpShift 1 (τ 0) - r * (x - s), τ 0) = _
    rw [hτ₀, hhalf, ← hG.periodic]
    ring_nf
  have hK₁ : ∀ r : I, K (1, r) = F.band F.μ (x - r * (x - s), 15 / 16) := fun r => by
    show F.band F.μ (x + bumpShift 1 (τ 1) - r * (x - s), τ 1) = _
    rw [hτ₁, htop, add_zero]
  have key := liftValue_sub_eq_of_family hL K
    (fun t => band_notMem_wound hW (p := (_, τ t)) (hτ1 t) (k := 0) (by simp; linarith)
      (by simp; linarith))
    (fun t => band_notMem_wound hW (p := (_, τ t)) (hτ1 t) (k := -1) (by simp; linarith)
      (by simp; linarith))
    (fun r => hK₀ r ▸ hlow _ (hrow r) _ (by norm_num [abs_lt]))
    (fun r => hK₁ r ▸ hlow _ (hrow r) _ (by norm_num [abs_lt]))
  rw [hK₀, hK₀, hK₁, hK₁] at key
  have h0 := hL.2 _ (mem_singleton _)
  simp only [Icc.coe_one, Icc.coe_zero, one_mul, zero_mul, sub_zero, sub_sub_cancel, h0] at key
  -- over the tip to the other side
  obtain ⟨y, hy₁, hy₂⟩ : ∃ y, F.s₀ - s < y * (2 * π) ∧ y * (2 * π) < F.s₀ - x + 2 * π :=
    ⟨(F.s₀ - (s + x) / 2 + π) / (2 * π), by rw [div_mul_cancel₀ _ hπ.ne']; linarith,
      by rw [div_mul_cancel₀ _ hπ.ne']; linarith⟩
  have hy : y ∈ Ioo (0 : ℝ) (1 : ℕ) := ⟨by nlinarith, by push_cast; nlinarith⟩
  obtain ⟨ht, hty⟩ := returnHeight_spec hy
  set t := returnHeight 1 y
  have hanti : ∀ {a b : ℝ}, a ∈ Icc (1 / 2 : ℝ) (15 / 16) → b ∈ Icc (1 / 2 : ℝ) (15 / 16) →
      a ≤ b → bumpTurns 1 b ≤ bumpTurns 1 a := fun {a b} ha hb hab => by
    by_cases h : b ≤ 7 / 8
    · exact (strictAntiOn_bumpTurns one_pos).antitoneOn ⟨ha.1, hab.trans h⟩ ⟨hb.1, h⟩ hab
    · rw [bumpTurns_of_seven_eighths_le 1 (not_le.1 h).le]
      exact (bumpTurns_mem 1 a).1
  have hturn : ∀ a, 0 ≤ bumpTurns 1 a ∧ bumpTurns 1 a ≤ 1 := fun a => by
    simpa using bumpTurns_mem 1 a
  have leg : ∀ {A : Set (ℝ × ℝ)}, Convex ℝ A → A ⊆ Icc s x ×ˢ Icc (1 / 2) (15 / 16) →
      (∀ p ∈ A, F.s₀ < p.1 + 2 * π * bumpTurns 1 p.2 ∧
        p.1 + 2 * π * bumpTurns 1 p.2 < F.s₀ + 2 * π) → ∀ p ∈ A, ∀ p' ∈ A,
      JoinedIn (C.union ∪ W.union)ᶜ (F.band F.μ p) (F.band F.μ p') := by
    intro A hA hsub h p hp p' hp'
    refine (((hA.isPathConnected ⟨p, hp⟩).joinedIn p hp p' hp').map hGc).mono ?_
    rintro _ ⟨q, hq, rfl⟩ (hm | hm)
    · exact hlow q.1 (hsub hq).1 q.2 (abs_lt.2 ⟨by linarith [(hsub hq).2.1],
        by linarith [(hsub hq).2.2]⟩) hm
    · refine band_notMem_wound hW (k := 0) (abs_lt.2 ⟨by linarith [(hsub hq).2.1],
        by linarith [(hsub hq).2.2]⟩) ?_ ?_ hm <;> rw [bumpShift] <;> push_cast <;>
      linarith [h q hq]
  have ht' : t ∈ Icc (1 / 2 : ℝ) (15 / 16) := ⟨ht.1.le, by linarith [ht.2]⟩
  have hsx : s ≤ x := (hs.trans hx).le
  have j₁ := leg (A := {s} ×ˢ Icc (1 / 2) t) ((convex_singleton s).prod (convex_Icc _ _))
    (Set.prod_mono (singleton_subset_iff.2 (left_mem_Icc.2 hsx)) (Icc_subset_Icc_right ht'.2))
    (by
      rintro ⟨q, a⟩ ⟨rfl, ha⟩
      have h1 := hanti ⟨ha.1, ha.2.trans ht'.2⟩ ht' ha.2
      exact ⟨by simp only; nlinarith, by simp only; nlinarith [hturn a]⟩)
    (s, 1 / 2) ⟨rfl, le_rfl, ht'.1⟩ (s, t) ⟨rfl, ht'.1, le_rfl⟩
  have j₂ := leg (A := Icc s x ×ˢ {t}) ((convex_Icc _ _).prod (convex_singleton t))
    (Set.prod_mono_right (singleton_subset_iff.2 ht'))
    (by
      rintro ⟨q, a⟩ ⟨hq, rfl⟩
      exact ⟨by simp only; nlinarith [hq.1], by simp only; nlinarith [hq.2]⟩)
    (s, t) ⟨⟨le_rfl, hsx⟩, rfl⟩ (x, t) ⟨⟨hsx, le_rfl⟩, rfl⟩
  have j₃ := leg (A := {x} ×ˢ Icc t (15 / 16)) ((convex_singleton x).prod (convex_Icc _ _))
    (Set.prod_mono (singleton_subset_iff.2 (right_mem_Icc.2 hsx)) (Icc_subset_Icc_left ht'.1))
    (by
      rintro ⟨q, a⟩ ⟨rfl, ha⟩
      have h1 := hanti ht' ⟨ht'.1.trans ha.1, ha.2⟩ ha.1
      exact ⟨by simp only; nlinarith [hturn a], by simp only; nlinarith⟩)
    (x, t) ⟨rfl, le_rfl, ht'.2⟩ (x, 15 / 16) ⟨rfl, ht'.2, le_rfl⟩
  have h3 := liftValue_eq_of_joinedIn hL ((j₁.trans j₂).trans j₃)
  linarith

/-- **The change round the meridian.**  The coefficients of the lower circles, weighted with their
crossings with the core run backwards, sum up to minus the value right of the longitude. -/
theorem sum_mul_crossing_core (hC : ∀ i, C.curve i = range (F.lower i))
    (hW : ∀ i, W.curve i = range (F.wound (bumpShift 1) i)) (hs : s < F.s₀) (hx : F.s₀ < x)
    (hxs : x < s + 2 * π) (hfree : ∀ i, ∀ q ∈ Icc s x, q ∉ F.level F.μ i)
    (hL : IsPeriodicLift C W {F.band F.μ (x, 1 / 2)} v u L) {y : S} {ℓ : Path y y}
    (hℓ : ∀ r : I, ℓ r = F.band F.μ (-(r * (2 * π)), 0)) :
    ∑ j, (v j : ℝ) * crossing (C.isCut j) ℓ =
      -liftValue C W v u L (F.band F.μ (x, 15 / 16)) := by
  have hπ := Real.two_pi_pos
  have hG := F.isBand F.μ
  have hGc := hG.contMDiff.continuous
  have hleft := liftValue_left_eq hC hW hs hx hxs hfree hL
  have htop : bumpShift 1 (15 / 16) = 0 := by
    rw [bumpShift, bumpTurns_of_seven_eighths_le 1 (by norm_num)]
    simp
  have ht : |(15 / 16 : ℝ)| < 1 := by norm_num [abs_lt]
  let γ : Path (F.band F.μ (s, 15 / 16)) (F.band F.μ (x, 15 / 16)) :=
    { toFun := fun r => F.band F.μ (s - r * (s - x + 2 * π), 15 / 16)
      continuous_toFun := hGc.comp (by fun_prop)
      source' := by simp
      target' := by
        rw [← hG.periodic_int (-1) x]
        congr 2
        simp
        ring }
  have hγ := hL.value_sub_value γ fun r => band_notMem_wound hW (k := -1)
    (p := (s - r * (s - x + 2 * π), 15 / 16)) ht
    (by simp only [htop]; push_cast; nlinarith [r.2.2])
    (by simp only [htop]; push_cast; nlinarith [r.2.1])
  rw [hleft] at hγ
  have hcr : ∀ j, crossing (C.isCut j) γ = crossing (C.isCut j) ℓ := fun j => by
    let K : C(I × I, S) :=
      ⟨fun p => F.band F.μ (s - p.2 * (s - x + 2 * π + p.1 * (x - s)), 15 / 16),
        hGc.comp (by fun_prop)⟩
    let γ' : Path (K (1, 0)) (K (1, 1)) := ⟨K.comp ⟨fun r => (1, r), by fun_prop⟩, rfl, rfl⟩
    let K' : C(I × I, S) :=
      ⟨fun p => F.band F.μ ((1 - p.1) * s - p.2 * (2 * π), (1 - p.1) * (15 / 16)),
        hGc.comp (by fun_prop)⟩
    have h1 : crossing (C.isCut j) γ = crossing (C.isCut j) γ' := by
      refine crossing_eq_of_family (C.isCut j) K (Continuous.sub ?_ ?_) (fun r => ?_) fun r => rfl
      · refine (C.isCut j).continuousOn.comp_continuous (by fun_prop) fun t h => ?_
        have h' := (F.level_add_mul 1).2 (((F.isRadial F.μ).mem_iff j (_, 15 / 16) ht).1
          (hC j ▸ h : F.band F.μ (s - (1 : I) * (s - x + 2 * π + t * (x - s)), 15 / 16) ∈ _))
        exact hfree j _ ⟨by push_cast; nlinarith [t.2.2],
          by push_cast; nlinarith [t.2.1]⟩ h'
      · exact (continuous_const (y := C.cut j (F.band F.μ (s, 15 / 16)))).congr fun t => by simp [K]
      · simp [γ, K]
    rw [h1]
    refine crossing_eq_of_family (C.isCut j) K' ((continuous_const (y := (0 : ℝ))).congr fun t =>
      (sub_eq_zero.2 (congrArg (C.cut j) ?_)).symm) (fun r => ?_) fun r => ?_
    · show F.band F.μ ((1 - t) * s - (1 : I) * (2 * π), (1 - t) * (15 / 16)) =
        F.band F.μ ((1 - t) * s - (0 : I) * (2 * π), (1 - t) * (15 / 16))
      rw [← hG.periodic]
      simp
    · simp only [γ', K, K', Path.coe_mk', ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Icc.coe_one, Icc.coe_zero]
      ring_nf
    · rw [hℓ]
      simp [K']
  simp only [hcr] at hγ
  rw [← hγ]
  ring

/-- Points off the longitude and the middle parts of the bands are off the wound family. -/
theorem notMem_wound_of_forall (hW : ∀ i, W.curve i = range (F.wound (bumpShift 1) i)) {p : S}
    (hp : p ∉ range F.long) (hpb : ∀ j (q : ℝ × ℝ), |q.2| < 15 / 16 → F.band j q ≠ p) :
    p ∉ W.union := fun h => by
  obtain ⟨j, hj⟩ := W.mem_union.1 h
  rw [hW] at hj
  obtain ⟨a, rfl⟩ := hj
  rcases eq_or_ne j F.μ with rfl | hj
  · by_cases ha : ∀ θ : ℝ, |θ| < 7 / 8 → a ≠ Circle.exp θ
    · exact hp ⟨a, (F.wound_self_eq_long (isShift_bumpShift 1) ha).symm⟩
    · push Not at ha
      obtain ⟨θ, hθ, rfl⟩ := ha
      exact hpb _ _ (hθ.trans (by norm_num)) (F.wound_self_exp _ (hθ.trans (by norm_num))).symm
  · obtain ⟨q, rfl⟩ := Circle.exp_surjective a
    exact hpb j (q, translateHeight q) ((translateHeight_spec.2.2 q).trans_lt (by norm_num))
      (F.wound_exp _ hj q).symm

/-- **Tips bound the coefficients.**  If the values of a periodic lift are not negative, the tips of
`N`-fold fingers bound the coefficients of the circles with fingers by the value at the tips. -/
theorem mul_abs_coeff_le (hC : ∀ i, C.curve i = range (F.lower i))
    (hW : ∀ i, W.curve i = range (F.wound (bumpShift 1) i)) {b : Set S}
    (hL : IsPeriodicLift C W b v u L)
    (hpos : ∀ p ∉ C.union ∪ W.union, 0 ≤ liftValue C W v u L p) {i₀ : Fin d} {N : ℕ} {w : S}
    (hw : w ∉ C.union)
    (ht : HasTips F.lower i₀
      {p | p ∉ range F.long ∧ ∀ j (q : ℝ × ℝ), |q.2| < 15 / 16 → F.band j q ≠ p} w N)
    {i : Fin d} (hi : i ≠ i₀) : N * |(v i : ℝ)| ≤ liftValue C W v u L w := by
  obtain ⟨C', hC', h⟩ := ht
  have hu : C'.union = C.union := by simp only [CutFamily.union, hC, hC']
  have hcurve : ∀ j, C'.curve j = C.curve j := fun j => (hC' j).trans (hC j).symm
  choose e he hcr using fun j => exists_crossing_eq_mul (C'.isConnected j) (C'.isCut j)
    (c' := C.cut j) (hcurve j ▸ C.isCut j)
  have key : ∀ a : ℝ, a = 1 ∨ a = -1 → 0 ≤ liftValue C W v u L w + v i * (e i * (a * N)) := by
    intro a ha
    obtain ⟨y, hy, γ, hγ, h1, h2⟩ := h i hi a ha
    have hoff := fun t => notMem_wound_of_forall hW (hγ t).1 (hγ t).2
    have hval := hL.value_sub_value γ hoff
    have hend : ∀ j, w ∉ C'.curve j ∧ y ∉ C'.curve j := fun j =>
      ⟨fun hm => hw (hu ▸ C'.mem_union.2 ⟨j, hm⟩), fun hm => hy (C'.mem_union.2 ⟨j, hm⟩)⟩
    have hcr' : ∀ j, crossing (C.isCut j) γ = e j * crossing (C'.isCut j) γ := fun j =>
      (crossing_congr _ _ rfl γ).trans (hcr j γ (hend j).1 (hend j).2)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hcr', h2 j hj, mul_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), hcr', h1] at hval
    have := hpos y fun hm => hm.elim (fun h => hy (hu ▸ h)) (γ.target ▸ hoff 1)
    exact this.trans (sub_le_iff_le_add'.1 hval.le)
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  rcases he i with h | h <;> rw [h] at h1 h2 <;>
    rcases abs_cases (v i : ℝ) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> linarith

end Frame

end FurtherProofs.ContactClass
