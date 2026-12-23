/-
Motions of the domains of discs near a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.NearJets
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StarPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckStars
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutMotionLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarUnknowns

/-!
# Motions of discs near a building

A disc near a building has two vector fields on its domain for each puncture of the discs of the
building: they move the place of the puncture and dilate about it, and they are cut off in the
coordinate of the disc of the building.  At the punctures where discs hang these fields move the
hanging discs.

## Main definitions

* `KnotContact.FramedTarget.starMotion`: the velocities of these motions.
* `KnotContact.Gluing.IsPlaced`: the punctures are near those of the discs of the building.

## Main results

* `KnotContact.Compactness.TendstoStar.eventually_isPlaced`
* `KnotContact.Compactness.TendstoStar.eventually_starMotion_eq`: what the equations of the discs of
  the building read of the motions.
* `KnotContact.Gluing.IsPlaced.starMotion_sub_mem`: the motions at the punctures are the variations
  at the ends up to admissible sections.

Role: lemma.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type*} {k K m n : ℕ} {k' n' : Fin m → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : Fin m → Fin k} {j : Fin K ≃ StarIndex p k'}

/-- Each free puncture of the upper disc is the source of one puncture. -/
theorem Gluing.existsUnique_source (j : Fin K ≃ StarIndex p k') {i : Fin k} (hi : i ∉ range p) :
    ∃! l, source p k' (j l) = i := by
  refine ⟨j.symm (.inl ⟨i, hi⟩), congrArg (source p k') (j.apply_symm_apply _),
    fun l (hl : source p k' (j l) = i) => ?_⟩
  rw [Equiv.eq_symm_apply]
  rcases hjl : j l with a | a <;> rw [hjl] at hl
  · exact congrArg _ (Subtype.ext hl)
  · exact (hi ⟨_, hl⟩).elim

/-- The punctures of a lower disc are those that come from where it hangs. -/
theorem Gluing.range_symm_inr (hp : Function.Injective p) (j : Fin K ≃ StarIndex p k') (i : Fin m) :
    range (fun l => j.symm (.inr ⟨i, l⟩)) = {l | source p k' (j l) = p i} := by
  ext l
  constructor
  · rintro ⟨a, rfl⟩
    exact congrArg (source p k') (j.apply_symm_apply _)
  · intro (hl : source p k' (j l) = p i)
    rcases hjl : j l with a | ⟨i', a⟩ <;> rw [hjl] at hl
    · exact (a.2 ⟨i, hl.symm⟩).elim
    · obtain rfl := hp hl
      exact ⟨a, j.symm_apply_eq.2 hjl.symm⟩

/-- The punctures of a lower disc keep their order. -/
theorem Gluing.strictMono_symm_inr (hE : ∀ i, StrictMono (E i).point)
    (hj : ∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
      source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y))
    (i : Fin m) : StrictMono fun l => j.symm (.inr ⟨i, l⟩) := by
  intro l l' hl
  refine (lt_or_gt_of_ne fun h => hl.ne ?_).resolve_right fun h => ?_
  · simpa using j.symm.injective h
  · have h1 := hj _ _ h
    rw [j.apply_symm_apply, j.apply_symm_apply] at h1
    exact h1.elim (lt_irrefl _) fun h => (hE i hl).not_gt h.2

/-- Motions of the domain of a disc near a building, cut off about the punctures of its discs. -/
def FramedTarget.starMotion (F : FramedTarget) (D : MarkedDisc k n)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (j : Fin K ≃ StarIndex p k') (α : ν → ℝ) (e : Fin k → ν)
    (e' : ∀ i, Fin (k' i) → ν) (ρ : ℝ) (q t : Fin k → ℝ) (x : Fin K → ℝ) (u : ℂ → Phase) :
    Fin k ⊕ (Σ i, Fin (k' i)) → Fin 2 → ℂ → Vec :=
  Sum.elim (fun i => F.cutMotion x u 1 0 (D.point i) ρ (α (e i)) (q i)) fun y =>
    F.cutMotion x u (t (p y.1)) (q (p y.1)) ((E y.1).point y.2) ρ (α (e' y.1 y.2))
      (x (j.symm (.inr y)))

/-- The punctures `x` of a disc near a building are near those of its discs: those of `D`, and those
of the discs `E i` in the coordinates `(z - q (p i)) / t (p i)`. -/
structure Gluing.IsPlaced (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (j : Fin K ≃ StarIndex p k') (ρ : ℝ) (q t : Fin k → ℝ) (x : Fin K → ℝ) : Prop where
  pos : ∀ i, 0 < t (p i)
  eq_puncture : ∀ i : {i // i ∉ range p}, q i = x (j.symm (.inl i))
  upper : ∀ a i, source p k' (j a) = i ∧ |x a - D.point i| < ρ ∨
    source p k' (j a) ≠ i ∧ 2 * ρ < |x a - D.point i|
  lower : ∀ a i b, j a = .inr ⟨i, b⟩ ∧ |(x a - q (p i)) / t (p i) - (E i).point b| < ρ ∨
    j a ≠ .inr ⟨i, b⟩ ∧ 2 * ρ < |(x a - q (p i)) / t (p i) - (E i).point b|

variable {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase} {s : ℕ → ℝ} {q t w : ℕ → Fin k → ℝ} {ρ : ℝ}

/-- The punctures of discs that converge to a building are near those of its discs. -/
theorem Compactness.TendstoStar.eventually_isPlaced (hp : Function.Injective p)
    (h : TendstoStar (source p k') (range p) (fun l y => x l (j.symm y)) u D.point D.map
      (starPoint p E) (lowerMap p E) q t (fun l _ => Real.exp (s l)) w) (hρ : 0 < ρ)
    (hρD : ∀ i i', i ≠ i' → 4 * ρ < |D.point i - D.point i'|)
    (hρE : ∀ l i i', i ≠ i' → 4 * ρ < |(E l).point i - (E l).point i'|) :
    ∀ᶠ l in atTop, IsPlaced D E j ρ (q l) (t l) (x l) := by
  have hpos (i) (l) := h.pos l _ (mem_range_self i)
  have ht (i) : Tendsto (fun l => t l (p i)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.tendsto_size ⟨i, rfl⟩, .of_forall fun l => (hpos i l).1⟩
  have hlow (i b) : Tendsto (fun l => (x l (j.symm (.inr ⟨i, b⟩)) - q l (p i)) / t l (p i)) atTop
      (𝓝 ((E i).point b)) := (h.lower (p i) ⟨i, rfl⟩).tendsto_point ⟨.inr ⟨i, b⟩, rfl⟩
  have hx (a) : Tendsto (fun l => x l a) atTop (𝓝 (D.point (source p k' (j a)))) := by
    simpa using h.tendsto_puncture (j a)
  have hfar {y : ℕ → ℝ} {a b : ℝ} (h1 : Tendsto y atTop (𝓝 a)) (hab : 4 * ρ < |a - b|) :
      ∀ᶠ l in atTop, 2 * ρ < |y l - b| :=
    (h1.sub_const b).abs.eventually_const_lt (by linarith)
  have hnear {y : ℕ → ℝ} {a : ℝ} (h1 : Tendsto y atTop (𝓝 a)) : ∀ᶠ l in atTop, |y l - a| < ρ := by
    have h2 := (h1.sub_const a).abs
    rw [sub_self, abs_zero] at h2
    exact h2.eventually_lt_const hρ
  have hup (a i) : ∀ᶠ l in atTop, source p k' (j a) = i ∧ |x l a - D.point i| < ρ ∨
      source p k' (j a) ≠ i ∧ 2 * ρ < |x l a - D.point i| := by
    by_cases hi : source p k' (j a) = i
    · exact (hnear (hi ▸ hx a)).mono fun l hl => .inl ⟨hi, hl⟩
    · exact (hfar (hx a) (hρD _ _ hi)).mono fun l hl => .inr ⟨hi, hl⟩
  have hlow' (a i b) : ∀ᶠ l in atTop,
      j a = .inr ⟨i, b⟩ ∧ |(x l a - q l (p i)) / t l (p i) - (E i).point b| < ρ ∨
        j a ≠ .inr ⟨i, b⟩ ∧ 2 * ρ < |(x l a - q l (p i)) / t l (p i) - (E i).point b| := by
    by_cases hi : source p k' (j a) = p i
    · obtain ⟨b', rfl⟩ := (range_symm_inr hp j i).ge hi
      simp only [Equiv.apply_symm_apply]
      by_cases hb : b' = b
      · subst hb
        exact (hnear (hlow i b')).mono fun l hl => .inl ⟨rfl, hl⟩
      · exact (hfar (hlow i b') (hρE i _ _ hb)).mono fun l hl => .inr ⟨by simpa using hb, hl⟩
    · have h2 := ((hx a).sub (h.top.tendsto_point (p i))).abs
      have h3 := h2.pos_mul_atTop (by linarith [hρD _ _ hi]) (ht i).inv_tendsto_nhdsGT_zero
      filter_upwards [h3.eventually_gt_atTop (2 * ρ + |(E i).point b|)] with l hl
      refine .inr ⟨fun h => hi (by rw [h]; rfl), ?_⟩
      rw [Pi.inv_apply, ← div_eq_mul_inv, ← abs_of_pos (hpos i l).1, ← abs_div] at hl
      linarith [abs_sub_abs_le_abs_sub ((x l a - q l (p i)) / t l (p i)) ((E i).point b)]
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (hup a),
    eventually_all.2 fun a => eventually_all.2 fun i => eventually_all.2 (hlow' a i)] with l h1 h2
  exact ⟨fun i => (hpos i l).1, fun i => (h.free (.inl i) i.2 l).1, h1, h2⟩

/-- Discs that converge do so at every point of the open half plane. -/
theorem Compactness.TendstoDisc.tendsto_apply {κ : Type*} {S : ℕ → Set ℂ} {a : ℕ → κ → ℝ}
    {b : κ → ℝ} {w : ℂ → Phase} (h : TendstoDisc S a u b w) {z : ℂ} (hz : 0 < z.im)
    (hw : (w z).2 ≠ 0) (hS : ∀ᶠ n in atTop, z ∈ S n) :
    Tendsto (fun n => u n z) atTop (𝓝 (w z)) := by
  refine tendsto_of_tendsto_relDist hw tendsto_const_nhds (tendsto_order.2
    ⟨fun ε hε => .of_forall fun n => hε.trans_le (relDist_nonneg _ _), fun ε hε => ?_⟩)
  filter_upwards [h.near z.im hz (ε / 2) (half_pos hε), hS] with n h1 h2
  exact (h1 z h2 fun i => by simpa using Complex.im_le_norm (z - b i)).trans_lt (half_lt_self hε)

/-- Discs near a building converge to its discs at every point of the open half plane. -/
theorem Compactness.TendstoStar.tendsto_apply (h : TendstoStar (source p k') (range p)
      (fun l y => x l (j.symm y)) u D.point D.map (starPoint p E) (lowerMap p E) q t
      (fun l _ => Real.exp (s l)) w) (hp : Function.Injective p) {z : ℂ} (hz : 0 < z.im) :
    ((D.map z).2 ≠ 0 → Tendsto (fun l => u l z) atTop (𝓝 (D.map z))) ∧
      ∀ i, ((E i).map z).2 ≠ 0 → Tendsto (fun l => scaleFibre (Real.exp (s l))
        (u l (q l (p i) + t l (p i) * z))) atTop (𝓝 ((E i).map z)) := by
  have him (a : ℝ) : z ≠ a := fun h => by simp [h] at hz
  refine ⟨fun h0 => h.top.tendsto_apply hz h0 ?_, fun i h0 => ?_⟩
  · have h1 : ∀ᶠ l in atTop, ∀ i, w l i ≤ z.im :=
      eventually_all.2 fun i => (h.tendsto_radius_zero i).eventually_le_const hz
    filter_upwards [h1] with l hl
    exact ⟨hz.le, fun i => ⟨him _, (hl i).trans (by simpa using Complex.im_le_norm (z - q l i))⟩⟩
  · have h1 := h.lower (p i) ⟨i, rfl⟩
    have h2 : lowerMap p E (p i) = (E i).map := hp.extend_apply _ _ i
    rw [h2] at h1
    refine h1.tendsto_apply hz h0 ?_
    filter_upwards [(h.tendsto_radius _ ⟨i, rfl⟩).2.eventually_ge_atTop ‖z‖] with l hl
    have h3 := (h.pos l (p i) ⟨i, rfl⟩).1
    refine ⟨hz.le, (mul_comm _ _).trans_le ((le_div_iff₀ h3).1 hl), fun a _ h4 => ?_⟩
    have h5 := congrArg Complex.im h4
    simp [h3.ne', hz.ne'] at h5

/-- At points off the punctures of `D`, and at points off those of the discs `E i` in their
coordinates, only the motions at the puncture above do not vanish. -/
theorem Compactness.TendstoStar.eventually_starMotion_eq (hp : Function.Injective p)
    (h : TendstoStar (source p k') (range p) (fun l y => x l (j.symm y)) u D.point D.map
      (starPoint p E) (lowerMap p E) q t (fun l _ => Real.exp (s l)) w) (hρ : 0 < ρ)
    (hρD : ∀ i i', i ≠ i' → 4 * ρ < |D.point i - D.point i'|) {X : Finset ℂ}
    (hX : ∀ z ∈ X, ∀ i, 2 * ρ < ‖z - D.point i‖) {Y : Fin m → Finset ℂ}
    (hY : ∀ i, ∀ z ∈ Y i, ∀ b, 2 * ρ < ‖z - (E i).point b‖) (F : FramedTarget) (α : ν → ℝ)
    (e : Fin k → ν) (e' : ∀ i, Fin (k' i) → ν) :
    ∀ᶠ l in atTop, ∀ (x : Fin K → ℝ) (u : ℂ → Phase) (ε : Fin 2),
      let Θ y z := F.starMotion D E j α e e' ρ (q l) (t l) x u y ε z
      (∀ z ∈ X, ∀ y, Θ y z = 0) ∧ ∀ i, ∀ ζ ∈ Y i, let z := q l (p i) + t l (p i) * ζ
        (∀ y ≠ .inl (p i), Θ y z = 0) ∧ Θ (.inl (p i)) z = F.motionField x u
          (fun z => if ε = 0 then (α (e (p i)))⁻¹ • (z - q l (p i)) else 1) z := by
  have hpos (i) (l) := h.pos l _ (mem_range_self i)
  have ht (i) : Tendsto (fun l => t l (p i)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.tendsto_size ⟨i, rfl⟩, .of_forall fun l => (hpos i l).1⟩
  have hq (i) : Tendsto (fun l => (q l i : ℂ)) atTop (𝓝 (D.point i)) :=
    (Complex.continuous_ofReal.tendsto _).comp (h.top.tendsto_point i)
  have hz (i) (ζ : ℂ) : Tendsto (fun l => q l (p i) + t l (p i) * ζ) atTop (𝓝 (D.point (p i))) := by
    have h1 := (hq (p i)).add (((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_nhds_of_tendsto_nhdsWithin (ht i))).mul_const ζ)
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at h1
  have hfar {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀)) (i) (h0 : z₀ ≠ D.point (p i)) (b) :
      ∀ᶠ l in atTop, 2 * ρ < ‖(z l - q l (p i)) / t l (p i) - (E i).point b‖ := by
    filter_upwards [((hz.sub (hq (p i))).norm.pos_mul_atTop (norm_pos_iff.2 (sub_ne_zero.2 h0))
      (ht i).inv_tendsto_nhdsGT_zero).eventually_gt_atTop (2 * ρ + |(E i).point b|)] with l hl
    have h1 := norm_sub_norm_le ((z l - q l (p i)) / t l (p i)) ((E i).point b)
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (hpos i l).1, div_eq_mul_inv] at h1
    exact (lt_sub_iff_add_lt.2 hl).trans_le h1
  have hD {i i'} (h1 : i ≠ i') : (D.point i : ℂ) ≠ D.point i' := fun h2 => by
    have h3 := hρD i i' h1
    rw [Complex.ofReal_injective h2, sub_self, abs_zero] at h3
    linarith
  have hzero {x : Fin K → ℝ} {u : ℂ → Phase} {A B b κ y : ℝ} {ε : Fin 2} {z : ℂ}
      (h1 : 2 * ρ < ‖(z - B) / A - b‖) : F.cutMotion x u A B b ρ κ y ε z = 0 := by
    rw [FramedTarget.cutMotion, FramedTarget.motionField, FramedTarget.field,
      bump_eq_zero hρ h1.le, zero_smul, map_zero, map_zero, ite_self]
  have h1 : ∀ᶠ l in atTop, ∀ z ∈ X, ∀ i b, 2 * ρ < ‖(z - q l (p i)) / t l (p i) - (E i).point b‖ :=
    (eventually_all_finset _).2 fun z hz => eventually_all.2 fun i => eventually_all.2 fun b =>
      hfar tendsto_const_nhds i (fun h1 => by
        have h2 := hX z hz (p i)
        rw [h1, sub_self, norm_zero] at h2
        linarith) b
  have h2 : ∀ᶠ l in atTop, ∀ i, ∀ ζ ∈ Y i, ∀ i', i' ≠ i → ∀ b,
      2 * ρ < ‖(q l (p i) + t l (p i) * ζ - q l (p i')) / t l (p i') - (E i').point b‖ :=
    eventually_all.2 fun i => (eventually_all_finset _).2 fun ζ _ => eventually_all.2 fun i' =>
      eventually_imp_distrib_left.2 fun hi => eventually_all.2 fun b =>
        hfar (hz i ζ) i' (hD (hp.ne hi.symm)) b
  have h3 : ∀ᶠ l in atTop, ∀ i, ∀ ζ ∈ Y i, ‖q l (p i) + t l (p i) * ζ - D.point (p i)‖ < ρ ∧
      ∀ i', i' ≠ p i → 2 * ρ < ‖q l (p i) + t l (p i) * ζ - D.point i'‖ := by
    refine eventually_all.2 fun i => (eventually_all_finset _).2 fun ζ _ => ?_
    have h4 := ((hz i ζ).sub_const (D.point (p i))).norm
    rw [sub_self, norm_zero] at h4
    refine (h4.eventually_lt_const hρ).and (eventually_all.2 fun i' =>
      eventually_imp_distrib_left.2 fun hi => ?_)
    refine ((hz i ζ).sub_const (D.point i')).norm.eventually_const_lt ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [hρD (p i) i' hi.symm]
  filter_upwards [h1, h2, h3] with l h1 h2 h3 x u ε
  refine ⟨fun z hz y => ?_, fun i ζ hζ => ⟨fun y hy => ?_, ?_⟩⟩
  · rcases y with i | ⟨i, b⟩
    · exact hzero (by simpa using hX z hz i)
    · exact hzero (h1 z hz i b)
  · rcases y with i' | ⟨i', b⟩
    · exact hzero (by simpa using (h3 i ζ hζ).2 i' fun h => hy (by rw [h]))
    · by_cases hi : i' = i
      · subst hi
        refine hzero ?_
        rw [add_sub_cancel_left,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hpos i' l).1.ne')]
        exact hY i' ζ hζ b
      · exact hzero (h2 i ζ hζ i' hi b)
  · change F.cutMotion x u 1 0 (D.point (p i)) ρ (α (e (p i))) (q l (p i)) ε _ = _
    rw [FramedTarget.cutMotion, FramedTarget.motionField, FramedTarget.field, bump_eq_one hρ
      (by simpa using (h3 i ζ hζ).1.le), one_smul]
    rfl

section Motions

variable {L : Set Phase} {F : FramedTarget} {x : Fin K → ℝ} {u top : ℂ → Phase}
  {ends : Fin K → ℂ → Phase} {r : Vec} {q t : Fin k → ℝ} {α : ν → ℝ} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν}

/-- The right-hand sides of the motions vanish near the punctures and far out. -/
theorem Gluing.IsPlaced.dbarOperator_starMotion (h : IsPlaced D E j ρ q t x)
    (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex) (hρ : 0 < ρ) (y) (ε : Fin 2) :
    let f := dbarOperator x (F.potential u) (F.starMotion D E j α e e' ρ q t x u y ε)
    f ∈ discTargets x ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : ℂ, (1 ≤ δ * ‖z‖ ∨ ∃ l, ‖z - x l‖ ≤ δ) →
      f z = 0 := by
  rcases y with i | ⟨i, b⟩
  · exact hu.dbarOperator_cutMotion hF one_pos hρ (fun l => by
      simpa using (h.upper l i).imp And.right And.right) _
  · exact hu.dbarOperator_cutMotion hF (h.pos i) hρ (fun l =>
      (h.lower l i b).imp And.right And.right) _

/-- The linearised equation with these motions as unknowns has an index. -/
theorem Gluing.IsPlaced.exists_hasIndex_starProblem (h : IsPlaced D E j ρ q t x)
    (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex) (hρ : 0 < ρ) {N : ℤ}
    (hP : (F.problem x u r).HasIndex N) :
    ∃ N', (F.starProblem x u r (F.starMotion D E j α e e' ρ q t x u)).HasIndex N' := by
  obtain ⟨hrad, -, Φ, T, d, hΦ, hT, -⟩ := hP
  refine ⟨_, hrad, fun a => ?_, Φ, T, d, { hΦ with }, hT, rfl⟩
  obtain ⟨⟨y, ε⟩, rfl⟩ := (starPairs k k').surjective a
  rw [FramedTarget.image_starPairs]
  exact (h.dbarOperator_starMotion hu hF hρ y ε).1

/-- With these unknowns the linearised equation has the same ends. -/
theorem Gluing.IsPlaced.hasEnds_starProblem (h : IsPlaced D E j ρ q t x)
    (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex) (hρ : 0 < ρ) {C₀ : EndOperator}
    {C : Fin K → EndOperator} (hP : (F.problem x u r).HasEnds C₀ C) :
    (F.starProblem x u r (F.starMotion D E j α e e' ρ q t x u)).HasEnds C₀ C := by
  obtain ⟨δ, hδ, h0⟩ := ((eventually_all.2 fun y => eventually_all.2 fun ε =>
    (h.dbarOperator_starMotion (α := α) (e := e) (e' := e') hu hF hρ y ε).2).and
      self_mem_nhdsWithin).exists
  refine ⟨hP.contDiffOn_frame, hP.totallyReal, hP.top, hP.hasEnd, δ, h0, fun a z hz => ?_⟩
  obtain ⟨⟨y, ε⟩, rfl⟩ := (starPairs k k').surjective a
  rw [FramedTarget.image_starPairs]
  exact hδ y ε z hz

variable (h : IsPlaced D E j ρ q t x) (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex)
  (hρ : 0 < ρ) (hL : F.SpansVelocities L) (hL' : IsLagrangianCone L)
  (hκ : ∀ a, α (starEnds p e e' (j a)) ≠ 0 ∧ IsExpDecaying (-1) fun w =>
    F.field x u (fun z => fderivWithin ℝ u upperHalf z (z - x a)) (x a + Complex.exp w) -
      α (starEnds p e e' (j a)) • F.radialField x u (x a + Complex.exp w))

include h hu hF hρ hL hL' hκ

/-- Up to admitted sections the motions at the punctures are the variations there. -/
theorem Gluing.IsPlaced.starMotion_sub_mem (a : Fin K) (ε : Fin 2) :
    F.starMotion D E j α e e' ρ q t x u (Sum.map (↑) id (j a)) ε -
      F.endVariation x u (finProdFinEquiv (a, ε)) ∈ (F.problem x u r).sections := by
  have h1 {A B b : ℝ} (hA : 0 < A) (hb) := (hu.cutMotion_sub_mem (α := A) (β := B) (b := b)
    (ε := ε) (r := r) (y := 0) hF hκ (fun s h0 => hL.fderivWithin_mem hu h0)
    (fun s h0 => hL.radial_mem hL' (hu.boundary s h0)) hA hρ hb).2 a
  rcases hja : j a with i | ⟨i, b⟩
  · have h2 (l) : source p k' (j l) = i ∧ |(x l - 0) / 1 - D.point i| < ρ ∨
        source p k' (j l) ≠ i ∧ 2 * ρ < |(x l - 0) / 1 - D.point i| := by simpa using h.upper l i
    have h3 := h1 one_pos (fun l => (h2 l).imp And.right And.right)
      ((h2 a).resolve_right fun h => h.1 (by rw [hja]; rfl)).2 fun l hl =>
        ((h2 l).resolve_left fun h => hl ?_).2
    · rw [hja] at h3
      have h4 := h.eq_puncture i
      rw [← hja, j.symm_apply_apply] at h4
      rw [← h4] at h3
      exact h3
    · exact (existsUnique_source j i.2).unique h.1 (by rw [hja]; rfl)
  · have h2 := h1 (h.pos i) (fun l => (h.lower l i b).imp And.right And.right)
      ((h.lower a i b).resolve_right fun h => h.1 hja).2 fun l hl =>
        ((h.lower l i b).resolve_left fun h => hl (j.injective (h.1.trans hja.symm))).2
    rw [hja] at h2
    have h3 : j.symm (.inr ⟨i, b⟩) = a := by rw [← hja, j.symm_apply_apply]
    rw [← h3] at h2 ⊢
    exact h2

/-- Up to admitted sections the motions are combinations of the variations at the punctures. -/
theorem Gluing.IsPlaced.exists_starMotion_sub_mem (y) (ε : Fin 2) : ∃ c : Fin (K * 2) → ℝ,
    F.starMotion D E j α e e' ρ q t x u y ε - ∑ a, c a • F.endVariation x u a ∈
      (F.problem x u r).sections := by
  have h1 {A B b y : ℝ} (hA : 0 < A) (hb) := (hu.cutMotion_sub_mem (α := A) (β := B) (b := b)
    (ε := ε) (r := r) (y := y) hF hκ (fun s h0 => hL.fderivWithin_mem hu h0)
    (fun s h0 => hL.radial_mem hL' (hu.boundary s h0)) hA hρ hb).1
  rcases y with i | ⟨i, b⟩
  · exact h1 one_pos (fun l => by simpa using (h.upper l i).imp And.right And.right) _
  · exact h1 (h.pos i) (fun l => (h.lower l i b).imp And.right And.right) _

end Motions

end KnotContact

end
