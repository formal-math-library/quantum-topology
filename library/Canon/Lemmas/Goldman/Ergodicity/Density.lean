/-
Density of the representations with minimal infinitesimal centraliser.
-/
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Ergodicity.Stabiliser
import Canon.Lemmas.Goldman.Ergodicity.TwistRank
import Canon.Lemmas.Goldman.Symplectic.HomChart

/-!
# Density of the representations with minimal infinitesimal centraliser

If the generators of a surface group fix a vector `X₀` outside the centre, multiplying one of them
by the one-parameter subgroup of `X₀` keeps the relation, and a small such move makes some
`a₁ b₁ ^ k` fix a vector that does not commute with `X₀`.  Twisting along this curve, or along
`a₂`, moves the representation so that fewer vectors are fixed.

## Main results

* `Goldman.exists_mem_fixed_eq_center`: near every solution of the relation one fixing only the
  centre.
* `Goldman.dense_minimalInfinitesimalCentralizer`: density among the representations.
* `Goldman.dense_image_minimalInfinitesimalCentralizer`: density among the classes.
-/

open Set Filter Function LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {g : ℕ}

/-- The elements whose adjoint action fixes a vector. -/
private def fixer (z : E) : Subgroup G where
  carrier := {k | chartAd 𝓘(ℝ, E) k z = z}
  mul_mem' {k l} (hk : _ = _) (hl : _ = _) := by
    show chartAd 𝓘(ℝ, E) (k * l) z = z
    rw [chartAd_mul, ContinuousLinearMap.comp_apply, hl, hk]
  one_mem' := show chartAd 𝓘(ℝ, E) (1 : G) z = z by simp
  inv_mem' {k} (hk : _ = _) := by
    show chartAd 𝓘(ℝ, E) k⁻¹ z = z
    conv_lhs => rw [← hk]
    simpa using chartAd_apply_inv 𝓘(ℝ, E) k⁻¹ z

/-- The displacement of a vector by the adjoint actions of the values on the generators. -/
private def fixedDefect (y : Fin g ⊕ Fin g → G) : E →ₗ[ℝ] (Fin g ⊕ Fin g → E) :=
  LinearMap.pi fun i => (chartAd 𝓘(ℝ, E) (y i)).toLinearMap - LinearMap.id

/-- The kernel of the displacement consists of the fixed vectors. -/
private theorem mem_ker_fixedDefect {y : Fin g ⊕ Fin g → G} {z : E} :
    z ∈ LinearMap.ker (fixedDefect (E := E) y) ↔ ∀ i, y i ∈ fixer z := by
  simp [fixedDefect, funext_iff, sub_eq_zero]
  rfl

omit [TopologicalSpace G] in
/-- The value of the relator is the product of the commutators of the values. -/
private theorem lift_freeRelator_congr {y y' : Fin g ⊕ Fin g → G}
    (h : ∀ j, ⁅y' (.inl j), y' (.inr j)⁆ = ⁅y (.inl j), y (.inr j)⁆) :
    FreeGroup.lift y' (freeRelator g) = FreeGroup.lift y (freeRelator g) := by
  rw [freeRelator, map_commutatorPrefix, map_commutatorPrefix]
  simp [commutatorPrefix, h]

/-- The handle move `a ↦ a b ^ k`. -/
private def shear (i : Fin g) (k : ℤ) (y : Fin g ⊕ Fin g → G) : Fin g ⊕ Fin g → G :=
  Function.update y (.inl i) (y (.inl i) * y (.inr i) ^ k)

omit [TopologicalSpace G] in
/-- A handle move keeps the value of the relator. -/
private theorem lift_shear (i : Fin g) (k : ℤ) (y : Fin g ⊕ Fin g → G) :
    FreeGroup.lift (shear i k y) (freeRelator g) = FreeGroup.lift y (freeRelator g) := by
  refine lift_freeRelator_congr fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp [shear, commutatorElement_def]
    group
  · simp [shear, hj]

omit [TopologicalSpace G] in
/-- A handle move is undone by the opposite one. -/
private theorem shear_shear (i : Fin g) (k : ℤ) (y : Fin g ⊕ Fin g → G) :
    shear i (-k) (shear i k y) = y := by
  funext j
  rcases eq_or_ne j (.inl i) with rfl | hj
  · simp [shear]
  · simp [shear, hj]

/-- Handle moves keep the fixed vectors. -/
private theorem ker_fixedDefect_shear (i : Fin g) (k : ℤ) (y : Fin g ⊕ Fin g → G) :
    LinearMap.ker (fixedDefect (E := E) (shear i k y)) = LinearMap.ker (fixedDefect y) := by
  have key : ∀ (k : ℤ) (y : Fin g ⊕ Fin g → G),
      LinearMap.ker (fixedDefect (E := E) y) ≤ LinearMap.ker (fixedDefect (shear i k y)) := by
    intro k y z hz
    rw [mem_ker_fixedDefect] at hz ⊢
    intro j
    rcases eq_or_ne j (.inl i) with rfl | hj
    · simpa [shear] using (fixer z).mul_mem (hz (.inl i)) ((fixer z).zpow_mem (hz (.inr i)) k)
    · simpa [shear, hj] using hz j
  refine le_antisymm ?_ (key k y)
  simpa only [shear_shear] using key (-k) (shear i k y)

/-- A handle move is continuous. -/
private theorem continuous_shear [IsTopologicalGroup G] (i : Fin g) (k : ℤ) :
    Continuous (shear (G := G) i k : _ → Fin g ⊕ Fin g → G) := by
  exact continuous_id.update _ ((continuous_apply _).mul ((continuous_apply _).zpow k))

omit [TopologicalSpace G] in
/-- Twisting a generator by an element commuting with its partner keeps the relator. -/
private theorem lift_update_of_commute {y : Fin g ⊕ Fin g → G} (i : Fin g) {z : G}
    (h : Commute (y (.inl i)) z) :
    FreeGroup.lift (update y (.inr i) (y (.inr i) * z)) (freeRelator g) =
      FreeGroup.lift y (freeRelator g) := by
  refine lift_freeRelator_congr fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [update_self, update_of_ne (Sum.inl_ne_inr), commutatorElement_def, mul_inv_rev,
      mul_assoc]
    rw [← mul_assoc z (y (.inl j))⁻¹, ← (h.inv_left).eq, mul_assoc, mul_inv_cancel_left]
  · simp [hj]

section Twist

variable [FiniteDimensional ℝ E] {γ : ℝ → G} {Y : E} (h0 : γ 0 = 1)
  (hder : ∀ w t, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w)
    (-structureForm 𝓘(ℝ, E) G Y (chartAd 𝓘(ℝ, E) (γ t) w)) t)

include h0 hder in
/-- The derivative of the displacement along a twist. -/
private theorem hasDerivAt_fixedDefect (y : Fin g ⊕ Fin g → G) (i : Fin g) (X : E) :
    HasDerivAt (fun t => fixedDefect (E := E) (update y (.inr i) (y (.inr i) * γ t)) X)
      (Pi.single (.inr i) (chartAd 𝓘(ℝ, E) (y (.inr i)) (-structureForm 𝓘(ℝ, E) G Y X))) 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine hasDerivAt_pi.2 fun j => ?_
  rcases eq_or_ne j (.inr i) with rfl | hj
  · have h := ((chartAd 𝓘(ℝ, E) (y (.inr i))).hasFDerivAt.comp_hasDerivAt 0
      (hder X 0)).sub_const X
    simpa [fixedDefect, chartAd_mul, Function.comp_def, h0] using h
  · simpa [fixedDefect, hj] using hasDerivAt_const (0 : ℝ) (chartAd 𝓘(ℝ, E) (y j) X - X)

include h0 hder in
/-- A twist does not increase the number of fixed vectors for small times. -/
private theorem eventually_finrank_fixed_le (y : Fin g ⊕ Fin g → G) (i : Fin g) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      Module.finrank ℝ
          (LinearMap.ker (fixedDefect (E := E) (update y (.inr i) (y (.inr i) * γ t)))) ≤
        Module.finrank ℝ (LinearMap.ker (fixedDefect (E := E) y)) :=
  eventually_finrank_ker_le fun v => by
    simpa [h0] using
      (hasDerivAt_fixedDefect h0 hder y i v).continuousAt.tendsto

end Twist

variable [CompactSpace G] [T2Space G] [FiniteDimensional ℝ E]

/-- **A twist lowers the number of fixed vectors** when its derivative on a fixed vector is not a
displacement. -/
private theorem exists_twist_lt {y : Fin g ⊕ Fin g → G}
    (hy : FreeGroup.lift y (freeRelator g) = 1) {O : Set (Fin g ⊕ Fin g → G)} (hO : O ∈ 𝓝 y)
    {X₀ : E} (hX₀ : X₀ ∈ LinearMap.ker (fixedDefect (E := E) y)) (i : Fin g) {Y : E}
    (hY : y (.inl i) ∈ fixer Y)
    (hno : ∀ v, (∀ j, j ≠ .inr i → y j ∈ fixer v) → chartAd 𝓘(ℝ, E) (y (.inr i)) v - v ≠
      chartAd 𝓘(ℝ, E) (y (.inr i)) (structureForm 𝓘(ℝ, E) G X₀ Y)) :
    ∃ y' ∈ O, FreeGroup.lift y' (freeRelator g) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (fixedDefect (E := E) y')) <
        Module.finrank ℝ (LinearMap.ker (fixedDefect (E := E) y)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, hγc, h0, -, hcomm, hder⟩ := LieGroup.exists_oneParameter (G := G) Y
  set c : ℝ → Fin g ⊕ Fin g → G := fun t => update y (.inr i) (y (.inr i) * γ t)
  have hc0 : c 0 = y := by simp [c, h0]
  have hcc : Tendsto c (𝓝 0) (𝓝 y) := by
    conv => arg 3; rw [← hc0]
    exact (tendsto_const_nhds.update _ (tendsto_const_nhds.mul (hγc.tendsto 0)))
  have hd := hasDerivAt_fixedDefect h0 hder y i X₀
  have hlt := eventually_finrank_ker_lt (T := fun t => fixedDefect (E := E) (c t))
    (fun v => (hasDerivAt_fixedDefect h0 hder y i v).continuousAt.tendsto)
    (X₀ := X₀) (by rw [hc0]; exact hX₀) hd fun hmem => by
      obtain ⟨v, hv⟩ := hmem
      rw [hc0] at hv
      refine hno v (fun j hj => ?_) ?_
      · have h := congrFun hv j
        rw [Pi.single_eq_of_ne hj] at h
        exact sub_eq_zero.1 h
      · have h := congrFun hv (.inr i)
        rw [Pi.single_eq_same, structureForm_swap 𝓘(ℝ, E) G Y X₀, neg_neg] at h
        exact h
  obtain ⟨t, ht, htO⟩ := (hlt.and ((hcc.eventually hO).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨c t, htO, ?_, by rwa [hc0] at ht⟩
  rw [lift_update_of_commute i ((hcomm _).1 hY t), hy]

variable [ConnectedSpace G] (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a, a ≠ 0 → 0 < B a a)

omit [ConnectedSpace G] in
include hB hsym hpos in
/-- **The step of the descent**: near a solution of the relation fixing a vector outside the
centre there is one with fewer fixed vectors. -/
private theorem exists_finrank_fixed_lt (hg : 2 ≤ g) {y : Fin g ⊕ Fin g → G}
    (hy : FreeGroup.lift y (freeRelator g) = 1) {O : Set (Fin g ⊕ Fin g → G)}
    (hO : IsOpen O) (hyO : y ∈ O) {X₀ : E} (hX₀ : X₀ ∈ LinearMap.ker (fixedDefect (E := E) y))
    (hX₀' : X₀ ∉ centerSubmodule 𝓘(ℝ, E) G) :
    ∃ y' ∈ O, FreeGroup.lift y' (freeRelator g) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (fixedDefect (E := E) y')) <
        Module.finrank ℝ (LinearMap.ker (fixedDefect (E := E) y)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let h₁ : Fin g := ⟨0, by omega⟩
  let h₂ : Fin g := ⟨1, hg⟩
  have h12 : h₁ ≠ h₂ := by simp [h₁, h₂, Fin.ext_iff]
  set A := -structureForm 𝓘(ℝ, E) G X₀ with hAdef
  have hA : ∀ a b, B (A a) b + B a (A b) = 0 := fun a b => by
    have := structureForm_invariant 𝓘(ℝ, E) B hB X₀ a b
    simp only [A, neg_apply, map_neg]
    linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a, A a ≠ 0 := by
    rw [mem_centerSubmodule] at hX₀'
    push Not at hX₀'
    obtain ⟨a, ha⟩ := hX₀'
    refine ⟨a, fun h => ha ?_⟩
    rw [structureForm_swap]
    simpa [A] using h
  obtain ⟨lam, hlam, Y₀, hY₀, hY₀'⟩ := exists_neg_sq_eigenvalue B hsym hpos A hA ha₀
  have hAd : ∀ {k : G}, k ∈ fixer X₀ → ∀ a, chartAd 𝓘(ℝ, E) k (A a) = A (chartAd 𝓘(ℝ, E) k a) :=
    fun {k} hk a => by simp [A, chartAd_structureForm, show chartAd 𝓘(ℝ, E) k X₀ = X₀ from hk]
  obtain ⟨γ, hγc, h0, hadd, hcomm, hder⟩ := LieGroup.exists_oneParameter (G := G) X₀
  have hX := mem_ker_fixedDefect.1 hX₀
  let a₁ := y (.inl h₁)
  let b₁ := y (.inr h₁)
  let c : ℝ → Fin g ⊕ Fin g → G := fun θ => update y (.inr h₁) (b₁ * γ θ)
  have hc : Tendsto c (𝓝 0) (𝓝 y) := by
    have hc0 : c 0 = y := by simp [c, b₁, h0]
    conv => arg 3; rw [← hc0]
    exact (tendsto_const_nhds.update _ (tendsto_const_nhds.mul (hγc.tendsto 0)))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((hc.eventually (hO.mem_nhds hyO)).and (eventually_finrank_fixed_le h0 hder y h₁))
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / (lam * δ))
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hM : a₁ * b₁ ^ k ∈ fixer X₀ :=
    (fixer X₀).mul_mem (hX _) ((fixer X₀).pow_mem (hX _) k)
  obtain ⟨α, hα, Y, hY, hYV, hYfix⟩ := exists_rotation_fixed B hsym hpos A hA hlam.ne' hY₀ hY₀'
    (chartAd 𝓘(ℝ, E) (a₁ * b₁ ^ k)) (hB _) (hAd hM)
  set θ := α / lam / k with hθdef
  have hθ : dist θ 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, hθdef, abs_div, abs_div, abs_of_pos hlam, Nat.abs_cast,
      div_div, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith
  obtain ⟨hθO, hle⟩ := hsmall hθ
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨c θ, hθO, by rw [lift_update_of_commute h₁ ((hcomm _).1 (hX _) θ), hy], hlt⟩
  have hcX : ∀ j, c θ j ∈ fixer X₀ := fun j => by
    rcases eq_or_ne j (.inr h₁) with rfl | hj
    · simpa [c] using (fixer X₀).mul_mem (hX _) ((hcomm (γ θ)).2 fun t => by
        rw [commute_iff_eq, ← hadd, ← hadd, add_comm])
    · simpa [c, hj] using hX j
  -- the moved generator `a₁ b₁ ^ k` fixes `Y`
  have hpow : ∀ n : ℕ, γ θ ^ n = γ (n * θ) := fun n => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [pow_succ, ih, ← hadd]; push_cast; ring_nf
  set y₂ := shear h₁ k (c θ) with hy₂
  have hy₂a : y₂ (.inl h₁) = a₁ * b₁ ^ k * γ (α / lam) := by
    rw [show α / lam = k * θ by rw [hθdef]; field_simp, ← hpow, mul_assoc]
    simp [y₂, shear, c, a₁, b₁,
      ((hcomm _).1 (hX (.inr h₁)) θ).mul_pow]
  have hrot : chartAd 𝓘(ℝ, E) (γ (α / lam)) Y =
      Real.cos α • Y + (Real.sin α / lam) • A Y := by
    have h := eq_rotation_of_hasDerivAt B hpos A hA hlam.ne' hYV
      (f := fun s => chartAd 𝓘(ℝ, E) (γ s) Y) (fun s => by
        simpa [A] using hder Y s)
      (by simp [h0]) (α / lam)
    rwa [mul_div_cancel₀ _ hlam.ne'] at h
  have hfix : y₂ (.inl h₁) ∈ fixer Y := by
    show chartAd 𝓘(ℝ, E) _ Y = Y
    rw [hy₂a, chartAd_mul, ContinuousLinearMap.comp_apply, hrot, hYfix]
  have hy₂r : FreeGroup.lift y₂ (freeRelator g) = 1 := by
    rw [hy₂, lift_shear, lift_update_of_commute h₁ ((hcomm _).1 (hX _) θ), hy]
  have hy₂X : X₀ ∈ LinearMap.ker (fixedDefect (E := E) y₂) := by
    rw [hy₂, ker_fixedDefect_shear]
    exact mem_ker_fixedDefect.2 hcX
  have hO₂ : shear h₁ (-k) ⁻¹' O ∈ 𝓝 y₂ :=
    (hO.preimage (continuous_shear _ _)).mem_nhds (by
      rw [mem_preimage, hy₂, shear_shear]
      exact hθO)
  suffices ∃ y' ∈ shear h₁ (-k) ⁻¹' O, FreeGroup.lift y' (freeRelator g) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (fixedDefect (E := E) y')) <
        Module.finrank ℝ (LinearMap.ker (fixedDefect (E := E) y₂)) by
    obtain ⟨y', hy', hy'r, hy'lt⟩ := this
    refine ⟨_, hy', by rw [lift_shear, hy'r], ?_⟩
    rw [ker_fixedDefect_shear]
    rw [hy₂, ker_fixedDefect_shear, heq] at hy'lt
    exact hy'lt
  by_cases hno : ∀ v, (∀ j, j ≠ .inr h₁ → y₂ j ∈ fixer v) →
      chartAd 𝓘(ℝ, E) (y₂ (.inr h₁)) v - v ≠
        chartAd 𝓘(ℝ, E) (y₂ (.inr h₁)) (structureForm 𝓘(ℝ, E) G X₀ Y)
  · exact exists_twist_lt hy₂r hO₂ hy₂X h₁ hfix hno
  push Not at hno
  obtain ⟨v, hv, hvb⟩ := hno
  have hfixX := mem_ker_fixedDefect.1 hy₂X
  rw [show structureForm 𝓘(ℝ, E) G X₀ Y = -A Y by simp [A], map_neg] at hvb
  have hAv : A v ≠ 0 := fun h => by
    have h' := congrArg A hvb
    rw [map_sub, map_neg, ← hAd (hfixX _), ← hAd (hfixX _), h, map_zero, sub_zero, hYV, map_smul,
      eq_comm, neg_eq_zero, smul_eq_zero] at h'
    refine h'.elim (by simp [hlam.ne']) fun h => hY ?_
    simpa [← ContinuousLinearMap.comp_apply, ← chartAd_mul] using
      congrArg (chartAd 𝓘(ℝ, E) (y₂ (.inr h₁))⁻¹) h
  refine exists_twist_lt hy₂r hO₂ hy₂X h₂ (hv _ Sum.inl_ne_inr) fun v₂ _ h2 => ?_
  have hb₂ : ∀ z, y₂ (.inr h₂) ∈ fixer z → chartAd 𝓘(ℝ, E) (y₂ (.inr h₂)) z = z := fun z h => h
  rw [show structureForm 𝓘(ℝ, E) G X₀ v = -A v by simp [A], map_neg, hAd (hfixX _),
    hb₂ v (hv _ (by simp [h12.symm]))] at h2
  have h3 := congrArg (fun z => B z (A v)) h2
  simp only [map_sub, map_neg, sub_apply, neg_apply] at h3
  have h4 := hB (y₂ (.inr h₂)) v₂ (A v)
  rw [hAd (hfixX _), hb₂ v (hv _ (by simp [h12.symm]))] at h4
  linarith [hpos _ hAv]

include hB hsym hpos in
/-- **Solutions fixing only the centre are dense**: every neighbourhood of a solution of the
relation contains one. -/
theorem exists_mem_fixed_eq_center (hg : 2 ≤ g) {y : Fin g ⊕ Fin g → G}
    (hy : FreeGroup.lift y (freeRelator g) = 1) {O : Set (Fin g ⊕ Fin g → G)}
    (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ y' ∈ O, FreeGroup.lift y' (freeRelator g) = 1 ∧
      familyFixedSpace 𝓘(ℝ, E) y' (basePoint 𝓘(ℝ, E) g G) = centerSubmodule 𝓘(ℝ, E) G := by
  induction h : Module.finrank ℝ (LinearMap.ker (fixedDefect (E := E) y))
    using Nat.strong_induction_on generalizing y with
  | _ d ih =>
  by_cases hker : LinearMap.ker (fixedDefect (E := E) y) ≤ centerSubmodule 𝓘(ℝ, E) G
  · refine ⟨y, hyO, hy, le_antisymm (fun z hz => hker ?_) fun z hz => ?_⟩
    · exact mem_ker_fixedDefect.2 fun i => show _ = _ by
        simpa using (mem_familyFixedSpace 𝓘(ℝ, E)).1 hz i
    · exact (mem_familyFixedSpace 𝓘(ℝ, E)).2 fun i =>
        chartAd_apply_of_mem_centerSubmodule _ hz _
  · obtain ⟨X₀, hX₀, hX₀'⟩ := not_subset.1 hker
    obtain ⟨y', hy'O, hy'r, hlt⟩ := exists_finrank_fixed_lt B hB hsym hpos hg hy hO hyO hX₀ hX₀'
    exact ih _ (h ▸ hlt) hy'r hy'O rfl

variable {π : Type*} [Group π]

include hB hsym hpos in
/-- **Density of the representations with minimal infinitesimal centraliser.** -/
theorem dense_minimalInfinitesimalCentralizer (hg : 2 ≤ g) (e : π ≃* SurfaceGroup g) :
    @Dense _ (homTopology π G) (minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) := by
  let _ := homTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hind := isInducing_genValues (G := G) e
  refine dense_iff_inter_open.2 fun U hU ⟨φ, hφ⟩ => ?_
  obtain ⟨O, hO, rfl⟩ := hind.isOpen_iff.1 hU
  obtain ⟨y, hyO, hy, hfix⟩ := exists_mem_fixed_eq_center B hB hsym hpos hg
    (lift_genValues_freeRelator e φ) hO hφ
  refine ⟨homOfValues e y hy, ?_, (mem_minimalInfinitesimalCentralizer_iff e _).2 ?_⟩
  · rwa [mem_preimage, genValues_homOfValues]
  · rwa [genValues_homOfValues]

include hB hsym hpos in
/-- **Density of the classes with minimal infinitesimal centraliser.** -/
theorem dense_image_minimalInfinitesimalCentralizer (hg : 2 ≤ g) (e : π ≃* SurfaceGroup g) :
    @Dense _ (homConjTopology π G)
      (CharacterVariety.HomConj.mk '' minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  exact Quot.mk_surjective.denseRange.dense_image continuous_coinduced_rng
    (dense_minimalInfinitesimalCentralizer B hB hsym hpos hg e)

end Goldman
