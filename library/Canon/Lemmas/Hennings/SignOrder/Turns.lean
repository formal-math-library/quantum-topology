/-
Closed curves of a Heegaard surface along which all circle-valued functions wind alike.
-/
import Canon.Kuperberg.FramedObject.SignOrdering
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CircleFibre
import Mathlib.Topology.Order.ExtendFrom

/-!
# Closed curves which turn alike

The canonical sign-ordering of the circles of a Heegaard diagram depends on their homology classes,
and these are read from the winding numbers of the circle-valued functions on the surface. Two
curves *turn alike* when they have the same winding numbers.

## Main definitions

* `AdditionalLemmas.SignOrder.TurnAlike R c c'`: every function on `R` winds alike along `c` and `c'`.

## Main results

* `AdditionalLemmas.SignOrder.hasWinding_iff_exists`: winding numbers are degrees.
* `AdditionalLemmas.SignOrder.hasWinding_of_Icc`: winding numbers are read over one period.
* `AdditionalLemmas.SignOrder.TurnAlike.of_homotopy`: homotopic closed curves turn alike.
* `AdditionalLemmas.SignOrder.TurnAlike.of_angle`, `AdditionalLemmas.SignOrder.TurnAlike.of_range_eq`: two
  parametrisations of one circle turn alike.
* `AdditionalLemmas.SignOrder.TurnAlike.areHomologous_iff`: curves which turn alike have the same
  homology relations.
-/

open Kuperberg Set Filter Topology
open scoped Real

namespace AdditionalLemmas.SignOrder

section Winding

variable {M : Type*} {f : M → Circle} {c c' : Circle → M} {w w' : ℤ}

/-- **Winding numbers are degrees.** -/
theorem hasWinding_iff_exists :
    HasWinding f c w ↔ ∃ u : C(Circle, Circle), (∀ z, u z = f (c z)) ∧ Circle.degree u = w := by
  constructor
  · rintro ⟨φ, hφ, hf, hw⟩
    have hc : Continuous fun z => f (c z) := by
      refine (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2 ?_
      exact (Circle.exp.continuous.comp hφ).congr fun s => (hf s).symm
    refine ⟨⟨_, hc⟩, fun _ => rfl, Circle.degree_eq_of_lift hφ (fun s => (hf s).symm) (t := 0) ?_⟩
    rw [zero_add, hw]
    ring
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨φ, hφ⟩ := Circle.exists_lift u
    refine ⟨φ, φ.continuous, fun s => by rw [hφ, hu], ?_⟩
    have h := Circle.lift_add_two_pi φ.continuous hφ 0
    rw [zero_add] at h
    rw [h]
    ring

/-- A closed curve has at most one winding number for a circle-valued function. -/
theorem eq_of_hasWinding (h : HasWinding f c w) (h' : HasWinding f c w') : w = w' := by
  obtain ⟨u, hu, rfl⟩ := hasWinding_iff_exists.1 h
  obtain ⟨u', hu', rfl⟩ := hasWinding_iff_exists.1 h'
  rw [ContinuousMap.ext fun z => (hu z).trans (hu' z).symm]

/-- The winding number of a function along a closed curve with other parameters. -/
theorem hasWinding_comp (h : HasWinding f c w) (κ : C(Circle, Circle)) :
    HasWinding f (fun z => c (κ z)) (w * Circle.degree κ) := by
  obtain ⟨u, hu, rfl⟩ := hasWinding_iff_exists.1 h
  exact hasWinding_iff_exists.2 ⟨u.comp κ, fun z => hu _, Circle.degree_comp u κ⟩

/-- A function which is continuous along a closed curve has a winding number. -/
theorem exists_hasWinding [TopologicalSpace M] {R : Set M} (hf : ContinuousOn f R)
    (hc : Continuous c) (hR : ∀ z, c z ∈ R) : ∃ w, HasWinding f c w :=
  ⟨_, hasWinding_iff_exists.2 ⟨⟨_, hf.comp_continuous hc hR⟩, fun _ => rfl, rfl⟩⟩

/-- Two lifts of a path on the circle have the same increment. -/
theorem sub_eq_sub_of_exp_eq {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (h : ∀ s ∈ Icc a b, Circle.exp (F s) = Circle.exp (G s)) :
    F b - F a = G b - G a := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc a b) (F := fun s => F s)
    (G := fun s => G s) hF.domRestrict hG.domRestrict fun s => h s s.2
  linarith [hm ⟨a, le_rfl, hab⟩, hm ⟨b, hab, le_rfl⟩]

/-- **The winding number is read over one period.** -/
theorem hasWinding_of_Icc {F : ℝ → ℝ} (hc : Continuous fun z => f (c z))
    (hF : ContinuousOn F (Icc 0 (2 * π)))
    (he : ∀ s ∈ Icc 0 (2 * π), f (c (Circle.exp s)) = Circle.exp (F s))
    (hw : F (2 * π) = F 0 + 2 * π * w) : HasWinding f c w := by
  obtain ⟨φ, hφ⟩ := Circle.exists_lift ⟨_, hc⟩
  refine ⟨φ, φ.continuous, fun s => (hφ s).symm, ?_⟩
  linarith [sub_eq_sub_of_exp_eq (by positivity) φ.continuous.continuousOn hF
    fun s hs => (hφ s).trans (he s hs)]

/-- A map of the circle to itself which sends no point to its antipode has degree `1`. -/
theorem degree_eq_one {κ : C(Circle, Circle)} (h : ∀ z, κ z ≠ -z) : Circle.degree κ = 1 := by
  have hne : ∀ z, κ z / z ≠ -1 := fun z hz =>
    h z (by rw [← div_mul_cancel (κ z) z, hz, neg_one_mul])
  have hκ : Continuous fun s : ℝ => κ (Circle.exp s) / Circle.exp s := by fun_prop
  have hc : Continuous fun s : ℝ => Complex.arg (κ (Circle.exp s) / Circle.exp s : Circle) :=
    continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := Complex.arg)
      (f := fun s => ((κ (Circle.exp s) / Circle.exp s : Circle) : ℂ))
      (Complex.continuousAt_arg (Circle.coe_mem_slitPlane (hne _)))
      (continuous_subtype_val.comp hκ).continuousAt
  refine Circle.degree_eq_of_lift (F := fun s =>
    Complex.arg (κ (Circle.exp s) / Circle.exp s : Circle) + s) (hc.add continuous_id)
    (fun s => ?_) (t := 0) ?_
  · rw [Circle.exp_add, Circle.exp_arg, div_mul_cancel]
  · simp

end Winding

variable {M : Type*} [TopologicalSpace M] {R : Set M} {c c' c'' : Circle → M}

/-- The closed curves `c` and `c'` *turn alike* in the set `R`: every circle-valued function which
is continuous on `R` has the same winding numbers along both. -/
def TurnAlike (R : Set M) (c c' : Circle → M) : Prop :=
  ∀ (f : M → Circle) (w : ℤ), ContinuousOn f R → (HasWinding f c w ↔ HasWinding f c' w)

namespace TurnAlike

theorem refl (R : Set M) (c : Circle → M) : TurnAlike R c c := fun _ _ _ => Iff.rfl

theorem symm (h : TurnAlike R c c') : TurnAlike R c' c := fun f w hf => (h f w hf).symm

theorem trans (h : TurnAlike R c c') (h' : TurnAlike R c' c'') : TurnAlike R c c'' :=
  fun f w hf => (h f w hf).trans (h' f w hf)

/-- It suffices that the winding numbers along the first curve, which lies in `R`, are winding
numbers along the second. -/
theorem of_imp (hc : Continuous c) (hR : ∀ z, c z ∈ R)
    (h : ∀ (f : M → Circle) (w : ℤ), ContinuousOn f R → HasWinding f c w → HasWinding f c' w) :
    TurnAlike R c c' := fun f w hf => by
  refine ⟨h f w hf, fun hw => ?_⟩
  obtain ⟨w', hw'⟩ := exists_hasWinding hf hc hR
  rwa [← eq_of_hasWinding (h f w' hf hw') hw]

/-- A closed curve with other parameters, run in the same direction, turns alike. -/
theorem comp (hc : Continuous c) (hR : ∀ z, c z ∈ R) {κ : C(Circle, Circle)}
    (hκ : Circle.degree κ = 1) : TurnAlike R c fun z => c (κ z) :=
  .of_imp hc hR fun f w _ hw => by simpa [hκ] using hasWinding_comp hw κ

/-- **Homotopic closed curves turn alike.** -/
theorem of_homotopy {h : ℝ → Circle → M} {a b : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn (fun p : ℝ × Circle => h p.1 p.2) (Icc a b ×ˢ univ))
    (hR : ∀ t ∈ Icc a b, ∀ z, h t z ∈ R) : TurnAlike R (h a) (h b) := by
  have hc : ∀ t ∈ Icc a b, Continuous (h t) := fun t ht =>
    hh.comp_continuous (Continuous.prodMk_right t) fun z => ⟨ht, mem_univ z⟩
  refine .of_imp (hc a ⟨le_rfl, hab⟩) (hR a ⟨le_rfl, hab⟩) fun f w hf hw => ?_
  obtain ⟨u, hu, rfl⟩ := hasWinding_iff_exists.1 hw
  have hp : ∀ t : unitInterval, a + t * (b - a) ∈ Icc a b := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  have hH : Continuous fun p : unitInterval × Circle => f (h (a + p.1 * (b - a)) p.2) :=
    hf.comp_continuous (hh.comp_continuous (f := fun p : unitInterval × Circle =>
      (a + p.1 * (b - a), p.2)) (by fun_prop) fun p => ⟨hp p.1, mem_univ _⟩) fun p => hR _ (hp _) _
  refine hasWinding_iff_exists.2 ⟨⟨fun z => f (h b z),
    hf.comp_continuous (hc b ⟨hab, le_rfl⟩) (hR b ⟨hab, le_rfl⟩)⟩, fun _ => rfl,
    Circle.degree_eq_of_homotopic (.symm ⟨⟨⟨_, hH⟩, fun z => ?_, fun z => ?_⟩⟩)⟩
  · simp [hu]
  · simp

/-- **A closed curve after a change of the angle** turns alike. -/
theorem of_angle {φ : ℝ → ℝ} (hc : Continuous c) (hR : ∀ z, c z ∈ R) (hc' : Continuous c')
    (hR' : ∀ z, c' z ∈ R) (hφ : ContinuousOn φ (Ioo 0 (2 * π))) (h0 : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto φ (𝓝[<] (2 * π)) (𝓝 (2 * π)))
    (he : ∀ s ∈ Ioo 0 (2 * π), c' (Circle.exp s) = c (Circle.exp (φ s))) : TurnAlike R c c' := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  refine .of_imp hc hR fun f w hf ⟨F, hF, hFc, hw⟩ => ?_
  have hf' : Continuous fun z => f (c' z) := hf.comp_continuous hc' hR'
  have hg := continuousOn_Icc_extendFrom_Ioo hφ h0 h1
  refine hasWinding_of_Icc (F := fun s => F (extendFrom (Ioo 0 (2 * π)) φ s)) hf'
    (hF.comp_continuousOn hg) (EqOn.of_subset_closure (s := Ioo 0 (2 * π)) (fun s hs => ?_)
      (hf'.comp Circle.exp.continuous).continuousOn
      (Circle.exp.continuous.comp_continuousOn (hF.comp_continuousOn hg))
      Ioo_subset_Icc_self (closure_Ioo h2.ne).ge) ?_
  · rw [he s hs, hFc, extendFrom_extends hφ s hs]
  · rw [eq_lim_at_left_extendFrom_Ioo h2 h0, eq_lim_at_right_extendFrom_Ioo h2 h1, hw]

/-- **Two parametrisations of a circle which agree off a short arc** turn alike. -/
theorem of_range_eq {δ : ℝ} (hδ : δ ≤ π / 4) (hc : IsEmbedding c) (hR : ∀ z, c z ∈ R)
    (hc' : IsEmbedding c') (hr : range c' = range c)
    (he : ∀ z : Circle, δ ≤ |Complex.arg z| → c' z = c z) : TurnAlike R c c' := by
  let κ : C(Circle, Circle) := ⟨fun z => hc.toHomeomorph.symm ⟨c' z, hr ▸ mem_range_self z⟩,
    hc.toHomeomorph.symm.continuous.comp (hc'.continuous.subtype_mk _)⟩
  have hκ : ∀ z, c (κ z) = c' z := fun z =>
    congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨c' z, hr ▸ mem_range_self z⟩)
  rw [← funext hκ]
  refine .comp hc.continuous hR (degree_eq_one fun z hz => ?_)
  have hne : z ≠ -z := fun h => Circle.coe_ne_zero z (self_eq_neg.1 (congrArg Subtype.val h))
  by_cases h : δ ≤ |Complex.arg z|
  · exact hne ((hc.injective ((hκ z).trans (he z h))).symm.trans hz)
  · refine hne (hc'.injective (((hκ z).symm.trans (congrArg c hz)).trans (he (-z) ?_).symm))
    have h1 : 0 < (z : ℂ).re := (Complex.abs_arg_lt_pi_div_two_iff.1
      (by linarith [Real.pi_pos])).resolve_right (Circle.coe_ne_zero z)
    have h2 : ¬|Complex.arg (-z : Circle)| ≤ π / 2 := fun h' => by
      have := Complex.abs_arg_le_pi_div_two_iff.1 h'
      simp at this
      linarith
    linarith [Real.pi_pos]

/-- Curves which turn alike have the same homology relations. -/
theorem areHomologous_iff {g : ℕ} {α β α' β' : Fin g → Circle → M}
    (hα : ∀ i, TurnAlike R (α i) (α' i)) (hβ : ∀ j, TurnAlike R (β j) (β' j)) {u v : Fin g → ℝ} :
    AreHomologous R α β u v ↔ AreHomologous R α' β' u v := by
  refine forall_congr' fun f => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun hf => ?_
  rw [forall_congr' fun i => hα i f (a i) hf, forall_congr' fun j => hβ j f (b j) hf]

end TurnAlike

end AdditionalLemmas.SignOrder
