/-
Full parts of a closed orbifold determine what happens over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Wide
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Full

/-!
# Gauge transformations over full parts

If the complement of a part of an orbifold has codimension two, then gauge transformations over the
part between connections over the orbifold extend to the orbifold.  So the part is wide: it
determines what happens over the orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.exists_mem_gaugeGroup`: gauge
  transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.isWide`: full parts are wide.
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Trivialization

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} (V : F.Trivialization e) {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Products of a function over the part with a one-form. -/
private theorem mul_form {f : X → ℍ[ℝ]} {g : ℍ[ℝ]} {x : U} (h : f x.1.1 = V.toFibre x g)
    (i : Fin 3) : V.form (fun y => WithLp.toLp 2 fun l => f y * a y l) i x = g * V.form a i x := by
  refine (V.toFibre x).injective ?_
  rw [V.isBundleMap.map_mul, ← h, form, form, formMap_apply_eq, formMap_apply_eq]
  simp [Finset.mul_sum]

/-- **Gauge transformations over a full part** between connections over the orbifold are
restrictions of gauge transformations over the orbifold. -/
theorem exists_mem_gaugeGroup (hU : IsFull U) (ha : F.IsConnection a) (hb : F.IsConnection b)
    {g : U → ℍ[ℝ]} (hg : g ∈ InstantonFloer.Closed.gaugeGroup U)
    (h : InstantonFloer.Closed.gaugeTransform e g (V.connection a) = V.connection b) :
    ∃ u ∈ F.gaugeGroup, (∀ x : U, u x.1.1 = V.toFibre x (g x)) ∧ F.gaugeTransform u a = b := by
  set v : X → ℍ[ℝ] := Function.extend (fun x : U => x.1.1) (fun x => V.toFibre x (g x)) 0
  have h1 (x : U) : v x.1.1 = V.toFibre x (g x) :=
    (isOpenEmbedding_val.injective.comp Subtype.val_injective).extend_apply _ _ x
  have h2 : (fun x : U => (V.toFibre x).symm (v x.1.1)) = g := funext fun x => by
    rw [h1, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨u, hu, huv⟩ := MetricBundle.exists_isSmoothAt_of_isSlight (f := v) (b := 0)
    (F := F.between ha hb) hU.isSlight_compl isOpen_univ
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) <| by
      rintro _ ⟨-, x, rfl⟩
      have h3 : F.IsSmoothAt v x.1.1 := V.isSmoothAt_iff.2 (h2 ▸ hg.1 x)
      have h4 : F.covForm a v x.1.1 = WithLp.toLp 2 fun l => v x.1.1 * (b - a) x.1.1 l := by
        refine V.eq_of_form_eq (b := fun y => WithLp.toLp 2 fun l => v y * (b - a) y l) fun i => ?_
        rw [← V.covDeriv_eq h3, h2, V.mul_form (h1 x), ← V.connection_sub, ← h]
        have h5 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 x])
        simp only [InstantonFloer.Closed.covDeriv, Pi.sub_apply,
          InstantonFloer.Closed.gaugeTransform, mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ h5,
          one_mul, Ring.lie_def]
        abel
      refine ⟨h3, ?_⟩
      rw [gradient_between]
      refine PiLp.ext fun i => ?_
      have h5 := congrArg (fun p : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => p i) h4
      simp only [covForm_apply, Ring.lie_def, Pi.sub_apply, PiLp.sub_apply, mul_sub] at h5
      rw [defect_apply, Pi.zero_apply, PiLp.zero_apply]
      refine Eq.trans ?_ (sub_eq_zero.2 h5)
      abel
  have hus : F.IsSmooth u := MetricBundle.isSmooth_iff.2 fun x => (hu x (mem_univ x)).1
  have huU (x : U) : u x.1.1 = V.toFibre x (g x) := (huv ⟨mem_univ _, x, rfl⟩).trans (h1 x)
  have hu1 (x : X) : ‖u x‖ = 1 := by
    refine congrFun (Continuous.ext_on hU.dense hus.continuous_norm continuous_const ?_) x
    rintro _ ⟨x, rfl⟩
    exact (congrArg norm (huU x)).trans (((V.toFibre x).norm_map _).trans (hg.2 x))
  refine ⟨u, ⟨hus, hu1⟩, huU, funext fun x => PiLp.ext fun i => sub_eq_zero.1 ?_⟩
  rw [gaugeTransform_sub_apply (norm_ne_zero_iff.1 (by simp [hu1 x])), ← gradient_between ha hb,
    (hu x (mem_univ x)).2, Pi.zero_apply, PiLp.zero_apply, mul_zero]

/-- **Irreducible connections** are irreducible over full parts. -/
private theorem isIrreducible [PreconnectedSpace U] (hU : IsFull U) (ha : F.IsConnection a)
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0) :
    InstantonFloer.Closed.IsIrreducible e (V.connection a) := by
  intro g hg h1
  obtain ⟨u, hu, hug, hua⟩ := V.exists_mem_gaugeGroup hU ha ha hg h1
  -- the imaginary part is parallel
  have h2 : (fun x => u x - star (u x)) = 0 := by
    refine h0 _ (hu.1.sub (isSmooth_star hu.1)) (fun x => by simp)
      (funext fun x => PiLp.ext fun i => ?_)
    have h2 : F.deriv i (fun x => u x - star (u x)) x = F.deriv i u x - star (F.deriv i u x) := by
      rw [MetricBundle.deriv_sub (hu.1.isDiffAt x) ((isSmooth_star hu.1).isDiffAt x),
        deriv_star (hu.1.isDiffAt x)]
    have h3 : F.deriv i u x = u x * a x i - a x i * u x := by
      have h3 := congrArg (fun b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => u x * b i) (congrFun hua x)
      simp only [gaugeTransform_apply, mul_add, mul_assoc,
        mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu x)] at h3
      exact eq_sub_of_add_eq' h3
    rw [QuaternionBundle.covForm_apply, h2, h3, Ring.lie_def, star_sub, star_mul, star_mul,
      Quaternion.star_eq_neg.2 (ha.2 x i)]
    change _ = 0
    noncomm_ring
  have h3 (x : U) : g x = 1 ∨ g x = -1 := by
    have h3 : u x.1.1 * star (u x.1.1) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.2, one_mul,
        Quaternion.coe_one]
    have h4 : V.toFibre x 1 = 1 := (mul_eq_left₀ (by simp)).1
      ((V.isBundleMap.map_mul x 1 1).symm.trans (by rw [one_mul]))
    rw [← sub_eq_zero.1 (congrFun h2 x.1.1), hug, ← V.isBundleMap.map_mul, ← h4] at h3
    exact mul_self_eq_one_iff.1 ((V.toFibre x).injective h3)
  -- the real part is continuous
  by_contra! h4
  obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro (Function.ne_iff.1 h4.1) (Function.ne_iff.1 h4.2)
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge
    (Quaternion.continuous_re.comp hg.1.continuous) (c := 0)
    ⟨x, by simp [(h3 x).resolve_left hx]⟩ ⟨y, by simp [(h3 y).resolve_right hy]⟩
  rcases h3 z with h5 | h5 <;> simp [h5] at hz

/-- **Full parts are wide.** -/
theorem isWide [T2Space X] [CompactSpace X] [PreconnectedSpace X] (hU : IsFull U) : V.IsWide := by
  have hc : PreconnectedSpace U :=
    ⟨by simpa using hU.isPreconnected isOpen_univ isPreconnected_univ⟩
  refine ⟨hc, fun ha hb hg h => ?_, V.isIrreducible hU, fun ha hb h0 hξ =>
    V.eq_zero_of_covDeriv hU ha hb h0 hξ⟩
  obtain ⟨u, hu, -, h1⟩ := V.exists_mem_gaugeGroup hU ha hb hg h
  exact ⟨u, hu, h1⟩

end FurtherProofs.Orbifold.QuaternionBundle.Trivialization
