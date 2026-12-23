/-
Gauge transformations over a trivial part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.ThinComplement

/-!
# Gauge transformations over a trivial part of an orbifold

Gauge transformations over a trivial part, between connections over the orbifold, are restrictions
of gauge transformations over the orbifold.  So connections without parallel sections are
irreducible over the part, and coclosed one-forms which are exact over the part vanish.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_mem_gaugeGroup`: gauge transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.isIrreducible`: irreducible connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.eq_zero_of_covDeriv`: coclosed forms.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsPart

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U} {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (U) in
/-- The inclusion of the part. -/
private def incl (x : U) : X := x.1.1

private theorem isOpenEmbedding_incl : Topology.IsOpenEmbedding (incl U) :=
  isOpenEmbedding_val.comp U.2.isOpenEmbedding_subtypeVal

/-- The complement of the part is thin. -/
private theorem isThin_range (h : F.IsPart e A₀) :
    InstantonKnot.IsThin T.cover (proj ⁻¹' range (incl U))ᶜ := by
  refine (congrArg (InstantonKnot.IsThin T.cover) (Set.ext fun y => ?_)).mp h.isThin
  refine ⟨fun hy ⟨x, hx⟩ => ?_, fun hy hr hU => hy ⟨⟨below y hr, hU⟩, rfl⟩⟩
  have hr : y ∈ regular := lift_mem_regular_iff.1 (hx ▸ x.1.2)
  refine hy hr ((congrArg (· ∈ U) (Subtype.ext hx : x.1 = below y hr)).mp x.2)

/-- Smooth functions over the part as sections over the orbifold. -/
private theorem exists_extension (h : F.IsPart e A₀) {g : U → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ∃ v : X → ℍ[ℝ], (∀ x : U, v x.1.1 = g x) ∧ ∀ x : U, F.IsSmoothAt v x.1.1 := by
  have hv (x : U) : extend (incl U) g 0 x.1.1 = g x :=
    isOpenEmbedding_incl.injective.extend_apply g 0 x
  exact ⟨_, hv, fun x => h.isSmoothAt_iff.2
    ((congrArg (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ · x) (funext hv)).mpr (hg x))⟩

/-- The part is connected. -/
theorem preconnectedSpace [PreconnectedSpace X] (h : F.IsPart e A₀) : PreconnectedSpace U := by
  refine ⟨isOpenEmbedding_incl.isInducing.isPreconnected_image.1 ?_⟩
  rw [image_univ]
  exact isPreconnected_of_isThin h.isThin_range

/-- **Gauge transformations over the part** between connections over the orbifold are restrictions
of gauge transformations over the orbifold. -/
theorem exists_mem_gaugeGroup (h : F.IsPart e A₀) (ha : F.IsConnection a) (hb : F.IsConnection b)
    {g : U → ℍ[ℝ]} (hg : g ∈ InstantonFloer.Closed.gaugeGroup U)
    (h1 : InstantonFloer.Closed.gaugeTransform e g (A₀ + onPart U a) = A₀ + onPart U b) :
    ∃ u ∈ F.gaugeGroup, (∀ x : U, u x.1.1 = g x) ∧ F.gaugeTransform u a = b := by
  obtain ⟨v, hv, h2⟩ := h.exists_extension hg.1
  have h3 (i : Fin 3) (x : U) : F.deriv i v x.1.1 = v x.1.1 * b x.1.1 i - a x.1.1 i * v x.1.1 := by
    have h4 : (g x)⁻¹ * (A₀ i x + a x.1.1 i) * g x + (g x)⁻¹ * e.deriv i g x =
      A₀ i x + b x.1.1 i := congrFun (congrFun h1 i) x
    have h5 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 x])
    have h6 := congrArg (g x * ·) h4
    simp only [mul_add, add_mul, ← mul_assoc, mul_inv_cancel₀ h5, one_mul] at h6
    have h7 : F.deriv i v x.1.1 = e.deriv i g x + (A₀ i x * g x - g x * A₀ i x) := by
      rw [h.deriv_apply (h2 x), funext hv]
      rfl
    rw [h7, hv]
    refine sub_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 h6))
    abel
  obtain ⟨u, hu, huv, hub⟩ := exists_mem_gaugeGroup_of_isThin h.isThin_range ha hb
    (forall_mem_range.2 h2) (forall_mem_range.2 fun x => (congrArg norm (hv x)).trans (hg.2 x))
    fun i => forall_mem_range.2 (h3 i)
  exact ⟨u, hu, fun x => (huv (mem_range_self x)).trans (hv x), hub⟩

/-- **Irreducible connections** are irreducible over the part. -/
theorem isIrreducible [PreconnectedSpace X] (h : F.IsPart e A₀) (ha : F.IsConnection a)
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0) :
    InstantonFloer.Closed.IsIrreducible e (A₀ + onPart U a) := by
  intro g hg h1
  have := h.preconnectedSpace
  obtain ⟨u, hu, hug, hua⟩ := h.exists_mem_gaugeGroup ha ha hg h1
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
    have h3 : g x * star (g x) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg.2, one_mul,
        Quaternion.coe_one]
    rw [← hug, ← sub_eq_zero.1 (congrFun h2 x.1.1), hug] at h3
    exact mul_self_eq_one_iff.1 h3
  -- the real part is continuous
  by_contra! h4
  obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro (Function.ne_iff.1 h4.1) (Function.ne_iff.1 h4.2)
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge
    (Quaternion.continuous_re.comp hg.1.continuous) (c := 0)
    ⟨x, by simp [(h3 x).resolve_left hx]⟩ ⟨y, by simp [(h3 y).resolve_right hy]⟩
  rcases h3 z with h5 | h5 <;> simp [h5] at hz

/-- **Coclosed forms which are exact over the part** vanish. -/
theorem eq_zero_of_covDeriv [T2Space X] [CompactSpace X] (h : F.IsPart e A₀)
    (ha : F.IsConnection a) (hb : F.IsConnection b) (h0 : F.covDivergence a b = 0) {ξ : U → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (h1 : InstantonFloer.Closed.covDeriv e (A₀ + onPart U a) ξ = onPart U b) : b = 0 := by
  obtain ⟨f, hf, h2⟩ := h.exists_extension hξ
  refine eq_zero_of_isThin h.isThin_range ha.1 hb.1 h0 (forall_mem_range.2 h2)
    (forall_mem_range.2 fun x => PiLp.ext fun i => ?_)
  exact (h.covForm_apply (h2 x) i).trans (funext hf ▸ congrFun (congrFun h1 i) x)

end FurtherProofs.Orbifold.QuaternionBundle.IsPart
