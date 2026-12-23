import Canon.Lemmas.Links2.Proofs.Topology.CircleClasses
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Topology.DiscCone
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageChain

/-!
# Chains of stages

The proof that hierarchies end cuts a compact region of a 3-manifold along surfaces again and again.
What it keeps is a chain of stages: compact regions, each in the interior of the one before, with
edges that are injective on loops, and on each stage a map to the circle. The conditions on discs
and lifts are those of the published notions: the edges are π₁-injective, and the homotopy classes
of the maps in the Bruschlinsky groups vanish, or do not.

## Main definitions

* `Published2.Links.Hierarchy.classOn`: the homotopy class of a map to the circle on a subset.

## Main results

* `Published2.Links.Hierarchy.isStageChain_iff`: chains of stages in terms of π₁-injective surfaces
  and Bruschlinsky groups.
* `Published2.Links.Hierarchy.isPi1Injective_iff`: π₁-injectivity in terms of singular discs.
* `Published2.Links.Hierarchy.forall_pullback_eq_zero_iff`: lifts along the rims of singular discs
  in terms of classes.
-/

open Set Metric Topology Function Published2.Bruschlinsky Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Hierarchy

/-- A map on a subset, extended to the whole space, is continuous on the subset. -/
theorem continuousOn_extend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {f : A → Y} (hf : Continuous f) (j : X → Y) : ContinuousOn (extend Subtype.val f j) A :=
  continuousOn_iff_continuous_domRestrict.2
    (hf.congr fun x => (Subtype.val_injective.extend_apply f j x).symm)

/-- On the subset the extended map is the given one. -/
theorem extend_apply {X Y : Type*} {A : Set X} (f : A → Y) (j : X → Y) {x : X} (hx : x ∈ A) :
    extend Subtype.val f j x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f j ⟨x, hx⟩

/-- Loops of `E` that bound singular discs in `O` bound singular discs in `E` if and only if `E` is
π₁-injective in `O`. -/
theorem isPi1Injective_iff {X : Type*} [TopologicalSpace X] {O E : Set X} (hE : E ⊆ O) :
    Manifold3.IsPi1Injective (Subtype.val ⁻¹' E : Set O) ↔ ∀ f : ℂ → X,
      ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) O → MapsTo f (sphere 0 1) E →
        ∃ f' : ℂ → X, ContinuousOn f' (closedBall 0 1) ∧ MapsTo f' (closedBall 0 1) E ∧
          (sphere 0 1).EqOn f' f := by
  constructor
  · intro hinj f hf hfO hfE
    obtain ⟨g, hg, hgE, hgf⟩ := hinj.exists_extension (fun z => ⟨f z, hfO z.2⟩)
      ((hf.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _)
      fun z hz => hfE (mem_sphere_zero_iff_norm.2 hz)
    refine ⟨extend Subtype.val (fun z => (g z).1) f, continuousOn_extend (by fun_prop) f,
      fun z hz => ?_, fun z hz => ?_⟩
    · rw [extend_apply _ _ hz]
      exact hgE ⟨_, rfl⟩
    · rw [extend_apply _ _ (sphere_subset_closedBall hz)]
      exact congrArg Subtype.val (hgf _ (mem_sphere_zero_iff_norm.1 hz))
  · intro h
    refine Manifold3.isPi1Injective_of_forall_exists_extension fun d hd hb => ?_
    let f : ℂ → X := extend Subtype.val (fun z => (d z).1)
      fun _ => (d ⟨0, mem_closedBall_self zero_le_one⟩).1
    have hf : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), f z = d ⟨z, hz⟩ := fun z hz =>
      extend_apply _ _ hz
    obtain ⟨f', hf', hfE, hff'⟩ := h f (continuousOn_extend (by fun_prop) _)
      (fun z hz => by rw [hf z hz]; exact (d _).2)
      fun z hz => by
        rw [hf z (sphere_subset_closedBall hz)]
        exact hb _ (mem_sphere_zero_iff_norm.1 hz)
    refine ⟨fun z => ⟨f' z, hE (hfE z.2)⟩,
      (hf'.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact hfE z.2
    · exact Subtype.ext ((hff' (mem_sphere_zero_iff_norm.2 hz)).trans (hf z z.2))

variable {N : Type} [TopologicalSpace N] {g : N → Circle} {A O : Set N}

/-- The homotopy class of a map to the circle on a subset. -/
def classOn (hg : ContinuousOn g A) : BruschlinskyGroup A :=
  homotopyClass ⟨A.domRestrict g, hg.domRestrict⟩

/-- The homotopy class of a map to the circle is trivial if and only if the map has a real lift. -/
theorem homotopyClass_eq_zero_iff (u : C(N, Circle)) :
    homotopyClass u = 0 ↔ ∃ θ : C(N, ℝ), ∀ x, Circle.exp (θ x) = u x :=
  (eq_comm.trans (homotopyCon N).eq).trans (Topology.homotopic_one_iff u)

/-- The class on a subset is trivial if and only if the map has a real lift there. -/
theorem classOn_eq_zero_iff (hg : ContinuousOn g A) :
    classOn hg = 0 ↔ ∃ θ : N → ℝ, ContinuousOn θ A ∧ ∀ x, x ∈ A → Circle.exp (θ x) = g x := by
  refine (homotopyClass_eq_zero_iff _).trans ⟨fun ⟨θ, hθ⟩ => ?_, fun ⟨θ, hθ, hθg⟩ => ?_⟩
  · refine ⟨extend Subtype.val θ 0, continuousOn_extend θ.continuous 0, fun x hx => ?_⟩
    rw [extend_apply _ _ hx]
    exact hθ ⟨x, hx⟩
  · exact ⟨⟨A.domRestrict θ, hθ.domRestrict⟩, fun x => hθg x x.2⟩

/-- The map has a real lift along the rims of singular discs in `O` if and only if its class is
trivial on all loops that are null-homotopic in `O`. -/
theorem forall_pullback_eq_zero_iff (hA : A ⊆ O) (hg : ContinuousOn g A) :
    (∀ γ : C(Circle, A), ((ContinuousMap.inclusion hA).comp γ).Nullhomotopic →
      pullback γ (classOn hg) = 0) ↔ ∀ f : ℂ → N,
        ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) O → MapsTo f (sphere 0 1) A →
          ∃ θ : ℂ → ℝ, ContinuousOn θ (sphere 0 1) ∧
            ∀ z ∈ sphere (0 : ℂ) 1, Circle.exp (θ z) = g (f z) := by
  constructor
  · intro h f hf hfO hfA
    have hs : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
      mem_sphere_zero_iff_norm.2 z.norm_coe
    let γ : C(Circle, A) := ⟨fun z => ⟨f z, hfA (hs z)⟩,
      (hf.comp_continuous continuous_subtype_val fun z =>
        sphere_subset_closedBall (hs z)).subtype_mk _⟩
    obtain ⟨θ, hθ⟩ := (homotopyClass_eq_zero_iff _).1 (h γ
      ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨⟨fun z => ⟨f z, hfO z.2⟩,
        (hf.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _⟩, fun _ => rfl⟩))
    let σ : sphere (0 : ℂ) 1 → Circle := fun z => ⟨z, z.2⟩
    refine ⟨extend Subtype.val (θ ∘ σ) 0, continuousOn_extend
      (θ.continuous.comp (continuous_subtype_val.subtype_mk _)) 0, fun z hz => ?_⟩
    rw [extend_apply _ _ hz]
    exact hθ (σ ⟨z, hz⟩)
  · intro h γ hγ
    obtain ⟨G, hG⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall _).1 hγ
    let f : ℂ → N := extend Subtype.val (fun z => (G z).1)
      fun _ => (G ⟨0, mem_closedBall_self zero_le_one⟩).1
    have hf : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), f z = G ⟨z, hz⟩ := fun z hz =>
      extend_apply _ _ hz
    have hs : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z =>
      mem_sphere_zero_iff_norm.2 z.norm_coe
    have hγf : ∀ z : Circle, f z = γ z := fun z =>
      (hf z (sphere_subset_closedBall (hs z))).trans (congrArg Subtype.val (hG z))
    obtain ⟨θ, hθ, hθg⟩ := h f (continuousOn_extend (by fun_prop) _)
      (fun z hz => by rw [hf z hz]; exact (G _).2)
      fun z hz => by
        have := hγf ⟨z, hz⟩
        exact this ▸ (γ ⟨z, hz⟩).2
    exact (homotopyClass_eq_zero_iff _).2 ⟨⟨fun z : Circle => θ z,
      hθ.comp_continuous continuous_subtype_val hs⟩, fun z =>
        (hθg z (hs z)).trans (congrArg g (hγf z))⟩

/-- **The functions `h 0, …, h n` are the stages of a chain with the maps `g j` to the circle if and
only if** they are connected compact sides in `O`, each in the interior of the one before, whose
edges are π₁-injective in `O` and have no sphere among their components, and the homotopy class of
`g j` on the stage `j` is trivial on all loops that are null-homotopic in `O` and on the next stage,
but not on the edge of the stage `j`. -/
theorem isStageChain_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : ℕ → N → ℝ}
    {g : ℕ → N → Circle} {n : ℕ} : IsStageChain O h g n ↔ ∃ hO : ∀ j ≤ n, {x | 0 ≤ h j x} ⊆ O,
      (∀ j ≤ n, IsCompactSide (h j) ∧ IsConnected {x | 0 ≤ h j x} ∧
        Manifold3.IsPi1Injective (Subtype.val ⁻¹' {x | h j x = 0} : Set O) ∧
        ∀ x, h j x = 0 → IsEmpty (connectedComponentIn {y | h j y = 0} x ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∀ j, ∀ hj : j < n, ∃ (hn : {x | 0 ≤ h (j + 1) x} ⊆ {x | 0 < h j x})
        (hg : ContinuousOn (g j) {x | 0 ≤ h j x}),
        (∀ γ : C(Circle, {x | 0 ≤ h j x}),
          ((ContinuousMap.inclusion (hO j hj.le)).comp γ).Nullhomotopic →
            pullback γ (classOn hg) = 0) ∧
        classOn (hg.mono (hn.trans fun x (hx : 0 < h j x) => hx.le)) = 0 ∧
        classOn (hg.mono fun _ (hx : h j _ = 0) => hx.ge) ≠ 0 := by
  constructor
  · intro hc
    refine ⟨fun j => hc.subset, fun j hj => ⟨hc.isCompactSide j hj, hc.isConnected j hj,
      (isPi1Injective_iff fun x (hx : h j x = 0) => hc.subset hj hx.ge).2
        (hc.exists_disc_in_edge j hj), hc.not_sphere j hj⟩, fun j hj => ⟨hc.nested j hj,
      hc.continuousOn j hj, (forall_pullback_eq_zero_iff _ _).2 (hc.exists_lift_rim j hj),
      (classOn_eq_zero_iff _).2 (hc.exists_lift_succ j hj), fun h0 =>
        hc.not_exists_lift_edge j hj ((classOn_eq_zero_iff _).1 h0)⟩⟩
  · rintro ⟨hO, hs, hg⟩
    exact {
      isCompactSide := fun j hj => (hs j hj).1
      isConnected := fun j hj => (hs j hj).2.1
      zero_subset := hO 0 n.zero_le
      nested := fun j hj => (hg j hj).1
      exists_disc_in_edge := fun j hj =>
        (isPi1Injective_iff fun x (hx : h j x = 0) => hO j hj hx.ge).1 (hs j hj).2.2.1
      not_sphere := fun j hj => (hs j hj).2.2.2
      continuousOn := fun j hj => (hg j hj).2.1
      exists_lift_rim := fun j hj =>
        (forall_pullback_eq_zero_iff (hO j hj.le) _).1 (hg j hj).2.2.1
      exists_lift_succ := fun j hj => (classOn_eq_zero_iff _).1 (hg j hj).2.2.2.1
      not_exists_lift_edge := fun j hj h0 =>
        (hg j hj).2.2.2.2 ((classOn_eq_zero_iff _).2 h0) }

end Published2.Links.Hierarchy

end
