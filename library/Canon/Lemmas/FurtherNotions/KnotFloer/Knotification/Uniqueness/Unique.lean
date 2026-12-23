/-
The knot of a link is unique.
-/
import Canon.Lemmas.Knot.RunsAlongReparametrization
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.Diamond
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Uniqueness.SamePair
import Canon.Lemmas.Skein.RogerYang.Independence.AmbientIsotopy

/-!
# The knot of a link is unique

The one-handles of the knot `κ(L)` are attached at any pairs of points, in any order.  The result
does not depend on them.

## Main results

* `FurtherNotions.KnotFloer.joinsComponents_unique`: two ways to join the same two components.
* `FurtherNotions.KnotFloer.isKnotification_unique`: all ways to join all components.
* `FurtherNotions.KnotFloer.isKnotification_unique_of_equivalent`: the same for isotopic links.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

universe u

/-- Each component is carried to one component. -/
private theorem CarriesPair.exists_forall_mem_range {M N : Type*} [TopologicalSpace M]
    [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace V3 N]
    [IsManifold (𝓡 3) ∞ N] {l l' : ℕ} {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M l}
    {o' : Manifold.Orientation (𝓡 3) N} {L' : Knot.Link (𝓡 3) N l'} {Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N}
    (h : CarriesPair o L o' L' Ψ) (c : Fin l) : ∃ a, ∀ x ∈ range (L c), Ψ x ∈ range (L' a) := by
  have := L'.t2Space
  have hL : ∀ x ∈ range (L c), ∃ a, Ψ x ∈ range (L' a) := fun x hx =>
    mem_iUnion.1 ((h.mem_carrier_iff x).2 (mem_iUnion.2 ⟨c, hx⟩))
  obtain ⟨a, ha⟩ := hL _ ⟨0, rfl⟩
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨a', ha'⟩ := hL x hx
  obtain rfl : a = a' := eq_of_isPreconnected (f := id)
    ((L.isConnected_range c).isPreconnected.image Ψ Ψ.continuous.continuousOn)
    (fun a => (L'.isCompact_range a).isClosed)
    (image_subset_iff.2 fun x hx => mem_iUnion.2 (hL x hx))
    (fun _ _ _ _ h₁ h₂ => L'.eq_of_mem_range h₁ h₂) ⟨_, mem_image_of_mem _ ⟨0, rfl⟩, ha⟩
    ⟨_, mem_image_of_mem _ hx, ha'⟩
  exact ha'

/-- The components of the feet of a handle. -/
private theorem exists_components {M N : Type*} [TopologicalSpace M] [ChartedSpace V3 M]
    [TopologicalSpace N] [ChartedSpace V3 N] {i : N → M} {G : Unit → ℝ × S2 → N}
    {b : Unit → Bool → V3 → M} {l l' : ℕ} {L : Knot.Link (𝓡 3) M l} {L' : Knot.Link (𝓡 3) N l'}
    (h : IsLinkNecks i G b L L')
    (hne : ∀ a, b () true 0 ∈ range (L a) → b () false 0 ∉ range (L a)) :
    ∃ c : Bool → Fin l, Injective c ∧ ∀ k, b () k 0 ∈ range (L (c k)) := by
  choose c hc using fun k =>
    mem_iUnion.1 ((h.ball_mem_link () k 0 (mem_ball_self one_pos)).2 ⟨rfl, rfl⟩)
  exact ⟨c, Bool.injective_iff.2 fun e => hne _ (e ▸ hc true) (hc false), hc⟩

/-- A knot has no two components to join. -/
private theorem not_joinsComponents_one {M N : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace V3 N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M (0 + 1)}
    {o' : Manifold.Orientation (𝓡 3) N} {L' : Knot.Link (𝓡 3) N 0} :
    ¬ JoinsComponents o L o' L' := by
  intro h
  obtain ⟨i, G, b, h, hne⟩ := joinsComponents_iff_exists_isOrientedNecks.1 h
  obtain ⟨c, hc, -⟩ := exists_components h.toIsLinkNecks hne
  exact Bool.false_ne_true (hc (Subsingleton.elim (α := Fin 1) _ _))

/-- **The knot `κ(L)` is unique**: for links that correspond under an oriented diffeomorphism, the
knots correspond under another one. -/
theorem IsKnotification.exists_carriesPair {n : ℕ} {M M' N N' : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M'] [T2Space M']
    [ChartedSpace V3 M'] [IsManifold (𝓡 3) ∞ M'] [TopologicalSpace N] [T2Space N]
    [ChartedSpace V3 N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [T2Space N']
    [ChartedSpace V3 N'] [IsManifold (𝓡 3) ∞ N'] {o : Manifold.Orientation (𝓡 3) M}
    {L : Knot.Link (𝓡 3) M (n + 1)} {o' : Manifold.Orientation (𝓡 3) M'}
    {L' : Knot.Link (𝓡 3) M' (n + 1)} {Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'} (hΨ : CarriesPair o L o' L' Ψ)
    {p : Manifold.Orientation (𝓡 3) N} {K : Knot.Link (𝓡 3) N 1} (h : IsKnotification p K o L)
    {p' : Manifold.Orientation (𝓡 3) N'} {K' : Knot.Link (𝓡 3) N' 1}
    (h' : IsKnotification p' K' o' L') : ∃ φ, CarriesPair p K p' K' φ := by
  induction n generalizing M M' N N' with
  | zero =>
    cases h with
    | join h => exact absurd h not_joinsComponents_one
    | knot =>
      cases h' with
      | join h => exact absurd h not_joinsComponents_one
      | knot => exact ⟨Ψ, hΨ⟩
  | succ n ih =>
    cases h with
    | @join _ _ _ _ _ _ _ _ N₁ _ _ _ _ o₁ L₁ h₁ hK₁ =>
    cases h' with
    | @join _ _ _ _ _ _ _ _ N₂ _ _ _ _ o₂ L₂ h₂ hK₂ =>
    obtain ⟨i₁, G₁, b₁, h₁, hne₁⟩ := joinsComponents_iff_exists_isOrientedNecks.1 h₁
    obtain ⟨i₂, G₂, b₂, h₂, hne₂⟩ := joinsComponents_iff_exists_isOrientedNecks.1 h₂
    obtain ⟨c₁, hi₁, hc₁⟩ := exists_components h₁.toIsLinkNecks hne₁
    replace h₂ := h₂.map hΨ.symm
    obtain ⟨c₂, hi₂, hc₂⟩ := exists_components h₂.toIsLinkNecks fun a ha ha' => by
      obtain ⟨a', h'⟩ := hΨ.exists_forall_mem_range a
      have h₃ := h' _ ha
      have h₄ := h' _ ha'
      simp only [comp_apply, Ψ.apply_symm_apply] at h₃ h₄
      exact hne₂ a' h₃ h₄
    have : Nonempty N₂ := ⟨L₂ 0 0⟩
    by_cases hcc : range c₂ ⊆ range c₁
    · obtain ⟨φ, hφ⟩ := h₁.exists_carriesPair_of_range_subset h₂ hi₂ hc₁ hc₂ hcc
      exact ih hφ hK₁ hK₂
    · obtain ⟨_, ⟨k₂, rfl⟩, hk₂⟩ := not_subset.1 hcc
      obtain ⟨_, ⟨k₁, rfl⟩, hk₁⟩ := not_subset.1 fun h : range c₁ ⊆ range c₂ =>
        hcc (eq_of_subset_of_ncard_le h (by
          rw [← image_univ, ← image_univ, ncard_image_of_injective _ hi₁,
            ncard_image_of_injective _ hi₂])).ge
      cases n with
      | zero =>
        exact absurd (((Fintype.bijective_iff_injective_and_card c₁).2 ⟨hi₁, by simp⟩).2 _) hk₂
      | succ n =>
        obtain ⟨N₃, _, _, _, _, o₃, L₃, i₃, G₃, b₃, N₄, _, _, _, _, o₄, L₄, h₃, hb₃, hL₁, hL₃⟩ :=
          h₁.exists_joinsComponents hc₁ hi₁ hi₂ hk₁ hk₂
        obtain ⟨N₅, _, _, _, _, o₅, K₅, hK₅⟩ := exists_knotification o₄ L₄
        obtain ⟨ψ, hψ⟩ := h₃.exists_carriesPair_of_range_subset h₂ hi₂ hb₃ hc₂ subset_rfl
        obtain ⟨φ, hφ⟩ := ih (.refl o₁ L₁) hK₁ (.join hL₁ hK₅)
        obtain ⟨φ', hφ'⟩ := ih hψ (.join hL₃ hK₅) hK₂
        exact ⟨_, hφ.trans hφ'⟩

/-- Isotopic links of a closed three-manifold correspond under a diffeomorphism. -/
theorem exists_carriesPair_of_equivalent {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {l : ℕ} {L L' : Knot.Link (𝓡 3) Y l} (h : L.Equivalent L') :
    ∃ Ψ, CarriesPair o L o L' Ψ := by
  obtain ⟨σ, F, hF, hF0, rfl⟩ := h
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨF⟩ :=
    Skein.RogerYang.ArcDetermined.exists_diffeomorph_family_of_links F hF isOpen_univ
      fun _ _ _ _ => mem_univ _
  have key : ∀ c t, Ψ 1 (L c t) = F 1 (σ.symm c) t := fun c t => by
    rw [← hΨF, hF0]
    exact congrArg (fun c => Ψ 1 (L c t)) (σ.apply_symm_apply c).symm
  refine ⟨Ψ 1, o.preserves_of_diffeomorph_family Ψ hΨ (Diffeomorph.ext hΨ0) 1, fun x =>
    ⟨fun hx => ?_, fun hx => ?_⟩, fun c s => ⟨σ.symm c, id, by simp, .of_forall (key c)⟩⟩
  · obtain ⟨c, t, ht⟩ := mem_iUnion.1 hx
    have h1 := (Ψ 1).injective ((hΨF c t).trans ht)
    exact h1 ▸ hF0 ▸ mem_iUnion.2 ⟨σ c, t, rfl⟩
  · obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨σ.symm c, t, (key c t).symm⟩

variable {Y Y₁ Y₂ : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y₁]
  [T2Space Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  [TopologicalSpace Y₂] [T2Space Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂]
  [IsManifold (𝓡 3) ∞ Y₂] {o : Manifold.Orientation (𝓡 3) Y} {o₁ : Manifold.Orientation (𝓡 3) Y₁}
  {o₂ : Manifold.Orientation (𝓡 3) Y₂} {l : ℕ}

/-- **A link with two components joined is unique**: two ways to join the same two components lead
to the same oriented link, up to an oriented diffeomorphism. -/
theorem joinsComponents_unique {L : Knot.Link (𝓡 3) Y (l + 1)}
    {L₁ : Knot.Link (𝓡 3) Y₁ l} {L₂ : Knot.Link (𝓡 3) Y₂ l}
    {S₁ S₂ : Manifold.FramedSphere.Embedding o 0 3} {i₁ : Y₁ → Y} {i₂ : Y₂ → Y} {B₁ : Set Y₁}
    {B₂ : Set Y₂} (h₁ : JoinsComponents.Through S₁ i₁ B₁ L o₁ L₁)
    (h₂ : JoinsComponents.Through S₂ i₂ B₂ L o₂ L₂)
    (hS : ∀ a, Disjoint S₁.core (range (L a)) → Disjoint S₂.core (range (L a))) :
    ∃ φ : Y₁ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y₂, o₁.Preserves o₂ φ ∧
      L₂.IsReparametrization (L₁.mapDiffeo φ) := by
  obtain ⟨G₁, b₁, h₁, hne₁, hS₁⟩ := h₁.exists_isOrientedNecks
  obtain ⟨G₂, b₂, h₂, hne₂, hS₂⟩ := h₂.exists_isOrientedNecks
  obtain ⟨c₁, -, hc₁⟩ := exists_components h₁.toIsLinkNecks hne₁
  obtain ⟨c₂, hi₂, hc₂⟩ := exists_components h₂.toIsLinkNecks hne₂
  have hcc : range c₂ ⊆ range c₁ := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨_, hx, hx'⟩ := not_disjoint_iff.1 fun h => disjoint_left.1 (hS _ h)
      (hS₂ ▸ mem_range_self k) (hc₂ k)
    obtain ⟨j, rfl⟩ := hS₁ ▸ hx
    exact ⟨j, L.eq_of_mem_range (hc₁ j) hx'⟩
  obtain _ | l := l
  · exact (Bool.false_ne_true (hi₂ (Subsingleton.elim (α := Fin 1) _ _))).elim
  have : Nonempty Y₂ := ⟨L₂ 0 0⟩
  obtain ⟨φ, hφ⟩ := h₁.exists_carriesPair_of_range_subset h₂ hi₂ hc₁ hc₂ hcc
  exact ⟨φ, hφ.preserves, Knot.Link.isReparametrization_of_runsAlong hφ.runsAlong⟩

/-- **The knot `κ(L)` is unique** up to an oriented diffeomorphism. -/
theorem isKnotification_unique {L : Knot.Link (𝓡 3) Y l} {K₁ : Knot.Link (𝓡 3) Y₁ 1}
    {K₂ : Knot.Link (𝓡 3) Y₂ 1} (h₁ : IsKnotification o₁ K₁ o L) (h₂ : IsKnotification o₂ K₂ o L) :
    ∃ φ : Y₁ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y₂, o₁.Preserves o₂ φ ∧
      K₂.IsReparametrization (K₁.mapDiffeo φ) := by
  obtain _ | l := l
  · cases h₁
  · obtain ⟨φ, hφ⟩ := h₁.exists_carriesPair (.refl o L) h₂
    exact ⟨φ, hφ.preserves, Knot.Link.isReparametrization_of_runsAlong hφ.runsAlong⟩

/-- **Isotopic links in a closed three-manifold have the same knot `κ(L)`**, up to an oriented
diffeomorphism. -/
theorem isKnotification_unique_of_equivalent [CompactSpace Y] {L L' : Knot.Link (𝓡 3) Y l}
    (h : L.Equivalent L') {K₁ : Knot.Link (𝓡 3) Y₁ 1} {K₂ : Knot.Link (𝓡 3) Y₂ 1}
    (h₁ : IsKnotification o₁ K₁ o L) (h₂ : IsKnotification o₂ K₂ o L') :
    ∃ φ : Y₁ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y₂, o₁.Preserves o₂ φ ∧
      K₂.IsReparametrization (K₁.mapDiffeo φ) := by
  obtain _ | l := l
  · cases h₁
  · obtain ⟨Ψ, hΨ⟩ := exists_carriesPair_of_equivalent o h
    obtain ⟨φ, hφ⟩ := h₁.exists_carriesPair hΨ h₂
    exact ⟨φ, hφ.preserves, Knot.Link.isReparametrization_of_runsAlong hφ.runsAlong⟩

end FurtherNotions.KnotFloer
