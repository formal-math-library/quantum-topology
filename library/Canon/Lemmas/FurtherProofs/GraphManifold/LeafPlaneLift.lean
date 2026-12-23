/-
Lifts to the universal covers of leaves of maps that jump a little.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.Covering.Peripheral
import Canon.Lemmas.Port.Topology.DeckGroup
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlane

/-!
# Lifts of maps that jump a little

A map of a simply connected space to the base of a covering lifts if it is continuous.  Here it may
jump: it is enough that its values nearby are joined by short paths, where paths that begin at one
point of the covering space and end over one point of the base end at one point if they are short.

## Main results

* `exists_lift_of_isNear`: the lift to a simply connected covering space.
* `IsLeafPlane.exists_lift_of_isLeafNear`: the lift to the universal cover of a leaf.
-/

open Set Filter Topology Topology.Pseudogroup

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

section Covering

variable {E X Y : Type*} [TopologicalSpace E] [PseudoMetricSpace Y] {P : E → X} {π : X → Y}
  {r ε : ℝ} {x y : X} {c c' : E}

/-- Deck transformations keep short paths. -/
theorem IsNear.smul (h : IsNear (π ∘ P) r c c') (g : Port.deckTransformations P) :
    IsNear (π ∘ P) r (g • c) (g • c') := by
  obtain ⟨δ, hδ⟩ := h
  have hg : ∀ e, π (P (g • e)) = π (P e) := fun e => congrArg π (g.2 e)
  exact ⟨δ.map g.1.continuous, fun s t => by simpa [hg] using hδ s t⟩

variable [TopologicalSpace X]

/-- Short paths lift to short paths. -/
theorem IsNear.exists_lift (h : IsNear π r x y) (hP : IsCoveringMap P) (hc : P c = x) :
    ∃ d, P d = y ∧ IsNear (π ∘ P) r c d := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨d, Γ, hd, hΓ⟩ := hP.exists_path_lift δ hc
  exact ⟨d, hd, Γ, fun s t => by simpa only [Function.comp_apply, hΓ] using hδ s t⟩

/-- **Lifts of maps that jump a little.**  A map of a simply connected space, not necessarily
continuous, whose values nearby are joined by short paths lifts to a simply connected covering space
if a path which is three times as long and ends over its beginning is closed. -/
theorem exists_lift_of_isNear [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hP : IsCoveringMap P) {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] {φ : B → X} (hφ : ∀ a, ∀ᶠ b in 𝓝 a, IsNear π ε (φ a) (φ b))
    (hε : ∀ t a b, P a = φ t → P b = φ t → IsNear (π ∘ P) (3 * ε) a b → a = b) {a₀ : B} {c₀ : E}
    (h₀ : P c₀ = φ a₀) :
    ∃ ψ : B → E, ψ a₀ = c₀ ∧ (∀ b, P (ψ b) = φ b) ∧
      ∀ a, ∀ᶠ b in 𝓝 a, IsNear (π ∘ P) ε (ψ a) (ψ b) := by
  have hpos : 0 < ε := (hφ a₀).self_of_nhds.pos
  -- all values lie under the covering
  have hrange : ∀ b, ∃ c, P c = φ b := by
    have hcl : IsClopen {b | ∃ c, P c = φ b} := by
      refine ⟨⟨isOpen_iff_mem_nhds.2 fun b hb => ?_⟩, isOpen_iff_mem_nhds.2 fun b hb => ?_⟩
      · filter_upwards [hφ b] with a ha ⟨c, hc⟩
        obtain ⟨d, hd, -⟩ := ha.symm.exists_lift hP hc
        exact hb ⟨d, hd⟩
      · obtain ⟨c, hc⟩ := hb
        filter_upwards [hφ b] with a ha
        obtain ⟨d, hd, -⟩ := ha.exists_lift hP hc
        exact ⟨d, hd⟩
    exact eq_univ_iff_forall.1 (hcl.eq_univ ⟨a₀, c₀, h₀⟩)
  choose c hc using hrange
  -- the lift near `i` that begins at `c i`
  have hf : ∀ i b, ∃ d, IsNear π ε (φ i) (φ b) → P d = φ b ∧ IsNear (π ∘ P) ε (c i) d := by
    intro i b
    by_cases h : IsNear π ε (φ i) (φ b)
    · obtain ⟨d, hd⟩ := h.exists_lift hP (hc i)
      exact ⟨d, fun _ => hd⟩
    · exact ⟨c i, fun h' => (h h').elim⟩
  choose f hf using hf
  let U : B → Set B := fun i => interior {b | IsNear π ε (φ i) (φ b)}
  have hU : ∀ {i b}, b ∈ U i → IsNear π ε (φ i) (φ b) := fun {i b} (h : b ∈ interior _) =>
    interior_subset (s := {b | IsNear π ε (φ i) (φ b)}) h
  have hmem : ∀ i, i ∈ U i := fun i => mem_interior_iff_mem_nhds.2 (hφ i)
  have hnear : ∀ {i x}, x ∈ U i → ∀ᶠ b in 𝓝 x, IsNear (π ∘ P) ε (f i x) (f i b) := by
    intro i x hx
    filter_upwards [hφ x, isOpen_interior.mem_nhds hx] with b hb hbU
    have h1 := hf i x (hU hx)
    have h2 := hf i b (hU hbU)
    obtain ⟨d, hd, hxd⟩ := hb.exists_lift hP h1.1
    have h3 := hε b d (f i b) hd h2.1 (((hxd.symm.trans h1.2.symm).trans h2.2).mono (by linarith))
    rwa [h3] at hxd
  -- two lifts differ by a deck transformation
  have hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : Port.deckTransformations P,
      ∀ᶠ b in 𝓝 x, f j b = g • f i b := by
    intro i j x hx
    have h1 := hf i x (hU hx.1)
    have h2 := hf j x (hU hx.2)
    obtain ⟨g, hg⟩ := Port.exists_deckTransformation_apply_eq hP (h2.1.trans h1.1.symm)
    refine ⟨g, ?_⟩
    filter_upwards [hnear hx.1, hnear hx.2, isOpen_interior.mem_nhds hx.1,
      isOpen_interior.mem_nhds hx.2] with b hbi hbj hi hj
    have h3 := hbi.smul g
    rw [hg] at h3
    exact hε b _ _ (hf j b (hU hj)).1 ((g.2 (f i b)).trans (hf i b (hU hi)).1)
      ((hbj.symm.trans h3).mono (by linarith))
  have hrigid : ∀ i, ∀ x ∈ U i, ∀ g : Port.deckTransformations P,
      (∀ᶠ b in 𝓝 x, g • f i b = f i b) → g = 1 := by
    intro i x _ g hg
    refine Subtype.ext (Homeomorph.ext fun e => ?_)
    exact congrFun (hP.eq_of_comp_eq g.1.continuous continuous_id (funext g.2) (f i x)
      hg.self_of_nhds) e
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (fun i => isOpen_interior)
    (fun x => ⟨x, hmem x⟩) hcompat hrigid
  have hdev' : ∀ b, P (dev b) = φ b := by
    intro b
    obtain ⟨g, hg⟩ := hdev b b (hmem b)
    rw [hg.self_of_nhds]
    exact (g.2 _).trans (hf b b (hU (hmem b))).1
  obtain ⟨g₀, hg₀⟩ := Port.exists_deckTransformation_apply_eq hP (h₀.trans (hdev' a₀).symm)
  refine ⟨fun b => g₀ • dev b, hg₀, fun b => (g₀.2 _).trans (hdev' b), fun a => ?_⟩
  obtain ⟨g, hg⟩ := hdev a a (hmem a)
  filter_upwards [hg, hnear (hmem a)] with b hb hab
  rw [hg.self_of_nhds, hb]
  exact (hab.smul g).smul g₀

end Covering

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {q : ℂ → Y}

/-- **Lifts to leaf planes.**  A map of a simply connected space to the foliated space whose values
nearby are joined by short paths in leaves lifts to the universal cover of a leaf which contains one
of its values, if short paths in the leaf plane with a closed image are closed. -/
theorem IsLeafPlane.exists_lift_of_isLeafNear (hq : IsLeafPlane F q) {ε : ℝ}
    (hε : ∀ a b, IsNear q (3 * ε) a b → q a = q b → a = b) {B : Type*} [TopologicalSpace B]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] {φ : B → Y}
    (hφ : ∀ a, ∀ᶠ b in 𝓝 a, IsLeafNear F ε (φ a) (φ b)) {a₀ : B} {c₀ : ℂ} (h₀ : q c₀ = φ a₀) :
    ∃ ψ : B → ℂ, ψ a₀ = c₀ ∧ (∀ b, q (ψ b) = φ b) ∧ ∀ a, ∀ᶠ b in 𝓝 a, IsNear q ε (ψ a) (ψ b) := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_lift_of_isNear (π := (Leafwise.of F).symm)
    (φ := fun b => Leafwise.of F (φ b)) hq hφ
    (fun t a b ha hb hab => hε a b hab ((Leafwise.of F).injective (ha.trans hb.symm)))
    (congrArg (Leafwise.of F) h₀)
  exact ⟨ψ, h1, fun b => (Leafwise.of F).injective (h2 b), h3⟩

end FurtherProofs.GraphManifold
