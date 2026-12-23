/-
To finitely many anchored functions there is one in general position.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.Proofs.CurvesApart
import Canon.Lemmas.FurtherProofs.FloerNaturality.GenericSide.Proofs.Isolated

/-!
# Anchored functions in general position

The spines of anchored functions consist of finitely many orbits. Once they are apart near the ends
of the anchor, a motion at rest near the anchor makes them meet only near the anchor, where all the
functions and fields agree.

## Main results

* `FurtherTheory.FloerNaturality.exists_generic_anchored`: a function in general position.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open Canon HandleCalculus FurtherTheory.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- A motion is a diffeomorphism at rest near the set. -/
theorem exists_diffeomorph {K : Set M} {h : M → M} (hh : IsMotionOff 3 K h) :
    ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, ⇑Ψ = h ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Ψ y = y := by
  induction hh with
  | refl => exact ⟨Diffeomorph.refl _ _ _, rfl, fun x _ => .of_forall fun y => rfl⟩
  | step _ hY hψ hK ih =>
    obtain ⟨Ψ, rfl, hΨ⟩ := ih
    refine ⟨Ψ.trans (hψ.timeDiffeo 1), rfl, fun x hx => ?_⟩
    filter_upwards [hΨ x hx, hK x hx] with y h1 h2
    show (hψ.timeDiffeo 1) (Ψ y) = y
    rw [h1]
    exact hψ.eq_self_of_field_eq_zero hY h2 1

end FurtherProofs.FloerNaturality

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {g : M → ℝ} {Z : M → E3} {E : Set M} {w m m' : M}

/-- **To finitely many anchored functions there is one in general position.** -/
theorem exists_generic_anchored (hE : IsAnchor g Z E w m m') {D : Set ((M → ℝ) × (M → E3))}
    (hD : D.Finite) (hne : D.Nonempty) (hDa : ∀ q ∈ D, IsAnchored g Z E q.1 q.2) :
    ∃ f₀ Z₀, IsAnchored g Z E f₀ Z₀ ∧ ∀ q ∈ D, ∀ φ ψ, IsFlowOf φ Z₀ → IsFlowOf ψ q.2 →
      ∀ x ∈ spines φ f₀, x ∈ spines ψ q.1 → f₀ =ᶠ[𝓝 x] q.1 ∧ Z₀ =ᶠ[𝓝 x] q.2 := by
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨X, hX, hiso⟩ := exists_isolated hE hD hDa (hDa q₀ hq₀)
  set f := q₀.1
  have hXs := hX.ordered.splitting.pseudoGradient.contMDiff_field
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hXs
  obtain ⟨F, hF, hFx⟩ := exists_finite_orbits hX.ordered hX.isLinearZero hφ
  -- the flows and orbits of the given functions
  have hflow : ∀ q ∈ D, ∃ ψ, IsFlowOf ψ q.2 ∧ ∃ F : Set M, F.Finite ∧
      ∀ x ∈ spines ψ q.1, ∃ a ∈ F, ∃ t, ψ t a = x := fun q hq => by
    obtain ⟨ψ, hψ⟩ := exists_isFlowOf (hDa q hq).ordered.splitting.pseudoGradient.contMDiff_field
    exact ⟨ψ, hψ, exists_finite_orbits (hDa q hq).ordered (hDa q hq).isLinearZero hψ⟩
  have : Nonempty M := ⟨m⟩
  choose! ψ hψ G hG hGx using hflow
  set A := spines φ f
  set B := ⋃ q ∈ D, spines (ψ q) q.1
  have hA : IsClosed A := isClosed_spines hX.ordered.splitting.cut hφ
  have hB : IsClosed B := hD.isClosed_biUnion fun q hq =>
    isClosed_spines (hDa q hq).ordered.splitting.cut (hψ q hq)
  -- a neighbourhood of the anchor where all agree and the spines meet on the anchor only
  set O : Set M := ({x | f =ᶠ[𝓝 x] g} ∩ {x | X =ᶠ[𝓝 x] Z}) ∩
    ((⋂ q ∈ D, {x | q.1 =ᶠ[𝓝 x] g} ∩ {x | q.2 =ᶠ[𝓝 x] Z}) ∩
      {x | ∀ᶠ y in 𝓝 x, y ∈ A → y ∈ B → y ∈ E})
  have hev : ∀ {P : M → Prop}, IsOpen {x | ∀ᶠ y in 𝓝 x, P y} := isOpen_setOfPred_eventually_nhds
  have hO : IsOpen O := (hev.inter hev).inter
    ((hD.isOpen_biInter fun q _ => hev.inter hev).inter hev)
  have hEO : E ⊆ O := fun x hx => by
    refine ⟨hX.eq x hx, mem_iInter₂.2 fun q hq => (hDa q hq).eq x hx, ?_⟩
    by_cases hxA : x ∈ A
    · filter_upwards [hiso φ hφ x (eq_or_eq_of_mem_spines hE hX hφ hxA hx)] with y hy hyA hyB
      by_contra hyE
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hyB
      exact hy hyA (fun h => hyE (h ▸ hx)) q hq (ψ q) (hψ q hq) hyq
    · filter_upwards [hA.isOpen_compl.mem_nhds hxA] with y hy hyA using absurd hyA hy
  obtain ⟨K, hK, hEK, hKO⟩ := exists_compact_between hE.isClosed.isCompact hO hEO
  -- the motion
  have hcurve : ∀ {χ : ℝ → M → M} {Y : M → E3}, IsFlowOf χ Y → ∀ a t,
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => χ t a) t := fun hχ a t =>
    ((hχ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)).contMDiffAt
  have := hF.countable.to_subtype
  have := hD.countable.to_subtype
  have : ∀ q : D, Countable (G q.1) := fun q => (hG q.1 q.2).countable.to_subtype
  obtain ⟨h, hh, -, hAB⟩ := exists_motionOff_inter_subset (n := 3) (by norm_num) hA hB hK.isClosed
    (fun x hx => hEK ((hKO hx.2).2.2.self_of_nhds hx.1.1 hx.1.2))
    (γ := fun (a : F) t => φ t a) (s := fun _ => univ) (fun a t _ => hcurve hφ a t)
    (fun x hx => by
      obtain ⟨a, ha, t, hat⟩ := hFx x hx
      exact mem_iUnion.2 ⟨⟨a, ha⟩, t, trivial, hat⟩)
    (δ := fun (j : Σ q : D, G q.1) t => ψ j.1 t j.2) (s' := fun _ => univ)
    (fun j t _ => hcurve (hψ _ j.1.2) j.2 t) (fun x hx => by
      obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨a, ha, t, hat⟩ := hGx q hq x hx
      exact mem_iUnion.2 ⟨⟨⟨q, hq⟩, a, ha⟩, t, trivial, hat⟩) univ_mem
  obtain ⟨Ψ, rfl, hΨ⟩ := exists_diffeomorph hh
  refine ⟨f ∘ Ψ.symm, pushField Ψ X, hX.pushField Ψ fun x hx => hΨ x (interior_subset (hEK hx)),
    fun q hq φ' ψ' hφ' hψ' x hx hx' => ?_⟩
  obtain rfl := flow_unique (isFlowOf_pushField Ψ hφ) hφ' (contMDiff_pushField Ψ hXs)
  obtain rfl := flow_unique (hψ q hq) hψ'
    (hDa q hq).ordered.splitting.pseudoGradient.contMDiff_field
  have hxK : x ∈ K := hAB ⟨⟨Ψ.symm x, fun ⟨t, ht⟩ => hx ⟨t, by simpa using ht⟩,
    Ψ.apply_symm_apply x⟩, mem_biUnion hq hx'⟩
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hKO hxK
  obtain ⟨h4, h5⟩ := mem_iInter₂.1 h3 q hq
  obtain ⟨h6, h7⟩ := eventuallyEq_of_eventually_eq (hΨ x hxK) f X
  exact ⟨h6.trans (h1.trans (EventuallyEq.symm h4)), h7.trans (h2.trans (EventuallyEq.symm h5))⟩

end FurtherTheory.FloerNaturality

end
