/-
Nearby members of a family of Morse functions share pseudo-gradients after a flow.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.CriticalCurves
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.FollowPoints

/-!
# Pseudo-gradients shared by nearby members of a family

Let the members of a smooth family of functions have near a time `t₀` the critical points of the
member at `t₀`, a Morse function.  A pseudo-gradient of that member which near each critical point
is linear in an adapted chart is a pseudo-gradient of every nearby member.  A family of flow maps
moves the critical points of nearby members back to those of the member at `t₀`, so in a family
nearby Morse members share such fields after a flow.

## Main definitions

* `HandleCalculus.IsAdaptedAt f X p`: the field is linear near `p` in an adapted chart of `f`.

## Main results

* `HandleCalculus.eventually_isPseudoGradient_of_compact`, `eventually_isPseudoGradient`:
  nearby members share the pseudo-gradient;
* `HandleCalculus.Cerf.exists_flowMap_shared`: after flows nearby members share adapted fields.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Near `p` the field is linear in some adapted chart of the function at `p`. -/
def IsAdaptedAt (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin n)) (p : M) : Prop :=
  ∃ (i : ℕ) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))), IsAdaptedChart f p i e ∧
    ∀ᶠ x in 𝓝 p, differential (𝓡 n) (𝓡 n) e x (X x) = linField i (e x)

/-- A pseudo-gradient linear near the critical points in adapted charts increases every nearby
member with the same critical points, if these increase along it outside a compact set. -/
theorem eventually_isPseudoGradient_of_compact {G : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry G)) {t₀ : ℝ}
    {X : M → EuclideanSpace ℝ (Fin n)} (hX : IsPseudoGradient (G t₀) X)
    (hlin : ∀ p, IsCriticalPoint (𝓡 n) (G t₀) p → IsAdaptedAt (G t₀) X p)
    (hcrit : ∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 n) (G t) x ↔
      IsCriticalPoint (𝓡 n) (G t₀) x)
    {K : Set M} (hK : IsCompact K)
    (hout : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (G t) x (X x)) :
    ∀ᶠ t in 𝓝 t₀, IsPseudoGradient (G t) X := by
  have hrate : Continuous fun q : ℝ × M => differential (𝓡 n) 𝓘(ℝ, ℝ) (G q.1) q.2 (X q.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((contMDiff_tangentMap_family (g := G) hG).continuous.comp
        (continuous_fst.prodMk (hX.contMDiff_field.continuous.comp continuous_snd)))
  have hpos : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ¬IsCriticalPoint (𝓡 n) (G t₀) x →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (G t) x (X x) := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun t x => ¬IsCriticalPoint (𝓡 n) (G t₀) x →
        0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (G t) x (X x)) fun p _ => ?_
    by_cases hp : IsCriticalPoint (𝓡 n) (G t₀) p
    · obtain ⟨i, e, he, hXe⟩ := hlin p hp
      obtain ⟨U, hU, hpU, hnormal⟩ := he.eventually_isNormalChart hG
        (hcrit.mono fun t ht => (ht p).2 hp)
      have hnhd : ∀ᶠ x in 𝓝 p, x ∈ U ∩ e.source ∧
          differential (𝓡 n) (𝓡 n) e x (X x) = linField i (e x) :=
        ((hU.inter e.open_source).eventually_mem ⟨hpU, he.mem_source⟩).and hXe
      filter_upwards [continuousAt_fst.eventually hnormal, continuousAt_snd.eventually hnhd]
        with z hz ⟨hzU, hzX⟩ hne
      have hzp : z.2 ≠ p := fun h => hne (h ▸ hp)
      have h1 := hz.fderiv_pos z.2 (by rw [e.restr_source' U hU]; exact ⟨hzU.2, hzU.1⟩) hzp
      rw [MorseDynamics.differential_apply_of_eq_comp he.mem_atlas hzU.2
        (g := G z.1 ∘ e.symm)
        ((contDiffAt_comp_symm (contMDiff_member hG z.1) he.mem_atlas
          (e.map_source hzU.2)).differentiableAt (by simp))
        (fun y hy => by simp [e.left_inv hy]), hzX]
      exact h1
    · exact ((hrate.tendsto (t₀, p)).eventually (eventually_gt_nhds (hX.pos p hp))).mono
        fun z hz _ => hz
  filter_upwards [hpos, hcrit, hout] with t ht htc hto
  refine ⟨hX.contMDiff_field, fun p hp => hX.eq_zero p ((htc p).1 hp), fun x hx => ?_⟩
  by_cases hxK : x ∈ K
  · exact ht x hxK fun h => hx ((htc x).2 h)
  · exact hto x hxK

/-- On a closed manifold a pseudo-gradient linear near the critical points in adapted charts
increases every nearby member with the same critical points. -/
theorem eventually_isPseudoGradient [CompactSpace M] {G : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry G)) {t₀ : ℝ}
    {X : M → EuclideanSpace ℝ (Fin n)} (hX : IsPseudoGradient (G t₀) X)
    (hlin : ∀ p, IsCriticalPoint (𝓡 n) (G t₀) p → IsAdaptedAt (G t₀) X p)
    (hcrit : ∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 n) (G t) x ↔
      IsCriticalPoint (𝓡 n) (G t₀) x) :
    ∀ᶠ t in 𝓝 t₀, IsPseudoGradient (G t) X :=
  eventually_isPseudoGradient_of_compact hG hX hlin hcrit isCompact_univ
    (.of_forall fun _ x hx => absurd (mem_univ x) hx)

namespace Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- **Stability.** Near a Morse time of a smooth family a family of flow maps carries the critical
points of the member at that time to those of the nearby members; the indices are kept, and each
adapted pseudo-gradient of the member is one of the nearby members carried back. -/
theorem exists_flowMap_shared {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {t₀ : ℝ}
    (hf : IsMorseFunction (𝓡 4) (F t₀)) :
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, (∀ x, Ψ t₀ x = x) ∧ (∀ t, IsFlowMap (Ψ t)) ∧
      (∀ᶠ t in 𝓝 t₀, IsMorseFunction (𝓡 4) (F t ∘ Ψ t)) ∧
      (∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 4) (F t ∘ Ψ t) x ↔
        IsCriticalPoint (𝓡 4) (F t₀) x) ∧
      (∀ p i (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))),
        IsAdaptedChart (F t₀) p i e → IsCriticalPoint (𝓡 4) (F t₀) p → ∀ᶠ t in 𝓝 t₀,
          ∃ e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)),
            IsAdaptedChart (F t ∘ Ψ t) p i e') ∧
      ∀ X : M → EuclideanSpace ℝ (Fin 4), IsPseudoGradient (F t₀) X →
        (∀ p, IsCriticalPoint (𝓡 4) (F t₀) p → IsAdaptedAt (F t₀) X p) →
        ∀ᶠ t in 𝓝 t₀, IsPseudoGradient (F t ∘ Ψ t) X := by
  obtain ⟨c, hc0, hcs, hciff⟩ := exists_critical_curves hF hf
  have : Finite {p // IsCriticalPoint (𝓡 4) (F t₀) p} :=
    hf.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨U, hU, hdis⟩ := hf.finite_setOf_isCriticalPoint.t2_separation
  obtain ⟨Ψ, hΨ, hΨ0, hΨf, -, hΨc⟩ := exists_family_follow_points hcs (W := fun q => U q.1)
    (fun q => by rw [hc0 q]; exact (hU q.1).2.mem_nhds (hU q.1).1)
    fun q q' hne => hdis q.2 q'.2 fun h => hne (Subtype.ext h)
  set G : ℝ → M → ℝ := fun t => F t ∘ Ψ t
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry G) :=
    hF.comp (contMDiff_fst.prodMk hΨ)
  have hG0 : G t₀ = F t₀ := funext fun x => congrArg (F t₀) (hΨ0 x)
  have hiff : ∀ t x, IsCriticalPoint (𝓡 4) (G t) x ↔ IsCriticalPoint (𝓡 4) (F t) (Ψ t x) :=
    fun t x => isCriticalPoint_comp_diffeomorph_iff (Ψ t)
  have hcrit : ∀ᶠ t in 𝓝 t₀, ∀ x, IsCriticalPoint (𝓡 4) (G t) x ↔
      IsCriticalPoint (𝓡 4) (G t₀) x := by
    filter_upwards [hciff, hΨc] with t ht htc x
    rw [hG0, hiff, ht]
    constructor
    · rintro ⟨q, hq⟩
      have hq' := htc q
      rw [hc0 q, ← hq] at hq'
      exact (Ψ t).injective hq' ▸ q.2
    · intro hx
      refine ⟨⟨x, hx⟩, ?_⟩
      have hq' := htc ⟨x, hx⟩
      rwa [hc0] at hq'
  have hmorse : ∀ᶠ t in 𝓝 t₀, IsMorseFunction (𝓡 4) (G t) :=
    eventually_isMorseFunction hG (hG0.symm ▸ hf)
  refine ⟨Ψ, hΨ0, hΨf, hmorse, hcrit.mono fun t ht x => hG0 ▸ ht x, fun p i e he hp => ?_,
    fun X hX hlin => ?_⟩
  · exact IsAdaptedChart.eventually_exists_isAdaptedChart hG (hG0.symm ▸ he) (hG0.symm ▸ hf)
      (hcrit.mono fun t ht => (ht p).2 (hG0.symm ▸ hp))
  · exact eventually_isPseudoGradient hG (hG0.symm ▸ hX) (fun p hp => hG0.symm ▸ hlin p (hG0 ▸ hp))
      hcrit

end Cerf

end HandleCalculus
