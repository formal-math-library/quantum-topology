/-
Changes in two hosts near the place.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ChangeMap
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InnerPlace
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.PlaceMap

/-!
# Changes in two hosts near the place

A host of three changes is a bundle over a three-orbifold which contains the place of the changes.
The four-orbifolds of the same changes in two hosts have isomorphic parts.

## Main result

* `FurtherProofs.SingularCube.IsHost.exists_isCovered_of_showsChanges`
-/

open Function Manifold Metric Set Filter
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [SigmaCompactSpace Y']
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace (𝓡 3) X'] {T' : MetricFrame (𝓡 3) X' 3}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {S' : InstantonKnot.MetricFrame (𝓡 3) Y' 3}
  {C : ConeStructure (𝓡 3) Y} {C' : ConeStructure (𝓡 3) Y'} {q : X ≃ₜ Y} {q' : X' ≃ₜ Y'}
  {ε m a b : ℝ} {Ψ : Circle × ℂ → Y} {Ψ' : Circle × ℂ → Y'}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y')}
  {R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D') 4}
  {G : QuaternionBundle R} {G' : QuaternionBundle R'}

/-- **Three changes in two hosts** are the same near the place, from the time `t` to the time `t'`.
Off the inner part of the place, and before the time `s` and after the time `s'`, the isomorphism is
that of the hosts. -/
theorem IsHost.exists_isCovered_of_showsChanges (hε : 0 < ε) (hm : 1 < m) (hεm : 2 * ε * m < 1)
    (h : IsHost F S C q ε m Ψ) (h' : IsHost F' S' C' q' ε m Ψ') {Q : SaddleEquations} {d : ZMod 3}
    (hC : ShowsPicture Q d C ε m Ψ) (hC' : ShowsPicture Q d C' ε m Ψ') {τ : Fin 3 → ℝ}
    (h₁ : τ 2 + 1 < τ 1) (h₀ : τ 1 + 1 < τ 0)
    (hD : ShowsChanges Q d D ε m Ψ τ) (hD' : ShowsChanges Q d D' ε m Ψ' τ)
    (hG : IsHostChange F G S q ε m Ψ (τ 2 - 2) (τ 0 + 3))
    (hG' : IsHostChange F' G' S' q' ε m Ψ' (τ 2 - 2) (τ 0 + 3)) {s s' t t' : ℝ} (hs : s < τ 2 - 2)
    (hs' : τ 0 + 3 < s') (ht : τ 2 - 6 < t) (ht' : t' < τ 0 + 7) :
    ∃ (e : OpenPartialHomeomorph X X') (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (j : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D'))
      (U : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (O : Set (Circle × ℂ)),
      IsPlaceMap F F' q q' ε m Ψ Ψ' e V ∧ R.IsPositive R' j ∧
      (∀ x p q, U x (p * q) = U x p * U x q) ∧ G.IsCovered G'.toMetricBundle j U ∧ IsOpen O ∧
      place ε m ⊆ O ∧ (∀ p ∈ j.source, ∃ x, Ψ x = p.2 ∧ j p = (p.1, Ψ' x)) ∧
      ∀ x ∈ O, q.symm (Ψ x) ∈ e.source ∧ ∀ u ∈ Icc t t', (u, Ψ x) ∈ j.source ∧
        ((u ∈ Icc s s' → x ∉ innerPlace ε) → U (u, Ψ x) = V (q.symm (Ψ x))) := by
  obtain ⟨e, V, he⟩ := h.exists_isPlaceMap hε hm hεm h'
    fun p hp k l hk hl => (hC p k hp hk).trans (hC' p l hp hl).symm
  obtain ⟨j, U, A, hj, hU, hGG, hA, hjs, hAj, hAp⟩ := he.exists_isCovered hε hm h h' hG hG'
    (Z := ∅) isClosed_empty fun u hu p hp _ k l hk hl => by
      have hu : u ∈ Ioo (τ 2 - 6) (τ 0 + 7) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, ∀ l, (i < l → τ l + 1 < u) ∧ (l < i → u < τ l) := by
        rcases lt_or_ge u (τ 1) with h1 | h1
        · exact ⟨2, by simp [Fin.forall_fin_succ]; constructor <;> linarith⟩
        · rcases le_or_gt u (τ 1 + 1) with h2 | h2
          · exact ⟨1, by simp [Fin.forall_fin_succ]; constructor <;> linarith⟩
          · exact ⟨0, by simp [Fin.forall_fin_succ]; constructor <;> linarith⟩
      exact (hD i u p k hu hi hp hk).trans (hD' i u p l hu hi hp hl).symm
  have hΨ := h.isLocalDiffeomorph.contMDiff.continuous
  -- the part where the isomorphism is as wanted
  let W : Set (ℝ × (Circle × ℂ)) := {x | q.symm (Ψ x.2) ∈ e.source ∧ (x.1, Ψ x.2) ∈ j.source ∧
    ((x.1, Ψ x.2) ∈ A ∨ x.1 ∈ Ioo s s' ∧ x.2 ∈ innerPlace ε)}
  have hΨ' : Continuous fun x : ℝ × (Circle × ℂ) => (x.1, Ψ x.2) :=
    continuous_fst.prodMk (hΨ.comp continuous_snd)
  have hW : IsOpen W :=
    (e.open_source.preimage (q.symm.continuous.comp (hΨ.comp continuous_snd))).inter
      ((j.open_source.preimage hΨ').inter ((hA.preimage hΨ').union
        ((isOpen_Ioo.preimage continuous_fst).inter
          ((isOpen_innerPlace hε.ne').preimage continuous_snd))))
  obtain ⟨I, O, hI, hO, hIO, hpO, hIOW⟩ := generalized_tube_lemma (isCompact_Icc (a := t) (b := t'))
    (isCompact_place hε m) hW fun x ⟨hx, hx'⟩ => by
      have h1 := hAp x.1 ⟨by linarith [hx.1], by linarith [hx.2]⟩ x.2 hx' (notMem_empty _)
      refine ⟨he.mem_source hx', h1.1, ?_⟩
      by_cases h2 : x.1 ∈ Icc (τ 2 - 2) (τ 0 + 3) ∧ x.2 ∈ tonguePoint ε '' closedBall 0 1
      · exact .inr ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩,
          image_closedBall_subset_innerPlace h2.2⟩
      · exact .inl (h1.2 fun h3 h4 => h2 ⟨h3, h4⟩)
  refine ⟨e, V, j, U, O ∩ {x | q.symm (Ψ x) ∈ e.source}, he, hj, hU, hGG,
    hO.inter (e.open_source.preimage (q.symm.continuous.comp hΨ)),
    subset_inter hpO fun x => he.mem_source, hjs, fun x hx => ⟨hx.2, fun u hu => ?_⟩⟩
  obtain ⟨-, h1, h2⟩ := hIOW (mk_mem_prod (hIO hu) hx.1)
  refine ⟨h1, fun h3 => ?_⟩
  rcases h2 with h2 | h2
  · exact (hAj _ h2).2
  · exact (h3 (Ioo_subset_Icc_self h2.1) h2.2).elim

end FurtherProofs.SingularCube
