/-
Pairs of solutions on the halves of a neck for corresponding equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Correspondence
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrbitPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricSolutions

/-!
# Pairs of corresponding solutions

The solutions on the halves of a neck are changed to corresponding ones.  Then the number of pairs
with the same limit on the neck, modulo automorphisms, stays the same.

## Main result

* `FurtherProofs.Orbifold.LongNeck.ncard_orbitPairs_eq`
-/

open scoped Manifold Quaternion
open Set Function
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle (equivalence_areSymmetric)

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type*} {K : SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {Q' Q₁' : Family F' Unit} {Q'' Q₁'' : Family F'' Unit}
  {GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {r' : (L → FormSpace) → (L → FormSpace) → Prop} {r'' : (R → FormSpace) → (R → FormSpace) → Prop}
  {s : ∀ k, (N k).Orbit (G k)} {t : ∀ k, (N' k).Orbit (G' k)}

/-- Pairs of the first equations have corresponding ones. -/
private theorem exists_mem_orbitPairs (h' : Q'.Corresponds Q₁' W' (Sum.rec (fun _ => GK) G) r')
    (h'' : Q''.Corresponds Q₁'' W'' (Sum.rec (fun _ => GK) G') r'') {p}
    (hp : p ∈ orbitPairs W' W'' Q' Q'' GK G G' s t) : ∃ A A₁ B B₁, r' A A₁ ∧ r'' B B₁ ∧
      p = (Quot.mk _ A, Quot.mk _ B) ∧
        (Quot.mk _ A₁, Quot.mk _ B₁) ∈ orbitPairs W' W'' Q₁' Q₁'' GK G G' s t := by
  obtain ⟨x, y, u, A, B, hx, hy, h, rfl⟩ := hp
  obtain ⟨A₁, hA, hA', h1⟩ := h'.exists_right ⟨h.mem_left.1, h.mem_left.2.1⟩ h.isRegular_left
  obtain ⟨B₁, hB, hB', h2⟩ := h''.exists_right ⟨h.mem_right.1, h.mem_right.2.1⟩ h.isRegular_right
  obtain ⟨a, b, ha, hb, hab⟩ := h.areMatched
  exact ⟨A, A₁, B, B₁, h1, h2, rfl, x, y, u, A₁, B₁, hx, hy,
    ⟨⟨hA, (h'.mem_withLimits_iff h1 _).1 h.mem_left.2.1, trivial⟩,
      ⟨hB, (h''.mem_withLimits_iff h2 _).1 h.mem_right.2.1, trivial⟩, hA', hB',
      a, b, (h'.isAsymptotic_iff h1 a).1 ha, (h''.isAsymptotic_iff h2 b).1 hb, hab⟩, rfl⟩

/-- **The number of pairs** of solutions with the same limit on the neck, for data whose solutions
correspond to each other. -/
theorem ncard_orbitPairs_eq (h' : Q'.Corresponds Q₁' W' (Sum.rec (fun _ => GK) G) r')
    (h'' : Q''.Corresponds Q₁'' W'' (Sum.rec (fun _ => GK) G') r'') (s t) :
    (orbitPairs W' W'' Q' Q'' GK G G' s t).ncard =
      (orbitPairs W' W'' Q₁' Q₁'' GK G G' s t).ncard := by
  choose! A A₁ B B₁ hA hB hp h1 using
    fun p => exists_mem_orbitPairs (s := s) (t := t) (p := p) h' h''
  have h2 {A A₁ C C₁} (h : r' A A₁) (h1 : r' C C₁) :=
    (equivalence_areSymmetric.quot_mk_eq_iff _ _).trans
      ((h'.areSymmetric_iff h h1).trans (equivalence_areSymmetric.quot_mk_eq_iff _ _).symm)
  have h3 {A A₁ C C₁} (h : r'' A A₁) (h1 : r'' C C₁) :=
    (equivalence_areSymmetric.quot_mk_eq_iff _ _).trans
      ((h''.areSymmetric_iff h h1).trans (equivalence_areSymmetric.quot_mk_eq_iff _ _).symm)
  refine ncard_congr (fun p _ => (Quot.mk _ (A₁ p), Quot.mk _ (B₁ p))) h1 (fun p q hp' hq' h => ?_)
    fun p hp' => ?_
  · rw [hp p hp', hp q hq']
    exact Prod.ext ((h2 (hA p hp') (hA q hq')).2 (congrArg Prod.fst h))
      ((h3 (hB p hp') (hB q hq')).2 (congrArg Prod.snd h))
  · obtain ⟨C₁, C, D₁, D, hC, hD, rfl, hq⟩ := exists_mem_orbitPairs h'.symm h''.symm hp'
    have h4 := hp _ hq
    exact ⟨_, hq, Prod.ext ((h2 (hA _ hq) hC).1 (congrArg Prod.fst h4).symm)
      ((h3 (hB _ hq) hD).1 (congrArg Prod.snd h4).symm)⟩

end FurtherProofs.Orbifold.LongNeck
