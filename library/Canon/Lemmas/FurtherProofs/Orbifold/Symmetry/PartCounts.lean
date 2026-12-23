/-
Numbers of solutions on parts of four-orbifolds modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsCount
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FixedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.IsomorphicCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitChainMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ReindexedCounts

/-!
# Numbers of solutions on parts

A bordism is determined by the part of a four-orbifold which it is.  So the numbers of solutions on
it modulo automorphisms are determined up to a boundary, whatever the numbering of its ends.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsPart.sub_mem_range_boundary`: **uniqueness.**
* `FurtherProofs.Orbifold.Bordism.IsPart.comp_sub_mem_range_boundary`: any numbering.
-/

open scoped Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {α : M → Matrix (Fin 4) (Fin 4) ℝ} {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X : Bordism N N'} {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} {U : Set M}
  {f : ∀ i, ℝ × (N i).Space → M} {f' : ∀ k, ℝ × (N' k).Space → M}
  {m : ∀ i, ℝ × (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {m' : ∀ k, ℝ × (N' k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {j : OpenPartialHomeomorph X.Space M} {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {r : ι → ℕ} {r' : κ → ℕ}

/-- **The numbers of solutions on a part** modulo automorphisms are determined up to a boundary. -/
theorem IsPart.sub_mem_range_boundary (h : X.IsPart F U f f' m m' j R) {X' : Bordism N N'}
    {j' R'} (h' : X'.IsPart F U f f' m m' j' R') (hα : T.IsOrientingForm α)
    {w : X.OrientingForm S S'} (hw : w.IsFrom T j α) {w' : X'.OrientingForm S S'}
    (hw' : w'.IsFrom T j' α) {c c' : OrbitEntries S S'} (hc : X.IsOrbitCount r r' w c)
    (hc' : X'.IsOrbitCount r r' w' c') : c' - c ∈ (OrbitEntries.boundary r r').range := by
  obtain ⟨V, hV⟩ := h.isIsomorphism h'
  exact hV.sub_mem_range_boundary (hw.isPullback hw' hα hV.isPositive h'.isPositive
    fun x hx => ⟨hx.1, h'.source_eq.ge trivial, j'.right_inv hx.2⟩) hc hc'

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ'] {e : ι' ≃ ι}
  {e' : κ' ≃ κ} (h : X.IsPart F U f f' m m' j R)
  {X' : Bordism (fun i => N (e i)) fun k => N' (e' k)} {j' R'}
  (h' : X'.IsPart F U (fun i => f (e i)) (fun k => f' (e' k)) (fun i => m (e i))
    (fun k => m' (e' k)) j' R') (hα : T.IsOrientingForm α) {w : X.OrientingForm S S'}
  (hw : w.IsFrom T j α) {w' : X'.OrientingForm (fun i => S (e i)) fun k => S' (e' k)}
  (hw' : w'.IsFrom T j' α) {c' : OrbitEntries (fun i => S (e i)) fun k => S' (e' k)}
  (hc' : X'.IsOrbitCount (r ∘ e) (r' ∘ e') w' c')
include h h' hα hw hw' hc'

/-- There are numbers of solutions which differ by a boundary from those of the part with its ends
numbered in another way. -/
theorem IsPart.exists_isOrbitCount : ∃ c : OrbitEntries (fun i => S (e i)) fun k => S' (e' k),
    c.differentialRight (r ∘ e) = c.differentialLeft (r' ∘ e') ∧
      c' - c ∈ (OrbitEntries.boundary (r ∘ e) (r' ∘ e')).range ∧
        X.IsOrbitCount r r' w fun s t => c (fun i => s (e i)) fun k => t (e' k) := by
  let a : (X.reindex e e').OrientingForm (fun i => S (e i)) fun k => S' (e' k) :=
    ⟨w.toFun, w.isOrientingForm, fun i => w.exists_incoming (e i),
      fun k => w.exists_outgoing (e' k)⟩
  obtain ⟨c, hc⟩ := Bordism.exists_isOrbitCount a hc'.1 hc'.2.1
  exact ⟨c, hc.differentialRight_eq, (h.reindex e e').sub_mem_range_boundary h' hα (w := a) hw hw'
    hc hc', .of_reindex (a' := a) rfl hc⟩

/-- **The numbers of solutions on a part** are determined up to a boundary also if its ends are
numbered in another way. -/
theorem IsPart.comp_sub_mem_range_boundary {c : OrbitEntries S S'} (hc : X.IsOrbitCount r r' w c)
    {p : (∀ i, (S (e i)).Orbit) → ∀ i, (S i).Orbit} (hp : ∀ s i, p s (e i) = s i)
    {q : (∀ k, (S' (e' k)).Orbit) → ∀ k, (S' k).Orbit} (hq : ∀ t k, q t (e' k) = t k) :
    (fun s t => c (p s) (q t)) - c' ∈ (OrbitEntries.boundary (r ∘ e) (r' ∘ e')).range := by
  have hpu {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {A : ι → Type} {e : ι' ≃ ι}
      {p : (∀ i, A (e i)) → ∀ i, A i} (hp : ∀ s i, p s (e i) = s i) (s i y) :
      p (update s i y) = update (p s) (e i) y := funext fun k => by
    obtain ⟨k, rfl⟩ := e.surjective k
    rw [hp]
    obtain rfl | hk := eq_or_ne k i
    · rw [update_self, update_self]
    · rw [update_of_ne hk, update_of_ne (e.injective.ne hk), hp]
  obtain ⟨d, -, h1, hd⟩ := h.exists_isOrbitCount h' hα hw hw' hc'
  have h2 := OrbitEntries.comp_mem_range_boundary e.injective e'.injective
    (fun i hi => (hi (e.surjective i)).elim) (fun k hk => (hk (e'.surjective k)).elim) hp
    (hpu (A := fun i => (S i).Orbit) hp) hq (hpu (A := fun k => (S' k).Orbit) hq)
    (h.sub_mem_range_boundary h hα hw hw hd hc)
  convert sub_mem h2 h1 using 1
  funext s t
  simp [hp, hq]

end FurtherProofs.Orbifold.Bordism
