/-
Bundles over a four-orbifold with ends which have the same punctures.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.SamePuncture

/-!
# The same punctures up to isomorphisms

Two bundles over a four-orbifold with ends may be isomorphic without some points, near which the
second is a cone.  Then it is isomorphic to a bundle with the same puncture as the first.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphicOver.exists_isRelative`
-/

open scoped Quaternion
open Set TopologicalSpace

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type*} [Finite ι]
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {W' : F'.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {O : Opens M} {q : ι → M} {K : Set M}
  {j : OpenPartialHomeomorph O M} {T₀ : MetricFrame I O 4} {F₀ : QuaternionBundle T₀}
  {W₀ : F₀.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N₀ i).Slice) M} {r : ι → ℝ}

/-- **Bundles which are isomorphic without the points** have the same punctures, up to
isomorphisms. -/
theorem AreIsomorphicOver.exists_isRelative (h : W'.AreIsomorphicOver W G O)
    (p : Puncture W₀ W j q K) (h0 : ∀ i A y, (N₀ i).term.toFun A y = 0)
    (ht : ∀ i, Subsingleton ((N₀ i).Orbit (N₀ i).bundle.automorphisms))
    (hT : T'.IsIdentification T (.refl M)) (hF' : ∀ i, F'.IsConeAt (N₀ i) (q i) (c i) (r i))
    (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h₁ : F₁.IsRelative F (interior K)ᶜ)
      (hW : ∀ x, 0 < W.time x → x ∈ (interior K)ᶜ),
      Nonempty (Puncture W₀ (h₁.ends W hW) j q K) ∧ W'.AreIsomorphic (h₁.ends W hW) G := by
  classical
  obtain ⟨U, b, hU, R, hR⟩ := h
  obtain ⟨T₁, F₁, h₁, hW, V, d, hp, hV, hVU⟩ :=
    p.exists_isRelative_of_isBundleMap h0 ht hT hF' hO hU
  obtain ⟨L, hL, -, hLK, hLF⟩ := h₁.exists_isIdentification
  have hLK' : L ⊆ K := (disjoint_compl_right_iff_subset.1 hLK).trans interior_subset
  have hK {x : M} (hx : x ∈ Kᶜ) : x ∈ O :=
    (hO x).2 fun i hi => hx (hi ▸ mem_of_mem_nhds (p.mem_nhds i))
  -- the given isomorphism off the points
  have hU' := (hU.trans_isIdentification hLF.symm).restrOpen p.isClosed.isOpen_compl
  let Ψ (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ K then V x else U x
  have hΨ {x : M} (hr : lift x ∈ (regular : Set (Cover I M))) : Ψ x = V x := by
    by_cases hx : x ∈ K
    exacts [if_pos hx, (if_neg hx).trans (hVU x hx hr).symm]
  obtain ⟨a, ha⟩ := exists_isBundleMap_of_forall_regular (F := F') (G := F₁) (j := .refl M) (U := Ψ)
    (fun x y z => by
      simp only [Ψ]
      split_ifs
      exacts [hV.map_mul x y z, hU.map_mul x y z]) fun x _ => by
    by_cases hx : x ∈ K
    · exact ⟨_, _, _, _, hV, mem_univ x, rfl, if_pos hx, fun y _ => ⟨mem_univ y, rfl, hΨ⟩⟩
    · exact ⟨_, _, _, _, hU', ⟨⟨hK hx, fun h => hx (hLK' h)⟩, hx⟩, rfl, if_neg hx, fun y hy =>
        ⟨mem_univ y, rfl, fun _ => if_neg hy.2⟩⟩
  refine ⟨T₁, F₁, h₁, hW, hp, Ψ, a, ha, max R 0, fun k t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hR k t ((le_max_left _ _).trans_lt ht)
  refine ⟨h1, (congrArg (· ∈ G k) (funext fun y => if_neg fun h3 => ?_)).mpr h2⟩
  have h4 := W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map _).2
    ((le_max_right _ _).trans_lt ht))
  rw [h1 y] at h3
  exact ((le_max_right _ _).trans_lt (ht.trans_eq h4.symm)).not_ge (p.time_nonpos h3)

end FurtherProofs.Orbifold.QuaternionBundle.Ends
