/-
The words of the differentials of a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ConormalChain
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DirectWords
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.WordCoefficients

/-!
# Words of differentials

The words in the differential of a chord are those of rigid discs.  For structures that converge
they are words of buildings of discs for the limit.

## Main results

* `KnotContact.IsFramedDifferential.hasBuilding`
* `KnotContact.StructureTendsto.eventually_hasBuilding_of_wordCoeff`
-/

open Filter Topology

noncomputable section

namespace KnotContact

/-- The words in the value of a count are those of its discs. -/
theorem DiscKind.Count.exists_of_wordCoeff_ne_zero {X Y : Type} {𝒟 : DiscKind X Y} (C : 𝒟.Count)
    {a : X} {w : List Y}
    (h : wordCoeff w (wordFree fibreScalar torusScalar (C.toDiscCount.value a)) ≠ 0) :
    ∃ i : C.index a, List.ofFn (𝒟.chord (C.disc i)) = w := by
  classical
  rw [C.wordCoeff_value] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, by_contra fun h => hi (if_neg h)⟩

/-- The words of a differential, if the letters of discs are those of buildings. -/
theorem IsFramedDifferential.hasBuilding {K K₀ : SpaceKnot} {J J₀ : Phase → Phase →L[ℝ] Phase}
    {r : ReebChord K₀ ≃ ReebChord K} {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (hd : IsFramedDifferential K J d)
    (h : ∀ (D : ConeDisc K J) (c : ReebChord K₀) (b : Fin D.arity → ReebChord K₀),
      D.positive = r c → (∀ i, D.negative i = r (b i)) → HasBuilding J₀ c (List.ofFn b))
    {c : ReebChord K} {w : List (ReebChord K)} (hw : wordCoeff w (d c) ≠ 0) :
    HasBuilding J₀ (r.symm c) (w.map r.symm) ∧ c.degree = (w.map ReebChord.degree).sum + 1 := by
  obtain ⟨D, rfl, hD, rfl⟩ : ∃ D : ConeDisc K J, D.positive = c ∧ D.IsRigid ∧
      List.ofFn D.negative = w := by
    obtain ⟨N, hN, cap, path, C, rfl⟩ := hd.exists_count
    obtain ⟨i, hi⟩ := C.exists_of_wordCoeff_ne_zero hw
    exact ⟨C.disc i, C.top_eq i, C.isRigid i, hi⟩
  rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  exact ⟨h D _ _ (by simp) fun j => by simp, hD⟩

/-- **The words of differentials for structures that converge** are those of buildings. -/
theorem StructureTendsto.eventually_hasBuilding_of_wordCoeff {K : SpaceKnot} {R : ℝ}
    {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
    (hJ : StructureTendsto R J J₀) (hJ₀ : IsAdmissible J₀)
    {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (hd : ∀ n, IsFramedDifferential K (J n) (d n)) :
    ∀ᶠ n in atTop, ∀ (c : ReebChord K) (w : List (ReebChord K)), wordCoeff w (d n c) ≠ 0 →
      HasBuilding J₀ c w ∧ c.degree = (w.map ReebChord.degree).sum + 1 := by
  obtain ⟨p, hp⟩ := (hd 0).1.transverse.1.hasMorseChords.exists_hasMorseLinkChords
  filter_upwards [hJ.eventually_hasBuilding (K := fun _ => K) (p := fun _ => p)
    (e := fun _ => .refl _) (fun m V hV => .of_forall fun _ _ => refl_mem_uniformity hV)
    tendsto_const_nhds (fun n => (hd n).1.admissible.1) hJ₀ hp
    ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ _ _ => rfl, fun _ _ => .rfl,
      fun _ _ => .rfl, fun _ _ => .rfl⟩] with n hn c w hw
  simpa using (hd n).hasBuilding (r := .refl _)
    (fun D c b hc hb => hn D c b (congrArg _ hc) fun i => congrArg _ (hb i)) hw

end KnotContact

end
