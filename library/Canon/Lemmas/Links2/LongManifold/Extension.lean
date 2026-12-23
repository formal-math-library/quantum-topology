/-
Bordisms extended by half-infinite cylinders are structured families.
-/
import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Extension of a bordism by half-infinite cylinders

A morphism of the cobordism category is a product near its two ends, so with the half-infinite
products before and after it, it is a structured family over all times.

## Main results

* `CobordismProgram.CobObj.exists_upright`: the direction of time is tangent to `ℝ × M`.
* `CobordismProgram.Bordism.isStructuredFamily_extension`
-/

open Bundle HigherBord

namespace CobordismProgram

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l : ℕ} {A B : CobObj F E d l}

/-- Through each point of `ℝ × M` passes a tangent vector in the direction of time. -/
theorem CobObj.exists_upright {z : GraphInf F E 1 l} (hz : z ∈ A.cylinder) :
    ∃ w ∈ A.cylinder, w.1.1 = z.1.1 ∧ w.1.2.2 0 ≠ 0 := by
  obtain ⟨U, -, hs, r, M, f, -, -, hG⟩ := A.isFamily (graphParam z)
  obtain ⟨q, rfl⟩ := hG.ge ⟨hz, hs⟩
  have hv : ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ verticalSpace M q.1.1 := by
    have hγ : HasDerivAt (fun t : ℝ => q.1.1.toAmbient +
        t • ((0, (fun _ => 1), 0) : Ambient r 1 l)) (0, (fun _ => 1), 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((0, (fun _ => 1), 0) : Ambient r 1 l)).const_add q.1.1.toAmbient
    refine mem_tangentSpace_of_hasDerivAt hγ (by simp) (.of_forall fun t => ?_)
    obtain ⟨q', hq'⟩ := hG.ge ⟨A.translate_mem t _ hz, hs⟩
    have h : q'.1.1 = (q.1.1.1, (fun i => q.1.1.2.1 i + t), q.1.1.2.2) :=
      Total.toInf_injective (congrArg (fun y => y.1.1) hq')
    exact ⟨_, h ▸ q'.2.1, by ext <;> simp [Total.toAmbient]⟩
  exact ⟨_, (hG.le ⟨⟨(q.1.1, (0, fun _ => 1)), q.2.1, hv⟩, rfl⟩).1, rfl, one_ne_zero⟩

/-- A set that is the product with the incoming manifold before a bordism, the bordism between its
ends and the product with the outgoing manifold after it is a structured family. -/
theorem Bordism.isStructuredFamily_extension (W : Bordism A B) {G : Set (GraphInf F E 1 l)}
    (h₀ : ∀ z, graphTime z < A.time (graphParam z) → (z ∈ G ↔ z ∈ A.cylinder))
    (h : ∀ z, A.time (graphParam z) ≤ graphTime z → graphTime z ≤ B.time (graphParam z) →
      (z ∈ G ↔ z ∈ W.graph))
    (h₁ : ∀ z, B.time (graphParam z) < graphTime z → (z ∈ G ↔ z ∈ B.cylinder)) :
    IsStructuredFamily F E d Set.univ G := by
  obtain ⟨ε, hε, hpos, hl⟩ := W.collar_left
  obtain ⟨ε', hε', hpos', hr⟩ := W.collar_right
  have hA := A.continuous_time
  have hB := B.continuous_time
  have ht : Continuous fun q : (Fin 1 → ℝ) × ExtSimplex l => q.1 0 := by fun_prop
  let u : ExtSimplex l → ℝ := fun s => min (B.time s) (A.time s + ε s)
  let v : ExtSimplex l → ℝ := fun s => max (A.time s) (B.time s - ε' s)
  let Ω₀ : Set ((Fin 1 → ℝ) × ExtSimplex l) := {q | q.1 0 < u q.2}
  let Ω₁ : Set ((Fin 1 → ℝ) × ExtSimplex l) := {q | v q.2 < q.1 0}
  have hΩ₀ : IsOpen Ω₀ := isOpen_lt ht ((hB.min (hA.add hε)).comp continuous_snd)
  have hΩ₁ : IsOpen Ω₁ := isOpen_lt ((hA.max (hB.sub hε')).comp continuous_snd) ht
  have hΩ := isOpen_timeSlab hA hB
  have e₀ : G ∩ {z | z.1.1.2 ∈ Ω₀} = A.cylinder ∩ {z | z.1.1.2 ∈ Ω₀} := Set.ext fun z =>
    and_congr_left fun hz => by
      have hz' : graphTime z < u (graphParam z) := hz
      obtain ⟨hzB, hzA⟩ := lt_min_iff.1 hz'
      rcases lt_or_ge (graphTime z) (A.time (graphParam z)) with ht | ht
      · exact h₀ z ht
      · exact (h z ht hzB.le).trans (hl z ht hzA)
  have e : G ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time} =
      W.graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time} := Set.ext fun z =>
    and_congr_left fun hz => h z (le_of_lt hz.1) (le_of_lt hz.2)
  have e₁ : G ∩ {z | z.1.1.2 ∈ Ω₁} = B.cylinder ∩ {z | z.1.1.2 ∈ Ω₁} := Set.ext fun z =>
    and_congr_left fun hz => by
      have hz' : v (graphParam z) < graphTime z := hz
      obtain ⟨hzA, hzB⟩ := max_lt_iff.1 hz'
      rcases lt_or_ge (B.time (graphParam z)) (graphTime z) with ht | ht
      · exact h₁ z ht
      · exact (h z hzA.le ht).trans (hr z ht hzB)
  have hcov : Set.univ = (timeSlab A.time B.time ∪ Ω₀) ∪ Ω₁ := (Set.eq_univ_of_forall fun q => by
    rcases lt_or_ge (q.1 0) (u q.2) with h0 | h0
    · exact .inl (.inr h0)
    rcases lt_or_ge (v q.2) (q.1 0) with h1 | h1
    · exact .inr h1
    · exact .inl (.inl ⟨(lt_min (W.time_lt _) (by linarith [hpos q.2])).trans_le h0,
        h1.trans_lt (max_lt (W.time_lt _) (by linarith [hpos' q.2]))⟩)).symm
  have cut : ∀ {Ω Ω' : Set ((Fin 1 → ℝ) × ExtSimplex l)}, Ω ⊆ Ω' →
      ∀ G : Set (GraphInf F E 1 l),
        G ∩ {z | z.1.1.2 ∈ Ω'} ∩ {z | z.1.1.2 ∈ Ω} = G ∩ {z | z.1.1.2 ∈ Ω} := fun h G =>
    Set.ext fun z => ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, h hz.2⟩, hz.2⟩⟩
  rw [hcov]
  refine .union (hΩ.union hΩ₀) hΩ₁ ?_ ?_ fun z _ => hcov.le trivial
  · refine .union hΩ hΩ₀ ?_ ?_ fun z hz => hz.2
    · rw [cut Set.subset_union_left, e]
      exact W.isFamily
    · rw [cut Set.subset_union_right, e₀]
      exact A.isFamily.restrict hΩ₀ (Set.subset_univ _)
  · rw [e₁]
    exact B.isFamily.restrict hΩ₁ (Set.subset_univ _)

end CobordismProgram
