/-
Four-orbifolds whose solutions see homology at their ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.GluedSpaces

/-!
# Four-orbifolds which see homology

The numbers modulo two of the solutions on a four-orbifold see homology at its ends, if they do not
vanish on some cycles and cocycles.  This is so for the cylinder over an orbifold with homology, it
is kept if two four-orbifolds are glued along a neck with one generator, and it excludes necks with
exact complexes.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.SeesHomology`

## Main results

* `FurtherProofs.Orbifold.IsDivision.seesHomology`: cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.SeesHomology.exists_glued`: **gluing**.
* `FurtherProofs.Orbifold.QuaternionBundle.SeesHomology.not_isExact`: **necks**.
-/

open scoped Manifold Quaternion
open Function Matrix Set

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

section

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

/-- The four-orbifold with the bundle `F` has ends, each of them in one of the sets `𝒞`, and the
numbers modulo two of its solutions do not vanish on some cycles and cocycles. -/
def QuaternionBundle.SeesHomology (F : QuaternionBundle T) (𝒞 : Set (Set M)) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : DecidableEq ι) (_ : DecidableEq κ)
    (N : ι → ModTwoSlice) (N' : κ → ModTwoSlice)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M)
    (m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (a : ∀ i, (N i).Generator → ZMod 2) (φ : ∀ k, (N' k).Generator → ZMod 2),
    IsMarkedSpace F e e' m m' ∧ (∀ i, (N i).IsCycle (a i)) ∧ (∀ k, (N' k).IsCocycle (φ k)) ∧
      F.SeesModTwo (fun i => e i) (fun k => e' k) m m' a φ ∧ (∀ i, ∃ C ∈ 𝒞, (e i).target ⊆ C) ∧
      ∀ k, ∃ C ∈ 𝒞, (e' k).target ⊆ C

variable {F : QuaternionBundle T} {𝒞 : Set (Set M)} {K : ModTwoSlice}
  {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M} {n} {U V : Set M}

/-- **Necks** of four-orbifolds which see homology are not exact. -/
theorem QuaternionBundle.SeesHomology.not_isExact [T2Space M] (h : F.SeesHomology 𝒞)
    (hc : IsMark F K c n) (hUV : InstantonKnot.Join.IsCut (fun _ : Unit => c) (fun k => k.elim :
      ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M) U V)
    (h𝒞 : ∀ C ∈ 𝒞, C ⊆ U \ c.target ∨ C ⊆ V \ c.target) : ¬ K.IsExact := fun hK => by
  obtain ⟨ι, κ, _, _, _, _, N, N', e, e', m, m', a, φ, hF, ha, hφ, hs, he, he'⟩ := h
  refine hF.not_seesModTwo hK hc hUV (fun i => ?_) (fun k => ?_) ha hφ hs
  · obtain ⟨C, hC, h1⟩ := he i
    exact (h𝒞 C hC).imp h1.trans h1.trans
  · obtain ⟨C, hC, h1⟩ := he' k
    exact (h𝒞 C hC).imp h1.trans h1.trans

end

/-- **Cylinders** over orbifolds with homology. -/
theorem IsDivision.seesHomology {N : ModTwoSlice} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T}
    {y : (datum N).Slice → Y} {m : (datum N).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hy : IsDivision (fun _ : Unit => N) F (fun _ => y) fun _ => m) (hN : ¬ N.IsExact) {b : ℝ}
    (hb : 0 ≤ b) : F.cylinder.SeesHomology {{z | z.1 < -b}, {z | b < z.1}} := by
  have := N.connectedSpace
  obtain ⟨a, φ, ha, hφ, h⟩ := N.exists_dotProduct_ne_zero hN
  have hY : HasIndexStep 2 (𝓡 3) Y :=
    ⟨by norm_num, hy.hasOrder fun _ => (SliceDatum.hasIndexStep _).hasOrder⟩
  obtain ⟨e, e', he, he', h1, h2, h3⟩ := (isTimed_refl F b).exists_isMarkedSpace hb hY.prod hy hy
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, _, _, e, e', _, _,
    fun _ => a, fun _ => φ, h3, fun _ => ha, fun _ => hφ, ?_, fun i => ⟨_, .inl rfl, h1 i⟩,
    fun k => ⟨_, .inr rfl, h2 k⟩⟩
  rw [funext fun i => funext (he i), funext fun k => funext (he' k)]
  exact seesModTwo_cylinder hy hb (fun _ => ha) (fun _ => hφ) h

section Gluing

variable {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁] [TopologicalSpace M₂] [T2Space M₂]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁ 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂ 4} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {K : ModTwoSlice} {c₁ : OpenPartialHomeomorph (ℝ × (datum K).Slice) M₁}
  {c₂ : OpenPartialHomeomorph (ℝ × (datum K).Slice) M₂} {n} {U₁ V₁ : Set M₁} {U₂ V₂ : Set M₂}
  {𝒞₁ : Set (Set M₁)} {𝒞₂ : Set (Set M₂)}

/-- **Two four-orbifolds which see homology are glued** along a neck with one generator: the part of
the first one before its neck `c₁`, and the part of the second one after its neck `c₂`. -/
theorem QuaternionBundle.SeesHomology.exists_glued (h₁ : F₁.SeesHomology 𝒞₁)
    (h₂ : F₂.SeesHomology 𝒞₂) (hc₁ : IsMark F₁ K c₁ n) (hc₂ : IsMark F₂ K c₂ n)
    (hUV₁ : InstantonKnot.Join.IsCut (fun _ : Unit => c₁) (fun k => k.elim :
      ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M₁) U₁ V₁)
    (hUV₂ : InstantonKnot.Join.IsCut (fun _ : Unit => c₂) (fun k => k.elim :
      ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M₂) U₂ V₂)
    (h𝒞₁ : ∀ C ∈ 𝒞₁, C ⊆ U₁ \ c₁.target) (h𝒞₂ : ∀ C ∈ 𝒞₂, C ⊆ V₂ \ c₂.target)
    -- each component of a stratum of the first part is unbounded
    (hs : ∀ V : Set M₁, (∀ x ∈ U₁ ∪ c₁.target, IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) V x) →
      (V ∩ (U₁ ∪ c₁.target)).Nonempty → ∀ D, IsCompact D → ¬ V ⊆ D)
    (hK : Nat.card K.Generator = 1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4)
      (F : QuaternionBundle T) (j₁ : OpenPartialHomeomorph M₁ M) (j₂ : OpenPartialHomeomorph M₂ M),
      j₁.source = U₁ ∪ c₁.target ∧ j₂.source = V₂ ∪ c₂.target ∧
      F₁.AgreesAlong F.toMetricBundle j₁ ∧ F₂.AgreesAlong F.toMetricBundle j₂ ∧
      j₁.target ∪ j₂.target = univ ∧ (∀ x ∈ j₁.source, ∀ y ∈ j₂.source,
        j₁ x = j₂ y ↔ ∃ p ∈ c₁.source, c₁ p = x ∧ c₂ p = y) ∧
      F.SeesHomology (image j₁ '' 𝒞₁ ∪ image j₂ '' 𝒞₂) := by
  obtain ⟨ι₁, κ₁, _, _, _, _, _, _, e₁, e₁', _, _, a₁, φ₁, hF₁, ha₁, hφ₁, hs₁, he₁, he₁'⟩ := h₁
  obtain ⟨ι₂, κ₂, _, _, _, _, _, _, e₂, e₂', _, _, a₂, φ₂, hF₂, ha₂, hφ₂, hs₂, he₂, he₂'⟩ := h₂
  have h3 {M : Type} {𝒞 : Set (Set M)} {B S : Set M} (h : ∃ C ∈ 𝒞, B ⊆ C) (h' : ∀ C ∈ 𝒞, C ⊆ S) :
      B ⊆ S := let ⟨C, hC, h4⟩ := h; h4.trans (h' C hC)
  obtain ⟨M, _, _, _, T, F, j₁, j₂, e, e', m, m', hj₁, hj₂, hF₁', hF₂', hM, hj, hel, her, hel',
    her', hF, hs'⟩ := hF₁.exists_glued hF₂ hc₁ hc₂ hUV₁ hUV₂ (fun i => h3 (he₁ i) h𝒞₁)
      (fun k => h3 (he₁' k) h𝒞₁) (fun i => h3 (he₂ i) h𝒞₂) (fun k => h3 (he₂' k) h𝒞₂)
      (fun V hV hne => by
        obtain ⟨y, hy, h4⟩ := not_subset.1 (hs V hV hne _ (hF₁.isCompact 0 le_rfl))
        simp only [notMem_compl_iff, mem_union, mem_iUnion] at h4
        refine ⟨y, hy, h4.imp (fun ⟨i, p, hp, hpy⟩ => ⟨i, ?_⟩) fun ⟨k, p, hp, hpy⟩ => ⟨k, ?_⟩⟩
        · exact hpy ▸ (e₁ i).map_source ((hF₁.source_incoming i).ge (by simpa using hp))
        · exact hpy ▸ (e₁' k).map_source ((hF₁.source_outgoing k).ge hp))
      hK ha₁ ha₂ hφ₁ hφ₂ hs₁ hs₂
  have h4 {Z M' : Type} [TopologicalSpace Z] [TopologicalSpace M'] {𝒞 : Set (Set M')}
      {e : OpenPartialHomeomorph Z M'} {j : OpenPartialHomeomorph M' M}
      (h : ∃ C ∈ 𝒞, e.target ⊆ C) : ∃ C ∈ image j '' 𝒞, (e.trans j).target ⊆ C := by
    obtain ⟨C, hC, h4⟩ := h
    exact ⟨_, mem_image_of_mem _ hC, fun x hx => ⟨_, h4 hx.2, j.right_inv hx.1⟩⟩
  refine ⟨M, _, ‹_›, _, T, F, j₁, j₂, hj₁, hj₂, hF₁', hF₂', hM, hj, ι₁ ⊕ ι₂, κ₁ ⊕ κ₂, inferInstance,
    inferInstance, inferInstance, inferInstance, _, _, e, e', m, m', _, _, hF, Sum.rec ha₁ ha₂,
    Sum.rec hφ₁ hφ₂, hs', ?_, ?_⟩
  · rintro (i | i)
    · obtain ⟨C, hC, h5⟩ := h4 (j := j₁) (he₁ i)
      exact ⟨C, .inl hC, hel i ▸ h5⟩
    · obtain ⟨C, hC, h5⟩ := h4 (j := j₂) (he₂ i)
      exact ⟨C, .inr hC, her i ▸ h5⟩
  · rintro (k | k)
    · obtain ⟨C, hC, h5⟩ := h4 (j := j₁) (he₁' k)
      exact ⟨C, .inl hC, hel' k ▸ h5⟩
    · obtain ⟨C, hC, h5⟩ := h4 (j := j₂) (he₂' k)
      exact ⟨C, .inr hC, her' k ▸ h5⟩

end Gluing

end FurtherProofs.Orbifold
