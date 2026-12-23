/-
Change invariant values of fillings on topological triangulations.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.FillingsFull
import Canon.Lemmas.FurtherProofs.HQFTComparison.Proofs.DegreeInvariance

/-!
# The value of a filling on every triangulation with its marks

A change invariant quantity of triangulations of a cobordism takes the value of a filling on every
triangulation, of class `C¹` or not, which has the marks of the filling as its boundary, in their
order, with the fundamental signs and with paths that restrict to those of the marks.

## Main results

* `FieldTheoryResults.HQFTComparison.eq_filling_of_isChangeInvariant`: the equality.
-/

open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT
open DefectTQFT.SurgeryHQFT (cobordismBordism cobordismBordism_inCollar cobordismBordism_outCollar)
open HQFT.StateSum
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.HQFTComparison

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  (conc : FundamentalGroup.Concat X x ≃* G) {W : HQFT.XCobordism.{0} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} {α : Sort*}
  {v : ∀ T : TriangulationB W.W, (T.Simplex 3 → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

open Classical in
/-- **The value of a filling on topological triangulations with its marks.** -/
theorem eq_filling_of_isChangeInvariant
    (hv : IsChangeInvariant (d := 2) W.orientation.toOrientation v) (F : Filling W m₀ m₁)
    {T : TriangulationB W.W} {ε : T.Simplex 3 → ℤˣ}
    (hε : IsFundamentalCycle W.orientation.toOrientation (T.signedChain ε))
    {κ₀ : Fin m₀.T.numVertices → Fin T.numVertices}
    {κ₁ : Fin m₁.T.numVertices → Fin T.numVertices}
    (hκ : Injective (Fin.addCases (motive := fun _ => Fin T.numVertices) κ₀ κ₁))
    (hfull : ∀ s, s.image (Fin.addCases (motive := fun _ => Fin T.numVertices) κ₀ κ₁) ∈ T.faces ↔
      s ∈ (m₀.T.sum m₁.T).faces)
    (hlt₀ : ∀ a b, a < b → {a, b} ∈ m₀.T.faces → κ₀ a < κ₀ b)
    (hlt₁ : ∀ a b, a < b → {a, b} ∈ m₁.T.faces → κ₁ a < κ₁ b)
    (apply₀ : ∀ (y : m₀.T.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ u, (y' : Fin T.numVertices → ℝ) (κ₀ u) = (y : Fin m₀.T.numVertices → ℝ) u) →
        T.toHomeomorph y' = W.incl₀ (m₀.T.toHomeomorph y))
    (apply₁ : ∀ (y : m₁.T.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ u, (y' : Fin T.numVertices → ℝ) (κ₁ u) = (y : Fin m₁.T.numVertices → ℝ) u) →
        T.toHomeomorph y' = W.incl₁ (m₁.T.toHomeomorph y))
    (γ : ∀ a, Path (W.charMap (T.vertex a)) x)
    (path₀ : ∀ u, ∃ h : W.xBase₀.charMap (m₀.T.vertex u) = W.charMap (T.vertex (κ₀ u)),
      ((γ (κ₀ u)).cast h rfl).Homotopic (m₀.path u))
    (path₁ : ∀ u, ∃ h : W.xBase₁.charMap (m₁.T.vertex u) = W.charMap (T.vertex (κ₁ u)),
      ((γ (κ₁ u)).cast h rfl).Homotopic (m₁.path u)) :
    v T ε (edgeDegree conc T W.charMap γ) = v F.T F.sign (F.deg conc) := by
  obtain ⟨F₁, hF₁, e₁⟩ := F.exists_isFull conc hv
  rw [← e₁]
  set κ : Fin (m₀.T.numVertices + m₁.T.numVertices) → Fin T.numVertices :=
    Fin.addCases (motive := fun _ => Fin T.numVertices) κ₀ κ₁ with hκdef
  have hκ₀ : ∀ u, κ (Fin.castAdd _ u) = κ₀ u := fun u => Fin.addCases_left u
  have hκ₁ : ∀ u, κ (Fin.natAdd _ u) = κ₁ u := fun u => Fin.addCases_right u
  rcases isEmpty_or_nonempty W.W with hW | hW
  · obtain rfl : T = F₁.T := FieldTheoryResults.Orbifold.eq_of_isEmpty T F₁.T
    have : IsEmpty (Fin F₁.T.numVertices) := ⟨fun i => isEmptyElim (F₁.T.vertex i)⟩
    have : IsEmpty (F₁.T.Simplex 3) := ⟨fun s => isEmptyElim (F₁.T.vertex (s.vertex 0))⟩
    exact congrArg₂ (v F₁.T) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  let Wb := cobordismBordism W
  have : Nonempty Wb.carrier := hW
  have happly : ∀ (y : (m₀.T.sum m₁.T).complex.stdRealization) (z : T.complex.stdRealization),
      (∀ u, (z : Fin T.numVertices → ℝ) (κ u) = y.1 u) → T.toHomeomorph z =
        DefectTQFT.elimCollar Wb.inCollar Wb.outCollar
          (halfLineMk 0, (m₀.T.sum m₁.T).toHomeomorph y) := by
    intro y z h
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
    rcases (m₀.T.mem_sum_faces m₁.T).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · let p : m₀.T.complex.stdRealization :=
        ⟨_, mem_iUnion₂.2 ⟨t, ht, (comp_mem_closedFace_image (Fin.castAdd_injective _ _) hy).1⟩⟩
      rw [m₀.T.sum_toHomeomorph_of_castAdd m₁.T p y fun u => rfl]
      exact (apply₀ p z fun u => (congrArg z.1 (hκ₀ u).symm).trans (h _)).trans
        (cobordismBordism_inCollar W _).symm
    · let p : m₁.T.complex.stdRealization :=
        ⟨_, mem_iUnion₂.2 ⟨t, ht, (comp_mem_closedFace_image (Fin.natAdd_injective _ _) hy).1⟩⟩
      rw [m₀.T.sum_toHomeomorph_of_natAdd m₁.T p y fun u => rfl]
      exact (apply₁ p z fun u => (congrArg z.1 (hκ₁ u).symm).trans (h _)).trans
        (cobordismBordism_outCollar W _).symm
  refine eq_of_endsVertex_degrees (W := Wb) (v := v) conc hv
    (isOfClass_sum m₀.isOfClass m₁.isOfClass) F₁.isOfClass F₁.injective_baseVertex hκ
    (fun s => ⟨hF₁ s, F₁.image_baseVertex_mem⟩) hfull F₁.apply_baseVertex happly
    (fun u w huw hlt => ?_) F₁.isFundamentalCycle hε W.charMap F₁.path γ fun u => ?_
  · -- the order on the edges of the marks
    rcases (m₀.T.mem_sum_faces m₁.T).1 huw with ⟨t, ht, et⟩ | ⟨t, ht, et⟩
    all_goals
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (et.symm ▸ Finset.mem_insert_self u {w})
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1
        (et.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      have hab : ({a, b} : Finset _) ⊆ t :=
        Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
    · have hf := m₀.T.down_closed _ ht _ hab (Finset.insert_nonempty _ _)
      rw [hκ₀, hκ₀]
      simp only [Filling.baseVertex_castAdd] at hlt
      rcases lt_trichotomy a b with h | rfl | h
      · exact hlt₀ a b h hf
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (F₁.lt₀ b a h (Finset.pair_comm a b ▸ hf)) hlt.not_gt
    · have hf := m₁.T.down_closed _ ht _ hab (Finset.insert_nonempty _ _)
      rw [hκ₁, hκ₁]
      simp only [Filling.baseVertex_natAdd] at hlt
      rcases lt_trichotomy a b with h | rfl | h
      · exact hlt₁ a b h hf
      · exact absurd hlt (lt_irrefl _)
      · exact absurd (F₁.lt₁ b a h (Finset.pair_comm a b ▸ hf)) hlt.not_gt
  · -- the paths on the marks
    induction u using Fin.addCases with
    | left a =>
      rw [F₁.baseVertex_castAdd, hκ₀]
      have hinj₀ : Injective κ₀ := fun i j e =>
        Fin.castAdd_injective _ _ (hκ ((hκ₀ i).trans (e.trans (hκ₀ j).symm)))
      have e : F₁.T.vertex (F₁.ι₀ a) = T.vertex (κ₀ a) :=
        (vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) F₁.apply₀
          F₁.injective₀ a).trans (vertex_eq_apply
            (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) apply₀ hinj₀ a).symm
      exact ⟨e, holonomy_cast_refl conc _ e (F₁.path₀ a) (path₀ a)⟩
    | right a =>
      rw [F₁.baseVertex_natAdd, hκ₁]
      have hinj₁ : Injective κ₁ := fun i j e =>
        Fin.natAdd_injective _ _ (hκ ((hκ₁ i).trans (e.trans (hκ₁ j).symm)))
      have e : F₁.T.vertex (F₁.ι₁ a) = T.vertex (κ₁ a) :=
        (vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) F₁.apply₁
          F₁.injective₁ a).trans (vertex_eq_apply
            (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) apply₁ hinj₁ a).symm
      exact ⟨e, holonomy_cast_refl conc _ e (F₁.path₁ a) (path₁ a)⟩

end FieldTheoryResults.HQFTComparison

end
