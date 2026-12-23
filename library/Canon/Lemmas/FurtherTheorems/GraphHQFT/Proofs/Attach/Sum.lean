/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Attach.Frozen
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Attach.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Degrees

/-!
# The state sum of a region with an attached system

A system of tetrahedra is attached to a region.  The state sum of the region with the other free
faces of the system is the one before, if the weights are related by the state sum of the system.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Attachment.colourDeg_old`, `colourDeg_new`: the degrees of the
  sides of the free faces.
* `FurtherTheorems.GraphHQFT.Region.Attachment.sum_eq`: the state sum.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Attachment

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {V : Type} [TopologicalSpace V] {B : Set V} {ι : Type}
  {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} {A : TetraSystem V B} {κ : Type}
  (h : Attachment P f φ A κ)

/-- Values on the space of a system, read on the attached system. -/
theorem extend_comp_place (T : (P.withTriangles f).System φ) {Z : Type*} (χ : T.Space → Z)
    (b : P.around.W → Z) : extend T.place χ b ∘ h.place = χ ∘ h.lift T := funext fun v =>
  (congrArg _ (h.place_lift T v)).symm.trans (T.isEmbedding.injective.extend_apply _ _ _)

section Degrees

variable (hA : A.IsGlued) {T : (P.withTriangles f).System φ} {a : Fin A.card × Fin 4} {m : Fin 3}
  {g : G}

include hA

theorem colourDeg_eq_deg {y z : T.Space} (p : Path y z) (hp : ∀ s, T.place (p s) =
    h.place (faceMapping A a (edgeCurve (m.succAbove 1) (m.succAbove 0) s))) :
    colourDeg (T.degree.comap (h.lift T)) A (faceMapping A a (sideMiddlePoint m)) =
      T.degree.deg p := by
  obtain ⟨u, v, r, hr, e⟩ := exists_colourDeg_eq_deg hA (T.degree.comap (h.lift T)) a m
  rw [e]
  refine T.degree.deg_eq_of_apply_eq (r.map (h.lift T).continuous) p fun s => ?_
  exact T.isEmbedding.injective ((h.place_lift T (r s)).trans
    ((congrArg h.place (hr s)).trans (hp s).symm))

/-- **The sides of the new triangles** have their degrees in the region. -/
theorem colourDeg_new (hP' : (P.withTriangles f).IsProper) {j : ι}
    (hg : (P.withTriangles f).IsSideDegree φ j m g)
    (hj : ∀ q, f j q = h.place (faceMapping A a q)) :
    colourDeg (T.degree.comap (h.lift T)) A (faceMapping A a (sideMiddlePoint m)) = g := by
  obtain ⟨u, v, r, hr, e⟩ := T.colourDeg_eq_deg hP' j m
  obtain ⟨z, hz⟩ := T.range_place.ge (hP'.face_mem j (sideMiddlePoint m))
  rw [← hg T z hz, e z hz]
  exact h.colourDeg_eq_deg hA r fun s => (hr s).trans (hj _)

/-- **The sides of the triangles where the system is attached** have their degrees before the region
is moved. -/
theorem colourDeg_old (hP : P.IsRegular) (hT : ∀ z, T.gauge z = 1) {c : κ}
    (hg : P.IsSideDegree φ (h.first c) m g) :
    colourDeg (T.degree.comap (h.lift T)) A (faceMapping A (h.second c) (sideMiddlePoint m)) =
      g := by
  have hc : Continuous (faceMapping A (h.second c)) :=
    (A.cell _).continuous.comp (stdSimplex.continuous_map _)
  let r := ((edgeCurve (m.succAbove 1) (m.succAbove 0)).map hc).map (h.lift T).continuous
  have hr : ∀ s, T.place (r s) = h.place (faceMapping A (h.second c)
      (edgeCurve (m.succAbove 1) (m.succAbove 0) s)) := fun s => h.place_lift T _
  rw [h.colourDeg_eq_deg hA r hr]
  exact h.move.deg_eq_of_isSideDegree hP hg T hT r fun s => (hr s).trans (h.face_eq c _)

end Degrees

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [Nonempty R.Label] [Fintype κ]

/-- **The state sum of a region with an attached system.**  The weight `Ψ` sees the labels and
states of the region, once it is moved, and those of the system.  With the values on the attached
faces frozen the state sum of the system makes the weight `Ψ₀` of it. -/
theorem sum_eq (hP : P.IsRegular) (hP' : (P.withTriangles f).IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hA : A.IsGlued)
    (hs : ∀ (S : P.System φ) c b, S.system.mate b = none →
      (∀ q, S.place (faceMapping S.system b q) = P.face (h.first c) q) →
        A.outgoing (h.second c) = !S.system.outgoing b)
    {d : κ → Fin 3 → G} (hd : ∀ c m, P.IsSideDegree φ (h.first c) m (d c m))
    {tri : κ → C(stdSimplex ℝ (Fin 3), V)} (htri : ∀ c q, tri c q = faceMapping A (h.second c) q)
    {Ψ Ψ₀ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : (P.withTriangles f).IsWeight R Ψ)
    (hΨ₀ : P.IsWeight R Ψ₀)
    {Φ : (P.around.W → R.Label) → (P.around.W → ℕ) → (V → R.Label) → (V → ℕ) → k}
    (hΦ₁ : ∀ μ r, P.IsWeight R fun χ s => Φ χ s μ r)
    (hΦ₂ : ∀ χ s ⦃μ μ' r r'⦄, EqOn μ μ' ↑A.edgeCentres → EqOn r r' ↑A.faceCentres →
      Φ χ s μ r = Φ χ s μ' r')
    (hΦ : ∀ χ s, Ψ χ s = Φ (χ ∘ h.move.map) (s ∘ h.move.map) (χ ∘ h.place) (s ∘ h.place))
    (hK : ∀ T : (P.withTriangles f).System φ, (∀ z, T.gauge z = 1) → ∀ χ s (c : Colouring tri d R),
      (∀ i m, χ (P.face (h.first i) (sideMiddlePoint m)) = c.label i m) →
      (∀ i, s (P.face (h.first i) stdSimplex.barycenter) = c.state i) →
      c.norm * systemSumWith (T.degree.comap (h.lift T)) A R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) (fun μ r =>
          (if (∀ i m, μ (tri i (sideMiddlePoint m)) = c.label i m) ∧
            ∀ i, r (tri i stdSimplex.barycenter) = c.state i then 1 else 0) * Φ χ s μ r) =
        Ψ₀ χ s) :
    (P.withTriangles f).sum φ R Ψ = P.sum φ R Ψ₀ := by
  obtain ⟨T, hT⟩ := hP'.exists_system φ
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨U, e, hU₀, hU₁, hU, hcycle, hfree⟩ := h.exists_union S T hP.isProper hA (hs S) hP'
  let S' : (P.withTriangles f).System φ :=
    { T with
      system := U
      isGlued := hU
      isLocalCycleAt := hcycle
      mem_freeFaces := hfree }
  rw [sum_eq_value hP' hγ hc S' hΨ, sum_eq_value hP hγ hc (h.move.pull S T hT) hΨ₀]
  set i := h.move.lift S T
  set j := h.lift T
  have hi : Injective i := h.move.injective_lift S T
  -- the cells of both parts
  have hcell : ∀ t y, U.cell (e (.inl (imageIndex (fun _ : Unit => A) ⟨(), t⟩))) y =
      j (A.cell t y) := fun t y => (hU₀.cell_eq _ y).trans (h.cell_image S T hP.isProper t y)
  have hUE : ∀ v ∈ A.edgeCentres, j v ∈ U.edgeCentres := fun v hv => by
    obtain ⟨t, a, b, hab, rfl⟩ := A.mem_edgeCentres.1 hv
    exact U.mem_edgeCentres.2 ⟨_, a, b, hab, hcell t _⟩
  have hUF : ∀ v ∈ A.faceCentres, j v ∈ U.faceCentres := fun v hv => by
    obtain ⟨t, l, rfl⟩ := A.mem_faceCentres.1 hv
    exact U.mem_faceCentres.2 ⟨_, l, hcell t _⟩
  have hUV : ∀ v ∈ A.vertexPoints, j v ∈ U.vertexPoints := fun v hv => by
    obtain ⟨t, l, rfl⟩ := A.mem_vertexPoints.1 hv
    exact U.mem_vertexPoints.2 ⟨_, l, hcell t _⟩
  have hcentres : ∀ z, (i z ∈ U.edgeCentres → z ∈ S.system.edgeCentres) ∧
      (i z ∈ U.faceCentres → z ∈ S.system.faceCentres) ∧
        (i z ∈ U.vertexPoints → z ∈ S.system.vertexPoints) := fun z => by
    obtain ⟨t, y, hy⟩ := S.system.cell_surjective z
    exact mem_centres_of_cell_eq hU ((hU₁.cell_eq t y).trans (congrArg i hy)) hy
  -- the points where the parts meet
  obtain ⟨inner, hin⟩ : ∃ inner : Set V, inner = {v | ∃ c q, tri c q = v} := ⟨_, rfl⟩
  have hinner : ∀ {v}, v ∈ inner ↔ ∃ c q, faceMapping A (h.second c) q = v := fun {v} => by
    simp only [hin, mem_ofPred_eq, htri]
  have hmeet : ∀ c q, ∃ z, S.place z = P.face (h.first c) q ∧ i z = j (tri c q) := fun c q => by
    obtain ⟨z, hz⟩ := S.range_place.ge (hP.isProper.face_mem (h.first c) q)
    exact ⟨z, hz, (h.move_lift_eq_iff S T).2 (by rw [hz, htri, h.face_eq])⟩
  have himage : ∀ {v} {E : Finset S.Space}, (∀ z, i z = j v → z ∈ E) →
      (j v ∈ E.image i ↔ v ∈ inner) := fun {v E} hE => by
    constructor
    · intro hv
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hv
      exact hinner.2 (h.exists_of_map_eq _ (S.place_mem z) v ((h.move_lift_eq_iff S T).1 hz))
    · rintro hv
      rw [hin] at hv
      obtain ⟨c, q, rfl⟩ := hv
      obtain ⟨z, -, hz⟩ := hmeet c q
      exact Finset.mem_image.2 ⟨z, hE z hz, hz⟩
  have key := systemSumWith_union_collar R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
    (ρ := T.degree) (ρ₁ := T.degree.comap i) (h.isAlone S T hP.isProper) hA hU
    ((Equiv.sumComm _ _).trans e) hU₁ hU₀ (fun _ => rfl) hc
    (fun _ l _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ l) inner
    (fun v hv v' hj => (h.eq_or_of_place_eq v v' ((h.lift_eq_iff T).1 hj)).resolve_right
      fun hv' => hv (hinner.2 hv'))
    (fun v hv => himage fun z hz => (hcentres z).2.2 (hz ▸ hUV v hv))
    (fun v hv => himage fun z hz => (hcentres z).1 (hz ▸ hUE v hv))
    (fun v hv => himage fun z hz => (hcentres z).2.1 (hz ▸ hUF v hv))
    (Φ := fun χ s => Φ (extend S.place χ fun _ => Classical.arbitrary R.Label)
      (extend S.place s fun _ => 0))
    (fun χ χ' s s' hχ hs => funext₂ fun μ r => S.weight_congr hP.isProper (hΦ₁ μ r) hχ hs _ _)
    (fun χ s => hΦ₂ _ _) (fun χ v => extend i χ (fun _ => Classical.arbitrary R.Label) (j v))
    (fun s v => extend i s (fun _ => 0) (j v))
    (fun χ z _ v _ e => (congrArg _ e).trans (hi.extend_apply _ _ _))
    (fun s z _ v _ e => (congrArg _ e).trans (hi.extend_apply _ _ _))
  refine Eq.trans (congrArg (systemSumWith T.degree U R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1)))
      (funext₂ fun χ s => ?_)) (key.trans (systemSumWith_congr S.system (T.degree.comap i)
        _ _ _ _ _ _ (Ψ := fun χ s => Ψ₀ (extend S.place χ fun _ => Classical.arbitrary R.Label)
          (extend S.place s fun _ => 0)) fun χ s hχ hs' => ?_))
  · refine (hΦ _ _).trans ((h.move.weight_extend S T hP.isProper (hΦ₁ _ _) χ s _ _
      (fun _ => Classical.arbitrary R.Label) fun _ => 0).trans ?_)
    exact congrArg₂ (Φ _ _) (h.extend_comp_place T χ _) (h.extend_comp_place T s _)
  · set χ' : P.around.W → R.Label := extend S.place χ fun _ => Classical.arbitrary R.Label
    set s' : P.around.W → ℕ := extend S.place s fun _ => 0
    have hχ' : ∀ z, χ' (S.place z) = χ z := S.isEmbedding.injective.extend_apply _ _
    have hs'' : ∀ z, s' (S.place z) = s z := S.isEmbedding.injective.extend_apply _ _
    -- the colouring of the attached faces
    have hface := fun i' => S.exists_faceMapping_eq hP.isProper (h.first i')
    let c : Colouring tri d R := {
      label := fun i' m => χ' (P.face (h.first i') (sideMiddlePoint m))
      state := fun i' => s' (P.face (h.first i') stdSimplex.barycenter)
      label_mem := fun i' m => by
        obtain ⟨a, -, ha⟩ := hface i'
        rw [← ha, hχ', ← hd i' m (h.move.pull S T hT) _ (ha _)]
        exact hχ _ (faceMapping_side_mem S.system a m)
      label_eq := fun i' m j' n e => by
        refine congrArg χ' (h.move.injOn (hP.isProper.face_mem _ _) (hP.isProper.face_mem _ _) ?_)
        rw [← h.face_eq, ← h.face_eq, ← htri, ← htri, e]
      state_lt := fun i' => by
        obtain ⟨a, -, ha⟩ := hface i'
        have hs₁ := hs' _ (S.system.mem_faceCentres.2 ⟨a.1, a.2, rfl⟩)
        have e₁ := fun m => (edgeCentre_succAbove S.system a m).symm
        rw [stateSet_faceCentre, Finset.mem_range] at hs₁
        simp only [← ha, hχ', hs'', e₁]
        exact hs₁ }
    rw [← hK T hT χ' s' c (fun _ _ => rfl) fun _ => rfl, hin]
    refine c.collarKernel_eq hA htri hc (FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ) _
      (fun i' m => ?_) (hΦ₂ _ _) (fun i' m => ?_) fun i' => ?_
    · rw [htri]
      exact h.colourDeg_old hA hP hT (hd i' m)
    · obtain ⟨z, hz, e⟩ := hmeet i' (sideMiddlePoint m)
      rw [← e, hi.extend_apply, ← hχ', hz]
    · obtain ⟨z, hz, e⟩ := hmeet i' stdSimplex.barycenter
      rw [← e, hi.extend_apply, ← hs'', hz]

end FurtherTheorems.GraphHQFT.Region.Attachment

end
