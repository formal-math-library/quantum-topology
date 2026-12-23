/-
Integral sutured Floer homology split along the relative Spin^c structures.
-/
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.Sutured.CountedSpinc

/-!
# The integral homology splits along the `Spin^c` structures

A counted class of disks joins generators with one structure.  So, for every path and every
coherent system, the signed complex of a set of generators that is a union of structures is the
sum of the complexes of these structures, and that of all generators is the sum of the complex of
such a set and that of the others.

## Main results

* `FarFloer.Sutured.signedCount_eq_zero_of_not_isGeneratorSpinc`: no count between two structures.
* `FarFloer.Sutured.nonempty_homology_equiv_directSum_spincHomology`: a union of structures.
* `FarFloer.Sutured.nonempty_homology_univ_equiv_prod`: such a union splits off.
-/

open scoped Manifold ContDiff DirectSum
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- Between generators of different structures the signed count is zero. -/
theorem signedCount_eq_zero_of_not_isGeneratorSpinc (J : T.Path) (or : T.Orientations)
    {x y : D.Generator} {s : γ.Spinc} (hx : D.IsGeneratorSpinc x s)
    (hy : ¬ D.IsGeneratorSpinc y s) : or.signedCount J.1 x y (D.IsCounted x y) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ => if_neg fun h => hy ((h.isGeneratorSpinc_iff s).1 hx)

/-- **A union of structures.**  If `G` consists of the generators whose structure satisfies `P`,
then its homology is the sum of the summands of these structures. -/
theorem nonempty_homology_equiv_directSum_spincHomology (J : T.Path) (or : T.Orientations)
    (G : Set D.Generator) (P : γ.Spinc → Prop)
    (hG : ∀ x s, D.IsGeneratorSpinc x s → (x ∈ G ↔ P s)) :
    Nonempty (T.homology J or G ≃+ ⨁ s : {s : γ.Spinc // P s}, T.spincHomology J or s.1) := by
  have := finite_generator (D := D)
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  have huniq : ∀ {x s}, D.IsGeneratorSpinc x s → cls x = s := fun h =>
    (D.existsUnique_isGeneratorSpinc _).unique (hcls _) h
  let c : ↥G → {s : γ.Spinc // P s} := fun x => ⟨cls x.1, (hG _ _ (hcls x.1)).1 x.2⟩
  let e : ∀ s : {s : γ.Spinc // P s},
      ↥{x : D.Generator | D.IsGeneratorSpinc x s.1} ≃ {x : ↥G // c x = s} := fun s =>
    { toFun := fun x => ⟨⟨x.1, (hG _ _ x.2).2 s.2⟩, Subtype.ext (huniq x.2)⟩
      invFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2 ▸ hcls x.1.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨E⟩ := FarFloer.nonempty_equiv_directSum_of_fibres c
    (fun x y : ↥G => or.signedCount J.1 x.1 y.1 (D.IsCounted x.1 y.1)) _ e fun x y hxy =>
      signedCount_eq_zero_of_not_isGeneratorSpinc J or (hcls x.1) fun hy =>
        hxy (Subtype.ext (huniq hy).symm)
  exact ⟨E.toAddEquiv⟩

/-- **A union of structures splits off.**  If `G` consists of the generators whose structure
satisfies `P`, then the homology of all generators is that of `G` times that of the others. -/
theorem nonempty_homology_univ_equiv_prod (J : T.Path) (or : T.Orientations)
    (G : Set D.Generator) (P : γ.Spinc → Prop)
    (hG : ∀ x s, D.IsGeneratorSpinc x s → (x ∈ G ↔ P s)) :
    Nonempty (T.homology J or univ ≃+ T.homology J or G × T.homology J or Gᶜ) := by
  classical
  have := finite_generator (D := D)
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  let H : Fin 2 → Set D.Generator := ![G, Gᶜ]
  let c : ↥(univ : Set D.Generator) → Fin 2 := fun x => if x.1 ∈ G then 0 else 1
  have hc : ∀ i (x : ↥(univ : Set D.Generator)), c x = i ↔ x.1 ∈ H i := fun i x => by
    fin_cases i <;> by_cases h : x.1 ∈ G <;> simp [c, H, h]
  let e : ∀ i, ↥(H i) ≃ {x : ↥(univ : Set D.Generator) // c x = i} := fun i =>
    { toFun := fun x => ⟨⟨x.1, trivial⟩, (hc i _).2 x.2⟩
      invFun := fun x => ⟨x.1.1, (hc i _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨E⟩ := FarFloer.nonempty_equiv_directSum_of_fibres c
    (fun x y : ↥(univ : Set D.Generator) => or.signedCount J.1 x.1 y.1 (D.IsCounted x.1 y.1)) _ e
    fun x y hxy => signedCount_eq_zero_of_not_isGeneratorSpinc J or (hcls x.1) fun hy => hxy (by
      simp only [c, hG _ _ (hcls x.1), hG _ _ hy])
  let F := fun i => T.homology J or (H i)
  let E' : T.homology J or univ ≃+ ⨁ i, F i := E.toAddEquiv
  exact ⟨E'.trans ((DirectSum.linearEquivFunOnFintype ℤ (Fin 2) fun i => F i).toAddEquiv.trans
    (LinearEquiv.piFinTwo ℤ fun i => F i).toAddEquiv)⟩

end FarFloer.Sutured

end
