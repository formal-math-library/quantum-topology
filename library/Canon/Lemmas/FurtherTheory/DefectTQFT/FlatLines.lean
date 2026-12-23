import Canon.Lemmas.DefectTQFT.HQFT.GradedLines
import Canon.Lemmas.DefectTQFT.StateSum.VecGEnds

/-!
# State sums of lines with flat holonomies

On a complex with flat holonomies `α`, for the untwisted lines of a finite group and on the edge `e`
only that of degree `(α e)⁻¹`, there is one colouring, and the state sum relative to ends with the
restricted holonomies is a unit times the weight of the vertices.

* `FurtherTheory.FlatLines.nonempty_unique_colouring`, `FurtherTheory.FlatLines.exists_eq`: for
  numbered lines.
* `FurtherTheory.FlatLines.nonempty_unique_gradedLines`,
  `FurtherTheory.FlatLines.exists_gradedLines_eq`: the same for the lines indexed by their degrees.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open DefectTQFT DefectTQFT.Lines

universe w v

noncomputable section

namespace FurtherTheory.FlatLines

variable {k : Type w} [Field k] {G : Type v} [Group G] [Finite G] {V U₀ U₁ : Type} [LinearOrder V]
  [Fintype V] [LinearOrder U₀] [Fintype U₀] [LinearOrder U₁] [Fintype U₁]
  {K : PreAbstractSimplicialComplex V} {K₀ : PreAbstractSimplicialComplex U₀}
  {K₁ : PreAbstractSimplicialComplex U₁} {α : K.OrdEdge → G} {α₀ : K₀.OrdEdge → G}
  {α₁ : K₁.OrdEdge → G}

section Numbered

variable {n : ℕ} (f : Fin n ≃ G) {A : K.OrdEdge → Finset (Fin n)}
  {A₀ : K₀.OrdEdge → Finset (Fin n)} {A₁ : K₁.OrdEdge → Finset (Fin n)}

omit [Fintype V] in
/-- With flat holonomies there is one colouring by lines of the inverse degrees. -/
theorem nonempty_unique_colouring
    (hα : ∀ t : K.OrdTriangle, α t.edge1 = α t.edge2 * α t.edge0)
    (hA : ∀ e i, i ∈ A e ↔ f i = (α e)⁻¹) : Nonempty (Unique (Colouring k (family k f) K A)) := by
  classical
  refine ⟨⟨⟨fun e => ⟨f.symm (α e)⁻¹, (hA _ _).2 (f.apply_symm_apply _)⟩, fun t => ⟨0, ?_⟩⟩,
    fun c => colouring_ext f fun e => ?_⟩⟩
  · refine lt_of_lt_of_eq Nat.zero_lt_one ((rank_eq k f _ _ _).trans (if_pos ?_)).symm
    simp only [Equiv.apply_symm_apply]
    rw [hα, mul_inv_rev]
  · exact ((hA _ _).1 (c.1 e).2).trans (f.apply_symm_apply _).symm

omit [Fintype U₀] in
/-- With flat holonomies that restrict to those of the ends the state sum is a unit times the
weight of the vertices. -/
theorem exists_eq
    (hα : ∀ t : K.OrdTriangle, α t.edge1 = α t.edge2 * α t.edge0)
    (hA : ∀ e i, i ∈ A e ↔ f i = (α e)⁻¹) (hA₀ : ∀ e i, i ∈ A₀ e ↔ f i = (α₀ e)⁻¹)
    (hA₁ : ∀ e i, i ∈ A₁ e ↔ f i = (α₁ e)⁻¹) {ι₀ : U₀ → V} {ι₁ : U₁ → V}
    (h₀ : ∀ (e : K₀.OrdEdge) (d : K.OrdEdge), d.1 = (ι₀ e.1.1, ι₀ e.1.2) → α d = α₀ e)
    (h₁ : ∀ (e : K₁.OrdEdge) (d : K.OrdEdge), d.1 = (ι₁ e.1.1, ι₁ e.1.2) → α d = α₁ e)
    (J₁ : Finset (Fin n)) (P : Set (Fin 4 → V)) (c₁ : Colouring k (family k f) K₁ A₁)
    (c₀ : Colouring k (family k f) K₀ A₀) :
    ∃ u : kˣ, relativeStateSum k (family k f) J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      (colourDim k (family k f) J₁)⁻¹ ^ (Fintype.card V - Fintype.card U₁) * u := by
  classical
  have : Finite K.OrdTetrahedron := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite K.OrdTetrahedron
  let := Fintype.ofFinite K.OrdTriangle
  obtain ⟨hu⟩ := nonempty_unique_colouring (k := k) f hα hA
  have hd : ∀ j : Fin n, StateSum.sphericalTrace k (family k f j :
      VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (𝟙 _) = 1 := fun j => by
    rw [StateSum.sphericalTrace_id, VecG.scalarDim_eq]
    simp
  refine ⟨∏ t, stateUnit f (default : Colouring k (family k f) K A) t ^ coefficient P t, ?_⟩
  unfold relativeStateSum
  refine congrArg _ ?_
  rw [Fintype.sum_unique, if_pos, finprod_tetrahedronWeight_lines,
    finprod_eq_one_of_forall_eq_one fun e => by rw [hd]; exact ite_self 1, mul_one]
  refine ⟨(restricts_iff f ι₀ _ _).2 fun e d hed => ?_,
    (restricts_iff f ι₁ _ _).2 fun e d hed => ?_⟩
  · exact ((hA _ _).1 (Subtype.prop _)).trans ((congrArg _ (h₀ e d hed)).trans
      ((hA₀ _ _).1 (c₀.1 e).2).symm)
  · exact ((hA _ _).1 (Subtype.prop _)).trans ((congrArg _ (h₁ e d hed)).trans
      ((hA₁ _ _).1 (c₁.1 e).2).symm)

end Numbered

/-- The numbering of the lines by their degrees. -/
def linesEquiv {n : ℕ} (f : Fin n ≃ G) : Fin n ≃ Σ _ : G, Fin 1 :=
  f.trans (Equiv.sigmaUnique G fun _ => Fin 1).symm

variable {A : K.OrdEdge → Finset (Σ _ : G, Fin 1)} {A₀ : K₀.OrdEdge → Finset (Σ _ : G, Fin 1)}
  {A₁ : K₁.OrdEdge → Finset (Σ _ : G, Fin 1)}

open Classical in
/-- The colourings by the lines with the degrees as labels are those with numbered lines. -/
def linesColouringEquiv {n : ℕ} (f : Fin n ≃ G) (A : K.OrdEdge → Finset (Σ _ : G, Fin 1)) :
    Colouring k (family k f) K (fun e => Finset.univ.filter fun i => linesEquiv f i ∈ A e) ≃
      Colouring k (gradedLines k 1) K A :=
  Colouring.reindex (gradedLines k 1) (linesEquiv f) fun e i => by simp

/-- With flat holonomies there is one colouring by lines of the inverse degrees. -/
theorem nonempty_unique_gradedLines
    (hα : ∀ t : K.OrdTriangle, α t.edge1 = α t.edge2 * α t.edge0)
    (hA : ∀ e j, j ∈ A e ↔ j.1 = (α e)⁻¹) :
    Nonempty (Unique (Colouring k (gradedLines k 1) K A)) := by
  classical
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin G
  obtain ⟨hu⟩ := nonempty_unique_colouring (k := k) f.symm hα
    (A := fun e => Finset.univ.filter fun i => linesEquiv f.symm i ∈ A e)
    fun e i => by simp [hA, linesEquiv]
  exact ⟨(linesColouringEquiv f.symm A).symm.unique⟩

/-- With flat holonomies that restrict to those of the ends the state sum is a unit times the
weight of the vertices. -/
theorem exists_gradedLines_eq
    (hα : ∀ t : K.OrdTriangle, α t.edge1 = α t.edge2 * α t.edge0)
    (hA : ∀ e j, j ∈ A e ↔ j.1 = (α e)⁻¹) (hA₀ : ∀ e j, j ∈ A₀ e ↔ j.1 = (α₀ e)⁻¹)
    (hA₁ : ∀ e j, j ∈ A₁ e ↔ j.1 = (α₁ e)⁻¹) {ι₀ : U₀ → V} {ι₁ : U₁ → V}
    (h₀ : ∀ (e : K₀.OrdEdge) (d : K.OrdEdge), d.1 = (ι₀ e.1.1, ι₀ e.1.2) → α d = α₀ e)
    (h₁ : ∀ (e : K₁.OrdEdge) (d : K.OrdEdge), d.1 = (ι₁ e.1.1, ι₁ e.1.2) → α d = α₁ e)
    (J₁ : Finset (Σ _ : G, Fin 1)) (P : Set (Fin 4 → V)) (c₁ : Colouring k (gradedLines k 1) K₁ A₁)
    (c₀ : Colouring k (gradedLines k 1) K₀ A₀) :
    ∃ u : kˣ, relativeStateSum k (gradedLines k 1) J₁ K A P K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      (colourDim k (gradedLines k 1) J₁)⁻¹ ^ (Fintype.card V - Fintype.card U₁) * u := by
  classical
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin G
  obtain ⟨c₀, rfl⟩ := (linesColouringEquiv f.symm A₀).surjective c₀
  obtain ⟨c₁, rfl⟩ := (linesColouringEquiv f.symm A₁).surjective c₁
  obtain ⟨u, hu⟩ := exists_eq (k := k) f.symm hα
    (A := fun e => Finset.univ.filter fun i => linesEquiv f.symm i ∈ A e)
    (fun e i => by simp [hA, linesEquiv]) (fun e i => by simp [hA₀, linesEquiv])
    (fun e i => by simp [hA₁, linesEquiv]) h₀ h₁
    (Finset.univ.filter fun i => linesEquiv f.symm i ∈ J₁) P c₁ c₀
  refine ⟨u, (relativeStateSum_reindex (gradedLines k 1) (linesEquiv f.symm) (by simp) (by simp)
    (by simp) (N := Finset.univ.filter fun i => linesEquiv f.symm i ∈ J₁) (fun j => by simp) P ι₀
    ι₁ c₁ c₀).trans (hu.trans (congrArg (fun d : k => d⁻¹ ^ _ * (u : k)) ?_))⟩
  unfold colourDim PivotalCategoryB.categoryDim
  rw [← finsum_comp_equiv ((linesEquiv f.symm).subtypeEquiv
    (p := (· ∈ Finset.univ.filter fun i => linesEquiv f.symm i ∈ J₁)) (q := (· ∈ J₁))
    fun j => by simp)]
  rfl

end FurtherTheory.FlatLines

end
