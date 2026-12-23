/-
Complete continuous coordinates of the positive representations of the model group.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.AttractingFlag
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveTwist
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ReadBack
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ReadContinuity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.ArcFrame

/-!
# The coordinates of positive representations

The flags of a positive representation at the vertices of the polygon of a model give a point of
the cell.  It is continuous, constant on conjugacy classes, gives the representation back up to
conjugation, and reads the point of a representation of the cell back.

## Main definitions and statements

* `GarsideBaxter.HigherTeichmuller.IsPositiveMapOf.translate`: the map of a conjugate.
* `GarsideBaxter.HigherTeichmuller.cellCoord`: the coordinates.
* `GarsideBaxter.HigherTeichmuller.exists_cellCoord`: their properties.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {r m : ℕ}

/-- A translate of an equivariant positive map belongs to the conjugate. -/
theorem IsPositiveMapOf.translate {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}
    {σ σ' : Γ →* RealPGL m} {Ψ : ℙ ℝ (Fin 2 → ℝ) → RealFlag m} (h : IsPositiveMapOf ρ₀ σ Ψ)
    (g : GL (Fin m) ℝ)
    (hσ : ∀ γ, pglHom σ' γ = ProjGenLinGroup.mk g * pglHom σ γ * (ProjGenLinGroup.mk g)⁻¹) :
    IsPositiveMapOf ρ₀ σ' fun y => g • Ψ y := by
  refine ⟨fun γ N A hN hA y hy => ?_, fun n y hn hy hord =>
    IsPositiveTuple.smul (h.2 n y hn hy hord) g⟩
  have e := h.map_smul γ hy
  rw [← hN, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk] at e
  show ProjGenLinGroup.mk g • Ψ (N • y) = ProjGenLinGroup.mk A • ProjGenLinGroup.mk g • Ψ y
  rw [e, show ProjGenLinGroup.mk A = pglHom σ' γ from hA, hσ, mul_smul, mul_smul, inv_smul_smul]

variable (M : PolygonModel r)

/-- The homomorphism of a point of the space of positive representations. -/
def readHom (f : RepSubspace (IsPositiveRep (m := m) M.hol)) : CellGroup r →* RealPGL m :=
  f.2.choose

/-- The homomorphism of a point has the values of the point. -/
theorem coe_readHom (f : RepSubspace (IsPositiveRep (m := m) M.hol)) : ⇑(readHom M f) = f.1 :=
  f.2.choose_spec.2

/-- An equivariant positive map of a positive representation; on the endpoints it is the only
one. -/
def readMap (f : RepSubspace (IsPositiveRep (m := m) M.hol)) :
    ℙ ℝ (Fin 2 → ℝ) → RealFlag m :=
  (isPositiveRep_iff.1 f.2.choose_spec.1).choose

/-- The chosen map is positive and equivariant. -/
theorem isPositiveMapOf_readMap (f : RepSubspace (IsPositiveRep (m := m) M.hol)) :
    IsPositiveMapOf M.hol (readHom M f) (readMap M f) :=
  (isPositiveRep_iff.1 f.2.choose_spec.1).choose_spec

variable {M} {C : Set SL(2, ℝ)} (hm : 0 < m) (hC : IsCompact C)
  (hcov : ∀ e : SL(2, ℝ), ∃ (γ : CellGroup r) (N : SL(2, ℝ)),
    (N : PSL(2, ℝ)) = M.hol γ ∧ N⁻¹ * e ∈ C)
  (htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1)

/-- **The coordinates of a positive representation.** -/
def cellCoord (f : RepSubspace (IsPositiveRep (m := m) M.hol)) : CellParam r m :=
  ⟨⟨readCoord (readMap M f ∘ M.vertex) (pglHom (readHom M f)),
      (isPositiveMapOf_readMap M f).isGapPoint_readCoord hm hC hcov htf⟩,
    twistCoord (readMap M f ∘ M.vertex) (pglHom (readHom M f))⟩

/-- The coordinates are invariant under conjugation. -/
theorem cellCoord_conj (f f' : RepSubspace (IsPositiveRep (m := m) M.hol))
    (hg : ∃ g : RealPGL m, ∀ γ, f'.1 γ = g * f.1 γ * g⁻¹) :
    cellCoord hm hC hcov htf f' = cellCoord hm hC hcov htf f := by
  obtain ⟨g, hg⟩ := hg
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have h := isPositiveMapOf_readMap M f
  have h' := isPositiveMapOf_readMap M f'
  have hσ : ∀ γ, pglHom (readHom M f') γ =
      ProjGenLinGroup.mk A * pglHom (readHom M f) γ * (ProjGenLinGroup.mk A)⁻¹ := fun γ => by
    show readHom M f' γ = (A : RealPGL m) * readHom M f γ * (A : RealPGL m)⁻¹
    rw [coe_readHom, coe_readHom]
    exact hg γ
  have ht := h.translate A hσ
  have hG : ∀ j, (readMap M f' ∘ M.vertex) j =
      ProjGenLinGroup.mk A • (readMap M f ∘ M.vertex) j := fun j =>
    eqOn_geodesicEndpoints hC hcov h'.1 h'.2 ht.1 ht.2 (M.vertex_mem j)
  refine Prod.ext (Subtype.ext (readCoord_translate hG hσ)) ?_
  exact twistCoord_translate hm hG hσ h.isGenericTriple_marked.1 h.isGenericTriple_marked.2

/-- A positive representation is conjugate to that of its coordinates. -/
theorem exists_conj_cellCoord (f : RepSubspace (IsPositiveRep (m := m) M.hol)) :
    ∃ g : RealPGL m, ∀ γ, f.1 γ = g * cellHom (cellCoord hm hC hcov htf f) γ * g⁻¹ := by
  obtain ⟨-, -, -, A, hA⟩ := (isPositiveMapOf_readMap M f).exists_conj_cellHom hm hC hcov htf
  refine ⟨A, fun γ => ?_⟩
  rw [← coe_readHom M f]
  exact hA γ

/-- The coordinates of the representation of a point are the point. -/
theorem cellCoord_cellHom (c : CellParam r m) (h : IsPositiveRep M.hol (cellHom c)) :
    cellCoord hm hC hcov htf ⟨cellHom c, cellHom c, h, rfl⟩ = c := by
  set f : RepSubspace (IsPositiveRep (m := m) M.hol) := ⟨cellHom c, cellHom c, h, rfl⟩
  have e : readHom M f = cellHom c := DFunLike.coe_injective (coe_readHom M f)
  have hΨ : IsPositiveMapOf M.hol (cellHom c) (readMap M f) := e ▸ isPositiveMapOf_readMap M f
  refine Prod.ext (Subtype.ext ?_) ?_
  · show readCoord _ (pglHom (readHom M f)) = _
    rw [e]
    exact hΨ.readCoord_cellHom hm hC hcov htf
  · show twistCoord _ (pglHom (readHom M f)) = _
    rw [e]
    exact hΨ.twistCoord_cellHom hm hC hcov htf

/-- The coordinates are continuous. -/
theorem continuous_cellCoord : Continuous (cellCoord (M := M) (m := m) hm hC hcov htf) := by
  have hf : ∀ γ, Continuous fun f : RepSubspace (IsPositiveRep (m := m) M.hol) =>
      readHom M f γ := fun γ => by
    simp only [coe_readHom]
    exact (continuous_apply γ).comp continuous_subtype_val
  have hΨc : ∀ x ∈ geodesicEndpoints M.hol,
      Continuous fun f : RepSubspace (IsPositiveRep (m := m) M.hol) => readMap M f x := fun x hx =>
    continuous_positiveMap M.isDiscreteFaithful hC hcov hf
      (fun f => (isPositiveMapOf_readMap M f).1) (fun f => (isPositiveMapOf_readMap M f).2) hx
  refine Continuous.prodMk ((continuous_readCoord (isPositiveMapOf_readMap M) hf hΨc).subtype_mk _)
    (continuous_iff_continuousAt.2 fun f => ?_)
  have h := isPositiveMapOf_readMap M f
  obtain ⟨hstart, hhalf, hcross, -⟩ := h.exists_conj_cellHom hm hC hcov htf
  exact continuousAt_twistCoord hm hf hΨc h.isGenericTriple_marked.1 h.isGenericTriple_marked.2
    hstart hhalf hcross

include hm hC hcov htf in
/-- **Complete continuous coordinates** of the positive representations of the model group. -/
theorem exists_cellCoord :
    ∃ coord : RepSubspace (IsPositiveRep (m := m) M.hol) → CellParam r m, Continuous coord ∧
      (∀ f f' : RepSubspace (IsPositiveRep (m := m) M.hol),
        (∃ g : RealPGL m, ∀ γ, f'.1 γ = g * f.1 γ * g⁻¹) → coord f' = coord f) ∧
      (∀ f : RepSubspace (IsPositiveRep (m := m) M.hol),
        ∃ g : RealPGL m, ∀ γ, f.1 γ = g * cellHom (coord f) γ * g⁻¹) ∧
      ∀ c (h : IsPositiveRep M.hol (cellHom c)), coord ⟨cellHom c, cellHom c, h, rfl⟩ = c :=
  ⟨cellCoord hm hC hcov htf, continuous_cellCoord hm hC hcov htf,
    cellCoord_conj hm hC hcov htf, exists_conj_cellCoord hm hC hcov htf,
    cellCoord_cellHom hm hC hcov htf⟩

end GarsideBaxter.HigherTeichmuller
