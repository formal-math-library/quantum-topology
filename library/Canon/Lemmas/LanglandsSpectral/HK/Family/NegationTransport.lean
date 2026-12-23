import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge

/-!
# Negation along equivalences of families of modules

In a family of modules on a space `P` with parameters in `V`, a loop of `P` that negates the
modules at a parameter negates them at every equivalent parameter, when the modules are single
ones.  For `V` the sheaves on a prestack this is `Prestack.IsNegatedBy.of_isInvertibleEdge`; the
proof is the same, with the family of sheaves replaced by an arbitrary one.

## Main results

* `LanglandsSpectral.isNegationEdge_of_isInvertibleEdge`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {P V : SSet.{u + 1}}

/-- **Negation along an equivalence of parameters**: a loop negating the modules at a parameter
negates those at an equivalent one. -/
theorem isNegationEdge_of_isInvertibleEdge (Φ : P ⊗ V ⟶ moduleFamily k) (α : P ⟶ DGAlgebra k)
    (hΦ : Φ ≫ moduleFamilyToAlgebra k = fst _ _ ≫ α) {e : P _⦋1⦌}
    (he : P.δ 0 e = P.δ 1 e) {F G : V _⦋0⦌} (h : Edge F G) (hi : V.IsInvertibleEdge h.edge)
    (hfin : (moduleFamilyToNFin k).app _ (Φ.app _ (P.σ 0 (P.δ 1 e), h.edge)) =
      NFin.σ 0 (NFin.pt.{u + 1} 1))
    (hF : IsNegationEdge (α.app _ (P.δ 1 e)) (Φ.app _ (P.δ 1 e, F))
      (Φ.app _ (e, V.σ 0 F))) :
    IsNegationEdge (α.app _ (P.δ 1 e)) (Φ.app _ (P.δ 1 e, G)) (Φ.app _ (e, V.σ 0 G)) := by
  obtain ⟨σ, hσR, h₂, h₁, h₀⟩ := hF
  let R := α.app _ (P.δ 1 e)
  have halg : α.app _ e = (DGAlgebra k).σ 0 R := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋1⦌))
      ((e, V.σ 0 F) : (P ⊗ V) _⦋1⦌)
    refine h.symm.trans ((congrArg ((moduleFamilyToAlgebra k).app _) h₂.symm).trans ?_)
    obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hσR
    refine (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hφ.symm).trans ?_)
    change (DGAlgebra k).map (SimplexCategory.δ 2).op ((DGAlgebra k).map φ.op R) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (SimplexCategory.δ 2 ≫ φ) (SimplexCategory.σ (0 : Fin 1))]
    rfl
  have := quasicategory_mod R
  let E : (Δ[1] : SSet.{u + 1}) ⟶ P := SSet.yonedaEquiv.symm e
  have hconst : E ≫ α = (SSet.const R : Δ[1] ⟶ DGAlgebra k) := by
    rw [SSet.yonedaEquiv_symm_comp, halg]
    exact (Equiv.symm_apply_eq _).2
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (DGAlgebra k).map φ.op R) (Subsingleton.elim _ _))
  let y := P.δ 1 e
  let Ψ : (Δ[1] : SSet.{u + 1}) ⊗ V ⟶ Mod R :=
    Subcomplex.lift (E ▷ _ ≫ Φ) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hΦ, whiskerRight_fst_assoc, hconst, SSet.comp_const]))
  let ψ : V ⟶ Mod R :=
    Subcomplex.lift (lift (SSet.const y) (𝟙 _) ≫ Φ) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hΦ, lift_fst_assoc, SSet.const_comp]))
  have hΨ : Ψ ≫ (Mod R).ι = E ▷ _ ≫ Φ := Subcomplex.lift_ι _ _
  have hψ : ψ ≫ (Mod R).ι = lift (SSet.const y) (𝟙 _) ≫ Φ := Subcomplex.lift_ι _ _
  have hend : ∀ i, E.app _ i = y → lift (SSet.const i) (𝟙 _) ≫ Ψ = ψ := fun i hi => by
    rw [← cancel_mono (Mod R).ι, Category.assoc, hΨ, hψ, lift_whiskerRight_assoc,
      SSet.const_comp, hi]
  obtain ⟨ma, mb, hma, hmb, hiso, hsq⟩ := exists_square_of_eq_ends Ψ ψ
    (hend _ (yonedaEquiv_symm_app_zero e))
    (hend _ ((yonedaEquiv_symm_app_one e).trans he)) h hi
  have hval : ∀ A : V _⦋0⦌, (ψ.app _ A).1 = Φ.app _ (y, A) := fun A =>
    congrArg (Φ.app _) (Prod.ext (InfinityCat.const_app_zero y A) rfl)
  have hloop : ∀ A : V _⦋0⦌,
      ((lift (𝟙 Δ[1]) (SSet.const A) ≫ Ψ).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))).1 =
        Φ.app _ (e, V.σ 0 A) := fun A =>
    congrArg (Φ.app _) (Prod.ext
      ((SSet.yonedaEquiv_comp (𝟙 _) E).symm.trans
        ((congrArg SSet.yonedaEquiv (Category.id_comp E)).trans (Equiv.apply_symm_apply _ e)))
      (const_app_one A (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))))
  have hfin' : (moduleFamilyToNFin k).app _ (h.map ψ).edge.1 = NFin.σ 0 (NFin.pt.{u + 1} 1) := by
    refine Eq.trans (congrArg ((moduleFamilyToNFin k).app _) ?_) hfin
    exact congrArg (Φ.app _) (Prod.ext (const_app_one y h.edge) rfl)
  obtain ⟨na, nb, hna, hnb, hn⟩ := exists_natural_negEdges (h.map ψ) hfin'
  obtain ⟨c⟩ := nonempty_compStruct_transfer (h.map ψ) hsq hn (Edge.CompStruct.mk ⟨σ, hσR⟩
    (Subtype.ext (h₂.trans ((hloop F).symm.trans (congrArg Subtype.val hma).symm)))
    (Subtype.ext (h₀.trans (congrArg _ (hval F).symm)))
    (Subtype.ext (h₁.trans ((congrArg (fun z : (moduleFamily k) _⦋0⦌ =>
      SemifreeTuple.negEdge (z.obj ⟨⟨0⟩⟩)) (hval F).symm).trans hna.symm))))
  exact ⟨c.simplex.1, c.simplex.2,
    (congrArg Subtype.val c.d₂).trans ((congrArg Subtype.val hmb).trans (hloop G)),
    (congrArg Subtype.val c.d₁).trans (hnb.trans (congrArg (fun z : (moduleFamily k) _⦋0⦌ =>
      SemifreeTuple.negEdge (z.obj ⟨⟨0⟩⟩)) (hval G))),
    (congrArg Subtype.val c.d₀).trans (congrArg ((moduleFamily k).σ 0) (hval G))⟩

/-- Negation along an equivalence of parameters, for the maps at the parameters. -/
theorem isNegationEdge_lift_const (Φ : P ⊗ V ⟶ moduleFamily k) (α : P ⟶ DGAlgebra k)
    (hΦ : Φ ≫ moduleFamilyToAlgebra k = fst _ _ ≫ α) {e : P _⦋1⦌}
    (he : P.δ 0 e = P.δ 1 e) {F G : V _⦋0⦌} (h : Edge F G) (hi : V.IsInvertibleEdge h.edge)
    (hfin : (moduleFamilyToNFin k).app _ (Φ.app _ (P.σ 0 (P.δ 1 e), h.edge)) =
      NFin.σ 0 (NFin.pt.{u + 1} 1))
    (hF : IsNegationEdge (α.app _ (P.δ 1 e)) ((lift (𝟙 P) (SSet.const F) ≫ Φ).app _ (P.δ 1 e))
      ((lift (𝟙 P) (SSet.const F) ≫ Φ).app _ e)) :
    IsNegationEdge (α.app _ (P.δ 1 e)) ((lift (𝟙 P) (SSet.const G) ≫ Φ).app _ (P.δ 1 e))
      ((lift (𝟙 P) (SSet.const G) ≫ Φ).app _ e) := by
  have h₀ : ∀ A : V _⦋0⦌,
      (lift (𝟙 P) (SSet.const A) ≫ Φ).app _ (P.δ 1 e) = Φ.app _ (P.δ 1 e, A) := fun A =>
    congrArg (Φ.app _) (Prod.ext rfl (InfinityCat.const_app_zero A (P.δ 1 e)))
  have h₁ : ∀ A : V _⦋0⦌, (lift (𝟙 P) (SSet.const A) ≫ Φ).app _ e = Φ.app _ (e, V.σ 0 A) :=
    fun A => congrArg (Φ.app _) (Prod.ext rfl (const_app_one A e))
  rw [h₀, h₁] at hF ⊢
  exact isNegationEdge_of_isInvertibleEdge Φ α hΦ he h hi hfin hF

end LanglandsSpectral
