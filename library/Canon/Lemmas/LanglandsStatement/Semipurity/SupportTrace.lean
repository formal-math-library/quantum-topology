import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# Extensions with supports only see the support

For a module zero off a closed subset, the extension by zero from a locally closed subset is the
one from its trace on that subset, so the extensions with supports in two subsets with the same
trace vanish together.

## Main results

* `Semipurity.subsingleton_ext_of_inter_eq`.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement

noncomputable section

namespace Semipurity

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {C : Set X.left}

omit [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- On a module zero off a closed subset restriction to the trace is invertible. -/
theorem nonempty_iso_extendByZero_inter (hC : IsClosed C)
    (h : IsZeroOn M ⟨Cᶜ, hC.isOpen_compl⟩) {Z : Set X.left} (hZ : IsLocallyClosed Z)
    (hR : IsLocallyClosed (Z ∩ C)) :
    Nonempty ((extendByZero hZ).obj M ≅ (extendByZero hR).obj M) := by
  have hO := hC.isOpen_compl
  have hY : IsLocallyClosed (Cᶜ ∩ Z) := hO.isLocallyClosed.inter hZ
  have e : Z ∩ C = Z \ Cᶜ := by rw [Set.sdiff_compl]
  obtain ⟨f, hf⟩ := exists_isCanonical_of_open hY hZ Set.inter_subset_right hO rfl M
  obtain ⟨g, hg⟩ := exists_isCanonical_of_closed hZ hR Set.inter_subset_left hO.isClosed_compl
    (by rw [compl_compl, Set.inter_comm]) M
  have hS := shortExact_of_isCanonical hf hg
    (Set.disjoint_left.2 fun x hx hx' => hx.1 hx'.2)
    (by rw [Set.inter_comm Cᶜ, Set.union_comm]; exact Set.inter_union_compl Z C)
  have : IsIso g :=
    hS.isIso_g_iff.2 (isZero_extendByZero_of_isZeroOn h hY Set.inter_subset_left)
  exact ⟨asIso g⟩

/-- **Subsets with one trace on the support have one vanishing of extensions with supports.** -/
theorem subsingleton_ext_of_inter_eq (hC : IsClosed C) (h : IsZeroOn M ⟨Cᶜ, hC.isOpen_compl⟩)
    {Z Z' : Set X.left} (hZ : IsLocallyClosed Z) (hZ' : IsLocallyClosed Z')
    (he : Z ∩ C = Z' ∩ C) (q : ℕ)
    [Subsingleton (Ext.{u} ((extendByZero hZ).obj M) N q)] :
    Subsingleton (Ext.{u} ((extendByZero hZ').obj M) N q) := by
  have hR : IsLocallyClosed (Z ∩ C) := hZ.inter hC.isLocallyClosed
  obtain ⟨a⟩ := nonempty_iso_extendByZero_inter hC h hZ hR
  obtain ⟨b⟩ := nonempty_iso_extendByZero_inter hC h hZ' (he ▸ hR)
  let φ : (extendByZero hZ').obj M ≅ (extendByZero hZ).obj M :=
    b ≪≫ (eqToIso (by congr 2; exact he.symm) ≪≫ a.symm)
  refine subsingleton_of_forall_eq 0 fun α => ?_
  rw [← Ext.mk₀_id_comp α, ← φ.hom_inv_id, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Subsingleton.elim ((Ext.mk₀ φ.inv).comp α (zero_add q)) 0,
    Ext.comp_zero]

end Semipurity
