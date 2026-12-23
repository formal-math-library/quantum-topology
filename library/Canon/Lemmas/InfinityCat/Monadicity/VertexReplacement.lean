import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Replacing the values of a diagram by equivalent ones

A diagram in a quasicategory is naturally equivalent to one whose values at the vertices are any
prescribed vertices joined to the given ones by invertible edges.  So a full subcategory that
meets every class of equivalent vertices is equivalent to the whole.

## Main results

* `InfinityCat.exists_homotopy_of_components`: the homotopy with given components.
* `InfinityCat.exists_areNaturallyEquivalent_of_vertices`: the replacement.
* `InfinityCat.isEquivalence_fullSubcomplex_ι`: the consequence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X : SSet.{u}}

/-- A diagram is the end of a homotopy with any prescribed invertible components. -/
theorem exists_homotopy_of_components [Quasicategory X] (v : K ⟶ X)
    (y : K _⦋0⦌ → X _⦋0⦌) (e : ∀ k, Edge (y k) (v.app _ k))
    (he : ∀ k, IsInvertibleEdge (e k)) :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₁ ≫ H = v ∧ (∀ k, (ι₀ ≫ H).app _ k = y k) ∧
      ∀ k, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) = (e k).edge := by
  obtain ⟨h, hk⟩ := exists_homotopy_vertexSubcomplex fun k => SSet.yonedaEquiv.symm (e k).edge
  have hend : ∀ (k : K _⦋0⦌) (i : Fin 2),
      h.app _ ((⟨k, mem_vertexSubcomplex k⟩ : (vertexSubcomplex K : SSet.{u}) _⦋0⦌),
        endSimplex (op ⦋0⦌) i) =
      (SSet.yonedaEquiv.symm (e k).edge).app _ (stdSimplex.obj₀Equiv.symm i) := fun k i => by
    refine (app_endSimplex_of_component _ h i).symm.trans ?_
    refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) (endSimplex _ i))
      (hk k)).trans ?_
    exact congrArg ((SSet.yonedaEquiv.symm (e k).edge).app _)
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have h₁ : ι₁ ≫ h = (vertexSubcomplex K).ι ≫ v := by
    ext d a
    obtain ⟨k, rfl⟩ := exists_eq_map_const a
    refine (NatTrans.naturality_apply (ι₁ ≫ h) _ _).trans
      ((congrArg _ ?_).trans (NatTrans.naturality_apply ((vertexSubcomplex K).ι ≫ v) _ _).symm)
    exact (hend k 1).trans ((yonedaEquiv_symm_app_one _).trans (e k).tgt_eq)
  have hedge : ∀ k, Nonempty (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (⟨k, mem_vertexSubcomplex k⟩ : (vertexSubcomplex K : SSet.{u}) _⦋0⦌))
        (𝟙 Δ[1]) ≫ h))).InvStruct := fun k => by
    obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (he k)
    exact ⟨I.ofEq ((Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv (hk k).symm))⟩
  obtain ⟨H, hH, hH₁⟩ := exists_cylinder_extension (vertexSubcomplex K) mem_vertexSubcomplex h v h₁
    fun _ _ _ _ => hedge _
  refine ⟨H, hH₁, fun k => ?_, fun k => ?_⟩
  · refine Eq.trans ?_ ((hend k 0).trans ((yonedaEquiv_symm_app_zero _).trans (e k).src_eq))
    rw [← hH]
    exact congrArg (H.app _) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))
  · refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv (e k).edge)
    refine congrArg SSet.yonedaEquiv ?_
    rw [← hk k, ← hH]
    ext d t
    rfl

/-- A diagram is naturally equivalent to one with any prescribed equivalent values. -/
theorem exists_areNaturallyEquivalent_of_vertices [Quasicategory X] (v : K ⟶ X)
    (y : K _⦋0⦌ → X _⦋0⦌) (e : ∀ k, Edge (y k) (v.app _ k))
    (he : ∀ k, IsInvertibleEdge (e k)) :
    ∃ w : K ⟶ X, (∀ k, w.app _ k = y k) ∧ AreNaturallyEquivalent w v := by
  obtain ⟨H, h₁, h₀, hc⟩ := exists_homotopy_of_components v y e he
  exact ⟨ι₀ ≫ H, h₀, H, rfl, h₁,
    fun k => isInvertibleEdge_of_edge_eq (f := e k) (hc k).symm (he k)⟩

/-- A full subcategory that meets every class of equivalent vertices is equivalent to the whole. -/
theorem isEquivalence_fullSubcomplex_ι [Quasicategory X] {P : Set (X _⦋0⦌)}
    (hP : ∀ x, ∃ y ∈ P, ∃ e : Edge y x, IsInvertibleEdge e) :
    IsEquivalence (fullSubcomplex X P).ι := by
  choose y hy e he using hP
  obtain ⟨w, hw, hwid⟩ := exists_areNaturallyEquivalent_of_vertices (𝟙 X) y e he
  let r : X ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift w (range_le_fullSubcomplex _ fun x => (hw x).symm ▸ hy x)
  have hr : r ≫ (fullSubcomplex X P).ι = w := Subcomplex.lift_ι _ _
  refine ⟨inferInstance, inferInstance, r, ?_, ?_⟩
  · refine areNaturallyEquivalent_of_comp_ι ?_
    rw [Category.id_comp, Category.assoc, hr]
    simpa only [Category.comp_id] using (hwid.comp_left (fullSubcomplex X P).ι).symm
  · rw [hr]
    exact hwid

end InfinityCat
