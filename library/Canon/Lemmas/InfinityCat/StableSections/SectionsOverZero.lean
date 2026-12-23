import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections

/-!
# Zero objects among the sections over a map to the base

When the fibres of a coCartesian fibration have zero objects and transports keep them, a
coCartesian section over a map to the base is a zero object exactly when all its values are zero
objects of their fibres.

## Main results

* `InfinityCat.MarkedPair.isZeroVertex_sectionsOver_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S K : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- **A section is zero exactly when its values are.** -/
theorem isZeroVertex_sectionsOver_iff (hq : IsCoCartesianFibration q)
    (hfib : ∀ s, ∃ w, IsZeroVertex (fibre q s : SSet.{u}) w)
    (hzero : ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → IsFibreZero q (X.δ 1 e) →
      IsFibreZero q (X.δ 0 e))
    (v : K ⟶ S) (x : (sectionsOver q v) _⦋0⦌) :
    IsZeroVertex (sectionsOver q v) x ↔
      ∀ c : K _⦋0⦌, IsFibreZero q
        ((sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).app _ (c, x)) := by
  have := hq.1
  have := isIso_sectionsOver_ι q v
  let P : Set (((ihom K).obj X) _⦋0⦌) :=
    {s | ∀ e : K _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv K X).symm s).app _ e)}
  let e : sectionsOver q v ≅ (fullSections q v P : SSet.{u}) :=
    asIso (sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι ≪≫
      (fullSectionsIsoCoCartesianSections q v).symm
  obtain ⟨o, ho, hok⟩ := exists_isZeroVertex_fullSections hq hfib hzero v P fun y _ hy => by
    intro a
    rw [Equiv.symm_apply_apply]
    exact hy a
  have hval : ∀ (y : (sectionsOver q v) _⦋0⦌) (c : K _⦋0⦌),
      ((fullSectionsValue q v P c).app _ (e.hom.app _ y)).1 =
        (sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).app _ (c, y) := by
    intro y c
    rw [fullSectionsValue_app_val]
    refine (congrArg (fun φ : K ⟶ X => φ.app (op ⦋0⦌) c)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry
        ((sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι ≫
          (coCartesianSections q (fst K Δ[0] ≫ v)).ι ≫ fst _ _) y)).trans ?_
    exact congrArg ((sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).app _)
      (Prod.ext rfl (const_app_vertex y c))
  have := quasicategory_fullSections_of_quasicategory (q := q) (u := v) (P := P)
  have hiso : ∀ {A B : SSet.{u}} (φ : A ≅ B) {a : A _⦋0⦌},
      IsZeroVertex A a → IsZeroVertex B (φ.hom.app _ a) := fun {A B} φ {a} ha =>
    (⟨inferInstance, fun f _ => ⟨f ≫ φ.hom, by simp⟩⟩ :
      IsFullInclusion φ.inv).isZeroVertex_of_app (by rwa [Iso.hom_inv_id_app_apply])
  constructor
  · intro hx c
    rw [← hval]
    exact ⟨_, _, isZeroVertex_fullSectionsValue ho
      (fun j => IsFibreZero.isZeroVertex (by rw [fullSectionsValue_app_val]; exact hok j))
      (hiso e hx) c, rfl⟩
  · intro hx
    obtain ⟨f⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge (e.hom.app _ x)
    obtain ⟨I⟩ := (isInvertibleEdge_fullSections f fun c => by
      have h₁ : IsZeroVertex (fibre q (v.app _ c) : SSet.{u})
          ((fullSectionsValue q v P c).app _ o) :=
        IsFibreZero.isZeroVertex (by rw [fullSectionsValue_app_val]; exact hok c)
      have h₂ : IsZeroVertex (fibre q (v.app _ c) : SSet.{u})
          ((fullSectionsValue q v P c).app _ (e.hom.app _ x)) :=
        IsFibreZero.isZeroVertex (by rw [hval]; exact hx c)
      exact ((isStronglyFinal_iff_isHomTerminal _).2 h₁.2).isInvertibleEdge
        ((isStronglyFinal_iff_isHomTerminal _).2 h₂.2) _).nonempty_invStruct
    have h := hiso e.symm (isZeroVertex_of_invStruct ho I)
    rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h

end InfinityCat.MarkedPair

end
