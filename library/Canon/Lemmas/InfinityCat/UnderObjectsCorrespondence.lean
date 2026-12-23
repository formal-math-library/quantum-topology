import Canon.Lemmas.InfinityCat.RightAdjointColimit
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Correspondences between objects under a vertex

A map given by vertices of a correspondence that are initial over its source induces, between
the objects under a vertex and under its image, a map given in the same way.  So, when enough
objects under the image are final in the correspondence, the induced map preserves colimits: this
is how the adjoint of a left adjoint passes to slices (Lurie, *Higher topos theory*, Proposition
5.2.5.1).

## Main results

* `InfinityCat.underObjects.isInitialOver_postcompTo`,
  `InfinityCat.underObjects.isFinalOver_postcompTo`: initial and final vertices.
* `InfinityCat.IsColimitCocone.map_underObjects`: colimits under a vertex are preserved.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D Z K : SSet.{u}}

namespace underObjects

/-- Composition with a map, between the objects under a vertex and under a vertex equal to its
image. -/
noncomputable def postcompTo (q : D ⟶ C) {e : D _⦋0⦌} {c : C _⦋0⦌} (he : q.app _ e = c) :
    underObjects (𝟙 D) e ⟶ underObjects (𝟙 C) c :=
  mk (base _ _ ≫ q) (homotopy (𝟙 _) ≫ q)
    (by rw [← Category.assoc, (homotopy_ends _).1, const_comp, he])
    (by rw [← Category.assoc, (homotopy_ends _).2, Category.id_comp, Category.comp_id,
      Category.comp_id])

variable {q : D ⟶ C} {e : D _⦋0⦌} {c : C _⦋0⦌} (he : q.app _ e = c) {T : SSet.{u}}

/-- The object of the image of a map. -/
theorem comp_postcompTo_base (x : T ⟶ underObjects (𝟙 D) e) :
    (x ≫ postcompTo q he) ≫ base (𝟙 C) c = (x ≫ base (𝟙 D) e) ≫ q := by
  rw [Category.assoc, postcompTo, mk_base, Category.assoc]

/-- The family of arrows of the image of a map. -/
theorem homotopy_comp_postcompTo (x : T ⟶ underObjects (𝟙 D) e) :
    homotopy (x ≫ postcompTo q he) = homotopy x ≫ q := by
  rw [homotopy_comp, postcompTo, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id]

/-- The object of the image of a vertex. -/
theorem base_postcompTo_app (x : (underObjects (𝟙 D) e) _⦋0⦌) :
    (base (𝟙 C) c).app _ ((postcompTo q he).app _ x) = q.app _ ((base (𝟙 D) e).app _ x) := by
  have h : postcompTo q he ≫ base (𝟙 C) c = base (𝟙 D) e ≫ q := mk_base _ _ _ _
  exact congrArg (fun φ => φ.app (op ⦋0⦌) x) h

/-- Composition with maps in turn is composition with their composite. -/
theorem postcompTo_comp {B : SSet.{u}} {r : C ⟶ B} {b : B _⦋0⦌} (hb : r.app _ c = b) :
    postcompTo q he ≫ postcompTo r hb =
      postcompTo (q ≫ r) ((congrArg (r.app _) he).trans hb) := by
  refine hom_ext ?_ ?_
  · simp only [comp_postcompTo_base]
    simp only [postcompTo, mk_base, Category.assoc]
  · simp only [homotopy_comp_postcompTo]
    simp only [postcompTo, homotopy_mk, Category.assoc]

/-- Composition with a map equal to the identity is the identity. -/
theorem postcompTo_eq_id {q : D ⟶ D} (hq : q = 𝟙 D) (he : q.app _ e = e) :
    postcompTo q he = 𝟙 _ := by
  subst hq
  refine hom_ext ?_ ?_
  · rw [postcompTo, mk_base, Category.id_comp, Category.comp_id]
  · rw [postcompTo, homotopy_mk, Category.comp_id]

/-- An object under an initial vertex whose value is initial over the base is initial over the
objects under the image. -/
theorem isInitialOver_postcompTo {π : Z ⟶ C} {z : Z _⦋0⦌} (he : π.app _ z = c)
    (hz : IsInitialOver π z) {w : (underObjects (𝟙 Z) z) _⦋0⦌}
    (hw : IsInitialOver π ((base (𝟙 Z) z).app _ w)) : IsInitialOver (postcompTo π he) w := by
  intro n σ τ hστ hσ
  have hb : (σ ≫ base _ _) ≫ π = ∂Δ[n + 1].ι ≫ τ ≫ base (𝟙 C) c := by
    rw [← comp_postcompTo_base he, hστ, Category.assoc]
  have hh : homotopy σ ≫ π = ((∂Δ[n + 1].ι) ▷ Δ[1]) ≫ homotopy τ := by
    rw [← homotopy_comp_postcompTo he, hστ, homotopy_comp]
  obtain ⟨v, hv, hvπ⟩ := IsInitialOver.exists_extension (π := π) ∂Δ[n + 1]
    (fun d => by simp [boundary_obj_eq_univ]) (σ ≫ base _ _) _ hb fun k s _ hsA => by
      have hfirst : s 0 = 0 := by
        have hsurj : Function.Surjective (stdSimplex.asOrderHom s) := by
          by_contra h
          exact hsA h
        obtain ⟨j, hj⟩ := hsurj 0
        exact le_antisymm
          (((stdSimplex.asOrderHom s).monotone (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)
      refine Eq.mpr (congrArg (IsInitialOver π) ?_) hw
      refine Eq.trans ?_ (congrArg ((base (𝟙 Z) z).app _) hσ)
      exact congrArg ((σ ≫ base _ _).app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hfirst))
  obtain ⟨F, hFS, hF₀, hF₁, hFπ⟩ := IsInitialOver.exists_cylinder_lift (π := π) ∂Δ[n + 1]
    (homotopy σ) (g₀ := SSet.const z) (g₁ := v)
    (by rw [(homotopy_ends σ).1, comp_const])
    (by rw [(homotopy_ends σ).2, Category.comp_id, hv]) (homotopy τ) hh
    (by rw [const_comp, he, (homotopy_ends τ).1])
    (by rw [hvπ, (homotopy_ends τ).2, Category.comp_id])
    fun k d _ => by
      refine Eq.mpr (congrArg (IsInitialOver π) ?_) hz
      change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, Z.map_id]
      rfl
  refine ⟨mk v F hF₀ (hF₁.trans (Category.comp_id v).symm), hom_ext ?_ ?_, hom_ext ?_ ?_⟩
  · rw [Category.assoc, mk_base, hv]
  · rw [homotopy_comp, homotopy_mk, hFS]
  · rw [comp_postcompTo_base, mk_base, hvπ]
  · rw [homotopy_comp_postcompTo, homotopy_mk, hFπ]

/-- An object under a vertex whose value is final over the base is final over the objects under
the image. -/
theorem isFinalOver_postcompTo {π : Z ⟶ C} {z : Z _⦋0⦌} (he : π.app _ z = c)
    {w : (underObjects (𝟙 Z) z) _⦋0⦌} (hw : IsFinalOver π ((base (𝟙 Z) z).app _ w)) :
    IsFinalOver (postcompTo π he) w := by
  intro n σ τ hστ hσ
  have hb : (σ ≫ base _ _) ≫ π = ∂Δ[n + 1].ι ≫ τ ≫ base (𝟙 C) c := by
    rw [← comp_postcompTo_base he, hστ, Category.assoc]
  have hh : homotopy σ ≫ π = ((∂Δ[n + 1].ι) ▷ Δ[1]) ≫ homotopy τ := by
    rw [← homotopy_comp_postcompTo he, hστ, homotopy_comp]
  have hlast : ∀ {k : ℕ} (s : (Δ[n + 1] : SSet.{u}) _⦋k⦌),
      s ∉ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋k⦌) →
        s (Fin.last k) = Fin.last (n + 1) := fun s hsA => by
    have hsurj : Function.Surjective (stdSimplex.asOrderHom s) := by
      by_contra h
      exact hsA h
    obtain ⟨j, hj⟩ := hsurj (Fin.last (n + 1))
    exact le_antisymm (Fin.le_last _)
      (hj.symm.le.trans ((stdSimplex.asOrderHom s).monotone (Fin.le_last j)))
  obtain ⟨v, hv, hvπ⟩ := IsFinalOver.exists_extension (π := π) ∂Δ[n + 1]
    (fun d => by simp [boundary_obj_eq_univ]) (σ ≫ base _ _) _ hb fun k s _ hsA => by
      refine Eq.mpr (congrArg (IsFinalOver π) ?_) hw
      refine Eq.trans ?_ (congrArg ((base (𝟙 Z) z).app _) hσ)
      exact congrArg ((σ ≫ base _ _).app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hlast s hsA))
  obtain ⟨F, hFS, hF₀, hF₁, hFπ⟩ := IsFinalOver.exists_cylinder_lift (π := π) ∂Δ[n + 1]
    (homotopy σ) (g₀ := SSet.const z) (g₁ := v)
    (by rw [(homotopy_ends σ).1, comp_const])
    (by rw [(homotopy_ends σ).2, Category.comp_id, hv]) (homotopy τ) hh
    (by rw [const_comp, he, (homotopy_ends τ).1])
    (by rw [hvπ, (homotopy_ends τ).2, Category.comp_id])
    fun k d hd => by
      refine Eq.mpr (congrArg (IsFinalOver π) ?_) hw
      refine Eq.trans ?_ (congrArg ((base (𝟙 Z) z).app _) hσ)
      refine Eq.trans ?_ (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z =>
        φ.app _ (boundaryVertex n (Fin.last (n + 1)))) hv)
      exact congrArg (v.app _) (SSet.stdSimplex.ext _ _ fun _ => hlast d hd)
  refine ⟨mk v F hF₀ (hF₁.trans (Category.comp_id v).symm), hom_ext ?_ ?_, hom_ext ?_ ?_⟩
  · rw [Category.assoc, mk_base, hv]
  · rw [homotopy_comp, homotopy_mk, hFS]
  · rw [comp_postcompTo_base, mk_base, hvπ]
  · rw [homotopy_comp_postcompTo, homotopy_mk, hFπ]

end underObjects

/-- **Colimits under a vertex along a correspondence.** A map `F` given by initial vertices of a
correspondence preserves colimits of objects under a vertex `a` when every object under `F a`
lifts to an object of the correspondence under the vertex of `a` that is final over them. -/
theorem IsColimitCocone.map_underObjects (π : Z ⟶ C) (b : Z ⟶ D) {F : C ⟶ D} (f : C ⟶ Z)
    (hfπ : f ≫ π = 𝟙 C) (hfb : f ≫ b = F) (hf : ∀ x, IsInitialOver π (f.app _ x)) (a : C _⦋0⦌)
    (hg : ∀ y : (underObjects (𝟙 D) (F.app _ a)) _⦋0⦌, ∃ w,
      (underObjects.postcompTo b (c := F.app _ a) (e := f.app _ a)
          (congrArg (fun φ : C ⟶ D => φ.app _ a) hfb)).app _ w = y ∧
        IsFinalOver (underObjects.postcompTo b (c := F.app _ a) (e := f.app _ a)
          (congrArg (fun φ : C ⟶ D => φ.app _ a) hfb)) w)
    {h : K ⊗ Δ[1] ⟶ underObjects (𝟙 C) a} {x : (underObjects (𝟙 C) a) _⦋0⦌}
    (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ underObjects.postcompTo F (c := F.app _ a) rfl)
      ((underObjects.postcompTo F (c := F.app _ a) rfl).app _ x) := by
  have hπ : π.app _ (f.app _ a) = a := congrArg (fun φ : C ⟶ C => φ.app _ a) hfπ
  refine IsColimitCocone.map_of_correspondence (underObjects.postcompTo π hπ) _
    (underObjects.postcompTo f rfl) ?_ ?_ (fun w => ?_) hg hh
  · exact (underObjects.postcompTo_comp rfl hπ).trans (underObjects.postcompTo_eq_id hfπ hπ)
  · subst hfb
    exact underObjects.postcompTo_comp rfl rfl
  · refine underObjects.isInitialOver_postcompTo hπ (hf a) ?_
    rw [underObjects.base_postcompTo_app]
    exact hf _

end InfinityCat
