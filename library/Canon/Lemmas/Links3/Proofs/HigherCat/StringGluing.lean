/-
Gluing strings in the proofs on the Morita 3-category.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.StringGlue
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Strings
import Canon.Published3.HigherCat.SimplicialCategory

/-!
# Gluing strings

The proofs on the Morita 3-category glue strings in simplicial categories. In the diagrams of these
proofs the functor from a string to its front and its last edge is the official Segal functor. In a
simplicial category strings can be glued at every vertex, in the sense of the proofs, exactly when
the official Segal condition holds and there is at most one morphism between two vertices.

## Main results

* `Published3.Links.StringGluing.segalFunctor_eq_glueFunctor`: the functor.
* `Published3.Links.StringGluing.isStringGluing_iff`,
  `Published3.Links.StringGluing.forall_isStringGluing_iff`: the condition.
-/

open CategoryTheory Simplicial Opposite Limits Published3.SimplicialCategory

namespace Published3.Links.StringGluing

open Canon.SimplicialSpace (frontIncl backIncl)

/-- The inclusion of the back is that of the last part. -/
theorem backIncl_eq (m l : ℕ) : backIncl m l = SimplexCategory.subinterval m l le_rfl := by
  ext i
  exact Nat.add_comm m i

section Functor

/-- Functors to a categorical pullback with equal components and isomorphisms are equal. -/
theorem functor_eq {A B D E : Type*} [Category* A] [Category* B] [Category* D] [Category* E]
    {F : A ⥤ D} {G : B ⥤ D} (p : E ⥤ A) {q q' : E ⥤ B} (hq : q = q')
    {i : ∀ z, F.obj (p.obj z) ≅ G.obj (q.obj z)} {j : ∀ z, F.obj (p.obj z) ≅ G.obj (q'.obj z)}
    (hij : ∀ z, (i z).hom ≫ eqToHom (congrArg G.obj (Functor.congr_obj hq z)) = (j z).hom)
    (hi : ∀ {z z'} (u : z ⟶ z'), F.map (p.map u) ≫ (i z').hom = (i z).hom ≫ G.map (q.map u))
    (hj : ∀ {z z'} (u : z ⟶ z'), F.map (p.map u) ≫ (j z').hom = (j z).hom ≫ G.map (q'.map u)) :
    ({ obj z := ⟨p.obj z, q.obj z, i z⟩
       map u := ⟨p.map u, q.map u, hi u⟩ } : E ⥤ CategoricalPullback F G) =
      { obj z := ⟨p.obj z, q'.obj z, j z⟩
        map u := ⟨p.map u, q'.map u, hj u⟩ } := by
  subst hq
  obtain rfl : i = j := funext fun z => Iso.ext (by simpa using hij z)
  rfl

variable (P : Canon.TensorMoritaDiagram)

/-- The strings of length `b` over `m` points, as a simplicial category in the first direction. -/
abbrev firstDirection (m b : ℕ) : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} :=
  ((Functor.const _).obj (Canon.SegalGamma.mk m)).prod'
    ((𝟭 _).prod' ((Functor.const _).obj (op ⦋b⦌))) ⋙ P

/-- **The functor from a string to its front and its last edge** is the official Segal functor. -/
theorem segalFunctor_eq_glueFunctor (a b : ℕ) :
    segalFunctor (firstDirection P 1 b) a 1 = P.glueFunctor a b :=
  functor_eq (F := P.restrLast 1 a b) (G := P.restrFirst 1 b) (P.restrFront 1 a b)
    (congrArg (fun v => P.restrA 1 v b) (backIncl_eq a 1).symm)
    (fun z => (congrArg (· ≫ _) (eqToHom_app _ z)).trans (eqToHom_trans _ _)) _ _

end Functor

section Condition

variable (C : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0})

/-- If there is at most one morphism between two vertices, strings can be glued exactly when the
official Segal functor is an equivalence. -/
theorem isStringGluing_iff [Quiver.IsThin (C.obj (op ⦋0⦌))] (m l : ℕ) :
    Canon.IsStringGluing C (frontIncl m l) (backIncl m l) ↔ (segalFunctor C m l).IsEquivalence := by
  rw [backIncl_eq]
  constructor
  · refine fun h => @Functor.IsEquivalence.mk _ _ _ _ _ ⟨fun {x y} s t hst => ?_⟩
      ⟨fun {x y} t => ?_⟩ ⟨fun q => ?_⟩
    · exact h.hom_ext s t (congrArg CategoricalPullback.Hom.fst hst)
        (congrArg CategoricalPullback.Hom.snd hst)
    · obtain ⟨w, hw, hw'⟩ := h.exists_hom t.fst t.snd
      exact ⟨w, CategoricalPullback.Hom.ext hw hw'⟩
    · obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := h.exists_obj q.fst q.snd ⟨q.iso⟩
      exact ⟨z, ⟨CategoricalPullback.mkIso e e' (Subsingleton.elim _ _)⟩⟩
  · intro h
    refine ⟨fun {x y} s t hs ht => ?_, fun {x y} s t => ?_, fun x y ⟨e⟩ => ?_⟩
    · exact (segalFunctor C m l).map_injective (CategoricalPullback.Hom.ext hs ht)
    · obtain ⟨w, hw⟩ := (segalFunctor C m l).map_surjective (X := x) (Y := y)
        ⟨s, t, Subsingleton.elim _ _⟩
      exact ⟨w, congrArg CategoricalPullback.Hom.fst hw, congrArg CategoricalPullback.Hom.snd hw⟩
    · let q : CategoricalPullback (vertex C (Fin.last m)) (vertex C (0 : Fin (l + 1))) := ⟨x, y, e⟩
      let i := (segalFunctor C m l).objObjPreimageIso q
      exact ⟨_, ⟨(CategoricalPullback.π₁ _ _).mapIso i⟩, ⟨(CategoricalPullback.π₂ _ _).mapIso i⟩⟩

/-- **Strings can be glued at every vertex** exactly when the official Segal condition holds and
there is at most one morphism between two vertices. -/
theorem forall_isStringGluing_iff :
    (∀ m l, Canon.IsStringGluing C (frontIncl m l) (backIncl m l)) ↔
      IsSegal C ∧ Quiver.IsThin (C.obj (op ⦋0⦌)) := by
  refine ⟨fun h => ?_, fun ⟨h, _⟩ m l => (isStringGluing_iff C m l).2 (h m l)⟩
  have hC : Quiver.IsThin (C.obj (op ⦋0⦌)) := fun x y => ⟨fun s t => ?_⟩
  · exact ⟨fun m l => (isStringGluing_iff C m l).1 (h m l), hC⟩
  · have h0 := h 0 0
    rw [show backIncl 0 0 = frontIncl 0 0 from
      Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _] at h0
    let ι : Canon.restrictFunctor C (frontIncl 0 0) ≅ 𝟭 (C.obj (op ⦋0⦌)) :=
      eqToIso ((congrArg (Canon.restrictFunctor C)
        (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ (𝟙 _))).trans
          (congrArg Cat.Hom.toFunctor (C.map_id _)))
    obtain ⟨w, hw, hw'⟩ := h0.exists_hom (ι.hom.app x ≫ s ≫ ι.inv.app y)
      (ι.hom.app x ≫ t ≫ ι.inv.app y)
    exact (cancel_mono (ι.inv.app y)).1 ((cancel_epi (ι.hom.app x)).1 (hw.symm.trans hw'))

end Condition

end Published3.Links.StringGluing
