import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations

/-!
# Cut-out loci from closed subsets of schemes

An open subset of a separated scheme of finite type over a Noetherian ring and its complement give
cut-out loci of the prestack of its points, hence of every prestack mapping to it.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.preimage`: cut-out loci pull back along maps of prestacks;
* `LanglandsTheory.Kashiwara.cutOut_pointRange`: closed subsets of schemes of finite type over
  Noetherian schemes;
* `LanglandsTheory.Kashiwara.cutOut_pointsLandingIn`: the loci of a closed subset of a scheme and of
  its complement are cut out.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClosedSupport AlgebraicGeometry

noncomputable section

namespace LanglandsTheory.Kashiwara

variable {k : Type u} [CommRing k]

/-- A finite set of elements is carried along an identification of algebras. -/
theorem exists_finset_of_eq {A A' : CommAlgCat.{u} k} (e : A = A') (t : Finset A) :
    ∃ t' : Finset A', ∀ (B B' : CommAlgCat.{u} k) (e' : B = B') (g : A ⟶ B) (g' : A' ⟶ B'),
      g ≫ eqToHom e' = eqToHom e ≫ g' →
        ((∀ x ∈ t, g.hom x = 0) ↔ ∀ x ∈ t', g'.hom x = 0) ∧
        (Ideal.span (g.hom '' (t : Set A)) = ⊤ ↔ Ideal.span (g'.hom '' (t' : Set A')) = ⊤) := by
  subst e
  refine ⟨t, fun B B' e' g g' h => ?_⟩
  subst e'
  rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.id_comp] at h
  subst h
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Cut-out loci pull back along maps of prestacks in groupoids. -/
theorem CutOut.preimage {W W' : ClassicalPrestack k} {S O : Set W.obj} (h : CutOut W S O)
    (F : W'.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    CutOut W' (F.obj ⁻¹' S) (F.obj ⁻¹' O) := by
  have hobj : ∀ a, W.p.obj (F.obj a) = W'.p.obj a := Functor.congr_obj F.w
  intro a ha
  obtain ⟨t, ht⟩ := h (F.obj a) (by rw [hobj]; exact ha)
  obtain ⟨t', ht'⟩ := exists_finset_of_eq (hobj a) t
  refine ⟨t', fun b φ hb => ?_⟩
  obtain ⟨h₁, h₂⟩ := ht (F.obj b) (F.map φ) (by rw [hobj]; exact hb)
  obtain ⟨g₁, g₂⟩ := ht' _ _ (hobj b) (W.p.map (F.map φ)) (W'.p.map φ) (by
    rw [show W.p.map (F.map φ) = _ from Functor.congr_hom F.w φ]
    simp)
  exact ⟨h₁.trans g₁, h₂.trans g₂⟩

variable {X₀ : Over (Spec (CommRingCat.of k))}

/-- The points of a prestack over a scheme whose image lies in a subset. -/
def pointsLandingIn {W : ClassicalPrestack k}
    (q : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)).toBasedCategory)
    (T : Set X₀.left) : Set W.obj :=
  {a | pointRange (q.obj a) ⊆ T}

/-- The loci of the complement of an open subset and of the open subset are cut out in the points
of a scheme separated and of finite type over a Noetherian scheme, whatever its base ring. -/
theorem cutOut_pointRange {T : Scheme.{u}} [AlgebraicGeometry.IsNoetherian T] (f : X₀.left ⟶ T)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] {U : Set X₀.left} (hU : IsOpen U) :
    CutOut (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X₀))
      {z | pointRange z ⊆ Uᶜ} {z | pointRange z ⊆ U} := by
  intro z _
  obtain ⟨t, ht⟩ := exists_finset_point_locus f hU (CommRingCat.of z.1) (z.2 : _ ⟶ X₀).left
  refine ⟨t, fun w γ hw => ?_⟩
  have hr : pointRange w = Set.range
      (Spec.map (CommRingCat.ofHom γ.val.hom.toRingHom) ≫ (z.2 : _ ⟶ X₀).left) := by
    exact congrArg (fun s : _ ⟶ X₀ => Set.range s.left) γ.property.symm
  obtain ⟨h₁, h₂⟩ := ht _ (CommRingCat.ofHom γ.val.hom.toRingHom)
  have : IsReduced w.1 := hw
  refine ⟨(show pointRange w ⊆ Uᶜ ↔ _ from ?_), (show pointRange w ⊆ U ↔ _ from ?_)⟩
  · rw [hr, h₂]
    exact forall₂_congr fun x _ => isNilpotent_iff_eq_zero
  · rw [hr, h₁]
    rfl

/-- The loci of the complement of an open subset of a separated scheme of finite type and of the
open subset are cut out in every prestack over the scheme. -/
theorem cutOut_pointsLandingIn [IsNoetherianRing k] [IsSeparated X₀.hom]
    [LocallyOfFiniteType X₀.hom] [QuasiCompact X₀.hom] {W : ClassicalPrestack k}
    (q : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)).toBasedCategory)
    {U : Set X₀.left} (hU : IsOpen U) :
    CutOut W (pointsLandingIn q Uᶜ) (pointsLandingIn q U) :=
  (cutOut_pointRange X₀.hom hU).preimage q

end LanglandsTheory.Kashiwara
