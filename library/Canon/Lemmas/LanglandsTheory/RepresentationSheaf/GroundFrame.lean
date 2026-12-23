import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# A frame over the ground field

At a point over the ground dg algebra the components are the ground field, and a frame whose
torsor is over `k` identifies `k` with them.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry CommDGAlgCat InfinityCat LanglandsStatement

namespace LanglandsTheory.Frames

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- The components of the ground dg algebra are the ground field. -/
theorem bijective_algebraMap_piZero_ground (σ : (DGAlgebra k) _⦋0⦌)
    (hσ : σ = algebraVertex (groundSemifree k)) :
    Function.Bijective (algebraMap k ((animatedAlgebras.piZeroChain
      ((toAnimated k).app _ σ)).obj 0)) := by
  have hA : simplexAlgebra σ 0 = groundSemifree k := hσ ▸ rfl
  have hb : ∀ b ∈ (simplexAlgebra σ 0).1.obj.deg 1, b = 0 := by
    rw [hA]; exact fun b hb => eq_zero_of_mem_groundDeg k one_ne_zero hb
  have hz : ∀ z : zeroCycles (simplexAlgebra σ 0).1, ∃ a, algebraMap k _ a = z := by
    rw [hA]; exact fun z => ⟨(show k from z.1), Subtype.ext rfl⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun c => ?_⟩
  · rw [← (piZeroClass σ 0).commutes] at ha
    obtain ⟨b, hb', hd⟩ := (piZeroClass_eq_zero_iff σ 0 _).1 ha
    rw [hb b hb'] at hd
    have hne : ∀ x : k, ((algebraMap k (zeroCycles (simplexAlgebra σ 0).1) x).1 = 0) → x = 0 := by
      rw [hA]; exact fun x hx => hx
    exact hne a (hd.symm.trans (map_zero _))
  · obtain ⟨z, rfl⟩ := surjective_piZeroClass σ 0 c
    obtain ⟨a, rfl⟩ := hz z
    exact ⟨a, ((piZeroClass σ 0).commutes a).symm⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ} {Y : Prestack k}
  {η : powerClassifying k H n ⟶ Y.obj}

omit [Algebra ℚ k] in
/-- A map of algebras between two algebras that the scalars identify with `k` is bijective. -/
theorem bijective_hom_of_bijective {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (hA : Function.Bijective (algebraMap k A)) (hB : Function.Bijective (algebraMap k B)) :
    Function.Bijective f.hom := by
  refine ⟨fun x y h => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := hA.2 x
    obtain ⟨b, rfl⟩ := hA.2 y
    rw [AlgHom.commutes, AlgHom.commutes] at h
    rw [hB.1 h]
  · obtain ⟨a, rfl⟩ := hB.2 c
    exact ⟨algebraMap k A a, f.hom.commutes a⟩

/-- **The ground frame**: at a point over the ground dg algebra a frame with torsor over `k`
identifies `k` with the components. -/
theorem bijective_toComponents_ground {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : y.1.2 = algebraVertex (groundSemifree k)) (e : TorsorFrame η y)
    (he : e.torsor = ⟨CommAlgCat.of k k, PUnit.unit⟩) :
    Function.Bijective e.toComponents.hom := by
  refine bijective_hom_of_bijective e.toComponents ?_ (bijective_algebraMap_piZero_ground y.1.2 hy)
  rw [he]
  exact Function.bijective_id

/-- Casts around an isomorphism after an isomorphism give an isomorphism. -/
theorem isIso_cast_comp {C : Type (u + 1)} [Category.{u} C] {a b b' c c' : C} (i : a ⟶ b)
    (h₁ : b = b') (f : b' ⟶ c) (h₂ : c = c') (hi : IsIso i) (hf : IsIso f) :
    IsIso (i ≫ eqToHom h₁ ≫ f ≫ eqToHom h₂) := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact IsIso.comp_isIso' hi hf

omit [Algebra ℚ k] in
/-- **A frame over an equivalence of algebras** identifies its algebra with the components, so its
map to them factors through no proper quotient. -/
theorem isIso_toComponents {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y)
    (h : InfinityCat.IsInvertibleEdge (e.edge.map Y.proj)) : IsIso e.toComponents := by
  have hq : (e.edge.map Y.proj).map (animatedAlgebras.piZero k) =
      e.edge.map (Y.proj ≫ animatedAlgebras.piZero k) := SSet.Edge.ext rfl
  have := (InfinityCat.isInvertibleEdge_iff_isIso_homEquiv _).1
    (hq ▸ h.map (animatedAlgebras.piZero k))
  exact isIso_cast_comp _ _ _ _ (componentsAlgebraIso.app e.torsor.base).symm.isIso_hom this

end LanglandsTheory.Frames

end
