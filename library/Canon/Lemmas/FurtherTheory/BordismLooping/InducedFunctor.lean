import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.TensorCat.Functor

/-!
# Functors induced through a levelwise weak equivalence

A levelwise weak equivalence of symmetric monoidal Segal spaces gives an equivalence of homotopy
categories. So a functor on homotopy categories that followed by it is the functor of a map of
`Γ`-objects is symmetric monoidal.

## Main results

* `FurtherTheory.isEquivalence_hoCat_map_app`
* `FurtherTheory.nonempty_braided_of_comp_hoCat_map_iso`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory

variable {A T T' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}

/-- A levelwise weak equivalence of symmetric monoidal Segal spaces gives an equivalence of
homotopy categories. -/
theorem isEquivalence_hoCat_map_app (hT : IsSymmetricMonoidal T) (hT' : IsSymmetricMonoidal T')
    (w : T ⟶ T') (hw : ∀ m K, IsWeakEquivalence ((w.app m).app K)) :
    (hoCat.map (w.app (1 : ℕ))).IsEquivalence := by
  have kT : ∀ K, SSet.KanComplex ((T.obj (1 : ℕ)).obj K) := fun K =>
    (hT.1 (1 : ℕ)).1.kanComplex_obj 0 K.unop
  have kT' : ∀ K, SSet.KanComplex ((T'.obj (1 : ℕ)).obj K) := fun K =>
    (hT'.1 (1 : ℕ)).1.kanComplex_obj 0 K.unop
  have sT : IsSegalSpace (T.obj (1 : ℕ)).zeroSlice := by
    rw [← slice_first_eq_zeroSlice]
    exact (hT.1 (1 : ℕ)).1 0 _
  have sT' : IsSegalSpace (T'.obj (1 : ℕ)).zeroSlice := by
    rw [← slice_first_eq_zeroSlice]
    exact (hT'.1 (1 : ℕ)).1 0 _
  have hbij : ∀ x y : (T.obj (1 : ℕ)).Obj, Function.Bijective
      (SSet.mapπ₀ ((homSpaceMap (w.app (1 : ℕ)) x y).app (op (zeroIndex 0)))) := fun x y =>
    (isWeakEquivalence_homSpaceMapOfEq_app (w.app (1 : ℕ)) rfl rfl kT kT' (hw _)
      (op (zeroIndex 0))).bijective_mapπ₀
  refine { faithful := ⟨fun {p q} g₁ g₂ hg => ?_⟩, full := ⟨fun {p q} φ => ?_⟩,
           essSurj := ⟨fun c => ?_⟩ }
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq sT g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq sT g₂
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at hg
    exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((hbij x y).1
      (hoCat.π₀_mk_eq_of_homMk_eq sT' hg)))
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq sT' φ
    obtain ⟨u, hu⟩ := (hbij x y).2 (SSet.π₀.mk c)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    exact ⟨hoCat.homMk a, (hoCat.map_map_homMk _ a).trans
      (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hu))⟩
  · obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 c
    obtain ⟨u, hu⟩ := ((hw (1 : ℕ) (op (zeroIndex 1))).bijective_mapπ₀).2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective u
    have := kT' (op (zeroIndex 1))
    obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq _ hu
    exact ⟨hoCat.mk x, hoCat.nonempty_iso_of_edge ε⟩

/-- A functor on homotopy categories that followed by the functor of a levelwise weak equivalence
is that of a map of `Γ`-objects is symmetric monoidal, for all structures that the symmetric
monoidal Segal spaces induce. -/
theorem nonempty_braided_of_comp_hoCat_map_iso (hA : IsSymmetricMonoidal A)
    (hT : IsSymmetricMonoidal T) (hT' : IsSymmetricMonoidal T') (w : T ⟶ T')
    (hw : ∀ m K, IsWeakEquivalence ((w.app m).app K)) (Z : A ⟶ T')
    {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}
    (γ : G ⋙ hoCat.map (w.app (1 : ℕ)) ≅ hoCat.map (Z.app (1 : ℕ)))
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (T.obj (1 : ℕ)))] [SymmetricCategory (hoCat (T.obj (1 : ℕ)))]
    (hsA : Nonempty (InducedComparisons A)) (hsT : Nonempty (InducedComparisons T)) :
    Nonempty G.Braided := by
  have := isEquivalence_hoCat_map_app hT hT' w hw
  obtain ⟨⟨mR, sR⟩, hsR⟩ := exists_inducedComparisons hT'
  let F := hoCat.map (w.app (1 : ℕ))
  let X := hoCat.map (Z.app (1 : ℕ))
  obtain ⟨bu⟩ := InducedComparisons.nonempty_braided_map hsT hT hsR w
  obtain ⟨bX⟩ := InducedComparisons.nonempty_braided_map hsA hA hsR Z
  have : F.asEquivalence.functor.Braided := bu
  let _ : F.inv.Braided := TensorCat.inverseBraided F.asEquivalence
  let e : X ⋙ F.inv ≅ G := Functor.isoWhiskerRight γ.symm F.inv ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft G F.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
  let _ : G.Monoidal := Functor.Monoidal.transport e
  have : NatTrans.IsMonoidal e.hom := Functor.Monoidal.natTransIsMonoidal_of_transport e
  exact ⟨{ braided := (Functor.LaxBraided.ofNatIso e).braided }⟩

end FurtherTheory
