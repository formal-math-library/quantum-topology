/-
Functors on fundamental groupoids from local morphisms, along maps of spaces and functors.
-/
import Canon.Lemmas.FundamentalGroup.LocalFunctor

/-!
# Local morphisms along maps of spaces

If a functor takes the local morphisms over one space to those over another one at the images of
the points, member by member, then it takes the morphism of each path to that of its image.

## Main results

* `FundamentalGroupoid.LocalFunctor.map_toFunctor_map`: the functors correspond.
* `FundamentalGroupoid.isoOfMap`: functors that correspond on the classes of paths.
-/

open CategoryTheory Set unitInterval Topology

namespace FundamentalGroupoid.LocalFunctor

universe u u' v v' w w'

variable {X : Type u} [TopologicalSpace X] {X' : Type u'} [TopologicalSpace X'] {C : Type v}
  [Category.{w} C] {C' : Type v'} [Category.{w'} C'] {ι ι' : Type*} {obj : X → C} {obj' : X' → C'}
  (L : LocalFunctor ι obj) (L' : LocalFunctor ι' obj') {f : C(X, X')} {Φ : C ⥤ C'}
  (h : ∀ x, Φ.obj (obj x) = obj' (f x)) {m₁ : ι → ι'}
  (hmem : ∀ i, ∀ x ∈ L.sets i, f x ∈ L'.sets (m₁ i))
  (hmap : ∀ i, ∀ x ∈ L.sets i, ∀ y ∈ L.sets i, Φ.map (L.map i x y) =
    eqToHom (h x) ≫ L'.map (m₁ i) (f x) (f y) ≫ eqToHom (h y).symm)

include hmem hmap in
/-- **Corresponding local morphisms give corresponding morphisms of paths.** -/
theorem map_toFunctor_map {a b : X} (γ : Path a b) :
    Φ.map (L.toFunctor.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk γ)) =
      eqToHom (h a) ≫
        L'.toFunctor.map (X := ⟨f a⟩) (Y := ⟨f b⟩)
          (Path.Homotopic.Quotient.mk (γ.map f.continuous)) ≫ eqToHom (h b).symm := by
  change Φ.map (L.pathHom γ) = eqToHom (h a) ≫ L'.pathHom (γ.map f.continuous) ≫ _
  obtain ⟨hP0, hP⟩ := L.isPotential_potential γ
  obtain ⟨hQ0, hQ⟩ := L'.isPotential_potential (γ.map f.continuous)
  obtain ⟨p, h0, hm, ⟨m, h1⟩, hU⟩ := L.exists_subdivision γ
  have key : ∀ n, ∀ t ≤ p n, Φ.map (L.potential γ t) =
      eqToHom (h a) ≫ L'.potential (γ.map f.continuous) t ≫ eqToHom (h (γ t)).symm := by
    intro n
    induction n with
    | zero =>
      intro t ht
      obtain rfl : t = 0 := le_antisymm (h0 ▸ ht) nonneg'
      rw [hP0, hQ0, CategoryTheory.eqToHom_map]
      exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm
    | succ n ih =>
      intro t ht
      rcases le_total t (p n) with hn | hn
      · exact ih t hn
      · obtain ⟨i, hr⟩ := hU n
        have hI : ∀ r ∈ Icc (p n) t, γ r ∈ L.sets i := fun r hr' => hr r ⟨hr'.1, hr'.2.trans ht⟩
        rw [hP i _ _ hn hI, hQ (m₁ i) _ _ hn fun r hr' => hmem i _ (hI r hr'), Φ.map_comp,
          ih _ le_rfl, hmap i _ (hI _ ⟨le_rfl, hn⟩) _ (hI t ⟨hn, le_rfl⟩)]
        simp only [Category.assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
        erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rfl
  rw [pathHom, pathHom, Φ.map_comp, CategoryTheory.eqToHom_map, key m 1 (h1 m le_rfl).ge]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ((Eq.trans ?_ (Category.assoc _ _ _).symm))
  exact congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm)

end FundamentalGroupoid.LocalFunctor

namespace FundamentalGroupoid

variable {X : Type*} [TopologicalSpace X] {X' : Type*} [TopologicalSpace X'] {C C' : Type*}
  [Category C] [Category C']

/-- Functors equal on points that correspond on the classes of paths are isomorphic. -/
noncomputable def isoOfMap (F : FundamentalGroupoid X ⥤ C) (F' : FundamentalGroupoid X' ⥤ C')
    (f : C(X, X')) (Φ : C ⥤ C') (h : ∀ x, Φ.obj (F.obj ⟨x⟩) = F'.obj ⟨f x⟩)
    (hmap : ∀ {a b : X} (γ : Path a b),
      Φ.map (F.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk γ)) =
        eqToHom (h a) ≫ F'.map (X := ⟨f a⟩) (Y := ⟨f b⟩)
          (Path.Homotopic.Quotient.mk (γ.map f.continuous)) ≫ eqToHom (h b).symm) :
    F ⋙ Φ ≅ FundamentalGroupoid.map f ⋙ F' :=
  NatIso.ofComponents (fun x => eqToIso (h x.as)) fun {x y} p => by
    induction p using Quotient.inductionOn with
    | h γ =>
      refine (congrArg (· ≫ eqToHom (h y.as)) (hmap γ)).trans ?_
      simp
      rfl

theorem isoOfMap_app (F : FundamentalGroupoid X ⥤ C) (F' : FundamentalGroupoid X' ⥤ C')
    (f : C(X, X')) (Φ : C ⥤ C') (h : ∀ x, Φ.obj (F.obj ⟨x⟩) = F'.obj ⟨f x⟩) (hmap) (x : X) :
    (isoOfMap F F' f Φ h hmap).hom.app ⟨x⟩ = eqToHom (h x) :=
  rfl

end FundamentalGroupoid
