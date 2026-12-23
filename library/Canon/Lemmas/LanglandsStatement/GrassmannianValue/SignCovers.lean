import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.GerbeMaps
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.EtaleCover

/-!
# Coproducts of points of the Grassmannian with the same chain

Two morphisms of points of the Grassmannian over one map of algebras differ by a square root of one
that multiplies the root.  So a point `A` with one map to each algebra has a coproduct with every
point `B` that it maps to: it lives over the étale cover of `B` that adjoins a square root of one.

## Main definitions and results

* `CommAlgCat.exists_signCover`: the cover;
* `LanglandsStatement.RootedGrassmannianPoint.signAut`: the automorphism of a square root of one;
* `LanglandsStatement.RootedGrassmannianPoint.exists_coproduct_of_hom`: the coproduct.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsTheory.RootedMorphisms DerivedGeometry
open scoped TensorProduct

/-- **The étale cover with a square root of one**, universally. -/
theorem CommAlgCat.exists_signCover {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
    (h₂ : IsUnit (2 : R)) : ∃ (B : CommAlgCat.{u} k) (c : R ⟶ B) (t : B),
      c.hom.toRingHom.Etale ∧ t * t = 1 ∧ ∀ (D : CommAlgCat.{u} k) (f : R ⟶ D) (r : D),
        r * r = 1 → ∃! g : B ⟶ D, c ≫ g = f ∧ g.hom t = r := by
  obtain ⟨B, c, i, hc, -, hi, hu⟩ := Module.Invertible.exists_doubleCover (A := R) (L := R)
    (s := (TensorProduct.lid R R).toLinearMap) (TensorProduct.lid R R).bijective h₂
  have hx (x : R) : i x = c.hom x * i 1 := by
    have := i.map_smulₛₗ x 1
    rwa [smul_eq_mul, mul_one] at this
  refine ⟨B, c, i 1, hc, (hi 1 1).trans (by simp), fun D f r hr => ?_⟩
  obtain ⟨g, ⟨hg, hg₁⟩, hgu⟩ := hu D f ((LinearMap.toSpanSingleton D D r).comp
    f.hom.toRingHom.toSemilinearMap) fun x y => by
      change f.hom x * r * (f.hom y * r) = f.hom (x * y)
      rw [map_mul]
      linear_combination f.hom x * f.hom y * hr
  refine ⟨g, ⟨hg, (hg₁ 1).trans ?_⟩, fun g' hg' => hgu g' ⟨hg'.1, fun x => ?_⟩⟩
  · change f.hom 1 * r = r
    rw [map_one, one_mul]
  · change _ = f.hom x * r
    rw [hx, map_mul, hg'.2, ← hg'.1]
    rfl

namespace LanglandsStatement.RootedGrassmannianPoint

open FactorisationOperation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} {n : ℕ}

section Signs

variable [IsProper X.hom] {A B : RootedGrassmannianPoint k H X n}

/-- The automorphism of a point that multiplies its root by a square root of one. -/
def signAut (A : RootedGrassmannianPoint k H X n) {t : A.point.chain.algebra} (ht : t * t = 1) :
    A ⟶ A :=
  ⟨signHom (A := A.point) (ε := fun _ => t) ⟨fun _ => ht, fun h => (not_isSplit h).elim⟩,
    (Hom.id A).operation_eq, frame_eq_id A⟩

/-- Morphisms commute with these automorphisms. -/
theorem signAut_comp (f : A ⟶ B) {t : A.point.chain.algebra} (ht : t * t = 1)
    {t' : B.point.chain.algebra} (ht' : t' * t' = 1) (h : f.hom.chain.map.hom t = t') :
    signAut A ht ≫ f = f ≫ signAut B ht' := by
  subst h
  refine Hom.ext (RootedChainPoint.Hom.ext'
    ((ChainPoint.Hom.id_comp _).trans (ChainPoint.Hom.comp_id _).symm) fun {D D'} e e' x => ?_)
  have := TrivialGroupChain.subsingleton_rootSet A
  have h : RootSet.IsComap f.hom.chain.operation D D' :=
    Subsingleton.elim (RootSet.comap _ D') D ▸ RootSet.isComap_comap _ _
  refine ((RootedChainPoint.Hom.comp_root _ f.hom e (RootSet.isComap_id_iff.2 rfl) h x).trans
    ((f.hom.root h).map_smulₛₗ t x)).trans ?_
  exact (RootedChainPoint.Hom.comp_root f.hom _ e' h (RootSet.isComap_id_iff.2 rfl) x).symm

end Signs

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] {A B : RootedGrassmannianPoint k H X n}

/-- **Two morphisms over one map of algebras** differ by a square root of one. -/
theorem existsUnique_comp_signAut (hH : HopfAlgebra.IsReductive k H) {f g : A ⟶ B}
    (h : f.hom.chain.map = g.hom.chain.map) :
    ∃! t : B.point.chain.algebra, ∃ ht : t * t = 1, f ≫ signAut B ht = g := by
  let p := toAlgebra k H X n
  have := TrivialGroupChain.subsingleton_rootSet B
  obtain ⟨D⟩ := LanglandsTheory.Grassmannian.nonempty_rootSet B
  obtain ⟨χ, ⟨hχ, rfl⟩, hu⟩ := (LanglandsTheory.Grassmannian.hasBaseChanges_point hH
    A).existsUnique_factor f g (t := 𝟙 (p.obj B)) ((Category.comp_id _).trans h)
  obtain ⟨⟨ε, hε⟩, he⟩ := exists_signs (isRigid_of_isReductive hH _) (chain_eq_of_map_eq χ (𝟙 B) hχ)
  obtain ⟨s, rfl⟩ : ∃ s, ε = fun _ => s :=
    ⟨ε D, funext fun D' => congrArg ε (Subsingleton.elim _ _)⟩
  refine ⟨s, ⟨hε.1 D, congrArg (f ≫ ·) (Hom.ext he)⟩, fun t ⟨ht, h'⟩ => ?_⟩
  have := congrArg Hom.hom (hu (signAut B ht) ⟨rfl, h'⟩)
  exact congrFun (signHom_injective ⟨fun _ => ht, fun h => (not_isSplit h).elim⟩ hε
    (this.trans he.symm)) D

/-- **Coproducts with a point that has one map of algebras to every other**, from a morphism to the
second point. -/
theorem exists_coproduct_of_hom (hH : HopfAlgebra.IsReductive k H) (φ : A ⟶ B)
    (hA : ∀ {S : CommAlgCat.{u} k} (f g : A.point.chain.algebra ⟶ S), f = g) :
    ∃ (C : RootedGrassmannianPoint k H X n) (i : A ⟶ C) (j : B ⟶ C),
      j.hom.chain.map.hom.toRingHom.Etale ∧
        ∀ (W) (f : A ⟶ W) (g : B ⟶ W), ∃! h : C ⟶ W, i ≫ h = f ∧ j ≫ h = g := by
  have h₂ : IsUnit (2 : B.point.chain.algebra) :=
    map_ofNat (algebraMap k B.point.chain.algebra) 2 ▸ (IsUnit.mk0 (2 : k) two_ne_zero).map _
  obtain ⟨S, c, t, hc, ht, hu⟩ := CommAlgCat.exists_signCover h₂
  have hB := LanglandsTheory.Grassmannian.hasBaseChanges_point hH B
  obtain ⟨C, j, hj⟩ := hB.1 c
  obtain rfl : (toAlgebra k H X n).obj C = S := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ c j hj
  obtain rfl : j.hom.chain.map = c :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (toAlgebra k H X n) _ _ c j hj).symm
  refine ⟨C, φ ≫ j ≫ signAut C ht, j, hc, fun W f g => ?_⟩
  obtain ⟨r, ⟨hr, hf⟩, hru⟩ := existsUnique_comp_signAut hH (f := φ ≫ g) (g := f) (hA _ _)
  obtain ⟨a, ⟨ha, hat⟩, hau⟩ := hu _ g.hom.chain.map r hr
  obtain ⟨h, ⟨hh, hjh⟩, hhu⟩ := hB.existsUnique_factor j g (t := a) ha
  have key (h' : C ⟶ W) (hh' : j ≫ h' = g) {r'} (hr' : r' * r' = 1)
      (e : h'.hom.chain.map.hom t = r') :
      (φ ≫ j ≫ signAut C ht) ≫ h' = (φ ≫ g) ≫ signAut W hr' := by
    rw [Category.assoc, Category.assoc, signAut_comp h' ht hr' e, ← Category.assoc j, hh',
      Category.assoc]
  refine ⟨h, ⟨(key h hjh hr ((congrArg (fun u => u.hom t) hh).trans hat)).trans hf, hjh⟩,
    fun h' ⟨hi, hj'⟩ => hhu h' ⟨hau _ ⟨congrArg (fun u => u.hom.chain.map) hj', ?_⟩, hj'⟩⟩
  have hr' : h'.hom.chain.map.hom t * h'.hom.chain.map.hom t = 1 :=
    (map_mul h'.hom.chain.map.hom t t).symm.trans
      ((congrArg h'.hom.chain.map.hom ht).trans (map_one _))
  exact hru _ ⟨hr', (key h' hj' hr' rfl).symm.trans hi⟩

end LanglandsStatement.RootedGrassmannianPoint
