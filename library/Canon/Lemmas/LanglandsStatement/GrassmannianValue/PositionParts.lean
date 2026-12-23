import Canon.Lemmas.LanglandsTheory.CartanPosition.Orbit
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.FreePoints
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.SignCovers

/-!
# The parts of the affine Grassmannian of a torus

For a torus the affine Grassmannian at a rational point of the curve is, up to nilpotent functions,
the disjoint union of its parts of one relative position each.  On the gerbe of roots the rational
points of a part are isomorphic, and one of them covers it.

## Main definitions and results

* `LanglandsStatement.positionPart`: the points of a relative position, and those of the others;
* `LanglandsStatement.positionGerbe`: the part of a relative position;
* `LanglandsStatement.exists_idempotents_positionPart`: the parts are open and closed;
* `LanglandsStatement.nonempty_iso_positionGerbe`: the rational points of a part;
* `LanglandsStatement.coversReduced_positionGerbe`: one of them covers it.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat HopfAlgebra
  LanglandsTheory SatakeTheory DerivedGeometry

namespace LanglandsStatement

open FactorisationOperation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

variable (P : BorelTorus k H Λ) (x : testScheme (CommAlgCat.of k k) ⟶ X) (l : Λ →+ ℤ)

/-- The points whose images have only the position `l`, or only others. -/
def positionPart (b : Bool) : ObjectProperty (grassmannianGerbeAt (H := H) x).obj := fun A =>
  ∀ (B : (grassmannianGerbeAt (H := H) x).obj) (_ : A ⟶ B) (μ : Λ →+ ℤ),
    Nontrivial B.obj.obj.point.chain.algebra → HasPositionShape B.obj.obj P μ → (μ = l ↔ b = true)

variable {P x l} {b : Bool} {A : (grassmannianGerbeAt (H := H) x).obj}

/-- They pass to images. -/
theorem positionPart.of_hom {B : (grassmannianGerbeAt (H := H) x).obj} (φ : A ⟶ B)
    (h : positionPart P x l b A) : positionPart P x l b B := fun C ψ => h C (φ ≫ ψ)

/-- The rational points of a part have its position, or another one. -/
theorem positionPart.eq_iff {μ : Λ →+ ℤ} {c : (grassmannianGerbeAt (H := H) x).obj} (φ : A ⟶ c)
    (h : positionPart P x l b A) (hc : c ∈ pointsOver x (orbitPoints P x μ)) :
    μ = l ↔ b = true := by
  obtain ⟨⟨e⟩, hs⟩ := hasPosition_iff_shape.1 (mem_pointsOver_orbitPoints.1 hc).2
  exact h c φ μ (CommAlgCat.algEquivOfIso e).surjective.nontrivial hs

/-- A point of the position belongs to its part. -/
theorem positionPart_of_hasPositionShape (hT : Function.Injective P.torus)
    (h : HasPositionShape A.obj.obj P l) : positionPart P x l true A := fun _ f _ _ hμ =>
  iff_of_true (positionShape_unique hT hμ (hasPositionShape_of_chainHom f.hom.hom.hom.chain h)) rfl

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- A rational point of a part lies over the cell. -/
theorem positionPart.mem_orbitPoints (hH : IsReductive k H) (h : positionPart P x l true A)
    (hA : Nonempty (A.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k)) :
    A ∈ pointsOver x (orbitPoints P x l) := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_mem_orbitPoints P hH A hA
  exact (h.eq_iff (𝟙 A) hμ).2 rfl ▸ hμ

/-- So it has the position. -/
theorem positionPart.hasPositionShape (hH : IsReductive k H) (h : positionPart P x l true A)
    (hA : Nonempty (A.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k)) :
    HasPositionShape A.obj.obj P l :=
  (hasPosition_iff_shape.1 (mem_pointsOver_orbitPoints.1 (h.mem_orbitPoints hH hA)).2).2

/-- A morphism of chains to that of a point goes on to the chain of an image of a point. -/
theorem exists_pointHom_of_chainHom (hH : IsReductive k H) {A A' : RootedGrassmannianPoint k H X 0}
    (f : ChainPoint.Hom A.point.chain A'.point.chain) :
    ∃ (B : RootedGrassmannianPoint k H X 0) (g : A ⟶ B)
      (e : A'.point.chain.algebra ≅ B.point.chain.algebra), g.hom.chain.map = f.map ≫ e.hom ∧
        Nonempty (ChainPoint.Hom A'.point.chain B.point.chain) := by
  obtain ⟨B, g, e, hg⟩ := exists_pointHom hH A f.map
  obtain ⟨χ, -, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor f g.hom.chain
    (eqToHom (A'.operation_eq.trans B.operation_eq.symm)) e.hom
    ((eq_eqToHom_of_eq_identity A.operation_eq B.operation_eq _).trans
      (eq_eqToHom_of_eq_identity A.operation_eq B.operation_eq _).symm) hg.symm
  exact ⟨B, g, e, hg, ⟨χ⟩⟩

/-- An image of a point at a rational point of the curve is one. -/
def imageAt (A : (grassmannianGerbeAt (H := H) x).obj) {B : RootedGrassmannianPoint k H X 0}
    (f : A.obj.obj ⟶ B) : (grassmannianGerbeAt (H := H) x).obj :=
  ⟨⟨B, ClassicalPrestack.hasBaseChanges_of_hom A.obj.property f⟩,
    RootedGrassmannianPoint.IsAt.of_hom (ObjectProperty.homMk f) A.property⟩

/-- The morphism to it. -/
def toImageAt (A : (grassmannianGerbeAt (H := H) x).obj) {B : RootedGrassmannianPoint k H X 0}
    (f : A.obj.obj ⟶ B) : A ⟶ imageAt A f :=
  ObjectProperty.homMk (ObjectProperty.homMk f)

/-- Over a reduced algebra a point has a position near every prime, smooth locally. -/
theorem exists_smooth_image_hasPositionShape (hH : IsReductive k H)
    (hT : Function.Injective P.torus) (A : RootedGrassmannianPoint k H X 0)
    [_root_.IsReduced A.point.chain.algebra] (p : PrimeSpectrum A.point.chain.algebra) :
    ∃ (B : RootedGrassmannianPoint k H X 0) (f : A ⟶ B) (μ : Λ →+ ℤ),
      f.hom.chain.map.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap f.hom.chain.map.hom.toRingHom) ∧
          HasPositionShape B P μ := by
  obtain ⟨A', f, μ, hf, ⟨p, rfl⟩, h⟩ :=
    exists_smooth_hasPositionShape hH hT A.point.chain A.operation_eq p
  obtain ⟨B, g, e, hg, ⟨χ⟩⟩ := exists_pointHom_of_chainHom hH f
  refine ⟨B, g, μ, hg ▸ hf.comp ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    (.of_bijective (ConcreteCategory.bijective_of_isIso e.hom))).2,
      ⟨PrimeSpectrum.comap e.inv.hom.toRingHom p, ?_⟩, hasPositionShape_of_chainHom χ h⟩
  have h : g.hom.chain.map ≫ e.inv = f.map := by
    rw [hg, Category.assoc, e.hom_inv_id, Category.comp_id]
  exact congrArg (fun u => PrimeSpectrum.comap u.hom.toRingHom p) h

/-- The parts are disjoint. -/
theorem eq_of_positionPart (hH : IsReductive k H) (hT : Function.Injective P.torus) {b' : Bool}
    (h : positionPart P x l b A) (h' : positionPart P x l b' A)
    [_root_.IsReduced A.obj.obj.point.chain.algebra]
    [Nontrivial A.obj.obj.point.chain.algebra] : b = b' := by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum A.obj.obj.point.chain.algebra) := inferInstance
  obtain ⟨B, f, μ, -, ⟨q, -⟩, hB⟩ := exists_smooth_image_hasPositionShape hH hT A.obj.obj p
  have : Nontrivial B.point.chain.algebra := q.nontrivial
  exact Bool.eq_iff_iff.2 ((h _ (toImageAt A f) μ this hB).symm.trans
    (h' _ (toImageAt A f) μ this hB))

/-- **On a part the function of the position is constant.** -/
theorem isPositionFunction_of_positionPart (hH : IsReductive k H) (h : positionPart P x l b A) :
    IsPositionFunction P l A.obj.obj.point.chain (if b then 0 else 1) := by
  classical
  refine ⟨by split_ifs; exacts [.zero, .one], fun A' f μ hμ => ?_⟩
  obtain hA | hA := subsingleton_or_nontrivial A'.point.chain.algebra
  · exact Subsingleton.elim _ _
  obtain ⟨B, g, e, hg, ⟨χ⟩⟩ := exists_pointHom_of_chainHom hH f
  have : Nontrivial B.point.chain.algebra := (CommAlgCat.algEquivOfIso e).symm.surjective.nontrivial
  have := h _ (toImageAt A g) μ this (hasPositionShape_of_chainHom χ hμ)
  cases b <;> simp [this]

/-- **The parts are open and closed** over a reduced algebra. -/
theorem exists_idempotents_positionPart (hH : IsReductive k H) (hT : Function.Injective P.torus)
    (A : (grassmannianGerbeAt (H := H) x).obj) [_root_.IsReduced A.obj.obj.point.chain.algebra] :
    ∃ e : Fin 2 → A.obj.obj.point.chain.algebra, CompleteOrthogonalIdempotents e ∧
      ∀ (i : Fin 2) (B : (grassmannianGerbeAt (H := H) x).obj) (φ : A ⟶ B),
        φ.hom.hom.hom.chain.map.hom (e i) = 1 → ∃ b, positionPart P x l b B := by
  classical
  obtain ⟨e, he, h⟩ := exists_isPositionFunction P l hH hT A.obj.obj.point.chain
    A.obj.obj.operation_eq
  refine ⟨![e, 1 - e], CompleteOrthogonalIdempotents.of_isIdempotentElem he, fun i B φ hi => ?_⟩
  have key (C : (grassmannianGerbeAt (H := H) x).obj) (ψ : B ⟶ C) (μ)
      (hμ : HasPositionShape C.obj.obj P μ) :
      ψ.hom.hom.hom.chain.map.hom (φ.hom.hom.hom.chain.map.hom e) = if μ = l then 0 else 1 :=
    h C.obj.obj (φ ≫ ψ).hom.hom.hom.chain μ hμ
  fin_cases i
  · refine ⟨false, fun C ψ μ _ hμ => iff_of_false (fun h => ?_) Bool.false_ne_true⟩
    replace hi : φ.hom.hom.hom.chain.map.hom e = 1 := hi
    exact zero_ne_one (((key C ψ μ hμ).trans (if_pos h)).symm.trans
      ((congrArg ψ.hom.hom.hom.chain.map.hom hi).trans (map_one _)))
  · refine ⟨true, fun C ψ μ _ hμ => iff_of_true (by_contra fun h => ?_) rfl⟩
    replace hi : φ.hom.hom.hom.chain.map.hom (1 - e) = 1 := hi
    rw [map_sub, map_one, sub_eq_self] at hi
    exact zero_ne_one ((map_zero ψ.hom.hom.hom.chain.map.hom).symm.trans
      ((congrArg ψ.hom.hom.hom.chain.map.hom hi).symm.trans ((key C ψ μ hμ).trans (if_neg h))))

variable (P x l) in
/-- The part of the affine Grassmannian of one position. -/
abbrev positionGerbe : ClassicalPrestack k :=
  (grassmannianGerbeAt (H := H) x).restrictPoints (positionPart P x l true) positionPart.of_hom

/-- **The rational points of a part are isomorphic.** -/
theorem nonempty_iso_positionGerbe [IsCommMonObj (hopfGroup k H)] (hH : IsReductive k H)
    (a b : (positionGerbe P x l).obj)
    (ha : Nonempty ((positionGerbe P x l).p.obj a ≅ CommAlgCat.of k k))
    (hb : Nonempty ((positionGerbe P x l).p.obj b ≅ CommAlgCat.of k k)) : Nonempty (a ≅ b) := by
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj.obj
  let B : RootedGrassmannianPoint k H X 0 := b.obj.obj.obj
  have hA := a.property.hasPositionShape hH ha
  have hB := b.property.hasPositionShape hH hb
  obtain ⟨ea⟩ := ha
  obtain ⟨eb⟩ := hb
  let g : A.point.chain.algebra ⟶ B.point.chain.algebra := (ea ≪≫ eb.symm).hom
  let rb : k ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eb.symm).toRingEquiv
  have : IsLocalRing A.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso ea.symm).toRingEquiv.isLocalRing
  have : IsLocalRing B.point.chain.algebra := rb.isLocalRing
  obtain ⟨φ, hφ⟩ := Tori.exists_hom_of_hasPositionShape hH (A := A) (B := B) (fun c _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (rb.symm c)
    exact ⟨rb z, by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]⟩) g (fun i => by
      refine (b.obj.property i).trans ?_
      rw [a.obj.property, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
      exact congrArg (fun f => testHom f ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))) hA hB
  let ψ : a ⟶ b := ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk φ))
  have hψ : (positionGerbe P x l).p.map ψ = (ea ≪≫ eb.symm).hom := hφ
  have := (positionGerbe P x l).isStronglyCocartesian ψ
  have : IsIso ((positionGerbe P x l).p.map ψ) := hψ ▸ Iso.isIso_hom _
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (positionGerbe P x l).p
    ((positionGerbe P x l).p.map ψ) ψ
  exact ⟨asIso ψ⟩

variable (F : FreeRuns.{u, u + 1} k H X) {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}

/-- **A rational point with free roots covers the part of its position.** -/
theorem coversReduced_positionGerbe [IsCommMonObj (hopfGroup k H)] (hH : IsReductive k H)
    (hT : Function.Injective P.torus) {a : (positionGerbe P x l).obj}
    (ha : Nonempty ((positionGerbe P x l).p.obj a ≅ CommAlgCat.of k k))
    (hC : a.obj.obj.obj.point = F.rootedOf C) : (positionGerbe P x l).CoversReduced a where
  exists_smooth y hy p := by
    have hy' : _root_.IsReduced y.obj.obj.obj.point.chain.algebra := hy
    obtain ⟨B, f, μ, hf, ⟨q, rfl⟩, hμ⟩ :=
      exists_smooth_image_hasPositionShape hH hT y.obj.obj.obj p
    obtain ⟨D, g, hg, ⟨r, rfl⟩⟩ := exists_smooth_hom_freePoint F hH B q
    have : Nontrivial B.point.chain.algebra :=
      (PrimeSpectrum.comap g.hom.chain.map.hom.toRingHom r).nontrivial
    obtain rfl : μ = l := (y.property (imageAt y.obj f) (toImageAt y.obj f) μ this hμ).2 rfl
    let c : (grassmannianGerbeAt (H := H) x).obj := imageAt y.obj (f ≫ g)
    obtain ⟨e⟩ := id ha
    obtain ⟨m⟩ := exists_hom_freePoint_freePoint F hH (A := a.obj.obj.obj) (B := D)
      (e.hom ≫ CommAlgCat.ofHom (Algebra.ofId k _)) (fun i => by
        refine (c.property i).trans ?_
        rw [a.obj.property, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
        exact congrArg (fun f => testHom f ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _)))
      (a.property.hasPositionShape hH ha) (hasPositionShape_of_chainHom (B := D) g.hom.chain hμ)
    rw [freePoint_eq F hC] at m
    exact ⟨⟨c, positionPart.of_hom (toImageAt y.obj (f ≫ g)) y.property⟩,
      ObjectProperty.homMk (toImageAt y.obj (f ≫ g)),
      ⟨ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk m))⟩, hf.comp hg, r, rfl⟩
  exists_isColimit y g hg := by
    obtain ⟨e⟩ := ha
    obtain ⟨D, i, j, hj, hu⟩ := RootedGrassmannianPoint.exists_coproduct_of_hom hH g.hom.hom.hom
      fun f f' => (cancel_epi e.inv).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _))
    refine ⟨⟨imageAt y.obj j, positionPart.of_hom (toImageAt y.obj j) y.property⟩,
      ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk i)),
      ObjectProperty.homMk (toImageAt y.obj j),
      TrivialGroupChain.nonempty_isColimit fun w f f' => ?_, hj⟩
    obtain ⟨h, hh, hu⟩ := hu w.obj.obj.obj f.hom.hom.hom f'.hom.hom.hom
    exact ⟨ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk h)),
      ⟨ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hh.1)),
        ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hh.2))⟩,
      fun h' hh' => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
        (hu h'.hom.hom.hom ⟨congrArg (·.hom.hom.hom) hh'.1, congrArg (·.hom.hom.hom) hh'.2⟩)))⟩

end LanglandsStatement

end
