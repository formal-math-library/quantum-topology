import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleCover
import Canon.Lemmas.LanglandsTheory.Grassmannian.RootSign
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Modification
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PowerAtlas
import Canon.Lemmas.RingTheory.LineSquareRoot
import Canon.Lemmas.SatakeTheory.Tori.TrivialGroup

/-!
# Étale covers of the Grassmannian of the trivial group

For the trivial group a point of the gerbe of roots on the Grassmannian is a tuple of points of the
curve with a line whose square is trivial.  Over an étale double cover the line has a generator of
square one, and then morphisms are maps of algebras.  So an affine étale cover of a power of a
smooth curve covers the gerbe.

## Main results

* `LanglandsStatement.TrivialGroupChain.exists_rootCover`: the double cover;
* `LanglandsStatement.TrivialGroupChain.exists_coproduct`: coproducts of points;
* `LanglandsStatement.TrivialGroupChain.exists_etaleCover_grassmannianGerbe`: the cover.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands InfinityCat
  CartesianMonoidalCategory DerivedGeometry
open scoped TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ CommAlgCat.{u} k}

/-- Maps out of a point with base changes factor uniquely. -/
theorem hasBaseChanges.existsUnique_factor {a b c : C} (h : hasBaseChanges p a) (φ : a ⟶ b)
    (ψ : a ⟶ c) {t : p.obj b ⟶ p.obj c} (ht : p.map φ ≫ t = p.map ψ) :
    ∃! χ : b ⟶ c, p.map χ = t ∧ φ ≫ χ = ψ := by
  have := h.2 b φ
  have : p.IsHomLift (p.map φ ≫ t) ψ := ht ▸ IsHomLift.map p ψ
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ :=
    Functor.IsStronglyCocartesian.universal_property p (p.map φ) φ t _ rfl ψ
  exact ⟨χ, ⟨(IsHomLift.eq_of_isHomLift p t χ).symm, hc⟩,
    fun χ' hχ' => hu χ' ⟨hχ'.1 ▸ IsHomLift.map p χ', hχ'.2⟩⟩

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement.TrivialGroupChain

open FactorisationOperation

attribute [local instance] subsingleton_sectionsOn

/-- A quotient of the base ring has no derivations but zero. -/
private theorem subsingleton_derivation_of_algebraMap {R A M : Type*} {_ : CommSemiring R}
    {_ : CommSemiring A} {_ : AddCommMonoid M} {_ : Algebra R A} {_ : Module A M}
    {_ : Module R M} (h : Function.Surjective (algebraMap R A)) :
    Subsingleton (Derivation R A M) :=
  ⟨fun D D' => Derivation.ext fun a => by
    obtain ⟨r, rfl⟩ := h a
    rw [D.map_algebraMap, D'.map_algebraMap]⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- The trivial group has no tangent vectors but zero. -/
private instance pointDerivationSubsingleton : Subsingleton (HopfAlgebra.PointDerivation k k) := by
  first
  | infer_instance
  | unfold HopfAlgebra.PointDerivation
    exact subsingleton_derivation_of_algebraMap fun x => ⟨x, rfl⟩
  | exact ⟨fun D D' => Subtype.ext (Subsingleton.elim _ _)⟩
  | refine ⟨fun D D' => ?_⟩
    obtain ⟨D, hD⟩ := D
    obtain ⟨D', hD'⟩ := D'
    have h := hD 1 1
    have h' := hD' 1 1
    simp at h h'
    obtain rfl : D = D' := congrArg WithConv.toConv (LinearMap.ext_ring (h.trans h'.symm))
    rfl

/-- The bundles of a point of the trivial group are their bases. -/
theorem isTrivialised (A : RootedGrassmannianPoint k k X n) : IsTrivialised A := fun _ =>
  SatakeTheory.Tori.isIso_proj_of_isIso_toUnit
    (isIso_of_isTerminal (isTerminal_hopfGroup (k := k)).some isTerminalTensorUnit _) _

section Line

variable {A B C : RootedGrassmannianPoint k k X n}

/-- The run of a point. -/
def run (A : RootedGrassmannianPoint k k X n) : RootSet A.point.chain.operation :=
  (LanglandsTheory.Grassmannian.nonempty_rootSet A).some

/-- It is the only one. -/
theorem eq_run (D : RootSet A.point.chain.operation) : D = run A :=
  (subsingleton_rootSet A).elim _ _

/-- The runs of points lie over each other. -/
theorem isComap_run (f : A ⟶ B) : RootSet.IsComap f.hom.chain.operation (run A) (run B) := by
  rw [← eq_run (RootSet.comap f.hom.chain.operation (run B))]
  exact RootSet.isComap_comap _ _

/-- The map of roots of a morphism. -/
def lineMap (f : A ⟶ B) :
    A.point.root (run A) →ₛₗ[f.hom.chain.map.hom.toRingHom] B.point.root (run B) :=
  f.hom.root (isComap_run f)

/-- The map of roots of a composite. -/
theorem lineMap_comp (f : A ⟶ B) (g : B ⟶ C) (x : A.point.root (run A)) :
    lineMap (f ≫ g) x = lineMap g (lineMap f x) :=
  RootedChainPoint.Hom.comp_root f.hom g.hom _ _ _ x

/-- The maps of roots keep the values of squares. -/
theorem form_lineMap (f : A ⟶ B) (x y : A.point.root (run A)) :
    squareForm B (run B) (lineMap f x ⊗ₜ lineMap f y) =
      f.hom.chain.map.hom (squareForm A (run A) (x ⊗ₜ y)) :=
  (isRunPushed_iff f.hom.chain _).1 (f.hom.root_square (isComap_run f) x y)

/-- The square of a root is the algebra. -/
theorem bijective_squareForm (A : RootedGrassmannianPoint k k X n) :
    Function.Bijective (squareForm A (run A)) :=
  (runEquiv A.point.chain (run A)).bijective.comp (A.point.square_bijective _)

/-- A generator of the root with square one. -/
theorem exists_isGenerator {e : A.point.root (run A)}
    (he : Function.Surjective
      (LinearMap.toSpanSingleton A.point.chain.algebra (A.point.root (run A)) e))
    (h : squareForm A (run A) (e ⊗ₜ e) = 1) : ∃ eA, IsGenerator A eA ∧ eA (run A) = e := by
  have := A.point.invertible (run A)
  refine ⟨fun D => A.point.rootCast (eq_run D).symm e, fun D => ?_, A.point.rootCast_rfl _ e⟩
  obtain rfl := eq_run D
  dsimp only
  rw [RootedChainPoint.rootCast_rfl]
  exact ⟨Module.Invertible.bijective_of_surjective he, h⟩

/-- The points of the curve, numbered. -/
def tuple (A : RootedGrassmannianPoint k k X n) (i : Fin (n + 1)) :
    testScheme A.point.chain.algebra ⟶ X :=
  A.point.chain.points (A.labels i)

/-- Maps of algebras that take the points of the curve to each other. -/
theorem points_eq_iff {g : A.point.chain.algebra ⟶ B.point.chain.algebra} :
    (∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i)) ↔
      ∀ i, tuple B i = testHom g ≫ tuple A i := by
  have h i : labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) (B.labels i) =
    A.labels i := RootedGrassmannianPoint.labelMap_eq _ rfl rfl
  refine ⟨fun H i => ?_, fun H i => ?_⟩
  · rw [tuple, H, h]
    rfl
  · obtain ⟨j, rfl⟩ := B.labels.surjective i
    rw [h]
    exact H j

/-- Morphisms take the points of the curve to each other. -/
theorem tuple_eq (f : A ⟶ B) (i : Fin (n + 1)) :
    tuple B i = testHom f.hom.chain.map ≫ tuple A i := by
  refine points_eq_iff.1 (fun i => ?_) i
  rw [← f.operation_eq]
  exact f.hom.chain.points_eq i

/-- A morphism for every map of algebras and every value of the root. -/
theorem exists_hom_of_tuple {eA : ∀ D, A.point.root D} (he : IsGenerator A eA)
    {eB : ∀ D, B.point.root D} (he' : IsGenerator B eB)
    {g : A.point.chain.algebra ⟶ B.point.chain.algebra}
    (hg : ∀ i, tuple B i = testHom g ≫ tuple A i) :
    ∃ f : A ⟶ B, f.hom.chain.map = g ∧ lineMap f (eA (run A)) = eB (run B) := by
  obtain ⟨f, hf, h⟩ := exists_hom (isTrivialised A) (isTrivialised B) he he' g (points_eq_iff.2 hg)
  exact ⟨f, hf, h _ _ (isComap_run f)⟩

/-- A morphism is fixed by its map of algebras and the image of a generator of the root. -/
theorem hom_ext_of_lineMap {eA : ∀ D, A.point.root D} (he : IsGenerator A eA) {f g : A ⟶ B}
    (h : f.hom.chain.map = g.hom.chain.map)
    (h' : lineMap f (eA (run A)) = lineMap g (eA (run A))) : f = g := by
  refine hom_ext (isTrivialised A) (fun D => (he D).1.2) f g h fun D D' hf hg => ?_
  obtain rfl := eq_run D
  obtain rfl := eq_run D'
  exact h'

end Line

open RootedGrassmannianPoint (toAlgebra)

/-- A point with base changes has one along every map. -/
theorem exists_baseChange {Y : RootedGrassmannianPoint k k X n}
    (hY : ClassicalPrestack.hasBaseChanges (toAlgebra k k X n) Y) {B : CommAlgCat.{u} k}
    (c : Y.point.chain.algebra ⟶ B) : ∃ (Z : RootedGrassmannianPoint k k X n) (φ : Y ⟶ Z),
      Z.point.chain.algebra = B ∧ HEq φ.hom.chain.map c := by
  obtain ⟨Z, φ, hφ⟩ := hY.1 c
  obtain rfl : (toAlgebra k k X n).obj Z = B := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ c φ hφ
  exact ⟨Z, φ, rfl, heq_of_eq
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (toAlgebra k k X n) _ _ c φ hφ).symm⟩

/-- **Over an étale cover a point has a root with a generator of square one**, universally. -/
theorem exists_rootCover (h₂ : IsUnit (2 : k)) (Y : RootedGrassmannianPoint k k X n)
    (hY : ClassicalPrestack.hasBaseChanges (toAlgebra k k X n) Y) :
    ∃ (Z : RootedGrassmannianPoint k k X n) (φ : Y ⟶ Z) (eZ : ∀ D, Z.point.root D),
      IsGenerator Z eZ ∧ φ.hom.chain.map.hom.toRingHom.Etale ∧
      Function.Surjective (PrimeSpectrum.comap φ.hom.chain.map.hom.toRingHom) ∧
      ∀ (W : RootedGrassmannianPoint k k X n) (eW : ∀ D, W.point.root D), IsGenerator W eW →
        ∀ g : Y ⟶ W, ∃! h : Z ⟶ W, φ ≫ h = g ∧ lineMap h (eZ (run Z)) = eW (run W) := by
  have := Y.point.invertible (run Y)
  have h₂' : IsUnit (2 : Y.point.chain.algebra) := by
    rw [← map_ofNat (algebraMap k Y.point.chain.algebra)]
    exact h₂.map _
  obtain ⟨B, c, i, hc, hs, hi, hu⟩ := Module.Invertible.exists_doubleCover
    (bijective_squareForm Y) h₂'
  obtain ⟨Z, φ, rfl, hφ⟩ := exists_baseChange hY c
  obtain rfl := eq_of_heq hφ
  obtain ⟨e, he, heu⟩ := Module.Invertible.existsUnique_generator (bijective_squareForm Y).2 i hi
    (lineMap φ)
  have hsq : squareForm Z (run Z) (e ⊗ₜ e) = 1 := by
    obtain ⟨t, ht⟩ := (bijective_squareForm Y).2 1
    have h (u) : φ.hom.chain.map.hom (squareForm Y (run Y) u) =
        φ.hom.chain.map.hom (squareForm Y (run Y) u) * squareForm Z (run Z) (e ⊗ₜ e) := by
      induction u with
      | zero => rw [map_zero, map_zero, zero_mul]
      | add u v hu hv => rw [map_add, map_add, add_mul, ← hu, ← hv]
      | tmul x y =>
        have h₁ := form_lineMap φ x y
        rw [he, he, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, ← hi] at h₁
        rw [← hi]
        linear_combination -h₁
    have := h t
    rw [ht, map_one, one_mul] at this
    exact this.symm
  have hsurj : Function.Surjective
      (LinearMap.toSpanSingleton Z.point.chain.algebra (Z.point.root (run Z)) e) := fun y => by
    have hy := (φ.hom.span_root (isComap_run φ)).ge (Submodule.mem_top (x := y))
    have hle : Submodule.span Z.point.chain.algebra (Set.range (φ.hom.root (isComap_run φ))) ≤
        LinearMap.range
          (LinearMap.toSpanSingleton Z.point.chain.algebra (Z.point.root (run Z)) e) :=
      Submodule.span_le.2 fun _ ⟨x, hx⟩ => ⟨i x, (he x).symm.trans hx⟩
    exact hle hy
  obtain ⟨eZ, heZ, hrun⟩ := exists_isGenerator hsurj hsq
  refine ⟨Z, φ, eZ, heZ, hc, hs, fun W eW heW g => ?_⟩
  let q := LinearEquiv.ofBijective _ (heW (run W)).1
  let j : Y.point.root (run Y) →ₛₗ[g.hom.chain.map.hom.toRingHom] W.point.chain.algebra :=
    q.symm.toLinearMap.comp (lineMap g)
  have hj (z) : lineMap g z = j z • eW (run W) := (q.apply_symm_apply (lineMap g z)).symm
  have hjj (x y) : j x * j y = g.hom.chain.map.hom (squareForm Y (run Y) (x ⊗ₜ y)) := by
    rw [← form_lineMap, hj, hj]
    exact (tmul_smul_smul (squareForm W (run W)) (heW (run W)).2 _ _).symm
  obtain ⟨t, ⟨ht, htj⟩, htu⟩ := hu _ g.hom.chain.map j hjj
  obtain ⟨h, ⟨hmap, hφh⟩, hhu⟩ := hY.existsUnique_factor φ g ht
  have hval (h' : Z ⟶ W) (hh' : φ ≫ h' = g) (z) :
      lineMap g z = h'.hom.chain.map.hom (i z) • lineMap h' e := by
    subst hh'
    rw [lineMap_comp, he, map_smulₛₗ]
    rfl
  refine ⟨h, ⟨hφh, ?_⟩, fun h' hh' => hhu h' ⟨htu _ ⟨?_, fun x => ?_⟩, hh'.1⟩⟩
  · rw [hrun]
    refine (Module.Invertible.existsUnique_generator (bijective_squareForm Y).2 j hjj
      (lineMap g)).unique (fun z => ?_) hj
    rw [hval h hφh z, ← htj, ← hmap]
    rfl
  · exact congrArg (fun f => f.hom.chain.map) hh'.1
  · refine (heW (run W)).1.1 ?_
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, ← hj, hval h' hh'.1 x,
      ← hh'.2, hrun]
    rfl

/-- **Coproducts with a point whose root has a generator of square one**, from pushouts of algebras
over the points. -/
theorem exists_coproduct (h₂ : IsUnit (2 : k)) {A Y : RootedGrassmannianPoint k k X n}
    {eA : ∀ D, A.point.root D} (hA : IsGenerator A eA)
    (hY : ClassicalPrestack.hasBaseChanges (toAlgebra k k X n) Y) {T : CommAlgCat.{u} k}
    (a : A.point.chain.algebra ⟶ T) (b : Y.point.chain.algebra ⟶ T)
    (hT : ∀ i, testHom a ≫ tuple A i = testHom b ≫ tuple Y i)
    (hu : ∀ {D : CommAlgCat.{u} k} (f : A.point.chain.algebra ⟶ D) (g : Y.point.chain.algebra ⟶ D),
      (∀ i, testHom f ≫ tuple A i = testHom g ≫ tuple Y i) → ∃! t : T ⟶ D, a ≫ t = f ∧ b ≫ t = g)
    (hb : b.hom.toRingHom.Etale)
    (hs : Function.Surjective (PrimeSpectrum.comap b.hom.toRingHom)) :
    ∃ (Z : RootedGrassmannianPoint k k X n) (i : A ⟶ Z) (j : Y ⟶ Z),
      j.hom.chain.map.hom.toRingHom.Etale ∧
      Function.Surjective (PrimeSpectrum.comap j.hom.chain.map.hom.toRingHom) ∧
      ∀ (W) (f : A ⟶ W) (g : Y ⟶ W), ∃! h : Z ⟶ W, i ≫ h = f ∧ j ≫ h = g := by
  obtain ⟨Y₁, φ, rfl, hφ⟩ := exists_baseChange hY b
  obtain rfl := eq_of_heq hφ
  obtain ⟨Z, ψ, eZ, heZ, hψ, hsψ, huψ⟩ :=
    exists_rootCover h₂ Y₁ (ClassicalPrestack.hasBaseChanges_of_hom hY φ)
  obtain ⟨i, hi, hie⟩ := exists_hom_of_tuple hA heZ (g := a ≫ ψ.hom.chain.map) fun i => by
    rw [tuple_eq ψ, tuple_eq φ, ← hT, PuncturedDiscData.testHom_comp, Category.assoc]
  have hmap {C : RootedGrassmannianPoint k k X n} (h : Z ⟶ C) :
      (i ≫ h).hom.chain.map = a ≫ (ψ ≫ h).hom.chain.map := by
    refine (congrArg (· ≫ h.hom.chain.map) hi).trans (Category.assoc _ _ _)
  refine ⟨Z, i, φ ≫ ψ, RingHom.Etale.stableUnderComposition _ _ hb hψ, fun p => ?_, fun W f g => ?_⟩
  · obtain ⟨q, rfl⟩ := hs p
    obtain ⟨r, rfl⟩ := hsψ q
    exact ⟨r, rfl⟩
  obtain ⟨t, ⟨hta, htb⟩, htu⟩ := hu f.hom.chain.map g.hom.chain.map
    fun i => (tuple_eq f i).symm.trans (tuple_eq g i)
  obtain ⟨g₁, ⟨hg₁, hφg⟩, hg₁u⟩ := hY.existsUnique_factor φ g htb
  have hfe : lineMap f (eA (run A)) = imageGenerator f eA (run W) := root_eq_imageGenerator f _
  obtain ⟨h, ⟨hψh, hhe⟩, hhu⟩ := huψ W _ (isGenerator_image hA f) g₁
  refine ⟨h, ⟨hom_ext_of_lineMap hA ?_ ?_, ?_⟩,
    fun h' hh' => hhu h' ⟨hg₁u _ ⟨htu _ ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · rw [hmap, hψh, ← hta, ← hg₁]
    rfl
  · rw [lineMap_comp, hie, hhe, hfe]
  · rw [Category.assoc, hψh, hφg]
  · exact (hmap h').symm.trans (congrArg (fun f => f.hom.chain.map) hh'.1)
  · exact congrArg (fun f => f.hom.chain.map) ((Category.assoc _ _ _).symm.trans hh'.2)
  · exact (Category.assoc _ _ _).symm.trans hh'.2
  · rw [← hie, ← lineMap_comp, hh'.1, hfe]

/-- A coproduct of two objects from unique maps out of it. -/
theorem nonempty_isColimit {C : Type*} [Category C] {a y c : C} {i : a ⟶ c} {j : y ⟶ c}
    (h : ∀ (w : C) (f : a ⟶ w) (g : y ⟶ w), ∃! h : c ⟶ w, i ≫ h = f ∧ j ≫ h = g) :
    Nonempty (IsColimit (BinaryCofan.mk i j)) :=
  ⟨BinaryCofan.IsColimit.mk _ (fun f g => (h _ f g).choose) (fun f g => (h _ f g).choose_spec.1.1)
    (fun f g => (h _ f g).choose_spec.1.2) fun f g m hf hg => (h _ f g).choose_spec.2 m ⟨hf, hg⟩⟩

/-- **The gerbe of the trivial group on the powers of a smooth curve has an étale cover** by an
affine scheme with étale coordinates. -/
theorem exists_etaleCover_grassmannianGerbe [SmoothOfRelativeDimension 1 X.hom]
    (h₂ : IsUnit (2 : k)) : ∃ (a : (grassmannianGerbe k k X n).obj)
      (f : MvPolynomial (Fin (n + 1)) k →ₐ[k] (grassmannianGerbe k k X n).p.obj a), f.Etale ∧
      (grassmannianGerbe k k X n).IsEtaleCover a := by
  obtain ⟨B, p, f, hf, hp⟩ := exists_powerCover X (n + 1)
  refine ⟨⟨grassmannianPoint p, hasBaseChanges_grassmannianPoint _⟩, f, hf, fun y => ?_⟩
  obtain ⟨T, a, b, h, hb, hs, hu⟩ := hp (tuple y.obj)
  obtain ⟨Z, i, j, hj, hs, hu⟩ := exists_coproduct h₂ (isGenerator_grassmannianPoint p) y.property
    a b h hu hb hs
  refine ⟨⟨Z, ClassicalPrestack.hasBaseChanges_of_hom y.property j⟩, ObjectProperty.homMk i,
    ObjectProperty.homMk j, nonempty_isColimit fun w f g => ?_, hj, hs⟩
  obtain ⟨h, hh, hu⟩ := hu w.obj f.hom g.hom
  exact ⟨ObjectProperty.homMk h, ⟨ObjectProperty.hom_ext _ hh.1, ObjectProperty.hom_ext _ hh.2⟩,
    fun h' hh' => ObjectProperty.hom_ext _
      (hu h'.hom ⟨congrArg (·.hom) hh'.1, congrArg (·.hom) hh'.2⟩)⟩

end LanglandsStatement.TrivialGroupChain

end
