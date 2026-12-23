import Canon.LanglandsStatement.Satake.SatakeCategory
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageComposition
import Canon.Lemmas.LanglandsSatake.Convolution.DegreeTransport
import Canon.Lemmas.LanglandsSatake.Exact.InvariancePush
import Canon.Lemmas.LanglandsSatake.Exact.RelativeDimension
import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.LanglandsSatake.Level.InclusionSquares
import Canon.Lemmas.LanglandsStatement.Satake.JetSpaceSmooth

/-!
# A Satake module spreads to the higher levels

The direct image of a Satake module along the inclusion of the next level is a Satake module
there: it is holonomic, lives on the Schubert varieties of the next level, and by base change
along the squares of the action and of the projection it is invariant.  So every Satake module
is the member of an object of the Satake category stable from its level on.

## Main results

* `LanglandsSatake.isSatakeModule_pushforward`
* `LanglandsSatake.exists_satakeCategory_of_module`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsStatement.MatrixRealisation ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

section Push

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The direct image of a module along a closed immersion is the module pushed forward. -/
theorem nonempty_directImage_singleObj_iso {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] (f : X ⟶ Y) [IsClosedImmersion f.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((pushforwardDModule f).obj M)) := by
  have hf : Topology.IsClosedEmbedding f.left.base := f.left.isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion f
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  exact ⟨(directImageIsoEmbeddingImage f hf hflat).app
      ⟨(DerivedCategory.singleFunctor _ 0).obj M, ⟨0, inferInstance⟩⟩ ≪≫
    ((transferBimoduleLeft f).embeddingImage.mapDerivedCategorySingleFunctor 0).app M⟩

variable [IsAlgClosed k]

/-- The pushforward of a holonomic module along a closed immersion is holonomic. -/
theorem isHolonomicDModule_pushforward {X Y : SmoothVariety k} (f : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom f)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((pushforwardDModule f.hom).obj M) := by
  have := X.property.1
  have := Y.property.1
  have : IsClosedImmersion f.hom.left := ‹_›
  obtain ⟨e⟩ := nonempty_directImage_singleObj_iso f.hom M
  exact ObjectProperty.prop_of_iso IsHolonomicDModule
    ((DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _)
    ((holonomicPreservation.push f _ (holonomicComplexes_of_module hM)).2 0)

omit [IsAlgClosed k] in
/-- The direct image in `Hol` of a module along a closed immersion is the module pushed
forward. -/
theorem nonempty_holPush_singleObj_iso {P : HolonomicPreservation.{w} k} {X Y : SmoothVariety k}
    (f : X ⟶ Y) [IsClosedImmersion (toSchemeHom f)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (h : holonomicComplexes X.obj ((DerivedCategory.singleFunctor _ 0).obj M)) :
    Nonempty (((P.holPush f).obj ⟨_, h⟩).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj ((pushforwardDModule f.hom).obj M)) := by
  have := X.property.1
  have := Y.property.1
  have : IsClosedImmersion f.hom.left := ‹_›
  exact nonempty_directImage_singleObj_iso f.hom M

omit [IsAlgClosed k] in
/-- Invariance along two maps passes to the maps composed with a map before them, read on
derived inverse images. -/
theorem nonempty_derivedInverseImage_comp_iso {X Z Z' : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Z.hom] [Smooth Z'.hom] (g : Z' ⟶ Z) (a p : Z ⟶ X) [Smooth a.left]
    [Smooth p.left] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) (h : IsInvariantAlong a p M) :
    Nonempty ((derivedInverseImage (g ≫ a)).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (derivedInverseImage (g ≫ p)).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := h
  obtain ⟨α⟩ := nonempty_iso_of_isUniversal (isUniversal_transferUnit a hM.isQuasicoherent) hφ
  obtain ⟨β⟩ := nonempty_iso_of_isUniversal (isUniversal_transferUnit p hM.isQuasicoherent) hψ
  obtain ⟨γ⟩ := nonempty_derivedInverseImage_single_iso a M
  obtain ⟨δ⟩ := nonempty_derivedInverseImage_single_iso p M
  let B : DerivedCategory.TStructure.t.bounded.FullSubcategory :=
    ⟨(DerivedCategory.singleFunctor _ 0).obj M, (holonomicComplexes_of_module hM).1⟩
  exact ⟨((derivedInverseImageCompIso g a).app B).symm ≪≫
    (derivedInverseImage g).mapIso
      (γ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (α ≪≫ β.symm) ≪≫ δ.symm) ≪≫
    (derivedInverseImageCompIso g p).app B⟩

/-- The direct image of a holonomic module along a closed immersion is invariant along `a` and `p`
if the module is invariant along the maps above them. -/
private theorem isInvariantAlong_pushforward {X Y X' Y' : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom]
    (hX : smoothSeparated k X) (hY : smoothSeparated k Y) (hX' : smoothSeparated k X')
    (hY' : smoothSeparated k Y') (f : X ⟶ Y) (f' : X' ⟶ Y') (a p : Y' ⟶ Y) (a' p' : X' ⟶ X)
    (hf : IsClosedImmersion f.left) (d : ℕ) (had : SmoothOfRelativeDimension d a.left)
    (hpd : SmoothOfRelativeDimension d p.left)
    (ha : IsPullback a'.left f'.left f.left a.left) (hp : IsPullback p'.left f'.left f.left p.left)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (γ : (derivedInverseImage a').obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (derivedInverseImage p').obj ((DerivedCategory.singleFunctor _ 0).obj M)) :
    IsHolonomicDModule ((pushforwardDModule f).obj M) ∧
      IsInvariantAlong a p ((pushforwardDModule f).obj M) := by
  obtain ⟨X, rfl⟩ : ∃ Z : SmoothVariety k, Z.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Z : SmoothVariety k, Z.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  obtain ⟨X', rfl⟩ : ∃ Z : SmoothVariety k, Z.obj = X' := ⟨⟨X', hX'⟩, rfl⟩
  obtain ⟨Y', rfl⟩ : ∃ Z : SmoothVariety k, Z.obj = Y' := ⟨⟨Y', hY'⟩, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ g : X ⟶ Y, g.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  obtain ⟨f', rfl⟩ : ∃ g : X' ⟶ Y', g.hom = f' := ⟨ObjectProperty.homMk f', rfl⟩
  obtain ⟨a, rfl⟩ : ∃ g : Y' ⟶ Y, g.hom = a := ⟨ObjectProperty.homMk a, rfl⟩
  obtain ⟨p, rfl⟩ : ∃ g : Y' ⟶ Y, g.hom = p := ⟨ObjectProperty.homMk p, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ g : X' ⟶ X, g.hom = a' := ⟨ObjectProperty.homMk a', rfl⟩
  obtain ⟨p', rfl⟩ : ∃ g : X' ⟶ X, g.hom = p' := ⟨ObjectProperty.homMk p', rfl⟩
  have : IsClosedImmersion (toSchemeHom f) := hf
  have : SmoothOfRelativeDimension d (toSchemeHom a) := had
  have : SmoothOfRelativeDimension d (toSchemeHom p) := hpd
  have hpush := isHolonomicDModule_pushforward f hM
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation (k := k))
  exact ⟨hpush, isInvariantAlong_of_iso_push I f f' a p a' p' d ha hp
    ⟨_, holonomicComplexes_of_module hM⟩ ⟨γ⟩ hpush.isQuasicoherent
    (nonempty_holPush_singleObj_iso f (holonomicComplexes_of_module hM)).some⟩

end Push

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {N : ℕ}

omit [CharZero k] in
/-- The inclusion carries the Schubert varieties into those of the next level. -/
theorem image_schubertVariety_subset (l : X →+ ℤ) :
    (ρ.ambientInclusion N k).left '' ρ.schubertVariety P N l ⊆
      ρ.schubertVariety P (N + 1) l := by
  refine (image_closure_subset_closure_image (ρ.ambientInclusion N k).left.continuous).trans
    (closure_mono ?_)
  rintro _ ⟨_, ⟨g, ⟨hg, hl⟩, rfl⟩, rfl⟩
  exact ⟨g, ⟨fun j a b n hn => hg j a b n (by omega), hl⟩,
    (ρ.ambientInclusion_loopClosedPoint N hg).symm⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {P} {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG in
/-- **The direct image in the next level of a Satake module is a Satake module.** -/
theorem isSatakeModule_pushforward (hM : ρ.IsSatakeModule P N M) :
    ρ.IsSatakeModule P (N + 1)
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj M) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun Y => HasDerivedCategory.standard _
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := ρ.isClosedImmersion_ambientInclusion N k
  have := JetAlgebra.smooth k H (2 * N)
  have := JetAlgebra.smooth k H (2 * (N + 1))
  obtain ⟨hhol, ⟨S, hS⟩, hinv⟩ := hM
  suffices h : IsHolonomicDModule ((pushforwardDModule (ρ.ambientInclusion N k)).obj M) ∧
      IsInvariantAlong (ρ.ambientAction (N + 1))
        (ρ.ambientProjection (N + 1) (JetAlgebra k H (2 * (N + 1))))
        ((pushforwardDModule (ρ.ambientInclusion N k)).obj M) by
    refine ⟨h.1, ⟨S, fun V hV => ?_⟩, h.2⟩
    refine (isZeroOn_pushforwardDModule_iff (ρ.ambientInclusion N k) M).2
      (hS _ (Set.disjoint_left.2 fun x hx hxS => ?_))
    obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.1 hxS
    exact Set.disjoint_left.1 hV hx
      (Set.mem_biUnion hl (image_schubertVariety_subset ρ P l ⟨x, hxl, rfl⟩))
  -- invariance, by base change
  obtain ⟨π, hπ⟩ := exists_truncation (k := k) (H := H) N
  let C₀ := fun j => (ρ.jetMatrix j N).map π
  have hC₀ : ∀ j, ∃ E, C₀ j * E = 1 := fun j =>
    ⟨(ρ.jetMatrix_rightInverse j N).choose.map π, by
      rw [← Matrix.map_mul, (ρ.jetMatrix_rightInverse j N).choose_spec,
        Matrix.map_one _ (map_zero _) (map_one _)]⟩
  let J' := JetAlgebra k H (2 * (N + 1))
  have hw : ρ.ambientMap N π.toRingHom (fun _ => 1) (fun _ => ⟨1, one_mul 1⟩) ≫
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))).obj
        (ρ.latticeAmbient N (JetAlgebra k H (2 * N)))).hom = (familySource ρ J' N).hom := by
    rw [Over.map_obj_hom, ← Category.assoc, MatrixRealisation.ambientMap_hom, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => _ ≫ Spec.map (CommRingCat.ofHom φ)) π.comp_algebraMap
  let g : familySource ρ J' N ⟶ (Over.map (Spec.map (CommRingCat.ofHom
      (algebraMap k (JetAlgebra k H (2 * N)))))).obj (ρ.latticeAmbient N _) :=
    Over.homMk (ρ.ambientMap N π.toRingHom (fun _ => 1) fun _ => ⟨1, one_mul 1⟩) hw
  have hga : g ≫ ρ.ambientAction N = ρ.familyAction N C₀ hC₀ := by
    refine Over.OverMorphism.ext ?_
    show ρ.ambientMap N _ _ _ ≫ ρ.ambientMap N _ _ _ = ρ.ambientMap N _ _ _
    have e : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) J') *
        (ρ.jetMatrix j N).map π.toRingHom = C₀ j := fun j => one_mul _
    rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => by rw [e j]; exact hC₀ j]
    exact ρ.ambientMap_congr N π.comp_algebraMap (funext e) _ _
  have hgp : g ≫ ρ.ambientProjection N (JetAlgebra k H (2 * N)) =
      ρ.ambientProjection N J' := by
    refine Over.OverMorphism.ext ?_
    show ρ.ambientMap N _ _ _ ≫ ρ.ambientMap N _ _ _ = ρ.ambientMap N _ _ _
    have e : ∀ j, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) J') *
        (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) (JetAlgebra k H (2 * N))).map π.toRingHom = 1 :=
      fun j => by rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rw [ρ.ambientMap_comp N _ _ _ _ _ _ fun j => ⟨1, by rw [e j, mul_one]⟩]
    exact ρ.ambientMap_congr N π.comp_algebraMap (funext e) _ _
  obtain ⟨d, hd₁, hd₂⟩ := exists_smoothOfRelativeDimension_ambientAction ρ (N + 1)
  have := ρ.smooth_latticeAmbient_jets (k := k) N
  have : Smooth (familySource ρ J' N).hom := (smoothSeparated_familySource ρ J' N).1
  have := ρ.smooth_ambientAction N
  have := ρ.smooth_ambientProjection N
  obtain ⟨γ⟩ := nonempty_derivedInverseImage_comp_iso g (ρ.ambientAction N)
    (ρ.ambientProjection N (JetAlgebra k H (2 * N))) hhol hinv
  rw [hga, hgp] at γ
  exact isInvariantAlong_pushforward (smoothSeparated_latticeAmbient ρ N)
    (smoothSeparated_latticeAmbient ρ (N + 1)) (smoothSeparated_familySource ρ J' N)
    (smoothSeparated_familySource ρ J' (N + 1)) (ρ.ambientInclusion N k)
    (Over.homMk (ρ.ambientInclusion N J').left
      (by rw [Over.map_obj_hom, Over.map_obj_hom, ← Category.assoc, Over.w]))
    (ρ.ambientAction (N + 1)) (ρ.ambientProjection (N + 1) J') (ρ.familyAction N C₀ hC₀)
    (ρ.ambientProjection N J') inferInstance d hd₁ hd₂
    (isPullback_ambientInclusion_familyAction ρ N C₀ hC₀ (fun j => ρ.jetMatrix j (N + 1))
      (fun j => ρ.jetMatrix_rightInverse j (N + 1))
      fun j => slotMatrix_mul_jetMatrix ρ N j π hπ)
    (isPullback_ambientInclusion_projection ρ N J') hhol γ

include hG in
/-- **A Satake module is the member at its level of an object of the Satake category.** -/
theorem exists_satakeCategory_of_module (hM : ρ.IsSatakeModule P N M) :
    ∃ A : ρ.SatakeCategory P, Nonempty (StableSystem.obj A.obj N ≅ M) ∧
      StableSystem.start A.obj ≤ N ∧
      ∀ n, N ≤ n → ρ.IsSatakeModule P n (StableSystem.obj A.obj n) := by
  let T := fun n => SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))
  let F := fun n => pushforwardDModule (ρ.ambientInclusion n k)
  let spread : ∀ i, T (N + i) := Nat.rec M fun i B => (F (N + i)).obj B
  let obj : ∀ n, T n := fun n =>
    if h : N ≤ n then (show N + (n - N) = n by omega) ▸ spread (n - N)
    else structureModule (ρ.latticeAmbient n k)
  have key : ∀ i n (e : N + i = n), obj n = e ▸ spread i := by
    rintro i n rfl
    simp only [obj, dif_pos (show N ≤ N + i by omega)]
    have hcast : ∀ i' (e' : N + i' = N + i), i' = i → e' ▸ spread i' = spread i := by
      rintro i' e' rfl
      rfl
    exact hcast _ _ (by omega)
  have hstep : ∀ n, N ≤ n → (F n).obj (obj n) = obj (n + 1) := fun n hn => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [key i _ rfl, key (i + 1) (N + i + 1) rfl]
  have hsat : ∀ n, N ≤ n → ρ.IsSatakeModule P n (obj n) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rw [key 0 N rfl]; exact hM
    | succ n hn ih => rw [← hstep n hn]; exact isSatakeModule_pushforward ρ hG ih
  exact ⟨⟨{ obj := obj, start := N, iso := fun n hn => eqToIso (hstep n hn) }, N, hsat⟩,
    ⟨eqToIso (key 0 N rfl)⟩, le_rfl, hsat⟩

end LanglandsSatake

end
