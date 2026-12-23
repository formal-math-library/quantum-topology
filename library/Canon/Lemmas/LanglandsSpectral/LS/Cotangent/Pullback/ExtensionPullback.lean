import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionFamily
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtensionSplitting

/-!
# Extensions by squares of complexes of vector spaces

Over a field a degreewise pullback along a surjection is cut out by identities between linear
maps.  These survive base change, so the extensions by an extended square form a pullback along a
surjection.  All the extensions map to the algebra, with kernel of square zero on `H₀`.

## Main results

* `LanglandsSpectral.existsUnique_extendedSquares`, `LanglandsSpectral.surjective_extendedSquares`:
  the pullback along a surjection.
* `LanglandsSpectral.complexExtensionInl`: the section of the augmentation.
* `LanglandsSpectral.mul_eq_zero_of_homologyZeroMap_fst`: the kernel on `H₀`.
* `LanglandsSpectral.exists_retraction_extensionUnit`: the retractions of the units on `H₀`.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt CommDGAlgCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

open ComplexTotal (component)

section Augmentation

variable (k : Type u) [CommRing k] {T : Type u} [CommRing T] [Algebra k T]
  (C : ChainComplex (ModuleCat.{u} T) ℕ)

/-- The inclusion `T → T ⊕ C`. -/
def complexExtensionInl : CommDGAlgCat.ofAlgebra k T ⟶ complexExtension k C :=
  ObjectProperty.homMk
    { toAlgHom := inlAlgHom k T (ComplexTotal C)
      map_mem := fun {n x} hx => by
        rcases eq_or_ne n 0 with rfl | hn
        · exact inl_mem_complexDeg (C := C) (x : T)
        · obtain rfl : x = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hx
          show (inl (0 : T) : TrivSqZeroExt T (ComplexTotal C)) ∈ complexDeg k C n
          rw [inl_zero]
          exact zero_mem _
      map_d := fun x => (inl_zero _).trans
        ((congrArg inr ((congrArg (ComplexTotal.d C) (snd_inl _ _)).trans (map_zero _))).trans
          (inr_zero _)).symm }

/-- The augmentation retracts the inclusion. -/
theorem complexExtensionInl_fst :
    complexExtensionInl k C ≫ complexExtensionFst k C = 𝟙 (CommDGAlgCat.ofAlgebra k T) :=
  hom_ext_apply fun x => fst_inl (ComplexTotal C) (x : T)

variable {k C}

/-- The maps of extensions over one algebra commute with the augmentations. -/
theorem complexExtensionFunctor_map_fst {C' : ChainComplex (ModuleCat.{u} T) ℕ} (g : C ⟶ C') :
    (complexExtensionFunctor k).map g ≫ complexExtensionFst k C' = complexExtensionFst k C :=
  hom_ext_apply fun x => fst_complexAlgHom (AlgHom.id k T)
    (fun n => (g.f n).hom.toAddMonoidHom) (fun n t c => (g.f n).hom.map_smul t c) x

/-- The classes that vanish on the algebra multiply to zero. -/
theorem mul_eq_zero_of_homologyZeroMap_fst (x y : (complexExtension k C).homologyZero)
    (hx : homologyZeroMap (complexExtensionFst k C) x = 0)
    (hy : homologyZeroMap (complexExtensionFst k C) y = 0) : x * y = 0 := by
  have key : ∀ a : zeroCycles (complexExtension k C),
      homologyZeroMap (complexExtensionFst k C) (zeroCycleClass (complexExtension k C) a) = 0 →
        TrivSqZeroExt.fst (a.1 : TrivSqZeroExt T (ComplexTotal C)) = 0 := fun a ha => by
    rw [homologyZeroMap_zeroCycleClass] at ha
    obtain ⟨w, -, hw⟩ := (homologyClass_eq_zero_iff
      (homogeneousOfZero (zeroCyclesMap (complexExtensionFst k C) a))).1 (congrArg Subtype.val ha)
    exact hw.symm
  obtain ⟨a, rfl⟩ := zeroCycleClass_surjective x
  obtain ⟨b, rfl⟩ := zeroCycleClass_surjective y
  have hmul : ∀ u v : TrivSqZeroExt T (ComplexTotal C), u.fst = 0 → v.fst = 0 → u * v = 0 :=
    fun u v hu hv => TrivSqZeroExt.ext (by rw [fst_mul, hu, zero_mul]; rfl)
      (by rw [snd_mul, op_smul_eq_smul, hu, hv, zero_smul, zero_smul, add_zero]; rfl)
  rw [← map_mul, show a * b = 0 from Subtype.ext (hmul a.1 b.1 (key a hx) (key b hy)), map_zero]

/-- The classes that a map of extensions kills multiply to zero. -/
theorem mul_eq_zero_of_homologyZeroMap_map {C' : ChainComplex (ModuleCat.{u} T) ℕ} (g : C ⟶ C')
    (x y : (complexExtension k C).homologyZero)
    (hx : homologyZeroMap (A := complexExtension k C) (B := complexExtension k C')
      ((complexExtensionFunctor k).map g) x = 0)
    (hy : homologyZeroMap (A := complexExtension k C) (B := complexExtension k C')
      ((complexExtensionFunctor k).map g) y = 0) : x * y = 0 := by
  have hcomp : homologyZeroMap (complexExtensionFst k C) = (homologyZeroMap
      (complexExtensionFst k C')).comp (homologyZeroMap (A := complexExtension k C)
        (B := complexExtension k C') ((complexExtensionFunctor k).map g)) :=
    (congrArg homologyZeroMap (complexExtensionFunctor_map_fst g).symm).trans
      (homologyZeroMap_comp _ _)
  refine mul_eq_zero_of_homologyZeroMap_fst x y ?_ ?_
  · rw [hcomp, RingHom.comp_apply, hx, map_zero]
  · rw [hcomp, RingHom.comp_apply, hy, map_zero]

end Augmentation

/-- A surjective map of connective algebras is surjective on `H₀`. -/
theorem surjective_homologyZeroMap_of_surjective {k : Type u} [CommRing k]
    {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (hf : Function.Surjective f.hom.toAlgHom) : Function.Surjective (homologyZeroMap f) :=
  fun y => by
  obtain ⟨b, rfl⟩ := zeroCycleClass_surjective y
  obtain ⟨a, ha⟩ := hf b.1
  let a₀ : zeroCycles A := ⟨(DirectSum.decompose A.obj.deg a 0 : A.obj.carrier),
    (DirectSum.decompose A.obj.deg a 0).2,
    eq_zero_of_connective hA (by omega) (A.obj.d_mem (DirectSum.decompose A.obj.deg a 0).2)⟩
  refine ⟨zeroCycleClass A a₀, ?_⟩
  rw [homologyZeroMap_zeroCycleClass]
  refine congrArg (zeroCycleClass B) (Subtype.ext ?_)
  show f.hom.toAlgHom (DirectSum.decompose A.obj.deg a 0 : A.obj.carrier) = b.1
  rw [map_decompose, ha, DirectSum.decompose_of_mem_same _ b.2.1]

section Splitting

/-- A pullback of vector spaces along a surjection is cut out by identities between linear
maps. -/
theorem exists_pullback_splitting {K P B C A : Type u} [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup A] [Module K A]
    (a : P →ₗ[K] B) (b : P →ₗ[K] C) (f : B →ₗ[K] A) (h : C →ₗ[K] A)
    (hw : f.comp a = h.comp b) (hpb : ∀ x y, f x = h y → ∃! z, a z = x ∧ b z = y)
    (hf : Function.Surjective f) :
    ∃ (rB : B →ₗ[K] P) (rC : C →ₗ[K] P) (s : A →ₗ[K] B),
      f.comp s = LinearMap.id ∧ rB.comp a + rC.comp b = LinearMap.id ∧
        a.comp rB + s.comp f = LinearMap.id ∧ b.comp rB = 0 ∧
          a.comp rC = s.comp h ∧ b.comp rC = LinearMap.id := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hs' : ∀ x, f (s x) = x := LinearMap.congr_fun hs
  let L := a.prod b
  have hL : Function.Injective L := fun z z' he => by
    obtain ⟨w, -, hu⟩ := hpb (a z) (b z) (LinearMap.congr_fun hw z)
    exact (hu z ⟨rfl, rfl⟩).trans
      (hu z' ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩).symm
  have hmem : ∀ x y, f x = h y → (x, y) ∈ LinearMap.range L := fun x y e => by
    obtain ⟨z, ⟨hz, hz'⟩, -⟩ := hpb x y e
    exact ⟨z, Prod.ext hz hz'⟩
  let E := LinearEquiv.ofInjective L hL
  let rB : B →ₗ[K] P := E.symm.toLinearMap.comp
    (((LinearMap.id - s.comp f).prod 0).codRestrict (LinearMap.range L) fun x =>
      hmem _ _ (by simp [hs']))
  let rC : C →ₗ[K] P := E.symm.toLinearMap.comp
    (((s.comp h).prod LinearMap.id).codRestrict (LinearMap.range L) fun y =>
      hmem _ _ (by simp [hs']))
  have hB : ∀ x, L (rB x) = (x - s (f x), 0) := fun x =>
    (congrArg Subtype.val (E.apply_symm_apply _) :)
  have hC : ∀ y, L (rC y) = (s (h y), y) := fun y =>
    (congrArg Subtype.val (E.apply_symm_apply _) :)
  refine ⟨rB, rC, s, hs, LinearMap.ext fun z => hL ?_,
    LinearMap.ext fun x => ?_, LinearMap.ext fun x => congrArg Prod.snd (hB x),
    LinearMap.ext fun y => congrArg Prod.fst (hC y),
    LinearMap.ext fun y => congrArg Prod.snd (hC y)⟩
  · show L (rB (a z) + rC (b z)) = L z
    rw [map_add, hB, hC, show f (a z) = h (b z) from LinearMap.congr_fun hw z]
    exact Prod.ext (sub_add_cancel (a z) _) (zero_add (b z))
  · show (L (rB x)).1 + s (f x) = x
    rw [hB]
    exact sub_add_cancel x _

end Splitting

section Squares

variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] {A : Type u} [CommRing A]
  [Algebra k A] (φ : K →ₐ[k] A) (D : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℕ)

/-- A map of the square, in one degree. -/
abbrev squareMapAt {i j : WithInitial WalkingCospan} (g : i ⟶ j) (n : ℕ) :
    (D.obj i).X n →ₗ[K] (D.obj j).X n :=
  ((D.map g).f n).hom

/-- The maps of the extended square on second coefficients, degree by degree. -/
theorem component_snd_extendedSquares_map {i j : WithInitial WalkingCospan} (g : i ⟶ j)
    (x : TrivSqZeroExt A (ComplexTotal (extendedComplex φ (D.obj i)))) (n : ℕ) :
    component n (TrivSqZeroExt.snd (((extendedSquares (k := k) φ D).map g).hom.toAlgHom x :
        TrivSqZeroExt A (ComplexTotal (extendedComplex φ (D.obj j))))) =
      ExtendedModule.mapLinear φ (squareMapAt D g n) (component n x.snd) :=
  (congrArg (component n) (snd_complexAlgHom (AlgHom.id k A) _
    (fun n t c => (((extendComplexes φ).map (D.map g)).f n).hom.map_smul t c) x)).trans
    (component_totalMap _ n x.snd)

/-- The maps of the extended square on first coefficients. -/
theorem fst_extendedSquares_map {i j : WithInitial WalkingCospan} (g : i ⟶ j)
    (x : TrivSqZeroExt A (ComplexTotal (extendedComplex φ (D.obj i)))) :
    TrivSqZeroExt.fst (((extendedSquares (k := k) φ D).map g).hom.toAlgHom x :
        TrivSqZeroExt A (ComplexTotal (extendedComplex φ (D.obj j)))) = x.fst :=
  fst_complexAlgHom (AlgHom.id k A) _
    (fun n t c => (((extendComplexes φ).map (D.map g)).f n).hom.map_smul t c) x

/-- **The extended square is surjective along its left leg.** -/
theorem surjective_extendedSquares (hsurj : ∀ n, Function.Surjective
      (squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n)) :
    Function.Surjective ((extendedSquares (k := k) φ D).map
      (WithInitial.incl.map WalkingCospan.Hom.inl)).hom.toAlgHom := fun y => by
  choose s hs using fun n =>
    (squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (hsurj n))
  let y' : TrivSqZeroExt A
      (ComplexTotal (extendedComplex φ (D.obj (WithInitial.incl.obj WalkingCospan.one)))) := y
  let S := totalMap (C := extendedComplex φ (D.obj (WithInitial.incl.obj WalkingCospan.one)))
    (C' := extendedComplex φ (D.obj (WithInitial.incl.obj WalkingCospan.left)))
    fun n => (ExtendedModule.mapLinear φ (s n)).toAddMonoidHom
  let x : TrivSqZeroExt A
      (ComplexTotal (extendedComplex φ (D.obj (WithInitial.incl.obj WalkingCospan.left)))) :=
    inl y'.fst + inr (S y'.snd)
  refine ⟨x, TrivSqZeroExt.ext ((fst_extendedSquares_map φ D _ x).trans (by simp [x]; rfl))
    (ComplexTotal.ext fun n => (component_snd_extendedSquares_map φ D _ x n).trans ?_)⟩
  have hx : component n x.snd = ExtendedModule.mapLinear φ (s n) (component n y'.snd) :=
    (congrArg (component n) (by simp [x] : x.snd = S y'.snd)).trans (component_totalMap _ n _)
  refine (congrArg _ hx).trans ((ExtendedModule.mapLinear_comp φ (s n)
    (squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n) _).symm.trans ?_)
  exact (congrArg (fun F => ExtendedModule.mapLinear φ F (component n y'.snd)) (hs n)).trans
    (ExtendedModule.mapLinear_id φ _)

/-- **The extended square is a pullback of sets.** -/
theorem existsUnique_extendedSquares
    (hpb : ∀ n x y, squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n x =
        squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inr) n y →
      ∃! z, squareMapAt D (WithInitial.homTo WalkingCospan.left) n z = x ∧
        squareMapAt D (WithInitial.homTo WalkingCospan.right) n z = y)
    (hsurj : ∀ n, Function.Surjective
      (squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n))
    (x : ((extendedSquares (k := k) φ D).obj
      (WithInitial.incl.obj WalkingCospan.left)).obj.carrier)
    (y : ((extendedSquares (k := k) φ D).obj
      (WithInitial.incl.obj WalkingCospan.right)).obj.carrier)
    (hxy : ((extendedSquares (k := k) φ D).map
        (WithInitial.incl.map WalkingCospan.Hom.inl)).hom.toAlgHom x =
      ((extendedSquares (k := k) φ D).map
        (WithInitial.incl.map WalkingCospan.Hom.inr)).hom.toAlgHom y) :
    ∃! z, ((extendedSquares (k := k) φ D).map
        (WithInitial.homTo WalkingCospan.left)).hom.toAlgHom z = x ∧
      ((extendedSquares (k := k) φ D).map
        (WithInitial.homTo WalkingCospan.right)).hom.toAlgHom z = y := by
  let a := squareMapAt D (WithInitial.homTo WalkingCospan.left)
  let b := squareMapAt D (WithInitial.homTo WalkingCospan.right)
  let f := squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl)
  let h := squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inr)
  have hw : ∀ n, (f n).comp (a n) = (h n).comp (b n) := fun n =>
    congrArg (fun g : D.obj WithInitial.star ⟶ D.obj (WithInitial.incl.obj WalkingCospan.one) =>
      (g.f n).hom)
      ((D.map_comp _ _).symm.trans
        ((congrArg D.map (WithInitial.starInitial.hom_ext _ _)).trans (D.map_comp _ _)))
  choose rB rC s hfs hid haB hbB haC hbC using fun n =>
    exists_pullback_splitting (a n) (b n) (f n) (h n) (hw n) (hpb n) (hsurj n)
  let x' : TrivSqZeroExt A
      (ComplexTotal (extendedComplex φ (D.obj (WithInitial.incl.obj WalkingCospan.left)))) := x
  let y' : TrivSqZeroExt A
      (ComplexTotal (extendedComplex φ (D.obj (WithInitial.incl.obj WalkingCospan.right)))) := y
  have hfst : x'.fst = y'.fst :=
    (fst_extendedSquares_map φ D _ x').symm.trans
      ((congrArg TrivSqZeroExt.fst hxy).trans (fst_extendedSquares_map φ D _ y'))
  have hsnd : ∀ n, ExtendedModule.mapLinear φ (f n) (component n x'.snd) =
      ExtendedModule.mapLinear φ (h n) (component n y'.snd) := fun n =>
    (component_snd_extendedSquares_map φ D _ x' n).symm.trans
      ((congrArg (fun w => component n (TrivSqZeroExt.snd w)) hxy).trans
        (component_snd_extendedSquares_map φ D _ y' n))
  let RB := totalMap (C := extendedComplex φ (D.obj (WithInitial.incl.obj WalkingCospan.left)))
    (C' := extendedComplex φ (D.obj WithInitial.star))
    fun n => (ExtendedModule.mapLinear φ (rB n)).toAddMonoidHom
  let RC := totalMap (C := extendedComplex φ (D.obj (WithInitial.incl.obj WalkingCospan.right)))
    (C' := extendedComplex φ (D.obj WithInitial.star))
    fun n => (ExtendedModule.mapLinear φ (rC n)).toAddMonoidHom
  let z : TrivSqZeroExt A (ComplexTotal (extendedComplex φ (D.obj WithInitial.star))) :=
    inl x'.fst + inr (RB x'.snd + RC y'.snd)
  have hz : ∀ n, component n z.snd = ExtendedModule.mapLinear φ (rB n) (component n x'.snd) +
      ExtendedModule.mapLinear φ (rC n) (component n y'.snd) := fun n =>
    (congrArg (component n) (by simp [z] : z.snd = RB x'.snd + RC y'.snd)).trans
      ((map_add _ _ _).trans
        (congrArg₂ (· + ·) (component_totalMap _ n _) (component_totalMap _ n _)))
  have hl : ∀ n (u : ExtendedModule φ ((D.obj (WithInitial.incl.obj WalkingCospan.left)).X n))
      (v : ExtendedModule φ ((D.obj (WithInitial.incl.obj WalkingCospan.right)).X n)),
      ExtendedModule.mapLinear φ (f n) u = ExtendedModule.mapLinear φ (h n) v →
        ExtendedModule.mapLinear φ (a n) (ExtendedModule.mapLinear φ (rB n) u +
            ExtendedModule.mapLinear φ (rC n) v) = u ∧
          ExtendedModule.mapLinear φ (b n) (ExtendedModule.mapLinear φ (rB n) u +
            ExtendedModule.mapLinear φ (rC n) v) = v := fun n u v e => by
    constructor
    · rw [map_add, ← ExtendedModule.mapLinear_comp, ← ExtendedModule.mapLinear_comp, haC,
        ExtendedModule.mapLinear_comp φ (h n) (s n), ← e, ← ExtendedModule.mapLinear_comp,
        ← ExtendedModule.mapLinear_add, haB, ExtendedModule.mapLinear_id]
    · rw [map_add, ← ExtendedModule.mapLinear_comp, ← ExtendedModule.mapLinear_comp, hbB, hbC,
        ExtendedModule.mapLinear_zero, zero_add, ExtendedModule.mapLinear_id]
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · refine TrivSqZeroExt.ext ((fst_extendedSquares_map φ D _ z).trans (by simp [z]; rfl))
      (ComplexTotal.ext fun n => (component_snd_extendedSquares_map φ D _ z n).trans ?_)
    rw [hz n]
    exact (hl n _ _ (hsnd n)).1
  · refine TrivSqZeroExt.ext ((fst_extendedSquares_map φ D _ z).trans (by simp [z, hfst]; rfl))
      (ComplexTotal.ext fun n => (component_snd_extendedSquares_map φ D _ z n).trans ?_)
    rw [hz n]
    exact (hl n _ _ (hsnd n)).2
  · rintro w ⟨hwx, hwy⟩
    let w' : TrivSqZeroExt A (ComplexTotal (extendedComplex φ (D.obj WithInitial.star))) := w
    refine TrivSqZeroExt.ext ?_ (ComplexTotal.ext fun n => ?_)
    · exact ((fst_extendedSquares_map φ D _ w').symm.trans
        (congrArg TrivSqZeroExt.fst hwx)).trans (show x'.fst = z.fst by simp [z])
    · have h₁ : ExtendedModule.mapLinear φ (a n) (component n w'.snd) = component n x'.snd :=
        (component_snd_extendedSquares_map φ D _ w' n).symm.trans
          (congrArg (fun q => component n (TrivSqZeroExt.snd q)) hwx)
      have h₂ : ExtendedModule.mapLinear φ (b n) (component n w'.snd) = component n y'.snd :=
        (component_snd_extendedSquares_map φ D _ w' n).symm.trans
          (congrArg (fun q => component n (TrivSqZeroExt.snd q)) hwy)
      refine Eq.trans ?_ (hz n).symm
      have hid' : ∀ u : ExtendedModule φ ((D.obj WithInitial.star).X n),
          ExtendedModule.mapLinear φ (rB n) (ExtendedModule.mapLinear φ (a n) u) +
            ExtendedModule.mapLinear φ (rC n) (ExtendedModule.mapLinear φ (b n) u) = u :=
          fun u => by
        rw [← ExtendedModule.mapLinear_comp, ← ExtendedModule.mapLinear_comp,
          ← ExtendedModule.mapLinear_add, hid, ExtendedModule.mapLinear_id]
      exact (hid' (component n w'.snd)).symm.trans
        (congrArg₂ (· + ·) (congrArg _ h₁) (congrArg _ h₂))

end Squares

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]
  {S₀ : StrictSemifree k} (e : S₀.obj.zeroHomology ≃ₐ[k] K)

/-- The unit followed by the augmentation is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_underExtensionUnit_fst (C : ChainComplex (ModuleCat.{u} K) ℕ)
    (c : Under S₀) : Function.Bijective (homologyZeroMap (underExtensionUnit e C c ≫
      complexExtensionFst k (extendedComplex (underZeroMap e c) C))) := by
  have hval : ∀ x : c.right.obj.obj.carrier, ((underExtensionUnit e C c ≫ complexExtensionFst k
      (extendedComplex (underZeroMap e c) C)).hom.toAlgHom x : c.right.obj.zeroHomology) =
        c.right.generators.classZero x := fun x =>
    fst_inl (ComplexTotal (extendedComplex (underZeroMap e c) C)) (c.right.generators.classZero x)
  refine bijective_homologyZeroMap _ (fun b => ?_) fun a ha => ?_
  · obtain ⟨x, hx, hxy⟩ := c.right.generators.exists_classZero_eq
      (b.1 : c.right.obj.zeroHomology)
    refine ⟨⟨x, hx, eq_zero_of_connective c.right.deg_eq_bot (by omega)
      (c.right.obj.obj.d_mem hx)⟩, ?_⟩
    rw [show (underExtensionUnit e C c ≫ complexExtensionFst k
      (extendedComplex (underZeroMap e c) C)).hom.toAlgHom x - b.1 = 0 from
      sub_eq_zero.2 ((hval x).trans hxy)]
    exact zero_mem _
  · obtain ⟨w, -, hw⟩ := ha
    exact (c.right.generators.classZero_eq_zero_iff a.2.1).1 ((hval a.1).symm.trans hw.symm)

/-- **The units have retractions on `H₀` with kernels of square zero.** -/
theorem exists_retraction_extensionUnit {J : Type} [SmallCategory J]
    (D : WithInitial J ⥤ ChainComplex (ModuleCat.{u} K) ℕ) (c : Under S₀) (l : WithInitial J) :
    ∃ π : (((extensionFamily e D).flip.obj l).obj c).homologyZero →+* c.right.obj.homologyZero,
      π.comp (homologyZeroMap ((levelUnit (extensionUnit e D) l).app c)) = RingHom.id _ ∧
        IsNilpotent (RingHom.ker π) := by
  rw [levelUnit_extensionUnit]
  let aug := complexExtensionFst k (extendedComplex (underZeroMap e c) (D.obj l))
  let r := RingEquiv.ofBijective _
    (bijective_homologyZeroMap_underExtensionUnit_fst e (D.obj l) c)
  refine ⟨r.symm.toRingHom.comp (homologyZeroMap aug), RingHom.ext fun x => ?_,
    isNilpotent_ker_of_mul_eq_zero _ fun x y hx hy => ?_⟩
  · refine r.injective ((r.apply_symm_apply _).trans ?_)
    exact (DFunLike.congr_fun (homologyZeroMap_comp _ aug) x).symm
  · exact mul_eq_zero_of_homologyZeroMap_fst x y
      (r.symm.injective (hx.trans (map_zero r.symm).symm))
      (r.symm.injective (hy.trans (map_zero r.symm).symm))

end LanglandsSpectral

end
