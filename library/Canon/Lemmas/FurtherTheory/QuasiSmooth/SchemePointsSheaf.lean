import Canon.DerivedGeometry.SchemePoints
import Canon.DerivedGeometry.ZariskiTopology
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Opposites

/-!
# The points of a scheme form a Zariski sheaf on algebras

A compatible family of points on the basic opens of a cover of an affine scheme glues to one
point, morphisms of schemes being local on the source.

## Main results

* `FurtherTheory.QuasiSmooth.isSheaf_schemePoints`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits TensorProduct

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry

noncomputable section

variable {k : Type u} [CommRing k]

/-- The spectrum of a map of algebras is that of its map of rings. -/
theorem algSpec_map_left_eq {R S : CommAlgCat.{u} k} (g : R ⟶ S) :
    ((algSpec (CommRingCat.of k)).map g.op).left =
      Spec.map (CommRingCat.ofHom g.hom.toRingHom) :=
  rfl

/-- The localisation of an algebra at an element. -/
def awayHom (R : CommAlgCat.{u} k) (c : R) : R ⟶ CommAlgCat.of k (Localization.Away c) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away c))

/-- The localisation at an element inverts it. -/
theorem isUnit_awayHom (R : CommAlgCat.{u} k) (c : R) : IsUnit ((awayHom R c).hom c) :=
  IsLocalization.Away.algebraMap_isUnit c

/-- A map inverting an element factors through the localisation at it. -/
theorem exists_awayHom_comp {R T : CommAlgCat.{u} k} (c : R) (g : R ⟶ T) (hc : IsUnit (g.hom c)) :
    ∃ g', awayHom R c ≫ g' = g :=
  ⟨CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom c hc),
    CommAlgCat.hom_ext (AlgHom.ext fun z => IsLocalization.Away.lift_eq c hc z)⟩

/-- Elements generating the unit ideal give a cover by basic opens. -/
def awayCover {R : CommAlgCat.{u} k} {s : Set R} (hs : Ideal.span s = ⊤) :
    (Spec (CommRingCat.of R)).OpenCover :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of R)
    (fun c : s => (c : R)) (by rwa [Subtype.range_coe])).openCover

/-- Maps out of an affine scheme agree when they agree on the basic opens of a cover. -/
theorem point_ext {R : CommAlgCat.{u} k} {s : Set R} (hs : Ideal.span s = ⊤)
    {X : Over (Spec (CommRingCat.of k))}
    {a b : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X}
    (h : ∀ c : s, (algSpec (CommRingCat.of k)).map (awayHom R c).op ≫ a =
      (algSpec (CommRingCat.of k)).map (awayHom R c).op ≫ b) : a = b :=
  Over.OverMorphism.ext
    (Scheme.Cover.hom_ext (awayCover hs) _ _ fun c => congrArg CommaMorphism.left (h c))

/-- The points of a scheme over `k` on algebras, as large sets on the Zariski site. -/
abbrev schemePointsPresheaf (X : Over (Spec (CommRingCat.of k))) :
    (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type (u + 1) :=
  unopUnop _ ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj X ⋙ uliftFunctor.{u + 1, u}

set_option maxHeartbeats 400000 in
/-- **The points of a scheme form a Zariski sheaf.** -/
theorem isSheaf_schemePoints (X : Over (Spec (CommRingCat.of k))) :
    Presheaf.IsSheaf (zariskiTopology k) (schemePointsPresheaf X) := by
  rw [isSheaf_iff_isSheaf_of_type]
  rintro ⟨R⟩ S hS x hx
  let G := algSpec (CommRingCat.of k)
  let s : Set R := {r | ∀ (T : CommAlgCat.{u} k) (f : R ⟶ T), IsUnit (f.hom r) → S.arrows f.op}
  have hs : Ideal.span s = ⊤ := hS
  have hι : ∀ c : s, S.arrows (awayHom R (c : R)).op := fun c => c.2 _ _ (isUnit_awayHom R c)
  have hval : ∀ {T T' : CommAlgCat.{u} k} (f : R ⟶ T) (hf : S.arrows f.op) (g : T ⟶ T')
      (f' : R ⟶ T') (hf' : S.arrows f'.op), f ≫ g = f' →
      (x f'.op hf').down = G.map g.op ≫ (x f.op hf).down := by
    rintro T T' f hf g _ hf' rfl
    exact congrArg ULift.down (hx.to_sieveCompatible f.op g.op hf)
  let F : ∀ c : s, Spec (CommRingCat.of (Localization.Away (c : R))) ⟶ X.left := fun c =>
    (x (awayHom R (c : R)).op (hι c)).down.left
  have hF : ∀ c d : (awayCover hs).I₀,
      pullback.fst ((awayCover hs).f c) ((awayCover hs).f d) ≫ F c = pullback.snd _ _ ≫ F d := by
    intro (c : s) (d : s)
    let A := Localization.Away (c : R)
    let B := Localization.Away (d : R)
    let T' : CommAlgCat.{u} k := CommAlgCat.of k (A ⊗[↑R] B)
    let g₁ : CommAlgCat.of k A ⟶ T' :=
      CommAlgCat.ofHom ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)).restrictScalars k)
    let g₂ : CommAlgCat.of k B ⟶ T' :=
      CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).restrictScalars k)
    let f : R ⟶ T' := awayHom R (c : R) ≫ g₁
    have hf : S.arrows f.op := c.2 _ _ ((isUnit_awayHom R (c : R)).map g₁.hom)
    have h₁ := hval (awayHom R (c : R)) (hι c) g₁ f hf rfl
    have h₂ := hval (awayHom R (d : R)) (hι d) g₂ f hf (CommAlgCat.hom_ext (AlgHom.ext fun z =>
      ((Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).commutes z).trans
        ((Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)).commutes z).symm))
    have h := congrArg CommaMorphism.left (h₁.symm.trans h₂)
    change pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫ F c = pullback.snd _ _ ≫ F d
    rw [← cancel_epi (pullbackSpecIso R A B).inv, pullbackSpecIso_inv_fst_assoc,
      pullbackSpecIso_inv_snd_assoc]
    exact h
  let ψ : Spec (CommRingCat.of R) ⟶ X.left := (awayCover hs).glueMorphisms F hF
  have hψ : ∀ c : s, Spec.map (CommRingCat.ofHom (awayHom R (c : R)).hom.toRingHom) ≫ ψ = F c :=
    fun c => (awayCover hs).ι_glueMorphisms F hF c
  let σ : G.obj (op R) ⟶ X := Over.homMk ψ <| Scheme.Cover.hom_ext (awayCover hs) _ _ fun (c : s) => by
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun z : Spec (CommRingCat.of (Localization.Away (c : R))) ⟶ X.left => z ≫ X.hom)
        (hψ c))).trans
      ((Over.w (x (awayHom R (c : R)).op (hι c)).down).trans
        (Over.w (G.map (awayHom R (c : R)).op)).symm)
  have hσ : ∀ c : s, G.map (awayHom R (c : R)).op ≫ σ = (x (awayHom R (c : R)).op (hι c)).down :=
    fun c => Over.OverMorphism.ext (hψ c)
  refine ⟨ULift.up σ, fun T f hf => ?_, fun t ht => ULift.ext _ _ ?_⟩
  · refine ULift.ext _ _ ?_
    let f' : R ⟶ T.unop := f.unop
    have hspan : Ideal.span (f'.hom '' s) = ⊤ :=
      (Ideal.map_span f'.hom s).symm.trans (by rw [hs, Ideal.map_top])
    refine point_ext hspan fun ⟨_, c, hc, rfl⟩ => ?_
    let ι := awayHom T.unop (f'.hom c)
    obtain ⟨g, hg⟩ := exists_awayHom_comp c (f' ≫ ι) (isUnit_awayHom T.unop (f'.hom c))
    have hf₂ : S.arrows (f' ≫ ι).op := hc _ _ (isUnit_awayHom T.unop (f'.hom c))
    refine Eq.trans ?_ (hval f' hf ι (f' ≫ ι) hf₂ rfl)
    refine Eq.trans ?_ (hval (awayHom R c) (hι ⟨c, hc⟩) g (f' ≫ ι) hf₂ hg).symm
    rw [← hσ ⟨c, hc⟩, ← Category.assoc (G.map g.op), ← G.map_comp, ← op_comp, hg, op_comp,
      G.map_comp, Category.assoc]
    rfl
  · refine point_ext hs fun c => ?_
    exact (congrArg ULift.down (ht (awayHom R (c : R)).op (hι c))).trans (hσ c).symm

end

end FurtherTheory.QuasiSmooth
