import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Discrete
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.RelativeCohomology.TwoPoints
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Topology.UnitInterval

/-!
# Relative singular cohomology on the category of pairs

Relative singular cohomology with coefficients in the ring `R` is a contravariant functor of the
pairs `(X, A)` of spaces, with a natural connecting homomorphism.  It satisfies each of the axioms
of Eilenberg and Steenrod, proved here one by one, so that theories which satisfy all of them
but one can be built from it by moving degrees.

## Main definitions and results

* `FoundationalLemmas.EilenbergSteenrod.Singular.H`: the functors `H^q`.
* `FoundationalLemmas.EilenbergSteenrod.Singular.δ`: the connecting homomorphism.
* `exact_zero`, `exact_left`, `exact_mid`, `exact_right`, `map_eq_of_homotopy`, `isIso_excision`,
  `isZero_point`: the axioms.
* `isZero_segment`, `nontrivial_point`, `nontrivial_segment_ends`: some values.
-/

open CategoryTheory CategoryTheory.Limits Opposite Topology AlgebraicTopology

noncomputable section

namespace FoundationalLemmas.EilenbergSteenrod.Singular

open TopPair (j incl proj₂)

variable (R : Type) [CommRing R]

/-- The subspace of a pair, as a subset of the space. -/
abbrev image (P : TopPair.{0}) : Set P.fst :=
  Set.range P.map

/-- A map of pairs carries the subspace into the subspace. -/
theorem mapsTo_image {P Q : TopPair.{0}} (f : P ⟶ Q) :
    Set.MapsTo (TopPair.Hom.fst f).hom (image P) (image Q) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨TopPair.Hom.snd f a, TopPair.Hom.w_apply f a⟩

/-- The subspace of `(X, ∅)` is empty. -/
theorem image_incl (X : TopCat.{0}) : image (incl.obj X) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨a, _⟩ => a.elim

/-- No point lies in the subspace of `(X, ∅)`. -/
theorem notMem_image_incl {X : TopCat.{0}} (x : X) : x ∉ image (incl.obj X) :=
  fun ⟨a, _⟩ => a.elim

/-- The relative singular cohomology functor `H^q(-, -; R)` of pairs. -/
def H (q : ℕ) : TopPair.{0}ᵒᵖ ⥤ ModuleCat.{0} R where
  obj P := ModuleCat.of R (relativeCohomology R P.unop.fst R (image P.unop) q)
  map f := ModuleCat.ofHom
    (relativeCohomology.map R R q (TopPair.Hom.fst f.unop).hom (mapsTo_image f.unop))
  map_id _ := ModuleCat.hom_ext (relativeCohomology.map_id R R _ q _)
  map_comp _ _ := ModuleCat.hom_ext (relativeCohomology.map_comp R R q _ _ _ _ _)

/-- The inverse of the corestriction of a pair to the image of its subspace. -/
def imageInverse (P : TopPair.{0}) : C(↥(image P), P.snd) :=
  ⟨P.isEmbedding_map.toHomeomorph.symm, Homeomorph.continuous _⟩

/-- The corestriction of a pair. -/
def imageFactor (P : TopPair.{0}) : C(P.snd, ↥(image P)) :=
  ⟨Set.rangeFactorization P.map, P.map.hom.continuous.rangeFactorization⟩

/-- The corestriction followed by its inverse is the identity. -/
theorem imageInverse_comp_imageFactor (P : TopPair.{0}) :
    (imageInverse P).comp (imageFactor P) = ContinuousMap.id P.snd :=
  ContinuousMap.ext fun a => P.isEmbedding_map.toHomeomorph.symm_apply_apply a

/-- The inverse of the corestriction followed by it is the identity. -/
theorem imageFactor_comp_imageInverse (P : TopPair.{0}) :
    (imageFactor P).comp (imageInverse P) = ContinuousMap.id ↥(image P) :=
  ContinuousMap.ext fun a => P.isEmbedding_map.toHomeomorph.apply_symm_apply a

/-- The empty subset of the space of a pair, as the subspace of `(X, ∅)`. -/
abbrev emptyImage (P : TopPair.{0}) : Set P.fst :=
  image (incl.obj P.fst)

/-- The inverse of the corestriction respects the empty subspaces. -/
theorem mapsTo_imageInverse (P : TopPair.{0}) :
    Set.MapsTo (imageInverse P) (Subtype.val ⁻¹' emptyImage P) (image (incl.obj P.snd)) :=
  fun _ ha => absurd ha (notMem_image_incl _)

/-- The corestriction respects the empty subspaces. -/
theorem mapsTo_imageFactor (P : TopPair.{0}) :
    Set.MapsTo (imageFactor P) (image (incl.obj P.snd)) (Subtype.val ⁻¹' emptyImage P) :=
  fun _ ha => absurd ha (notMem_image_incl _)

/-- The connecting homomorphism of a pair, before naturality. -/
def connectingHom (q : ℕ) (P : TopPair.{0}) :
    relativeCohomology R P.snd R (image (incl.obj P.snd)) q →ₗ[R]
      relativeCohomology R P.fst R (image P) (q + 1) :=
  (relativeCohomology.connecting R R (image P) (Subtype.val ⁻¹' emptyImage P) q).comp
    (relativeCohomology.map R R q (imageInverse P) (mapsTo_imageInverse P))

/-- The connecting homomorphism `H^q(A) → H^{q+1}(X, A)`, natural in the pair. -/
def δ (q : ℕ) : proj₂.op ⋙ incl.op ⋙ H R q ⟶ H R (q + 1) where
  app P := ModuleCat.ofHom (connectingHom R q P.unop)
  naturality P Q f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    let g : Q.unop ⟶ P.unop := f.unop
    let g' : C(↥(image Q.unop), ↥(image P.unop)) :=
      ⟨(mapsTo_image g).restrict, (TopPair.Hom.fst g).hom.continuous.restrict (mapsTo_image g)⟩
    have hg' : Set.MapsTo g' (Subtype.val ⁻¹' emptyImage Q.unop)
        (Subtype.val ⁻¹' emptyImage P.unop) := fun _ ha => absurd ha (notMem_image_incl _)
    have hm : Set.MapsTo ((imageInverse P.unop).comp g') (Subtype.val ⁻¹' emptyImage Q.unop)
        (image (incl.obj P.unop.snd)) := (mapsTo_imageInverse P.unop).comp hg'
    have hsq : (imageInverse P.unop).comp g' =
        (TopPair.Hom.snd g).hom.comp (imageInverse Q.unop) :=
      ContinuousMap.ext fun a => P.unop.isEmbedding_map.injective (by
        have h₁ := congrArg Subtype.val
          (P.unop.isEmbedding_map.toHomeomorph.apply_symm_apply (g' a))
        have h₂ := congrArg Subtype.val (Q.unop.isEmbedding_map.toHomeomorph.apply_symm_apply a)
        refine h₁.trans ?_
        change (TopPair.Hom.fst g) a.1 = _
        exact (congrArg _ h₂.symm).trans (TopPair.Hom.w_apply g _).symm)
    symm
    change relativeCohomology.map R R (q + 1) (TopPair.Hom.fst g).hom (mapsTo_image g)
        (relativeCohomology.connecting R R (image P.unop) _ q
          (relativeCohomology.map R R q (imageInverse P.unop) (mapsTo_imageInverse _) c)) =
      relativeCohomology.connecting R R (image Q.unop) _ q
        (relativeCohomology.map R R q (imageInverse Q.unop) (mapsTo_imageInverse _)
          (relativeCohomology.map R R q (TopPair.Hom.snd g).hom
            (mapsTo_image (incl.map (TopPair.Hom.snd g))) c))
    refine (relativeCohomology.map_connecting R R (TopPair.Hom.fst g).hom (mapsTo_image g) g'
      (fun _ => rfl) hg' q _).trans ?_
    refine congrArg (relativeCohomology.connecting R R (image Q.unop) _ q) ?_
    refine (relativeCohomology.map_map R R q _ _ _ _ _ hm).trans ?_
    refine Eq.trans ?_ (relativeCohomology.map_map R R q _ _ _ _ _
      (show Set.MapsTo ((TopPair.Hom.snd g).hom.comp (imageInverse Q.unop)) _ _ from
        hsq ▸ hm)).symm
    congr 2

/-- Pulling along two maps whose composite is the identity changes nothing. -/
theorem map_map_eq_self {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}
    {T : Set Y} (q : ℕ) (g : C(Y, X)) (f : C(X, Y)) (hg : Set.MapsTo g T S)
    (hf : Set.MapsTo f S T) (h : g.comp f = ContinuousMap.id X)
    (c : relativeCohomology R X R S q) :
    relativeCohomology.map R R q f hf (relativeCohomology.map R R q g hg c) = c := by
  rw [relativeCohomology.map_map R R q g f hg hf c (show Set.MapsTo (g.comp f) S S from hg.comp hf)]
  simp only [h, relativeCohomology.map_id, LinearMap.id_apply]

/-- A class of degree zero relative to a subset that restricts to zero is zero. -/
theorem eq_zero_of_map_id {X : Type} [TopologicalSpace X] {S T : Set X}
    (hid : Set.MapsTo (ContinuousMap.id X) T S) (c : relativeCohomology R X R S 0)
    (hc : relativeCohomology.map R R 0 (ContinuousMap.id X) hid c = 0) : c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff,
    mem_relativeCoboundaries_zero_iff] at hc
  change singularCochainMap R R 0 (ContinuousMap.id X) (φ : singularCochain X R 0) = 0 at hc
  rw [singularCochainMap_id, LinearMap.id_apply] at hc
  exact (relativeCohomology.mk_eq_zero_iff φ).2 (mem_relativeCoboundaries_zero_iff.2 hc)

/-- The map `j^* : H^0(X, A) → H^0(X)` is injective. -/
theorem exact_zero (P : TopPair.{0}) :
    Function.Injective ((H R 0).map (j P).op).hom :=
  (injective_iff_map_eq_zero _).2 fun c hc => eq_zero_of_map_id R (mapsTo_image (j P)) c hc

/-- The inclusion of the image respects the empty subspaces. -/
theorem mapsTo_restrict (P : TopPair.{0}) :
    Set.MapsTo ((ContinuousMap.id P.fst).restrict (image P)) (Subtype.val ⁻¹' emptyImage P)
      (emptyImage P) :=
  fun _ ha => ha

/-- Restriction to the subspace is restriction to the image, pulled along the corestriction. -/
theorem map_incl_eq (q : ℕ) (P : TopPair.{0})
    (c : relativeCohomology R P.fst R (emptyImage P) q) :
    ((H R q).map (incl.map P.map).op).hom c =
      relativeCohomology.map R R q (imageFactor P) (mapsTo_imageFactor P)
        (relativeCohomology.map R R q ((ContinuousMap.id P.fst).restrict (image P))
          (mapsTo_restrict P) c) :=
  (relativeCohomology.map_map R R q ((ContinuousMap.id P.fst).restrict (image P)) (imageFactor P)
    (mapsTo_restrict P) (mapsTo_imageFactor P) c (mapsTo_image (incl.map P.map))).symm

/-- Pulling along the inverse of the corestriction and then along it changes nothing. -/
theorem map_factor_inverse (q : ℕ) (P : TopPair.{0})
    (c : relativeCohomology R P.snd R (image (incl.obj P.snd)) q) :
    relativeCohomology.map R R q (imageFactor P) (mapsTo_imageFactor P)
      (relativeCohomology.map R R q (imageInverse P) (mapsTo_imageInverse P) c) = c :=
  map_map_eq_self R q (imageInverse P) (imageFactor P) _ _ (imageInverse_comp_imageFactor P) c

/-- Pulling along the corestriction and then along its inverse changes nothing. -/
theorem map_inverse_factor (q : ℕ) (P : TopPair.{0})
    (c : relativeCohomology R ↥(image P) R (Subtype.val ⁻¹' emptyImage P) q) :
    relativeCohomology.map R R q (imageInverse P) (mapsTo_imageInverse P)
      (relativeCohomology.map R R q (imageFactor P) (mapsTo_imageFactor P) c) = c :=
  map_map_eq_self R q (imageFactor P) (imageInverse P) _ _ (imageFactor_comp_imageInverse P) c

/-- Exactness at `H^q(X)`. -/
theorem exact_left (q : ℕ) (P : TopPair.{0}) :
    Function.Exact ((H R q).map (j P).op).hom ((H R q).map (incl.map P.map).op).hom := fun c => by
  have hid : Set.MapsTo (ContinuousMap.id P.fst) (emptyImage P) (image P) := mapsTo_image (j P)
  constructor
  · intro h
    have h' := ((map_inverse_factor R q P _).symm.trans (congrArg
      (relativeCohomology.map R R q (imageInverse P) (mapsTo_imageInverse P))
        ((map_incl_eq R q P c).symm.trans h))).trans (map_zero _)
    obtain ⟨c', hc'⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R R q hid
      (mapsTo_restrict P) c h'
    exact ⟨c', hc'⟩
  · rintro ⟨c', rfl⟩
    exact (map_incl_eq R q P _).trans ((congrArg _
      (relativeCohomology.map_restrict_map_id R R q hid (mapsTo_restrict P) c')).trans (map_zero _))

/-- Exactness at `H^q(A)`. -/
theorem exact_mid (q : ℕ) (P : TopPair.{0}) :
    Function.Exact ((H R q).map (incl.map P.map).op).hom ((δ R q).app (op P)).hom := fun c => by
  constructor
  · intro h
    obtain ⟨c', hc'⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero R R q
      (fun x hx => absurd hx (notMem_image_incl x)) (mapsTo_restrict P)
      (relativeCohomology.map R R q (imageInverse P) (mapsTo_imageInverse P) c) h
    exact ⟨c', (map_incl_eq R q P c').trans ((congrArg _ hc').trans (map_factor_inverse R q P c))⟩
  · rintro ⟨c', rfl⟩
    refine (congrArg (connectingHom R q P) (map_incl_eq R q P c')).trans ?_
    exact (congrArg (relativeCohomology.connecting R R (image P) _ q)
      (map_inverse_factor R q P _)).trans
        (relativeCohomology.connecting_map_restrict R R q (mapsTo_restrict P) c')

/-- Exactness at `H^{q+1}(X, A)`. -/
theorem exact_right (q : ℕ) (P : TopPair.{0}) :
    Function.Exact ((δ R q).app (op P)).hom ((H R (q + 1)).map (j P).op).hom := fun c => by
  constructor
  · intro h
    obtain ⟨c', hc'⟩ :=
      relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R R q (mapsTo_image (j P)) c h
    exact ⟨relativeCohomology.map R R q (imageFactor P) (mapsTo_imageFactor P) c',
      (congrArg (relativeCohomology.connecting R R (image P) _ q)
        (map_inverse_factor R q P c')).trans hc'⟩
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.map_id_connecting R R q (mapsTo_image (j P)) _

/-- The connecting homomorphism of one pair. -/
def connectingMap (q : ℕ) (P : TopPair.{0}) :
    (H R q).obj (op (incl.obj P.snd)) ⟶ (H R (q + 1)).obj (op P) :=
  (δ R q).app (op P)

/-- The connecting homomorphism of one pair commutes with the maps of pairs. -/
theorem connectingMap_naturality (q : ℕ) {P Q : TopPair.{0}} (f : P ⟶ Q) :
    (H R q).map (incl.map (TopPair.Hom.snd f)).op ≫ connectingMap R q P =
      connectingMap R q Q ≫ (H R (q + 1)).map f.op :=
  (δ R q).naturality f.op

/-- Exactness at `H^q(A)`, for the connecting homomorphism of one pair. -/
theorem exact_connectingMap_right (q : ℕ) (P : TopPair.{0}) :
    Function.Exact ((H R q).map (incl.map P.map).op).hom (connectingMap R q P).hom :=
  exact_mid R q P

/-- Exactness at `H^{q+1}(X, A)`, for the connecting homomorphism of one pair. -/
theorem exact_connectingMap_left (q : ℕ) (P : TopPair.{0}) :
    Function.Exact (connectingMap R q P).hom ((H R (q + 1)).map (j P).op).hom :=
  exact_right R q P

/-- Maps of pairs joined by a homotopy that keeps the subspace inside induce one map. -/
theorem map_eq_of_homotopy (q : ℕ) {P Q : TopPair.{0}} {f g : P ⟶ Q}
    (F : ContinuousMap.Homotopy (TopPair.Hom.fst f).hom (TopPair.Hom.fst g).hom)
    (hF : ∀ (t : unitInterval) (a : P.snd), F (t, P.map a) ∈ Set.range Q.map) :
    (H R q).map f.op = (H R q).map g.op :=
  ModuleCat.hom_ext (relativeCohomology.map_eq_of_homotopy R R q (mapsTo_image f) (mapsTo_image g)
    F.toContinuousMap F.apply_zero F.apply_one fun t _ ⟨a, ha⟩ => ha ▸ hF t a)

/-- Excision. -/
theorem isIso_excision (q : ℕ) (X : TopCat.{0}) (A U : Set X) (h : closure U ⊆ interior A) :
    IsIso ((H R q).map (TopPair.GeneralizedCohomologyTheory.excisionMap X A U).op) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  let ι : C(↥Uᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f := TopPair.GeneralizedCohomologyTheory.excisionMap X A U
  have key : ∀ S : Set ↥Uᶜ, S = ι ⁻¹' image (TopPair.ofSubset A) →
      ∀ hm : Set.MapsTo ι S (image (TopPair.ofSubset A)),
        Function.Bijective (relativeCohomology.map R R q ι hm) := by
    rintro S rfl hm
    refine relativeCohomology.bijective_map_excision R R ι IsEmbedding.subtypeVal _
      (Set.eq_univ_of_forall fun x => ?_) q hm
    by_cases hx : x ∈ closure U
    · refine Or.inr (interior_mono (fun a ha => ?_) (h hx))
      exact ⟨⟨a, ha⟩, rfl⟩
    · refine Or.inl (interior_maximal (fun a ha => ?_)
        (isClosed_closure (s := U)).isOpen_compl hx)
      exact ⟨⟨a, fun hU => ha (subset_closure hU)⟩, rfl⟩
  exact key _ (Set.ext fun a => ⟨fun ha => mapsTo_image f ha,
    fun ⟨b, hb⟩ => ⟨⟨a, show a.1 ∈ A from (show b.1 = a.1 from hb) ▸ b.2⟩, rfl⟩⟩) (mapsTo_image f)

/-- A point has no cohomology in positive degrees. -/
theorem isZero_point (q : ℕ) (hq : q ≠ 0) :
    IsZero ((H R q).obj (op (incl.obj (TopCat.of PUnit.{1})))) := by
  have : Subsingleton
      (relativeCohomology R PUnit.{1} R (image (incl.obj (TopCat.of PUnit.{1}))) q) :=
    relativeCohomology.subsingleton_of_discreteTopology R R _ hq
  exact @ModuleCat.isZero_of_subsingleton _ _ _ this

/-- The degree zero cohomology of a point is not zero. -/
theorem nontrivial_point [Nontrivial R] :
    Nontrivial ((H R 0).obj (op (incl.obj (TopCat.of PUnit.{1})))) := by
  change Nontrivial (relativeCohomology R PUnit.{1} R (image (incl.obj (TopCat.of PUnit.{1}))) 0)
  rw [image_incl]
  exact relativeCohomology.nontrivial_zero_empty R R

/-- The segment has no cohomology in positive degrees, being contractible. -/
theorem isZero_segment (q : ℕ) (hq : q ≠ 0) :
    IsZero ((H R q).obj (op (incl.obj (TopCat.of unitInterval)))) := by
  let r : TopCat.of unitInterval ⟶ TopCat.of PUnit.{1} :=
    TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let z : TopCat.of PUnit.{1} ⟶ TopCat.of unitInterval := TopCat.ofHom (ContinuousMap.const _ 0)
  let squeeze : C(unitInterval × unitInterval, unitInterval) :=
    ⟨fun p => unitInterval.symm p.1 * p.2, Continuous.subtype_mk (by fun_prop) _⟩
  let F : ContinuousMap.Homotopy (TopPair.Hom.fst (𝟙 (incl.obj (TopCat.of unitInterval)))).hom
      (TopPair.Hom.fst (incl.map r ≫ incl.map z)).hom :=
    { toContinuousMap := squeeze
      map_zero_left := fun (x : unitInterval) => Subtype.ext (by
        change (1 - ((0 : unitInterval) : ℝ)) * (x : ℝ) = (x : ℝ)
        simp)
      map_one_left := fun (x : unitInterval) => Subtype.ext (by
        change (1 - ((1 : unitInterval) : ℝ)) * (x : ℝ) = ((0 : unitInterval) : ℝ)
        simp) }
  have h := map_eq_of_homotopy R q F fun _ a => a.elim
  rw [op_id, (H R q).map_id, op_comp, (H R q).map_comp,
    (isZero_point R q hq).eq_of_tgt ((H R q).map (incl.map z).op) 0,
    Limits.zero_comp] at h
  exact (IsZero.iff_id_eq_zero _).2 h

/-- The segment relative to its two ends. -/
abbrev segmentEnds : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of unitInterval) ({0, 1} : Set unitInterval)

/-- The first cohomology of the segment relative to its ends is not zero. -/
theorem nontrivial_segment_ends [Nontrivial R] :
    Nontrivial ((H R 1).obj (op segmentEnds)) := by
  classical
  change Nontrivial (relativeCohomology R unitInterval R (image segmentEnds) 1)
  let S : Set unitInterval := image segmentEnds
  have hS : S = {0, 1} := Subtype.range_coe
  have : Finite ↥S := by rw [hS]; exact Set.finite_coe_iff.2 (by simp)
  have h0 : (0 : unitInterval) ∈ S := by rw [hS]; simp
  have h1 : (1 : unitInterval) ∈ S := by rw [hS]; simp
  let g : ↥S → R := fun x => if x.1 = 1 then 1 else 0
  have hg : functionCochain R g ∈ relativeCocycles R ↥S R ∅ 0 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
      exact (hσ (stdSimplex.vertex 0)).elim
    · exact mem_singularCocycles_iff.1 (mem_singularCocycles_zero_iff.2 fun x y hxy => by
        rw [eq_of_joined_of_totallyDisconnectedSpace x y hxy])
  let γ : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  refine Function.Surjective.nontrivial (f := relativeCohomology.evalPath R R S h0 h1 γ) ?_
  intro r
  refine ⟨r • relativeCohomology.connecting R R S ∅ 0 (Submodule.Quotient.mk ⟨_, hg⟩), ?_⟩
  have hval : ∀ x : ↥S, singularCochainExtend R R 0 ((ContinuousMap.id unitInterval).restrict S)
      (functionCochain R g) (SingularSimplex.vertexAt x.1) = g x := fun x => by
    have := congrFun (singularCochainMap_singularCochainExtend (R := R) (A := R) 0
      ((ContinuousMap.id unitInterval).restrict S) (fun a b e => Subtype.ext e)
      (functionCochain R g)) (SingularSimplex.vertexAt x)
    exact this.trans (functionCochain_vertexAt g x)
  have hone : relativeCohomology.evalPath R R S h0 h1 γ
      (relativeCohomology.connecting R R S ∅ 0 (Submodule.Quotient.mk ⟨_, hg⟩)) = 1 := by
    rw [relativeCohomology.connecting_mk]
    change singularCoboundary R unitInterval R 0
      (singularCochainExtend R R 0 ((ContinuousMap.id unitInterval).restrict S)
        (functionCochain R g)) (SingularSimplex.ofPath γ) = 1
    rw [singularCoboundary_zero_ofPath, hval ⟨1, h1⟩, hval ⟨0, h0⟩]
    simp [g]
  rw [map_smul, hone, smul_eq_mul, mul_one]

end FoundationalLemmas.EilenbergSteenrod.Singular
