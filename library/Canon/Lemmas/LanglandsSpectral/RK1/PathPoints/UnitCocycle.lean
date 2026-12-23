import Canon.Lemmas.LanglandsSpectral.RK1.PathPoints.Point
import Canon.Lemmas.RingTheory.UnitsSpan
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Cocycles of units on the points of a reduced separated scheme

A cocycle of units on the points of a reduced separated quasi-compact scheme with values in reduced
algebras is a coboundary.  On an affine open the coboundary is the value of the cocycle on the
arrow out of the algebra of paths of a finite affine cover; on overlaps these values agree, as
a unit of a polynomial algebra over a reduced ring is constant.

## Main results

* `LanglandsSpectral.exists_unit_coboundary`.
-/

universe u

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

open AlgebraicGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The map on units of a map of algebras. -/
abbrev unitMap {A B : CommAlgCat.{u} k} (h : A ⟶ B) : Aˣ →* Bˣ :=
  Units.map (h.hom.toRingHom : A →* B)

/-- Polynomials over a reduced ring form a reduced ring. -/
theorem isReduced_polynomial (B : Type u) [CommRing B] [_root_.IsReduced B] :
    _root_.IsReduced (Polynomial B) :=
  ⟨fun _ hx => Polynomial.ext fun n =>
    IsReduced.eq_zero _ (Polynomial.isNilpotent_iff.1 hx n)⟩

/-- A localisation of a reduced ring is reduced. -/
theorem isReduced_away {A : Type u} [CommRing A] [_root_.IsReduced A] (f : A) :
    _root_.IsReduced (Localization.Away f) :=
  isReduced_localizationPreserves (Submonoid.powers f) (Localization.Away f) inferInstance

/-- The map to the functions on a basic open. -/
abbrev toAway {A : CommAlgCat.{u} k} (f : A) : A ⟶ CommAlgCat.of k (Localization.Away f) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away f))

/-- A map of algebras between the functions on basic opens. -/
theorem exists_awayMap {A B : CommAlgCat.{u} k} (h : A ⟶ B) (f : A) (g : B)
    (hg : IsUnit (algebraMap B (Localization.Away g) (h.hom f))) :
    ∃ m : CommAlgCat.of k (Localization.Away f) ⟶ CommAlgCat.of k (Localization.Away g),
      toAway f ≫ m = h ≫ toAway g := by
  let g₀ : Localization.Away f →+* Localization.Away g :=
    IsLocalization.Away.lift f (g := (algebraMap B _).comp h.hom.toRingHom) hg
  have h₀ : ∀ a : A, g₀ (algebraMap A (Localization.Away f) a) =
      algebraMap B (Localization.Away g) (h.hom a) := fun a => IsLocalization.Away.lift_eq f hg a
  have hc : ∀ c : k, g₀ (algebraMap k (Localization.Away f) c) =
      algebraMap k (Localization.Away g) c := fun c =>
    (congrArg g₀ (IsScalarTower.algebraMap_apply k A (Localization.Away f) c)).trans
      ((h₀ _).trans ((congrArg _ (h.hom.commutes c)).trans
        (IsScalarTower.algebraMap_apply k B (Localization.Away g) c).symm))
  exact ⟨CommAlgCat.ofHom ⟨g₀, hc⟩, CommAlgCat.hom_ext (AlgHom.ext h₀)⟩

/-- The maps to the functions on the intersection of two basic opens. -/
theorem exists_toAwayMul {R : CommAlgCat.{u} k} (f g : R) :
    ∃ (mr : CommAlgCat.of k (Localization.Away f) ⟶ CommAlgCat.of k (Localization.Away (f * g)))
      (ml : CommAlgCat.of k (Localization.Away g) ⟶ CommAlgCat.of k (Localization.Away (f * g))),
      toAway f ≫ mr = toAway g ≫ ml ∧
      (∀ x, mr.hom x =
        IsLocalization.Away.awayToAwayRight (P := Localization.Away (f * g)) f g x) ∧
      ∀ x, ml.hom x =
        IsLocalization.Away.awayToAwayLeft (P := Localization.Away (f * g)) g f x := by
  have hfg : IsUnit (algebraMap R (Localization.Away (f * g)) f *
      algebraMap R (Localization.Away (f * g)) g) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨mr, hmr⟩ := exists_awayMap (𝟙 R) f (f * g) (isUnit_of_mul_isUnit_left hfg)
  obtain ⟨ml, hml⟩ := exists_awayMap (𝟙 R) g (f * g) (isUnit_of_mul_isUnit_right hfg)
  have er : ∀ y, mr.hom (algebraMap R (Localization.Away f) y) =
      algebraMap R (Localization.Away (f * g)) y := fun y => ConcreteCategory.congr_hom hmr y
  have el : ∀ y, ml.hom (algebraMap R (Localization.Away g) y) =
      algebraMap R (Localization.Away (f * g)) y := fun y => ConcreteCategory.congr_hom hml y
  refine ⟨mr, ml, hmr.trans hml.symm, RingHom.congr_fun (f := mr.hom.toRingHom) ?_,
    RingHom.congr_fun (f := ml.hom.toRingHom) ?_⟩
  · refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun y => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
    exact er y
  · refine IsLocalization.ringHom_ext (Submonoid.powers g) (RingHom.ext fun y => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
    exact el y

/-- An open immersion is a monomorphism on points. -/
theorem hom_eq_of_map_eq {A S : CommAlgCat.{u} k} (p : AlgPoint X A) [IsOpenImmersion p.left]
    {c d : A ⟶ S} (h : p.map c = p.map d) : c = d :=
  Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      (Over.OverMorphism.ext
    ((cancel_mono p.left).1 (congrArg CommaMorphism.left h))))

/-- **The points of a finite affine cover.** -/
theorem exists_chartPoints [CompactSpace X.left] [IsReduced X.left] :
    ∃ (J : Type u) (_ : Fintype J) (A : J → CommAlgCat.{u} k) (ι : ∀ j, AlgPoint X (A j)),
      (∀ j, _root_.IsReduced (A j)) ∧ (∀ j, IsOpenImmersion (ι j).left) ∧
        ∀ x : X.left, ∃ j, x ∈ Set.range (ι j).left := by
  let 𝒰 := X.left.affineOpenCover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i : 𝒰.I₀ => Set.range (𝒰.f i)) (fun i => (𝒰.f i).isOpenEmbedding.isOpen_range)
    fun x _ => Set.mem_iUnion.2 ⟨_, 𝒰.covers x⟩
  let alg : ∀ i, Algebra k (𝒰.X i) := fun i => (Spec.preimage (𝒰.f i ≫ X.hom)).hom.toAlgebra
  refine ⟨t, inferInstance, fun i => @CommAlgCat.of k _ (𝒰.X i) _ (alg i),
    fun i => Over.homMk (𝒰.f i) (Spec.map_preimage _).symm, fun i => ?_, fun i => ?_, fun x => ?_⟩
  · have := isReduced_of_isOpenImmersion (𝒰.f i)
    exact (affine_isReduced_iff _).1 this
  · exact inferInstanceAs (IsOpenImmersion (𝒰.f i))
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
    obtain ⟨hit, hx⟩ := Set.mem_iUnion.1 hi
    exact ⟨⟨i, hit⟩, hx⟩

/-- **The functions on an overlap, for reduced algebras.** -/
theorem exists_overlap [IsSeparated X.hom] {A B : CommAlgCat.{u} k} (p : AlgPoint X A)
    (q : AlgPoint X B) :
    ∃ (E : CommAlgCat.{u} k) (a : A ⟶ E) (b : B ⟶ E), _root_.IsReduced E ∧ p.map a = q.map b ∧
      ∀ (S : CommAlgCat.{u} k) [_root_.IsReduced S] (c : A ⟶ S) (d : B ⟶ S),
        p.map c = q.map d → ∃ g : E ⟶ S, a ≫ g = c ∧ b ≫ g = d := by
  let T := CommAlgCat.of k (A ⊗[k] B)
  let i : A ⟶ T := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j : B ⟶ T := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  obtain ⟨K, hK⟩ := exists_ideal_forall_map_comp_eq_iff (p.map i) (q.map j)
  let E := CommAlgCat.of k ((A ⊗[k] B) ⧸ K.radical)
  let π : T ⟶ E := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k K.radical)
  refine ⟨E, i ≫ π, j ≫ π,
    (Ideal.isRadical_iff_quotient_reduced _).1 K.radical_isRadical, ?_, fun S _ c d h => ?_⟩
  · rw [← AlgPoint.map_map, ← AlgPoint.map_map]
    exact (hK E π).2 fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical hx)
  · let cd : T ⟶ S := CommAlgCat.ofHom (Algebra.TensorProduct.productMap c.hom d.hom)
    have hc : i ≫ cd = c := CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left c.hom d.hom)
    have hd : j ≫ cd = d := CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right c.hom d.hom)
    have hk : K ≤ RingHom.ker cd.hom.toRingHom := (hK S cd).1 (by
      rw [← hc, ← hd] at h
      exact (AlgPoint.map_map p i cd).trans (h.trans (AlgPoint.map_map q j cd).symm))
    refine ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ K.radical cd.hom fun x hx => ?_), ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hx
      exact IsReduced.eq_zero _ ⟨n, (map_pow cd.hom x n).symm.trans (hk hn)⟩
    · exact CommAlgCat.hom_ext (AlgHom.ext fun x => ConcreteCategory.congr_hom hc x)
    · exact CommAlgCat.hom_ext (AlgHom.ext fun x => ConcreteCategory.congr_hom hd x)

/-- **A point is near each prime the point of a chart.** -/
theorem span_chart_eq_top {J : Type*} {A : J → CommAlgCat.{u} k} (ι : ∀ j, AlgPoint X (A j))
    [∀ j, IsOpenImmersion (ι j).left] (hι : ∀ x : X.left, ∃ j, x ∈ Set.range (ι j).left)
    {S : CommAlgCat.{u} k} (p : AlgPoint X S) :
    Ideal.span {f : S | ∃ (j : J) (c : A j ⟶ CommAlgCat.of k (Localization.Away f)),
      p.map (toAway f) = (ι j).map c} = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let x : Spec (CommRingCat.of S) := (⟨m, hm.isPrime⟩ : PrimeSpectrum S)
  obtain ⟨j, hj⟩ := hι (p.left x)
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfs⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := S)).exists_subset_of_mem_open
      (show x ∈ p.left ⁻¹' Set.range (ι j).left from hj)
      ((ι j).left.isOpenEmbedding.isOpen_range.preimage p.left.continuous)
  refine hxf (hle (Ideal.subset_span ?_))
  let q : Spec (CommRingCat.of (Localization.Away f)) ⟶ X.left := (p.map (toAway f)).left
  have hq : Set.range q ⊆ Set.range (ι j).left := by
    rintro _ ⟨y, rfl⟩
    refine hfs ?_
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨y, rfl⟩
  let l := IsOpenImmersion.lift (ι j).left q hq
  let T : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away f)
  let L : (algSpec (CommRingCat.of k)).obj (op T) ⟶
      (algSpec (CommRingCat.of k)).obj (op (A j)) :=
    Over.homMk l ((congrArg (l ≫ ·) (Over.w (ι j)).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ X.hom) (IsOpenImmersion.lift_fac (ι j).left q hq)).trans
        (Over.w (p.map (toAway f))))))
  refine ⟨j, ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage L).unop,
      Over.OverMorphism.ext ?_⟩
  refine (IsOpenImmersion.lift_fac (ι j).left q hq).symm.trans (congrArg (· ≫ (ι j).left) ?_)
  exact (congrArg CommaMorphism.left ((algSpec.fullyFaithful (R := CommRingCat.of
      k)).map_preimage L)).symm

variable (ε : ∀ {A B : CommAlgCat.{u} k} [_root_.IsReduced A] [_root_.IsReduced B],
    AlgPoint X A → (A ⟶ B) → Bˣ)
  (hε : ∀ {A B C : CommAlgCat.{u} k} [_root_.IsReduced A] [_root_.IsReduced B]
    [_root_.IsReduced C] (p : AlgPoint X A) (h : A ⟶ B) (h' : B ⟶ C),
      ε p (h ≫ h') = unitMap h' (ε p h) * ε (p.map h) h')

include hε

/-- The cocycle is one on identities. -/
theorem cocycle_id {A : CommAlgCat.{u} k} [_root_.IsReduced A] (p : AlgPoint X A) :
    ε p (𝟙 A) = 1 := by
  have h := hε p (𝟙 A) (𝟙 A)
  rw [Category.id_comp, p.map_id] at h
  exact mul_eq_left.1 (h.trans (congrArg (· * _) (Units.ext rfl))).symm

/-- Agreement of the cocycle on two arrows passes to their composites. -/
theorem cocycle_comp_congr {A B C : CommAlgCat.{u} k} [_root_.IsReduced A] [_root_.IsReduced B]
    [_root_.IsReduced C] (p : AlgPoint X A) {h h' : A ⟶ B} (hp : p.map h = p.map h')
    (he : ε p h = ε p h') (g : B ⟶ C) : ε p (h ≫ g) = ε p (h' ≫ g) := by
  rw [hε, hε, he, hp]

/-- **The cocycle takes the same value at the two ends of a constant path.** -/
theorem cocycle_path {R B : CommAlgCat.{u} k} [_root_.IsReduced R] [_root_.IsReduced B]
    (P : AlgPoint X R) (q : AlgPoint X B) (π : R ⟶ CommAlgCat.of k (Polynomial B))
    (hπ : P.map π = q.map (CommAlgCat.ofHom Polynomial.CAlgHom)) :
    ε P (π ≫ CommAlgCat.ofHom (AlgGraph.valueAt (k := k) (0 : B))) =
      ε P (π ≫ CommAlgCat.ofHom (AlgGraph.valueAt (k := k) (1 : B))) := by
  have : _root_.IsReduced (CommAlgCat.of k (Polynomial B)) := isReduced_polynomial B
  have hconst : ∀ (v : (CommAlgCat.of k (Polynomial B))ˣ) (b b' : B),
      unitMap (CommAlgCat.ofHom (AlgGraph.valueAt (k := k) b)) v =
        unitMap (CommAlgCat.ofHom (AlgGraph.valueAt (k := k) b')) v := fun v b b' => Units.ext (by
    have hv := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1 v.isUnit).2
    have h0 : (v : Polynomial B) = Polynomial.C ((v : Polynomial B).coeff 0) :=
      Polynomial.ext fun n => by
        rcases n with _ | n
        · simp
        · simpa using (hv (n + 1) n.succ_ne_zero).eq_zero
    change Polynomial.aeval b (v : Polynomial B) = Polynomial.aeval b' (v : Polynomial B)
    rw [h0, Polynomial.aeval_C, Polynomial.aeval_C])
  have hend : ∀ b : B, ε P (π ≫ CommAlgCat.ofHom (AlgGraph.valueAt (k := k) b)) =
      unitMap (CommAlgCat.ofHom (AlgGraph.valueAt (k := k) b)) (ε P π) *
        (unitMap (CommAlgCat.ofHom (AlgGraph.valueAt (k := k) b))
          (ε q (CommAlgCat.ofHom Polynomial.CAlgHom)))⁻¹ := fun b => by
    rw [hε, hπ, mul_right_inj, eq_inv_iff_mul_eq_one, mul_comm, ← hε]
    have hid : CommAlgCat.ofHom (Polynomial.CAlgHom : B →ₐ[k] Polynomial B) ≫
        CommAlgCat.ofHom (AlgGraph.valueAt (k := k) b) = 𝟙 B :=
      CommAlgCat.hom_ext (AlgHom.ext fun x => Polynomial.aeval_C b x)
    rw [hid]
    exact cocycle_id ε hε q
  rw [hend, hend, hconst _ 0 1, hconst _ 0 1]

variable [IsSeparated X.hom]

/-- **Values on the charts agreeing on overlaps.** -/
theorem exists_chartValue {J : Type u} [Fintype J] (A : J → CommAlgCat.{u} k)
    (ι : ∀ j, AlgPoint X (A j)) (hA : ∀ j, _root_.IsReduced (A j))
    [∀ j, IsOpenImmersion (ι j).left] :
    ∃ val : ∀ (j : J) (S : CommAlgCat.{u} k) [_root_.IsReduced S], (A j ⟶ S) → Sˣ,
      (∀ (j : J) (S S' : CommAlgCat.{u} k) [_root_.IsReduced S] [_root_.IsReduced S']
        (c : A j ⟶ S) (g : S ⟶ S'),
          val j S' (c ≫ g) = unitMap g (val j S c) * ε ((ι j).map c) g) ∧
      ∀ (i j : J) (S : CommAlgCat.{u} k) [_root_.IsReduced S] (c : A i ⟶ S) (d : A j ⟶ S),
        (ι i).map c = (ι j).map d → val i S c = val j S d := by
  classical
  choose E a b hE hab hlift using fun e : {e : J × J // e.1 ≠ e.2} =>
    exists_overlap (ι e.1.1) (ι e.1.2)
  let G : AlgGraph k :=
    { vertices := J, edges := {e : J × J // e.1 ≠ e.2}
      src := fun e => e.1.1, tgt := fun e => e.1.2, src_ne_tgt := fun e => e.2
      vertexAlg := A, edgeAlg := E, srcHom := a, tgtHom := b }
  obtain ⟨P, hv, he⟩ := exists_pathPoint (G := G) ι hE hA hab
  have : _root_.IsReduced (pathObj G) := G.isReduced_pathAlgebra hA hE
  let π : ∀ j, pathObj G ⟶ A j := fun j => CommAlgCat.ofHom (G.vertexProj j)
  refine ⟨fun j S _ c => ε P (π j ≫ c), fun j S S' _ _ c g => ?_, fun i j S _ c d h => ?_⟩
  · dsimp only
    rw [← Category.assoc, hε]
    refine congrArg (fun q => unitMap g (ε P (π j ≫ c)) * ε q g) ?_
    exact (AlgPoint.map_map P (π j) c).symm.trans (congrArg (AlgPoint.map · c) (hv j))
  · obtain rfl | hij := eq_or_ne i j
    · exact congrArg _ (congrArg (π i ≫ ·) (hom_eq_of_map_eq (ι i) h))
    let e : G.edges := ⟨(i, j), hij⟩
    have : _root_.IsReduced (E e) := hE e
    obtain ⟨g, hc, hd⟩ := hlift e S c d h
    dsimp only
    rw [← hc, ← hd, ← Category.assoc, ← Category.assoc]
    refine cocycle_comp_congr ε hε P ?_ ?_ g
    · refine (AlgPoint.map_map P (π i) (a e)).symm.trans (Eq.trans ?_ (AlgPoint.map_map P (π j) _))
      exact ((congrArg (AlgPoint.map · (a e)) (hv i)).trans (hab e)).trans
        (congrArg (AlgPoint.map · (b e)) (hv j)).symm
    · have h₀ : π i ≫ a e = CommAlgCat.ofHom (G.edgeProj e) ≫
          CommAlgCat.ofHom (AlgGraph.valueAt (k := k) (0 : E e)) :=
        CommAlgCat.hom_ext (AlgHom.ext fun x => (G.valueAt_zero_edgeProj e x).symm)
      have h₁ : π j ≫ b e = CommAlgCat.ofHom (G.edgeProj e) ≫
          CommAlgCat.ofHom (AlgGraph.valueAt (k := k) (1 : E e)) :=
        CommAlgCat.hom_ext (AlgHom.ext fun x => (G.valueAt_one_edgeProj e x).symm)
      rw [h₀, h₁]
      exact cocycle_path ε hε P _ (CommAlgCat.ofHom (G.edgeProj e)) (he e)

omit [IsSeparated X.hom] in
/-- The local coboundary is natural. -/
theorem unitMap_localValue {J : Type u} {A : J → CommAlgCat.{u} k} {ι : ∀ j, AlgPoint X (A j)}
    {val : ∀ (j : J) (S : CommAlgCat.{u} k) [_root_.IsReduced S], (A j ⟶ S) → Sˣ}
    (hval : ∀ (j : J) (S S' : CommAlgCat.{u} k) [_root_.IsReduced S] [_root_.IsReduced S']
      (c : A j ⟶ S) (g : S ⟶ S'), val j S' (c ≫ g) = unitMap g (val j S c) * ε ((ι j).map c) g)
    {R S S' : CommAlgCat.{u} k} [_root_.IsReduced R] [_root_.IsReduced S] [_root_.IsReduced S']
    (p : AlgPoint X R) (h : R ⟶ S) (j : J) (c : A j ⟶ S) (g : S ⟶ S')
    (hp : p.map h = (ι j).map c) :
    unitMap g (val j S c * (ε p h)⁻¹) = val j S' (c ≫ g) * (ε p (h ≫ g))⁻¹ := by
  rw [hval j S S' c g, hε p h g, hp, map_mul, map_inv, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

omit [IsSeparated X.hom] in
/-- **The local values glue.** -/
theorem exists_gluedValue {J : Type u} {A : J → CommAlgCat.{u} k} {ι : ∀ j, AlgPoint X (A j)}
    [∀ j, IsOpenImmersion (ι j).left] (hι : ∀ x : X.left, ∃ j, x ∈ Set.range (ι j).left)
    {val : ∀ (j : J) (S : CommAlgCat.{u} k) [_root_.IsReduced S], (A j ⟶ S) → Sˣ}
    (hval : ∀ (j : J) (S S' : CommAlgCat.{u} k) [_root_.IsReduced S] [_root_.IsReduced S']
      (c : A j ⟶ S) (g : S ⟶ S'), val j S' (c ≫ g) = unitMap g (val j S c) * ε ((ι j).map c) g)
    (hagree : ∀ (i j : J) (S : CommAlgCat.{u} k) [_root_.IsReduced S] (c : A i ⟶ S) (d : A j ⟶ S),
      (ι i).map c = (ι j).map d → val i S c = val j S d)
    (R : CommAlgCat.{u} k) [_root_.IsReduced R] (p : AlgPoint X R) :
    ∃ u : Rˣ, ∀ (S : CommAlgCat.{u} k) [_root_.IsReduced S] (h : R ⟶ S) (j : J) (c : A j ⟶ S),
      p.map h = (ι j).map c → unitMap h u = val j S c * (ε p h)⁻¹ := by
  have hs := span_chart_eq_top ι hι p
  have hred : ∀ f : R, _root_.IsReduced (CommAlgCat.of k (Localization.Away f)) := fun f =>
    isReduced_away f
  choose j c hc using fun f : {f : R | ∃ (j : J)
    (c : A j ⟶ CommAlgCat.of k (Localization.Away f)), p.map (toAway f) = (ι j).map c} => f.2
  have hsame : ∀ (f g : {f : R | ∃ (j : J)
      (c : A j ⟶ CommAlgCat.of k (Localization.Away f)), p.map (toAway f) = (ι j).map c})
      (S : CommAlgCat.{u} k) [_root_.IsReduced S]
      (m : CommAlgCat.of k (Localization.Away f.1) ⟶ S)
      (m' : CommAlgCat.of k (Localization.Away g.1) ⟶ S), toAway f.1 ≫ m = toAway g.1 ≫ m' →
      unitMap m (val (j f) _ (c f) * (ε p (toAway f.1))⁻¹) =
        unitMap m' (val (j g) _ (c g) * (ε p (toAway g.1))⁻¹) := fun f g S _ m m' hm => by
    rw [unitMap_localValue ε hε hval p _ _ _ m (hc f),
      unitMap_localValue ε hε hval p _ _ _ m' (hc g), hm]
    congr 1
    refine hagree _ _ _ _ _ ?_
    rw [← AlgPoint.map_map, ← AlgPoint.map_map, ← hc f, ← hc g, AlgPoint.map_map,
      AlgPoint.map_map, hm]
  obtain ⟨r, hr⟩ := Localization.exists_unit_of_span_eq_top hs
    (fun f => val (j f) _ (c f) * (ε p (toAway f.1))⁻¹) fun f g => by
      obtain ⟨mr, ml, hm, her, hel⟩ := exists_toAwayMul f.1 g.1
      exact (her _).symm.trans ((congrArg Units.val (hsame f g _ mr ml hm)).trans (hel _))
  refine ⟨r, fun S _ h j' c' hp => Localization.unit_eq_of_span_eq_top
    (s := h.hom.toRingHom '' _) ((Ideal.map_span h.hom.toRingHom _).symm.trans
      ((congrArg _ hs).trans (Ideal.map_top _))) ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨m, hm⟩ := exists_awayMap h f (h.hom f)
    (IsLocalization.Away.algebraMap_isUnit (h.hom f))
  have : _root_.IsReduced (CommAlgCat.of k (Localization.Away (h.hom f))) := isReduced_away _
  have e₁ : unitMap (toAway (h.hom f)) (unitMap h r) = unitMap m (unitMap (toAway f) r) :=
    Units.ext (ConcreteCategory.congr_hom hm (r : R)).symm
  have e₂ : unitMap (toAway f) r = val (j ⟨f, hf⟩) _ (c ⟨f, hf⟩) * (ε p (toAway f))⁻¹ :=
    Units.ext (hr ⟨f, hf⟩)
  have key : unitMap (toAway (h.hom f)) (unitMap h r) =
      unitMap (toAway (h.hom f)) (val j' S c' * (ε p h)⁻¹) := by
    rw [e₁, e₂, unitMap_localValue ε hε hval p _ _ _ m (hc ⟨f, hf⟩),
      unitMap_localValue ε hε hval p h j' c' _ hp, hm]
    congr 1
    refine hagree _ _ _ _ _ ?_
    rw [← AlgPoint.map_map, ← AlgPoint.map_map, ← hc ⟨f, hf⟩, ← hp, AlgPoint.map_map,
      AlgPoint.map_map, hm]
  exact congrArg Units.val key

/-- **A cocycle of units on the reduced points of a reduced separated quasi-compact scheme is a
coboundary.** -/
theorem exists_unit_coboundary [CompactSpace X.left] [IsReduced X.left] :
    ∃ u : ∀ (A : CommAlgCat.{u} k) [_root_.IsReduced A], AlgPoint X A → Aˣ,
      ∀ (A B : CommAlgCat.{u} k) [_root_.IsReduced A] [_root_.IsReduced B] (p : AlgPoint X A)
        (h : A ⟶ B), ε p h = (unitMap h (u A p))⁻¹ * u B (p.map h) := by
  obtain ⟨J, _, A, ι, hA, _, hι⟩ := exists_chartPoints (X := X)
  obtain ⟨val, hval, hagree⟩ := exists_chartValue ε hε A ι hA
  choose u hu using fun (R : CommAlgCat.{u} k) (hR : _root_.IsReduced R) (p : AlgPoint X R) =>
    exists_gluedValue ε hε hι hval hagree R p
  refine ⟨fun R _ p => u R inferInstance p, fun R S _ _ p h => eq_inv_mul_iff_mul_eq.2 ?_⟩
  refine Localization.unit_eq_of_span_eq_top (span_chart_eq_top ι hι (p.map h)) ?_
  rintro f ⟨j, c, hc⟩
  have : _root_.IsReduced (CommAlgCat.of k (Localization.Away f)) := isReduced_away _
  have e₂ := hu S inferInstance (p.map h) _ (toAway f) j c hc
  rw [AlgPoint.map_map] at hc
  have e₁ : unitMap (toAway f) (unitMap h (u R inferInstance p)) =
      val j _ c * (ε p (h ≫ toAway f))⁻¹ :=
    (Units.ext rfl).trans (hu R inferInstance p _ (h ≫ toAway f) j c hc)
  refine congrArg Units.val (show unitMap (toAway f) (unitMap h (u R inferInstance p) * ε p h) =
    unitMap (toAway f) (u S inferInstance (p.map h)) from ?_)
  rw [map_mul, e₁, e₂, hε, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

end LanglandsSpectral

end
