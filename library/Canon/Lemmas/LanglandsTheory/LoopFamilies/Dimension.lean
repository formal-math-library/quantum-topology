import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Exhausted
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Topology.KrullDimension

/-!
# The dimension of a family of points of a functor

Let a scheme locally of finite type represent the closure of a set `S` of rational points of a
functor.  A point with values in a reduced algebra of finite type whose specialisations at rational
points lie in `S`, each reached finitely often, makes the algebra of dimension at most that of the
closure of `S`.

## Main result

* `LanglandsTheory.LoopFamilies.ringKrullDim_le`: the bound.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Topology

attribute [local instance] zariskiTopologyPoints

namespace LanglandsTheory.LoopFamilies

variable {k : Type u} [Field k] [IsAlgClosed k] {F : CommAlgCat.{u} k ⥤ Type (max u w)}
  {B : CommAlgCat.{u} k} [Algebra.FiniteType k B] [IsReduced B]

/-- A point whose specialisations at rational points lie in a closed subfunctor lies in it. -/
theorem mem_of_forall_map_mem {Z : Subfunctor F} (hZ : IsClosedSubfunctor Z) {p : F.obj B}
    (h : ∀ z : B ⟶ CommAlgCat.of k k, F.map z p ∈ Z.obj _) : p ∈ Z.obj B := by
  obtain ⟨I, hI⟩ := hZ B p
  have hI₀ : ∀ a ∈ I, a = 0 := fun a ha => by
    have hJ : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
    have hB : (⊥ : Ideal B).jacobson = ⊥ :=
      hJ.out (Ideal.isRadical_bot_iff.2 inferInstance)
    rw [← Ideal.mem_bot, ← hB, Ideal.jacobson, Ideal.mem_sInf]
    rintro m ⟨-, hm⟩
    let := Ideal.Quotient.field m
    have : Algebra.FiniteType k (B ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
    have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
    let e := (AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
    have := (hI _ (CommAlgCat.ofHom (e.toAlgHom.comp (Ideal.Quotient.mkₐ k m)))).1 (h _) a ha
    exact Ideal.Quotient.eq_zero_iff_mem.1 (e.injective (this.trans (map_zero e).symm))
  have := (hI B (𝟙 B)).2 fun a ha => hI₀ a ha
  rwa [CategoryTheory.Functor.map_id] at this

/-- A point whose specialisations lie in a set lies in the closure of the set. -/
theorem mem_pointsClosure_of_forall {S : Set (F.obj (CommAlgCat.of k k))} {p : F.obj B}
    (h : ∀ z : B ⟶ CommAlgCat.of k k, F.map z p ∈ S) : p ∈ (pointsClosure F S).obj B :=
  mem_of_forall_map_mem (isClosedSubfunctor_pointsClosure S) fun z => subset_pointsClosure S (h z)

omit [IsAlgClosed k] in
/-- A morphism of Jacobson schemes with finitely many closed points over the closed image of each
closed point is locally quasi-finite. -/
theorem locallyQuasiFinite_of_finite_fibres {X Y : Scheme.{u}} [JacobsonSpace X] (f : X ⟶ Y)
    [LocallyOfFiniteType f] (hf : ∀ x ∈ closedPoints X,
      IsClosed ({f x} : Set Y) ∧ (f ⁻¹' {f x} ∩ closedPoints X).Finite) :
    LocallyQuasiFinite f := by
  rw [← f.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  obtain ⟨x, hxW, hx⟩ := nonempty_inter_closedPoints (X := X)
    (Z := (f.quasiFiniteLocus : Set X)ᶜ)
    (Set.nonempty_compl.2 fun h ↦ hne (SetLike.coe_injective h))
    f.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  refine hxW ?_
  obtain ⟨hy, hfin⟩ := hf x hx
  have hF : IsClosed (f ⁻¹' {f x}) := hy.preimage f.continuous
  have hcl := closure_inter_closedPoints hF
  have hclosed : IsClosed (f ⁻¹' {f x} ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton (f ⁻¹' {f x} ∩ closedPoints X)]
    exact hfin.isClosed_biUnion fun z hz ↦ hz.2
  rw [hclosed.closure_eq] at hcl
  have : Finite ↥(f ⁻¹' {f x}) := by rw [← hcl]; exact hfin.to_subtype
  have : T1Space ↥(f ⁻¹' {f x}) := ⟨fun z ↦ by
    have hz : IsClosed ({z.1} : Set X) := (hcl.ge z.2).2
    have := hz.preimage continuous_subtype_val (X := ↥(f ⁻¹' {f x}))
    rwa [show Subtype.val ⁻¹' {z.1} = ({z} : Set ↥(f ⁻¹' {f x})) by ext; simp [Subtype.ext_iff]]
      at this⟩
  rw [SetLike.mem_coe, f.mem_quasiFiniteLocus, f.quasiFiniteAt_iff_isOpen_singleton_asFiber,
    ← (f.fiberHomeo (f x)).isOpen_image]
  exact isOpen_discrete _

section QuasiFinite

attribute [local instance] specializationOrder

omit [IsAlgClosed k] in
/-- Strict specialisations stay strict along a locally quasi-finite morphism, so the dimension of
the source is at most that of the target. -/
theorem krullDim_le_of_quasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  refine Order.krullDim_le_of_strictMono f fun a b hab ↦ lt_iff_le_and_ne.2
    ⟨(show b ⤳ a from hab.le).map f.continuous, fun h ↦ hab.ne ?_⟩
  have := isDiscrete_iff_discreteTopology.1 (f.isDiscrete_preimage_singleton (f a))
  exact congrArg Subtype.val ((subtype_specializes_iff (⟨b, h.symm⟩ : ↥(f ⁻¹' {f a}))
    ⟨a, rfl⟩).2 (show b ⤳ a from hab.le)).eq.symm

end QuasiFinite

variable {S : Set (F.obj (CommAlgCat.of k k))} {Y : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType Y.hom]

/-- **A family with values in `S`, each value taken finitely often, has at most the dimension of
the closure of `S`.** -/
theorem ringKrullDim_le (e : schemePointsUlift.{u, w} Y ≅ (pointsClosure F S).toFunctor)
    (p : F.obj B) (hS : ∀ z : B ⟶ CommAlgCat.of k k, F.map z p ∈ S)
    (hfin : ∀ s ∈ S, {z : B ⟶ CommAlgCat.of k k | F.map z p = s}.Finite) :
    ringKrullDim B ≤ topologicalKrullDim ↥(closure S) := by
  obtain ⟨y, hy⟩ := ((isIso_iff_bijective _).1 (inferInstance : IsIso (e.hom.app B))).2
    ⟨p, mem_pointsClosure_of_forall hS⟩
  let X : Over (Spec (CommRingCat.of k)) := (algSpec (CommRingCat.of k)).obj (Opposite.op B)
  let f : X ⟶ Y := y.down
  have : LocallyOfFiniteType X.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (algebraMap k B))).2 (RingHom.finiteType_algebraMap.2 ‹_›)
  have : LocallyOfFiniteType f.left :=
    have : LocallyOfFiniteType (f.left ≫ Y.hom) := (Over.w f).symm ▸ ‹_›
    locallyOfFiniteType_of_comp _ Y.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  -- the value at a rational point of the spectrum
  let hff := algSpec.fullyFaithful (R := CommRingCat.of k)
  let z : (schemePointsUlift.{u, w} X).obj (CommAlgCat.of k k) → (B ⟶ CommAlgCat.of k k) :=
    fun x => (hff.preimage x.down).unop
  have hz : ∀ x, (algSpec (CommRingCat.of k)).map (z x).op = x.down := fun x =>
    hff.map_preimage x.down
  have hpt : ∀ x, F.map (z x) p =
      (e.hom.app _ ((schemePointsMap.{u, w} f).app _ x)).1 := fun x => by
    have h := congrArg Subtype.val (NatTrans.naturality_apply e.hom (z x) y)
    rw [hy] at h
    refine h.symm.trans (congrArg (fun w => (e.hom.app _ w).1) (ULift.down_injective ?_))
    exact congrArg (· ≫ y.down) (hz x)
  -- closed fibres of closed points are finite
  have hf : ∀ x ∈ closedPoints X.left,
      IsClosed ({f.left x} : Set Y.left) ∧ (f.left ⁻¹' {f.left x} ∩ closedPoints X.left).Finite := by
    intro x hx
    obtain ⟨x₀, rfl⟩ := range_rationalImage.{u, w}.ge hx
    rw [← rationalImage_map]
    refine ⟨mem_closedPoints_iff.1 (range_rationalImage.{u, w}.le ⟨_, rfl⟩), ?_⟩
    have hinj : Function.Injective z := fun a b hab =>
      ULift.down_injective (hff.homEquiv.symm.injective (Quiver.Hom.unop_inj hab))
    refine (((hfin _ (hS (z x₀))).preimage hinj.injOn).image rationalImage).subset ?_
    rintro _ ⟨hfx, hx'⟩
    obtain ⟨x', rfl⟩ := range_rationalImage.{u, w}.ge hx'
    refine ⟨x', ?_, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← rationalImage_map] at hfx
    rw [Set.mem_preimage, Set.mem_ofPred_eq, hpt, hpt, rationalImage_injective hfx]
  have := locallyQuasiFinite_of_finite_fibres f.left hf
  have hle := krullDim_le_of_quasiFinite f.left
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine hle.trans_eq ?_
  rw [← IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Y.left).isHomeomorph,
    ← pointsDimension_image_closedPointEmbedding e (isClosedSubfunctor_pointsClosure S)
      isClosed_univ.isLocallyClosed, Set.preimage_univ, Set.image_univ,
    range_closedPointEmbedding, pointsClosure_obj_eq_closure]
  rfl

end LanglandsTheory.LoopFamilies

end
