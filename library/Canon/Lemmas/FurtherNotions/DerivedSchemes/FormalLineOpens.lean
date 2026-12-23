import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ElementsDescent
import Canon.Lemmas.DerivedGeometry.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.ElementsOverCone
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# The formal line and its affine opens

The nilpotent elements of the components of animated algebras form a derived stack.  On ordinary
algebras it is the formal completion of the line at its origin; over an animated algebra it has a
set of points, and the derived formal completion a space, with these points as its components.  Over
a field its affine opens are empty, so they do not cover the origin: an open with a point over a
nonzero algebra contains the nilpotent elements of all truncated polynomial rings, and these are not
the images of one.

## Main results

* `FurtherNotions.isDerivedStack_formalLine`
* `FurtherNotions.subsingleton_pointRing_formalLine`
* `FurtherNotions.not_hasFiniteAffineOpenCover_formalLine`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry TensorProduct

noncomputable section

namespace FurtherNotions

variable (k : Type u) [CommRing k]

/-- The functor of nilpotent elements. -/
def nilpotents : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := ULift.{u + 1} {r : R // IsNilpotent r}
  map φ := ↾fun r ↦ ⟨⟨φ.hom r.down.1, r.down.2.map φ.hom⟩⟩

variable {k}

theorem nilpotents_ext {R : CommAlgCat.{u} k} {r s : (nilpotents k).obj R}
    (h : r.down.1 = s.down.1) : r = s :=
  ULift.ext _ _ (Subtype.ext h)

/-- **Étale descent for elements**: an element over a covering whose two images agree comes from
the base. -/
theorem exists_of_isEtaleConerve {G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k}
    (hG : IsEtaleConerve G) (b : G.obj (WithInitial.of ⦋0⦌))
    (hb : (G.map (WithInitial.incl.map (SimplexCategory.δ 0))).hom b =
      (G.map (WithInitial.incl.map (SimplexCategory.δ 1))).hom b) :
    ∃ a, (conerveAugmentation G).hom a = b := by
  let A := G.obj WithInitial.star
  let B := G.obj (WithInitial.of ⦋0⦌)
  let f : A →ₐ[k] B := (conerveAugmentation G).hom
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : Module.FaithfullyFlat A B := RingHom.faithfullyFlat_algebraMap_iff.1 hG.faithfullyFlat
  let l : B →ₐ[k] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[k] B ⊗[A] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k
  let T : CommAlgCat.{u} k := CommAlgCat.of k (B ⊗[A] B)
  have hlr : conerveAugmentation G ≫ (CommAlgCat.ofHom l : B ⟶ T) =
      conerveAugmentation G ≫ CommAlgCat.ofHom r :=
    CommAlgCat.hom_ext (AlgHom.ext fun a ↦ Algebra.TensorProduct.tmul_one_eq_one_tmul a)
  obtain ⟨h, hh, -⟩ := hG.existsUnique_desc 1 T ![CommAlgCat.ofHom l, CommAlgCat.ofHom r] (by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [rfl, hlr, hlr.symm, rfl])
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 :=
    SimplexCategory.Hom.ext_zero_left _ _
  have h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _
  have hl : l b = r b := by
    refine (congrArg (fun m : B ⟶ T ↦ m.hom b) (hh 0)).symm.trans
      (Eq.trans ?_ (congrArg (fun m : B ⟶ T ↦ m.hom b) (hh 1)))
    rw [h₀, h₁]
    exact congrArg h.hom hb.symm
  exact (Algebra.IsEffective.eqLocus_includeLeft_includeRight (.of_faithfullyFlat A B)).le hl

variable (k) in
/-- The formal line: its points over an animated algebra are the nilpotent elements of its
components.  They form a set, so that this is not the derived formal completion of the line, but the
functor of components of its points. -/
abbrev formalLine : Prestack k :=
  ⟨nerveElements (animatedAlgebras.piZero k) (nilpotents k), leftFibrations_elementsOver _ _⟩

/-- **The formal line is a derived stack.** -/
theorem isDerivedStack_formalLine : IsDerivedStack (formalLine k).obj := by
  refine isDerivedStack_nerveElements (areNaturallyEquivalent_refl _)
    (fun n A B π hπ ↦ ⟨fun r s h ↦ nilpotents_ext (hπ.1 (funext fun i ↦
      congrArg (fun r : (nilpotents k).obj (B i) ↦ r.down.1) (congrFun h i))), fun b ↦ ?_⟩)
    fun G hG a ha ↦ ?_
  · obtain ⟨r, hr⟩ := hπ.2 fun i ↦ (b i).down.1
    choose N hN using fun i ↦ (b i).down.2
    refine ⟨⟨r, Finset.univ.sup N, hπ.1 (funext fun i ↦ ?_)⟩, funext fun i ↦
      nilpotents_ext (congrFun hr i)⟩
    refine (map_pow (π i).hom r _).trans (Eq.trans ?_ (map_zero (π i).hom).symm)
    exact (congrArg (· ^ _) (congrFun hr i)).trans
      (pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hN i))
  · obtain ⟨r, hr⟩ := exists_of_isEtaleConerve hG a.down.1
      (congrArg (fun r : (nilpotents k).obj _ ↦ r.down.1) ha)
    have hinj : Function.Injective (conerveAugmentation G).hom :=
      RingHom.FaithfullyFlat.injective hG.faithfullyFlat
    exact ⟨⟨r, (IsNilpotent.map_iff hinj).1 (hr.symm ▸ a.down.2)⟩, nilpotents_ext hr,
      fun s hs ↦ nilpotents_ext (hinj ((congrArg (fun r : (nilpotents k).obj _ ↦ r.down.1) hs).trans
        hr.symm))⟩

/-- The point of the formal line given by a nilpotent element. -/
abbrev nilpotentPoint (A : (animatedAlgebras k) _⦋0⦌)
    (a : (nilpotents k).obj (baseObject (animatedAlgebras.piZero k) A)) :
    (formalLine k).points _⦋0⦌ :=
  elementsOverVertex (animatedAlgebras.piZero k) (nilpotents k) A a

/-- An edge of animated algebras pushes points forward. -/
theorem exists_edge_nilpotentPoint {A B : (animatedAlgebras k) _⦋0⦌} (d : Edge A B)
    (a : (nilpotents k).obj (baseObject (animatedAlgebras.piZero k) A)) :
    Nonempty (Edge (nilpotentPoint A a)
      (nilpotentPoint B ((nilpotents k).map (baseHom (animatedAlgebras.piZero k) d) a))) := by
  let r := animatedAlgebras.piZero k
  have h := hom_elementsOverVertex r (nilpotents k) A a
  obtain ⟨z, e, hz, he⟩ := (formalLine k).property.exists_edge_lift (nilpotentPoint A a)
    (d.ofEq h.symm rfl)
  obtain ⟨b, rfl⟩ := exists_eq_elementsOverVertex r (nilpotents k) z hz
  obtain rfl := map_eq_of_elementsOver_edge r (nilpotents k) d e.edge he
    ((vertexOf_zero_one _).trans e.src_eq) ((vertexOf_edge_one _).trans e.tgt_eq)
  exact ⟨e⟩

/-- Along an edge powers of the elements that vanish keep vanishing. -/
theorem pow_eq_zero_of_edge {A B : (animatedAlgebras k) _⦋0⦌}
    {a : (nilpotents k).obj (baseObject (animatedAlgebras.piZero k) A)}
    {b : (nilpotents k).obj (baseObject (animatedAlgebras.piZero k) B)}
    (e : Edge (nilpotentPoint A a) (nilpotentPoint B b)) {N : ℕ} (h : a.down.1 ^ N = 0) :
    b.down.1 ^ N = 0 := by
  obtain ⟨g, rfl⟩ : ∃ g, (nilpotents k).map g a = b :=
    ⟨_, map_eq_of_elementsOver_edge (animatedAlgebras.piZero k) (nilpotents k)
      ((e.map (formalLine k).proj).ofEq (hom_elementsOverVertex _ _ _ _)
        (hom_elementsOverVertex _ _ _ _)) e.edge rfl
      ((vertexOf_zero_one _).trans e.src_eq) ((vertexOf_edge_one _).trans e.tgt_eq)⟩
  exact (map_pow g.hom _ _).symm.trans ((congrArg g.hom h).trans (map_zero g.hom))

/-- An animated algebra has an edge to the discrete one of its components. -/
theorem exists_edge_components (A : (animatedAlgebras k) _⦋0⦌) :
    Nonempty (Edge A ((animatedAlgebras.ofAlgebraFunctor k).app _
      ((animatedAlgebras.piZero k).app _ A))) := by
  obtain ⟨_, _, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  exact ⟨(adj.isUnitTransformation.2.2 A).choose⟩

/-- The components of a point over the discrete animated algebra of an algebra. -/
theorem nonempty_ringEquiv_nilpotentPoint (R : CommAlgCat.{u} k)
    (a : (nilpotents k).obj (baseObject (animatedAlgebras.piZero k)
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (algebraNerveVertex R)))) :
    Nonempty (pointRing (animatedAlgebras.piZero k) (formalLine k).proj
      (nilpotentPoint _ a) ≃+* R) := by
  have h : pointRing (animatedAlgebras.piZero k) (formalLine k).proj (nilpotentPoint _ a) =
      piZeroObj ((animatedAlgebras.ofAlgebraFunctor k).app _ (algebraNerveVertex R)) :=
    congrArg (fun A ↦ piZeroObj A) (hom_elementsOverVertex _ _ _ a)
  exact ⟨(CommAlgCat.algEquivOfIso (eqToIso h ≪≫ piZeroOfAlgebraIso R)).toRingEquiv⟩

/-- A nilpotent element moves along an isomorphism. -/
theorem exists_element {R S : CommAlgCat.{u} k} (i : R ≅ S) {x : S} (hx : IsNilpotent x) :
    ∃ a : (nilpotents k).obj R, ∀ N, a.down.1 ^ N = 0 → x ^ N = 0 := by
  let E := CommAlgCat.algEquivOfIso i
  exact ⟨⟨⟨E.symm x, hx.map E.symm⟩⟩, fun N h ↦
    E.symm.injective ((map_pow E.symm x N).trans (h.trans (map_zero E.symm).symm))⟩

/-- A nontrivial algebra has a map to a field. -/
theorem exists_hom_field (R : CommAlgCat.{u} k) [Nontrivial R] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), Nonempty (R ⟶ CommAlgCat.of k K) := by
  obtain ⟨q⟩ := PrimeSpectrum.nonempty_iff_nontrivial.2 ‹Nontrivial R›
  exact ⟨q.asIdeal.ResidueField, inferInstance, inferInstance,
    ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom k R _)⟩⟩

/-- A ring has one prime ideal if the kernel of a map onto a field is nilpotent. -/
theorem subsingleton_primeSpectrum {T K : Type*} [CommRing T] [Field K] {f : T →+* K}
    (hf : Function.Surjective f) (h : ∀ x, f x = 0 → IsNilpotent x) :
    Subsingleton (PrimeSpectrum T) := by
  have hq : ∀ q : PrimeSpectrum T, RingHom.ker f = q.asIdeal := fun q ↦
    (RingHom.ker_isMaximal_of_surjective f hf).eq_of_le q.2.ne_top fun x hx ↦ by
      obtain ⟨n, hn⟩ := h x hx
      exact q.2.mem_of_pow_mem n (hn ▸ zero_mem _)
  exact ⟨fun q q' ↦ PrimeSpectrum.ext ((hq q).symm.trans (hq q'))⟩

/-- Over an algebra whose components form a field there is one point. -/
theorem subsingleton_nilpotents {R : CommAlgCat.{u} k} {K : Type*} [Field K] (E : R ≃+* K) :
    Subsingleton ((nilpotents k).obj R) := by
  have h : ∀ a : (nilpotents k).obj R, a.down.1 = 0 := fun a ↦
    E.injective (((a.down.2.map E).eq_zero).trans (map_zero E).symm)
  exact ⟨fun a b ↦ nilpotents_ext ((h a).trans (h b).symm)⟩

/-- Over a field an open of the formal line with a point over a nonzero algebra contains all points
over discrete animated algebras with one prime ideal. -/
theorem nilpotentPoint_mem {k : Type u} [Field k] {P : Set ((formalLine k).points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) (formalLine k).proj P)
    {y : (formalLine k).points _⦋0⦌} (hy : y ∈ P)
    [Nontrivial (pointRing (animatedAlgebras.piZero k) (formalLine k).proj y)]
    (T : CommAlgCat.{u} k) [Subsingleton (PrimeSpectrum T)] (f : T ⟶ CommAlgCat.of k k)
    (a : (nilpotents k).obj (baseObject (animatedAlgebras.piZero k)
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (algebraNerveVertex T)))) :
    nilpotentPoint _ a ∈ P := by
  let r := animatedAlgebras.piZero k
  let D := animatedAlgebras.ofAlgebraFunctor k
  obtain ⟨K, _, _, ⟨φ⟩⟩ := exists_hom_field (pointRing r (formalLine k).proj y)
  -- the open contains the point over `K`
  obtain ⟨b, hb⟩ := exists_eq_elementsOverVertex r (nilpotents k) y rfl
  obtain ⟨d⟩ := exists_edge_components ((formalLine k).proj.app _ y)
  obtain ⟨e₁⟩ := exists_edge_nilpotentPoint d b
  obtain ⟨e₂⟩ := exists_edge_nilpotentPoint
    (((nerve.edgeMk φ).ofEq (nerveEquiv.symm_apply_apply _) rfl).map D) _
  have hK := hP.mem_of_edge e₂ (hP.mem_of_edge e₁ ((congrArg (· ∈ P) hb).mp hy))
  have hsub := subsingleton_nilpotents
    (CommAlgCat.algEquivOfIso (piZeroOfAlgebraIso (CommAlgCat.of k K))).toRingEquiv
  -- to which the given one maps
  let d' := (nerve.edgeMk (f ≫ CommAlgCat.ofHom (Algebra.ofId k K))).map D
  obtain ⟨e⟩ := exists_edge_nilpotentPoint d' a
  obtain ⟨W, hW⟩ := hP (nilpotentPoint _ a)
  have h := (hW _ e).1
    ((congrArg (fun c ↦ nilpotentPoint _ c ∈ P) (@Subsingleton.elim _ hsub _ _)).mp hK)
  have : Nontrivial (pointRing r (formalLine k).proj
      (nilpotentPoint _ ((nilpotents k).map (baseHom r d') a))) :=
    (nonempty_ringEquiv_nilpotentPoint (CommAlgCat.of k K) _).some.toEquiv.nontrivial
  obtain ⟨q⟩ := PrimeSpectrum.nonempty_iff_nontrivial.2 this
  have hone : Subsingleton (PrimeSpectrum (pointRing r (formalLine k).proj (nilpotentPoint _ a))) :=
    (PrimeSpectrum.comapEquiv (nonempty_ringEquiv_nilpotentPoint T a).some).toEquiv.subsingleton
  exact (hW _ (Edge.id _)).2 fun q' _ ↦ @Subsingleton.elim _ hone _ q' ▸ h ⟨q, rfl⟩

/-- **The affine opens of the formal line over a field are empty**: the algebras of their points
have trivial components. -/
theorem subsingleton_pointRing_formalLine {k : Type u} [Field k]
    {P : Set ((formalLine k).points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) (formalLine k).proj P)
    (hA : IsAffineSubprestack P) {y : (formalLine k).points _⦋0⦌} (hy : y ∈ P) :
    Subsingleton (pointRing (animatedAlgebras.piZero k) (formalLine k).proj y) := by
  by_contra hR
  have := not_subsingleton_iff_nontrivial.1 hR
  obtain ⟨⟨v, hv⟩, hinit⟩ := hA
  obtain ⟨A, hA⟩ : ∃ A, (formalLine k).proj.app _ v = A := ⟨_, rfl⟩
  obtain ⟨c, rfl⟩ := exists_eq_elementsOverVertex _ (nilpotents k) v hA
  obtain ⟨N, hN⟩ := c.down.2
  -- the truncated polynomials, with their variable
  let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ (N + 1)}
  have hI : Ideal.Quotient.mk I Polynomial.X ^ (N + 1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let T : CommAlgCat.{u} k := CommAlgCat.of k (Polynomial k ⧸ I)
  let f : (Polynomial k ⧸ I) →ₐ[k] k := Ideal.Quotient.liftₐ I (Polynomial.aeval 0) fun q hq ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hq
    simp
  have : Subsingleton (PrimeSpectrum T) := by
    refine subsingleton_primeSpectrum (f := f.toRingHom)
      (fun z ↦ ⟨algebraMap k _ z, f.commutes z⟩) fun z hz ↦ ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.2 ((Polynomial.coeff_zero_eq_aeval_zero q).trans hz)
    refine ⟨N + 1, ?_⟩
    rw [map_mul, mul_pow, hI, zero_mul]
  obtain ⟨a, ha⟩ := exists_element (piZeroOfAlgebraIso T) ⟨N + 1, hI⟩
  -- the initial point maps to it, so its powers vanish too early
  obtain ⟨e⟩ := hinit.nonempty_edge ⟨_, (vertex_mem_fullSubcomplex_iff _).2
    (nilpotentPoint_mem hP hy T (CommAlgCat.ofHom f) a)⟩
  have h := ha N (pow_eq_zero_of_edge (e.map (InfinityCat.fullSubcomplex _ P).ι) hN)
  rw [← map_pow] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X] at h
  omega

/-- The formal line over a field has a point with values in that field. -/
theorem exists_isField_pointRing_formalLine (k : Type u) [Field k] :
    ∃ x : (formalLine k).points _⦋0⦌,
      IsField (pointRing (animatedAlgebras.piZero k) (formalLine k).proj x) :=
  ⟨_, (nonempty_ringEquiv_nilpotentPoint (CommAlgCat.of k k) ⟨⟨0, .zero⟩⟩).some.toMulEquiv.isField
    (Field.toIsField k)⟩

/-- **No affine opens cover the formal line over a field.** -/
theorem not_hasFiniteAffineOpenCover_formalLine {k : Type u} [Field k] :
    ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (formalLine k).proj := by
  rintro ⟨n, P, hP, hcov⟩
  obtain ⟨x, hx⟩ := exists_isField_pointRing_formalLine k
  obtain ⟨i, hi⟩ := hcov x hx
  have := hx.nontrivial
  exact not_subsingleton _ (subsingleton_pointRing_formalLine (hP i).1 (hP i).2 hi)

end FurtherNotions

end
