import Canon.ClassicalLanglands.GraphNeighbourhood
import Canon.Lemmas.LanglandsSpectral.SL.DiagonalGenerator
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Members of a tuple of points of a curve are cut out by single functions

For a tuple of points of a separated smooth curve over a field, with values in an algebra `A`,
and a prime of `A`, after inverting an element outside the prime the following holds: for every
reduced algebra `B` under it and every point of the curve over `B` in the union of the graphs,
the locus where this point equals a given member is the zero set of one function on `B`, and
these functions have product zero.

## Main results

* `LanglandsSpectral.isClosed_setOf_fromSpecResidueField_eq`: the locus of equality is closed.
* `LanglandsSpectral.exists_algHom_of_range_subset`: points landing in an affine chart.
* `LanglandsSpectral.exists_cutting_function`: the function for one member.
* `LanglandsSpectral.exists_notMem_forall_isUnit`: a pair of points near a prime in a chart.
* `LanglandsSpectral.exists_localisation_cutting_functions`: the functions after localisation.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Algebra
open scoped TensorProduct

noncomputable section

namespace LanglandsSpectral

section Locus

variable {T T' X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] {y z : T ⟶ X}

include f in
/-- Two points of a separated scheme with values in a scheme agree after a field-valued point if
and only if they agree at its image. -/
theorem comp_eq_iff_fromSpecResidueField_eq (h : y ≫ f = z ≫ f) (K : Type u) [Field K]
    (g : Spec (.of K) ⟶ T) :
    g ≫ y = g ≫ z ↔ T.fromSpecResidueField (g (IsLocalRing.closedPoint K)) ≫ y =
      T.fromSpecResidueField (g (IsLocalRing.closedPoint K)) ≫ z := by
  have hg := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K T g
  refine ⟨fun he => ?_, fun he => by rw [← hg, Category.assoc, Category.assoc, he]⟩
  let a := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo g))
  have : IsDominant a := ⟨Function.Surjective.denseRange fun x =>
    ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  refine ext_of_isDominant_of_isSeparated f (by simp only [Category.assoc, h]) a ?_
  simpa only [a, ← Category.assoc, hg] using he

include f in
/-- Agreement at a point is read off after a map of schemes at any of its preimages. -/
theorem fromSpecResidueField_comp_eq_iff (h : y ≫ f = z ≫ f) (φ : T' ⟶ T) (t : T') :
    T'.fromSpecResidueField t ≫ φ ≫ y = T'.fromSpecResidueField t ≫ φ ≫ z ↔
      T.fromSpecResidueField (φ t) ≫ y = T.fromSpecResidueField (φ t) ≫ z := by
  have := comp_eq_iff_fromSpecResidueField_eq f h (T'.residueField t)
    (T'.fromSpecResidueField t ≫ φ)
  rw [show (T'.fromSpecResidueField t ≫ φ) (IsLocalRing.closedPoint _) = φ t from
    congrArg φ (Scheme.fromSpecResidueField_apply t _)] at this
  simpa only [Category.assoc] using this

include f in
/-- The points at which two points of a separated scheme agree form a closed set. -/
theorem isClosed_setOf_fromSpecResidueField_eq (h : y ≫ f = z ≫ f) :
    IsClosed {t : T | T.fromSpecResidueField t ≫ y = T.fromSpecResidueField t ≫ z} := by
  let y' : Over.mk (y ≫ f) ⟶ Over.mk f := Over.homMk y
  let z' : Over.mk (y ≫ f) ⟶ Over.mk f := Over.homMk z h.symm
  have : IsSeparated (Over.mk f).hom := ‹_›
  suffices e : {t : T | T.fromSpecResidueField t ≫ y = T.fromSpecResidueField t ≫ z} =
      Set.range (equalizer.ι y' z').left from
    e ▸ (equalizer.ι y' z').left.isClosedEmbedding.isClosed_range
  refine Set.ext fun t => ?_
  constructor
  · intro ht
    let a : Over.mk (T.fromSpecResidueField t ≫ y ≫ f) ⟶ Over.mk (y ≫ f) :=
      Over.homMk (T.fromSpecResidueField t)
    have e : a ≫ y' = a ≫ z' := Over.OverMorphism.ext ht
    refine ⟨(equalizer.lift a e).left (IsLocalRing.closedPoint _), ?_⟩
    exact (congr($(congrArg CommaMorphism.left (equalizer.lift_ι a e))
      (IsLocalRing.closedPoint (T.residueField t)))).trans (Scheme.fromSpecResidueField_apply t _)
  · rintro ⟨w, rfl⟩
    refine (fromSpecResidueField_comp_eq_iff f h _ w).1 (congrArg _ ?_)
    exact congr($(equalizer.condition y' z').left)

/-- Points that agree at a point have the same image there. -/
theorem apply_eq_of_fromSpecResidueField_eq {t : T}
    (ht : T.fromSpecResidueField t ≫ y = T.fromSpecResidueField t ≫ z) : y t = z t := by
  have := congr($ht (IsLocalRing.closedPoint _))
  exact ((congrArg y (Scheme.fromSpecResidueField_apply t _)).symm.trans this).trans
    (congrArg z (Scheme.fromSpecResidueField_apply t _))

end Locus

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

omit [Field k] in
/-- The two ways to compare points with values in an algebra, at a prime. -/
theorem comp_algebraMap_residueField_eq_iff {B : Type u} [CommRing B]
    {y z : Spec (.of B) ⟶ X} (t : PrimeSpectrum B) :
    Spec.map (CommRingCat.ofHom (algebraMap B t.asIdeal.ResidueField)) ≫ y =
        Spec.map (CommRingCat.ofHom (algebraMap B t.asIdeal.ResidueField)) ≫ z ↔
      (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ y =
        (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ z := by
  simp only [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of B) t,
    Category.assoc, cancel_epi]

/-- An algebra map out of the target of two maps goes through the map of the pairs. -/
theorem map_productMap {K : Type*} [CommRing K] {R S S' : Type*} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (h : S →ₐ[K] S') (u v : R →ₐ[K] S)
    (r : R ⊗[K] R) :
    h (TensorProduct.productMap u v r) = TensorProduct.productMap (h.comp u) (h.comp v) r :=
  DFunLike.congr_fun (show h.comp (TensorProduct.productMap u v) =
      TensorProduct.productMap (h.comp u) (h.comp v) from
    Algebra.TensorProduct.ext' fun r s => by simp) r

/-- The map of the pairs of two equal maps is the map after multiplication. -/
theorem productMap_self {K : Type*} [CommRing K] {R S : Type*} [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (u : R →ₐ[K] S) (r : R ⊗[K] R) :
    TensorProduct.productMap u u r = u (TensorProduct.lmul' K r) :=
  DFunLike.congr_fun (show TensorProduct.productMap u u = u.comp (TensorProduct.lmul' K) from
    Algebra.TensorProduct.ext' fun r s => by simp) r

/-- A point with values in an algebra that lands in an open affine is given by a map of
algebras. -/
theorem exists_algHom_of_range_subset {R B : Type u} [CommRing R] [Algebra k R] [CommRing B]
    [Algebra k B] (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) (g : Spec (.of B) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (h : Set.range g ⊆ Set.range j) :
    ∃ a : R →ₐ[k] B, Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j = g := by
  obtain ⟨a₀, ha₀⟩ := Spec.map_surjective (IsOpenImmersion.lift j g h)
  have e : Spec.map a₀ ≫ j = g := by rw [ha₀, IsOpenImmersion.lift_fac]
  refine ⟨{ a₀.hom with commutes' := fun c => congr($(Spec.map_injective (?_ :
    Spec.map (CommRingCat.ofHom (algebraMap k R) ≫ a₀) =
      Spec.map (CommRingCat.ofHom (algebraMap k B)))) c) }, e⟩
  rw [Spec.map_comp, ← hj, reassoc_of% e, hg]

section CuttingFunction

variable [IsSeparated f] {R B : Type u} [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
  {ι : Type*} [Finite ι]

/-- **One function cuts out one member of a tuple.**  Let the members in `C` land in an open
affine `Spec R` with an equation `δ` of the diagonal valid where `w` is invertible, be nowhere
equal to the others, and let `w` be invertible on the pairs of a member of `C` and `i`.  Then for
a point in the graphs of the tuple the locus of equality with `i` is the zero set of a function. -/
theorem exists_cutting_function (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) {δ w : R ⊗[k] R}
    (hδ : TensorProduct.lmul' k δ = 0)
    (hw : ∀ r : R, δ ∣ w * ((1 : R) ⊗ₜ[k] r - r ⊗ₜ[k] (1 : R)))
    (x : ι → (Spec (.of B) ⟶ X))
    (hx : ∀ l, x l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (y : Spec (.of B) ⟶ X) (hy : y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k B)))
    (hmem : ClassicalLanglands.LiesInGraphs x (𝟙 _) y) (C : Set ι) (i : ι) (hi : i ∈ C)
    (a : ι → (R →ₐ[k] B))
    (ha : ∀ l ∈ C, Spec.map (CommRingCat.ofHom (a l).toRingHom) ≫ j = x l)
    (hu : ∀ l ∈ C, IsUnit (TensorProduct.productMap (a l) (a i) w))
    (hne : ∀ l ∈ C, ∀ m ∉ C, ∀ t : PrimeSpectrum B,
      (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ x l ≠
        (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ x m) :
    ∃ c : B, ∀ t : PrimeSpectrum B,
      (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ y =
          (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ x i ↔ c ∈ t.asIdeal := by
  let Z (l : ι) : Set (PrimeSpectrum B) :=
    {t | (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ y =
      (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ x l}
  have hyl (l : ι) : y ≫ f = x l ≫ f := hy.trans (hx l).symm
  have hZ (l : ι) : IsClosed (Z l) := isClosed_setOf_fromSpecResidueField_eq f (hyl l)
  have hcl (D : Set ι) : IsClosed (⋃ l ∈ D, Z l) :=
    (Set.toFinite D).isClosed_biUnion fun l _ => hZ l
  have hcompl : (⋃ l ∈ C, Z l)ᶜ = ⋃ l ∈ Cᶜ, Z l := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · intro ht
      obtain ⟨l, hl⟩ := hmem t
      rw [Category.id_comp] at hl
      exact ⟨l, fun hlC => ht l hlC hl, hl⟩
    · rintro ⟨m, hm, hmt⟩ l hl hlt
      exact hne l hl m hm t (hlt.symm.trans hmt)
  obtain ⟨e, he, heU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (R := B) (s := ⋃ l ∈ C, Z l) ⟨hcl C, isClosed_compl_iff.1 (hcompl ▸ hcl Cᶜ)⟩
  have hmemU (t : PrimeSpectrum B) : (∃ l ∈ C, t ∈ Z l) ↔ e ∉ t.asIdeal := by
    have := Set.ext_iff.1 heU t
    simpa [PrimeSpectrum.mem_zeroLocus] using this
  -- the part of the spectrum where the point equals a member of `C`
  let I : Ideal B := Ideal.span {1 - e}
  have hI (t : PrimeSpectrum B) : e ∉ t.asIdeal ↔ I ≤ t.asIdeal := by
    rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨fun h => ?_, fun h h' => t.isPrime.ne_top
      ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem h h'))⟩
    exact (t.isPrime.mem_or_mem (show e * (1 - e) ∈ t.asIdeal by
      rw [he.mul_one_sub_self]; exact zero_mem _)).resolve_left h
  let q : B →ₐ[k] B ⧸ I := Ideal.Quotient.mkₐ k I
  have hrange : Set.range (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ y) ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨l, hl, hlt⟩ := (hmemU (Spec.map (CommRingCat.ofHom q.toRingHom) t)).2
      ((hI _).2 fun b hb => by
        change q b ∈ t.asIdeal
        rw [show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hb]
        exact zero_mem _)
    have e₁ := apply_eq_of_fromSpecResidueField_eq hlt
    rw [← ha l hl] at e₁
    exact ⟨_, e₁.symm⟩
  obtain ⟨b, hb⟩ := exists_algHom_of_range_subset f j hj
    (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ y) (by
      rw [Category.assoc, hy, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) q.comp_algebraMap) hrange
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective
    (TensorProduct.productMap b (q.comp (a i)) δ)
  refine ⟨e * d + (1 - e), fun t => ?_⟩
  by_cases het : e ∈ t.asIdeal
  · refine iff_of_false (fun h => (hmemU t).1 ⟨i, hi, h⟩ het) fun h => t.isPrime.ne_top
      ((Ideal.eq_top_iff_one _).2 ?_)
    have := sub_mem (add_mem h het) (Ideal.mul_mem_right d _ het)
    rwa [show e * d + (1 - e) + e - e * d = 1 by ring] at this
  let K := t.asIdeal.ResidueField
  let g : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hgI : ∀ c ∈ I, g c = 0 := fun c hc =>
    Ideal.algebraMap_residueField_eq_zero.2 ((hI t).1 het hc)
  let g' : B ⧸ I →ₐ[k] K := Ideal.Quotient.liftₐ I g hgI
  have hg' : g'.comp q = g := AlgHom.ext fun c => rfl
  -- agreement with a member of `C` at `t`, on rings
  have key (l : ι) (hl : l ∈ C) : t ∈ Z l ↔ g'.comp b = g.comp (a l) := by
    change _ = _ ↔ _
    rw [← comp_algebraMap_residueField_eq_iff t]
    have e₁ : Spec.map (CommRingCat.ofHom (algebraMap B K)) ≫ y =
        Spec.map (CommRingCat.ofHom (g'.comp b).toRingHom) ≫ j := by
      have hq : CommRingCat.ofHom (algebraMap B K) =
          CommRingCat.ofHom q.toRingHom ≫ CommRingCat.ofHom g'.toRingHom := by
        rw [← CommRingCat.ofHom_comp]
        exact congrArg CommRingCat.ofHom (congrArg AlgHom.toRingHom hg').symm
      rw [hq, Spec.map_comp, Category.assoc, ← hb, ← Spec.map_comp_assoc]
      rfl
    have e₂ : Spec.map (CommRingCat.ofHom (algebraMap B K)) ≫ x l =
        Spec.map (CommRingCat.ofHom (g.comp (a l)).toRingHom) ≫ j := by
      rw [← ha l hl, ← Spec.map_comp_assoc]
      rfl
    rw [e₁, e₂, cancel_mono, Spec.map_inj]
    exact ⟨fun h => AlgHom.ext fun c => congr($h c), fun h => by rw [h]⟩
  have hc : e * d + (1 - e) ∈ t.asIdeal ↔
      TensorProduct.productMap (g'.comp b) (g.comp (a i)) δ = 0 := by
    rw [← Ideal.algebraMap_residueField_eq_zero]
    change g (e * d + (1 - e)) = 0 ↔ _
    have h1 : g (1 - e) = 0 := hgI _ (Ideal.mem_span_singleton_self _)
    have h2 : g e = 1 := by rw [map_sub, map_one, sub_eq_zero] at h1; exact h1.symm
    rw [map_add, map_mul, h1, h2, one_mul, add_zero, ← hg', AlgHom.comp_apply]
    rw [show q d = TensorProduct.productMap b (q.comp (a i)) δ from hd, map_productMap,
      ← AlgHom.comp_assoc, hg']
  rw [show ((Spec (CommRingCat.of B)).fromSpecResidueField t ≫ y =
    (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ x i) ↔ _ from key i hi, hc]
  constructor
  · intro h
    rw [h, productMap_self, hδ, map_zero]
  · intro h
    obtain ⟨l, hl, hlt⟩ := (hmemU t).2 het
    have hbl := (key l hl).1 hlt
    refine AlgHom.ext fun r => ?_
    obtain ⟨s, hs⟩ := hw r
    have := congrArg (TensorProduct.productMap (g'.comp b) (g.comp (a i))) hs
    rw [map_mul, map_mul, h, zero_mul, map_sub, TensorProduct.productMap_apply_tmul,
      TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one] at this
    refine (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ?_)).symm
    rw [hbl, ← map_productMap]
    exact ((hu l hl).map g).ne_zero

end CuttingFunction

/-- Each point of a smooth curve has an affine neighbourhood with an equation of the diagonal
that is valid away from a function which is one on the diagonal. -/
theorem exists_chart_diagonal_generator [SmoothOfRelativeDimension 1 f] (z : X) :
    ∃ (R : CommAlgCat.{u} k) (j : Spec (.of R) ⟶ X) (δ w : R ⊗[k] R),
      IsOpenImmersion j ∧ z ∈ Set.range j ∧
        j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)) ∧
        TensorProduct.lmul' k δ = 0 ∧ TensorProduct.lmul' k w = 1 ∧
        ∀ r : R, δ ∣ w * ((1 : R) ⊗ₜ[k] r - r ⊗ₜ[k] (1 : R)) := by
  obtain ⟨U, hU, V, hV, hz, e, hsm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) z
  obtain rfl : U = ⊤ := top_unique fun p _ =>
    (Subsingleton.elim (α := PrimeSpectrum k) (f z) p) ▸ e hz
  let α : CommRingCat.of k ⟶ Γ(X, V) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V e
  let := α.hom.toAlgebra
  have : Nontrivial Γ(X, V) := have : Nonempty V := ⟨⟨z, hz⟩⟩; inferInstance
  have : IsStandardSmoothOfRelativeDimension 1 k Γ(X, V) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hsm
  obtain ⟨δ, w, h₁, h₂, h₃⟩ := exists_diagonal_generator k Γ(X, V)
  refine ⟨CommAlgCat.of k Γ(X, V), hV.fromSpec, δ, w, inferInstance,
    hV.range_fromSpec ▸ hz, ?_, h₁, h₂, h₃⟩
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV e,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

section Localisation

variable [IsSeparated f] {A : Type u} [CommRing A] [Algebra k A]

omit [IsSeparated f] in
/-- A point with values in an algebra stays one along a map of algebras. -/
theorem map_comp_over {B : Type u} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (g : Spec (.of A) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
  rw [Category.assoc, hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) φ.comp_algebraMap

omit [Algebra k A] in
/-- An open neighbourhood of a prime contains every point over an algebra in which a suitable
element outside the prime is invertible. -/
theorem exists_notMem_forall_mem {U : Set (Spec (CommRingCat.of A))} (hU : IsOpen U)
    {p : Spec (CommRingCat.of A)} (hp : p ∈ U) :
    ∃ s ∉ p.asIdeal, ∀ (B : Type u) [CommRing B] (φ : A →+* B), IsUnit (φ s) →
      ∀ t : Spec (CommRingCat.of B), Spec.map (CommRingCat.ofHom φ) t ∈ U := by
  obtain ⟨_, ⟨s, rfl⟩, hps, hs⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  exact ⟨s, hps, fun B _ φ hφ t =>
    hs fun h => t.isPrime.ne_top (t.asIdeal.eq_top_of_isUnit_mem h hφ)⟩

/-- Two points that differ at a prime differ at every point near it. -/
theorem exists_notMem_forall_ne (g g' : Spec (.of A) ⟶ X) (h : g ≫ f = g' ≫ f)
    (p : Spec (CommRingCat.of A)) (hp : (Spec (CommRingCat.of A)).fromSpecResidueField p ≫ g ≠
      (Spec (CommRingCat.of A)).fromSpecResidueField p ≫ g') :
    ∃ s ∉ p.asIdeal, ∀ (B : Type u) [CommRing B] [Algebra k B] (φ : A →ₐ[k] B), IsUnit (φ s) →
      ∀ t : Spec (CommRingCat.of B),
        (Spec (CommRingCat.of B)).fromSpecResidueField t ≫
            Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g ≠
          (Spec (CommRingCat.of B)).fromSpecResidueField t ≫
            Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g' := by
  obtain ⟨s, hps, hs⟩ := exists_notMem_forall_mem (p := p)
    (isClosed_setOf_fromSpecResidueField_eq f h).isOpen_compl hp
  exact ⟨s, hps, fun B _ _ φ hφ t ht =>
    hs B φ.toRingHom hφ t ((fromSpecResidueField_comp_eq_iff f h _ t).1 ht)⟩

omit [IsSeparated f] in
/-- Maps of algebras to a chart for a point are carried to such maps along maps of algebras. -/
theorem comp_chart_eq {A₀ B R : Type u} [CommRing A₀] [Algebra k A₀] [CommRing B] [Algebra k B]
    [CommRing R] [Algebra k R] (j : Spec (.of R) ⟶ X) [IsOpenImmersion j] (ι₀ : A →ₐ[k] A₀)
    (φ₀ : A₀ →ₐ[k] B) (φ : A →ₐ[k] B) (hφ₀ : φ₀.comp ι₀ = φ) (a : R →ₐ[k] B) (c : R →ₐ[k] A₀)
    (g : Spec (.of A) ⟶ X)
    (hc : Spec.map (CommRingCat.ofHom c.toRingHom) ≫ j =
      Spec.map (CommRingCat.ofHom ι₀.toRingHom) ≫ g)
    (ha : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g) : φ₀.comp c = a := by
  have e : Spec.map (CommRingCat.ofHom (φ₀.comp c).toRingHom) ≫ j =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j := by
    rw [ha, ← hφ₀,
      show CommRingCat.ofHom (φ₀.comp c).toRingHom =
        CommRingCat.ofHom c.toRingHom ≫ CommRingCat.ofHom φ₀.toRingHom from rfl,
      show CommRingCat.ofHom (φ₀.comp ι₀).toRingHom =
        CommRingCat.ofHom ι₀.toRingHom ≫ CommRingCat.ofHom φ₀.toRingHom from rfl,
      Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hc]
  rw [cancel_mono, Spec.map_inj] at e
  exact AlgHom.ext fun r => congr($e r)

omit [IsSeparated f] in
/-- The numerator of the value of a function that is one on the diagonal, at a pair of points
that agree at a prime, lies outside the prime. -/
theorem numerator_notMem_of_agree {R : Type u} [CommRing R] [Algebra k R]
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j] {w : R ⊗[k] R}
    (hw : TensorProduct.lmul' k w = 1) {g g' : Spec (.of A) ⟶ X} {p : PrimeSpectrum A}
    (hp : (Spec (CommRingCat.of A)).fromSpecResidueField p ≫ g =
      (Spec (CommRingCat.of A)).fromSpecResidueField p ≫ g')
    {s₀ : A} (hs₀ : s₀ ∉ p.asIdeal) {b b' : R →ₐ[k] Localization.Away s₀}
    (hb : Spec.map (CommRingCat.ofHom b.toRingHom) ≫ j =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s₀))) ≫ g)
    (hb' : Spec.map (CommRingCat.ofHom b'.toRingHom) ≫ j =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away s₀))) ≫ g')
    {num : A} {d : Submonoid.powers s₀}
    (hnum : TensorProduct.productMap b b' w * algebraMap A (Localization.Away s₀) d =
      algebraMap A (Localization.Away s₀) num) : num ∉ p.asIdeal := fun hmem => by
  let ι₀ : A →ₐ[k] Localization.Away s₀ := IsScalarTower.toAlgHom k A _
  let e : A →ₐ[k] p.asIdeal.ResidueField := IsScalarTower.toAlgHom k A _
  have he (m : Submonoid.powers s₀) : IsUnit (e m) := by
    obtain ⟨_, n, rfl⟩ := m
    exact IsUnit.mk0 _ fun h => hs₀ (p.isPrime.mem_of_pow_mem n
      (Ideal.algebraMap_residueField_eq_zero.1 h))
  let e₀ : Localization.Away s₀ →ₐ[k] p.asIdeal.ResidueField := IsLocalization.liftAlgHom he
  have he₀ (c : A) : e₀ (algebraMap A (Localization.Away s₀) c) = e c :=
    IsLocalization.lift_eq he c
  have hbb : e₀.comp b = e₀.comp b' := by
    refine comp_chart_eq j ι₀ e₀ e (AlgHom.ext he₀) _ b g hb ?_
    rw [show CommRingCat.ofHom (e₀.comp b').toRingHom =
        CommRingCat.ofHom b'.toRingHom ≫ CommRingCat.ofHom e₀.toRingHom from rfl,
      Spec.map_comp, Category.assoc, hb', ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      show e₀.toRingHom.comp (algebraMap A (Localization.Away s₀)) = e.toRingHom from
        RingHom.ext he₀]
    exact ((comp_algebraMap_residueField_eq_iff p).2 hp).symm
  have := congrArg e₀ hnum
  rw [map_mul, map_productMap, hbb, productMap_self, hw, map_one, one_mul, he₀, he₀] at this
  exact (he d).ne_zero (this.trans (Ideal.algebraMap_residueField_eq_zero.2 hmem))

omit [IsSeparated f] in
/-- Two points that agree at a prime lie near it in a chart, where a function that is one on the
diagonal is invertible on their pair. -/
theorem exists_notMem_forall_isUnit {R : Type u} [CommRing R] [Algebra k R]
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) {w : R ⊗[k] R}
    (hw : TensorProduct.lmul' k w = 1) (g g' : Spec (.of A) ⟶ X)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hg' : g' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (p : Spec (CommRingCat.of A)) (hp : (Spec (CommRingCat.of A)).fromSpecResidueField p ≫ g =
      (Spec (CommRingCat.of A)).fromSpecResidueField p ≫ g')
    (hpj : g' p ∈ Set.range j) :
    ∃ s ∉ p.asIdeal, ∀ (B : Type u) [CommRing B] [Algebra k B] (φ : A →ₐ[k] B), IsUnit (φ s) →
      Set.range (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g) ⊆ Set.range j ∧
      ∀ a a' : R →ₐ[k] B,
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j =
          Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g →
        Spec.map (CommRingCat.ofHom a'.toRingHom) ≫ j =
          Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g' →
        IsUnit (TensorProduct.productMap a a' w) := by
  have hO := j.isOpenEmbedding.isOpen_range
  have hpg : g p ∈ Set.range j := by rwa [apply_eq_of_fromSpecResidueField_eq hp]
  obtain ⟨s₀, hps₀, hs₀⟩ := exists_notMem_forall_mem (p := p)
    (U := g ⁻¹' Set.range j ∩ g' ⁻¹' Set.range j)
    ((hO.preimage g.continuous).inter (hO.preimage g'.continuous)) ⟨hpg, hpj⟩
  have hrange {B : Type u} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (hφ : IsUnit (φ s₀)) :
      Set.range (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g) ⊆ Set.range j ∧
        Set.range (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g') ⊆ Set.range j :=
    ⟨Set.range_subset_iff.2 fun t => (hs₀ B φ.toRingHom hφ t).1,
      Set.range_subset_iff.2 fun t => (hs₀ B φ.toRingHom hφ t).2⟩
  -- the value of `w` at the pair over the algebra where `s₀` is inverted
  let A₀ := Localization.Away s₀
  let ι₀ : A →ₐ[k] A₀ := IsScalarTower.toAlgHom k A A₀
  obtain ⟨hr, hr'⟩ := hrange ι₀ (IsLocalization.Away.algebraMap_isUnit s₀)
  obtain ⟨b, hb⟩ := exists_algHom_of_range_subset f j hj _ (map_comp_over f ι₀ g hg) hr
  obtain ⟨b', hb'⟩ := exists_algHom_of_range_subset f j hj _ (map_comp_over f ι₀ g' hg') hr'
  obtain ⟨⟨num, d⟩, hnum⟩ := IsLocalization.surj (Submonoid.powers s₀)
    (TensorProduct.productMap b b' w)
  have hnump : num ∉ p.asIdeal := numerator_notMem_of_agree j hw hp hps₀ hb hb' hnum
  refine ⟨s₀ * num, fun h => (p.isPrime.mem_or_mem h).elim hps₀ hnump,
    fun B _ _ φ hφ => ?_⟩
  obtain ⟨hφ₁, hφ₂⟩ := IsUnit.mul_iff.1 (map_mul φ s₀ num ▸ hφ)
  refine ⟨(hrange φ hφ₁).1, fun a a' ha ha' => ?_⟩
  have hm (m : Submonoid.powers s₀) : IsUnit (φ m) := by
    obtain ⟨_, n, rfl⟩ := m
    exact map_pow φ s₀ n ▸ hφ₁.pow n
  let φ₀ : A₀ →ₐ[k] B := IsLocalization.liftAlgHom hm
  have hφ₀ : φ₀.comp ι₀ = φ := AlgHom.ext fun c => IsLocalization.lift_eq hm c
  have := congrArg φ₀ hnum
  rw [map_mul, map_productMap, comp_chart_eq j ι₀ φ₀ φ hφ₀ a b g hb ha,
    comp_chart_eq j ι₀ φ₀ φ hφ₀ a' b' g' hb' ha'] at this
  refine isUnit_of_mul_isUnit_left (y := φ₀ (algebraMap A A₀ d)) ?_
  rw [this]
  exact (DFunLike.congr_fun hφ₀ num).symm ▸ hφ₂

omit [IsSeparated f] in
/-- Functions that cut out the loci of agreement with members whose graphs contain the point have
product zero. -/
theorem prod_eq_zero_of_liesInGraphs {B : Type u} [CommRing B] [IsReduced B] {ι : Type*}
    [Fintype ι] {y : Spec (.of B) ⟶ X} {x : ι → (Spec (.of B) ⟶ X)}
    (hmem : ClassicalLanglands.LiesInGraphs x (𝟙 _) y) {c : ι → B}
    (hc : ∀ l (t : Spec (CommRingCat.of B)), (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ y =
      (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ x l → c l ∈ t.asIdeal) :
    ∏ l, c l = 0 :=
  IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 fun J hJ => by
    obtain ⟨l, hl⟩ := hmem (⟨J, hJ⟩ : PrimeSpectrum B)
    rw [Category.id_comp] at hl
    exact hJ.prod_mem_iff.2 ⟨l, Finset.mem_univ l, hc l ⟨J, hJ⟩ hl⟩)

/-- A function that cuts out the locus of agreement of two points at the primes does so on
points with values in reduced rings. -/
theorem map_comp_eq_iff_map_eq_zero {B : Type u} [CommRing B] {y z : Spec (.of B) ⟶ X}
    (h : y ≫ f = z ≫ f) {c : B}
    (hc : ∀ t : Spec (CommRingCat.of B), (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ y =
      (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ z ↔ c ∈ t.asIdeal)
    {B' : Type u} [CommRing B'] [IsReduced B'] (ψ : B →+* B') :
    Spec.map (CommRingCat.ofHom ψ) ≫ y = Spec.map (CommRingCat.ofHom ψ) ≫ z ↔ ψ c = 0 := by
  refine ⟨fun he => IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 fun J hJ => ?_), fun he => ?_⟩
  · exact (hc (Spec.map (CommRingCat.ofHom ψ) (⟨J, hJ⟩ : PrimeSpectrum B'))).1
      ((fromSpecResidueField_comp_eq_iff f h _ _).1 (congrArg _ he))
  · refine ext_of_fromSpecResidueField_eq _ _ f Set.univ dense_univ (fun t _ => ?_)
      (by simp only [Category.assoc, h])
    refine (fromSpecResidueField_comp_eq_iff f h _ t).2 ((hc _).2 ?_)
    change ψ c ∈ t.asIdeal
    rw [he]
    exact zero_mem _

/-- **Members of a tuple of points of a curve are cut out by functions after localisation.** -/
theorem exists_localisation_cutting_functions [SmoothOfRelativeDimension 1 f]
    {ι : Type*} [Fintype ι] (x : ι → (Spec (.of A) ⟶ X))
    (hx : ∀ l, x l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (p : Spec (CommRingCat.of A)) :
    ∃ s ∉ p.asIdeal, ∀ (B : Type u) [CommRing B] [IsReduced B] [Algebra k B] (φ : A →ₐ[k] B),
      IsUnit (φ s) → ∀ y : Spec (.of B) ⟶ X,
        y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k B)) →
        ClassicalLanglands.LiesInGraphs
          (fun l => Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x l) (𝟙 _) y →
        ∃ c : ι → B, ∏ l, c l = 0 ∧ ∀ (i : ι) (B' : Type u) [CommRing B'] [IsReduced B']
          (ψ : B →+* B'), Spec.map (CommRingCat.ofHom ψ) ≫ y =
              Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x i ↔
            ψ (c i) = 0 := by
  choose R j δ w hopen hzj hj hδ hw₁ hw using
    fun i => exists_chart_diagonal_generator f (x i p)
  let Eqp (i l : ι) : Prop :=
    (Spec (CommRingCat.of A)).fromSpecResidueField p ≫ x l =
      (Spec (CommRingCat.of A)).fromSpecResidueField p ≫ x i
  have hpair (i l : ι) : ∃ s ∉ p.asIdeal, ∀ (B : Type u) [CommRing B] [Algebra k B]
      (φ : A →ₐ[k] B), IsUnit (φ s) →
        (Eqp i l → Set.range (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x l) ⊆ Set.range (j i) ∧
          ∀ a a' : R i →ₐ[k] B,
            Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j i =
              Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x l →
            Spec.map (CommRingCat.ofHom a'.toRingHom) ≫ j i =
              Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x i →
            IsUnit (TensorProduct.productMap a a' (w i))) ∧
        (¬ Eqp i l → ∀ t : Spec (CommRingCat.of B),
          (Spec (CommRingCat.of B)).fromSpecResidueField t ≫
              Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x l ≠
            (Spec (CommRingCat.of B)).fromSpecResidueField t ≫
              Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x i) := by
    have := hopen i
    by_cases h : Eqp i l
    · obtain ⟨s, hs, hs'⟩ := exists_notMem_forall_isUnit f (j i) (hj i) (hw₁ i) (x l) (x i)
        (hx l) (hx i) p h (hzj i)
      exact ⟨s, hs, fun B _ _ φ hφ => ⟨fun _ => hs' B φ hφ, fun h' => absurd h h'⟩⟩
    · obtain ⟨s, hs, hs'⟩ := exists_notMem_forall_ne f (x l) (x i)
        ((hx l).trans (hx i).symm) p h
      exact ⟨s, hs, fun B _ _ φ hφ => ⟨fun h' => absurd h' h, fun _ => hs' B φ hφ⟩⟩
  choose s hs hs' using hpair
  refine ⟨∏ i, ∏ l, s i l, fun h => ?_, fun B _ _ _ φ hφ y hy hmem => ?_⟩
  · obtain ⟨i, -, h⟩ := p.isPrime.prod_mem_iff.1 h
    obtain ⟨l, -, h⟩ := p.isPrime.prod_mem_iff.1 h
    exact hs i l h
  have hφ' (i l : ι) : IsUnit (φ (s i l)) := by
    simp only [map_prod] at hφ
    exact IsUnit.prod_univ_iff.1 (IsUnit.prod_univ_iff.1 hφ i) l
  let x' (l : ι) : Spec (CommRingCat.of B) ⟶ X := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x l
  have hx' (l : ι) : x' l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k B)) :=
    map_comp_over f φ (x l) (hx l)
  have hcut (i : ι) : ∃ c : B, ∀ t : Spec (CommRingCat.of B),
      (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ y =
          (Spec (CommRingCat.of B)).fromSpecResidueField t ≫ x' i ↔ c ∈ t.asIdeal := by
    have := hopen i
    have hchart (l : ι) : ∃ a : R i →ₐ[k] B, Eqp i l →
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j i = x' l := by
      obtain ⟨a₀, h₀⟩ := exists_algHom_of_range_subset f (j i) (hj i) _ (hx' i)
        ((hs' i i B φ (hφ' i i)).1 rfl).1
      by_cases h : Eqp i l
      · obtain ⟨a, ha⟩ := exists_algHom_of_range_subset f (j i) (hj i) _ (hx' l)
          ((hs' i l B φ (hφ' i l)).1 h).1
        exact ⟨a, fun _ => ha⟩
      · exact ⟨a₀, fun h' => absurd h' h⟩
    choose a ha using hchart
    exact exists_cutting_function f (j i) (hj i) (hδ i) (hw i) x' hx' y hy hmem {l | Eqp i l} i
      rfl a ha (fun l hl => ((hs' i l B φ (hφ' i l)).1 hl).2 _ _ (ha l hl) (ha i rfl))
      fun l hl m hm t h => (hs' l m B φ (hφ' l m)).2 (fun e => hm (e.trans hl)) t h.symm
  choose c hc using hcut
  exact ⟨c, prod_eq_zero_of_liesInGraphs hmem fun l t => (hc l t).1, fun i B' _ _ ψ =>
    map_comp_eq_iff_map_eq_zero f (hy.trans (hx' i).symm) (hc i) ψ⟩

end Localisation

end LanglandsSpectral

end
