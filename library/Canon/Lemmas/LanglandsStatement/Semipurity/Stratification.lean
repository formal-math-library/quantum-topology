import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Sections
import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSupport
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenClosed
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.Sober

/-!
# Decomposition into coordinate subspaces

In a smooth quasi-compact scheme over a field of characteristic zero a locally closed subset is
built in finitely many open-closed steps from subsets `U \ ⋃ j, D(c.coord (e j))`, with `U` an
affine open from a given hereditary family containing neighbourhoods of its closed points, `c`
coordinates on `U` and the ideal of the chosen coordinates prime, so that a piece given by `m` of
`n` coordinates has dimension at least `n - m`. In particular vanishing of extensions out of
extensions by zero passes from these pieces to all locally closed subsets.

## Main results

* `Semipurity.exists_adapted_piece`: adapted coordinates keeping given ones at a generic point.
* `Semipurity.exists_piece`: adapted coordinates at a generic point of a locally closed subset.
* `Semipurity.induction_on_generic_points`: Noetherian induction on generic points.
* `Semipurity.induction_on_pieces`: the decomposition, as an induction principle.
* `Semipurity.subsingleton_ext_of_pieces`: vanishing passes from the pieces to the subset.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Topology DerivedGeometry
  ClassicalLanglands LanglandsStatement

noncomputable section

namespace Semipurity

/-- A nonempty locally closed subset of a sober Noetherian space has a point of which the subset
is, near that point, the closure. -/
theorem exists_generic_point {T : Type*} [TopologicalSpace T] [QuasiSober T] [NoetherianSpace T]
    {Z : Set T} (hZ : IsLocallyClosed Z) (hne : Z.Nonempty) :
    ∃ η ∈ Z, ∃ W : Set T, IsOpen W ∧ η ∈ W ∧ W ∩ Z = W ∩ closure {η} := by
  obtain ⟨z, hz⟩ := hne
  have : Nonempty (closure Z) := ⟨⟨z, subset_closure hz⟩⟩
  obtain ⟨C, hC, -⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    {(⟨z, subset_closure hz⟩ : closure Z)} isIrreducible_singleton
  obtain ⟨o, ho, hone, hoC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 ho
  let C' : Set T := Subtype.val '' C
  have hC'c : IsClosed C' :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents C hC)
  have hC'i : IsIrreducible C' := hC.1.image _ continuous_subtype_val.continuousOn
  have hgen := hC'i.isGenericPoint_genericPoint hC'c
  obtain ⟨⟨y, hy⟩, hyo⟩ := hone
  obtain ⟨z', hz'O, hz'Z⟩ := mem_closure_iff.1 hy O hO hyo
  have hz'C : z' ∈ C' := ⟨⟨z', subset_closure hz'Z⟩, hoC hz'O, rfl⟩
  refine ⟨hC'i.genericPoint, ?_, O ∩ coborder Z, hO.inter hZ.isOpen_coborder, ?_, ?_⟩
  · refine coborder_inter_closure.subset ⟨?_, ?_⟩
    · exact (hgen.specializes hz'C).mem_open hZ.isOpen_coborder (subset_coborder hz'Z)
    · obtain ⟨w, -, hw⟩ := hgen.mem
      exact hw ▸ w.2
  · exact (hgen.specializes hz'C).mem_open (hO.inter hZ.isOpen_coborder)
      ⟨hz'O, subset_coborder hz'Z⟩
  · rw [hgen.def]
    refine Set.Subset.antisymm (fun x hx => ⟨hx.1, ⟨x, subset_closure hx.2⟩, hoC hx.1.1, rfl⟩) ?_
    rintro x ⟨hxW, w, -, rfl⟩
    exact ⟨hxW, coborder_inter_closure.subset ⟨hxW.2, w.2⟩⟩

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {Q : X.left.Opens → Prop}

omit [CharZero k] [Smooth X.hom] in
/-- On an affine open the closure of a point is the zero locus of its prime. -/
theorem inter_closure_eq_zeroLocus {U : X.left.Opens} (hU : IsAffineOpen U) {η : X.left}
    (hη : η ∈ U) :
    (U : Set X.left) ∩ closure {η} =
      X.left.zeroLocus (U := U) ↑(hU.primeIdealOf ⟨η, hη⟩).asIdeal ∩ U := by
  have hpre : hU.fromSpec ⁻¹' {η} = {hU.primeIdealOf ⟨η, hη⟩} := by
    ext y
    exact ⟨fun hy => hU.fromSpec.isOpenEmbedding.injective
      (hy.trans (hU.fromSpec_primeIdealOf ⟨η, hη⟩).symm),
      fun hy => hy ▸ hU.fromSpec_primeIdealOf ⟨η, hη⟩⟩
  have hcl : closure (hU.fromSpec ⁻¹' {η}) =
      PrimeSpectrum.zeroLocus ((hU.primeIdealOf ⟨η, hη⟩).asIdeal : Set Γ(X.left, U)) := by
    rw [hpre]
    exact PrimeSpectrum.closure_singleton _
  rw [← hU.fromSpec_image_zeroLocus, ← hcl,
    ← hU.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      hU.fromSpec.continuous, Set.image_preimage_eq_inter_range, hU.range_fromSpec, Set.inter_comm]

/-- At a point of which a subset is near it the closure, coordinates can be changed, keeping given
ones that vanish at the point, so that some of them, with a prime ideal, cut out the subset on a
basic open around the point. -/
theorem exists_adapted_piece {U₁ : X.left.Opens} (hU₁ : IsAffineOpen U₁) {n : ℕ}
    (c₁ : CoordinateSystem k Γ(X.left, U₁) (Fin n)) {η : X.left} (hη₁ : η ∈ U₁) {Z : Set X.left}
    (hZ : (U₁ : Set X.left) ∩ Z = (U₁ : Set X.left) ∩ closure {η}) (S : Set (Fin n))
    (hS : ∀ i ∈ S, η ∉ X.left.basicOpen (c₁.coord i)) :
    ∃ g : Γ(X.left, U₁), η ∈ X.left.basicOpen g ∧
      ∃ (c : CoordinateSystem k Γ(X.left, X.left.basicOpen g) (Fin n)) (d : ℕ)
        (e : Fin d ↪ Fin n),
        (∀ i ∈ S, c.coord i = restrictSections X (X.left.basicOpen_le g) (c₁.coord i)) ∧
        S ⊆ Set.range e ∧
        (X.left.basicOpen g : Set X.left) ∩ Z =
          (X.left.basicOpen g : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))) ∧
        (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime ∧
        ((n - d : ℕ) : WithBot ℕ∞) ≤
          topologicalKrullDim ↥((X.left.basicOpen g : Set X.left) ∩ Z) := by
  classical
  have : Algebra.Smooth k Γ(X.left, U₁) := smooth_sections (k := k) hU₁
  let p := (hU₁.primeIdealOf ⟨η, hη₁⟩).asIdeal
  let ι : Fin S.toFinset.card ≃ S.toFinset := S.toFinset.equivFin.symm
  let f₀ := fun s => c₁.coord (ι s).1
  have hf₀ : ∀ s, f₀ s ∈ p := fun s => by_contra fun h => hS _ (Set.mem_toFinset.1 (ι s).2)
    ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU₁ ⟨η, hη₁⟩ _).2 h)
  have hli : LinearIndependent p.ResidueField fun s => c₁.gradient p (f₀ s) := by
    have h : ∀ i, c₁.gradient p (c₁.coord i) = Pi.basisFun p.ResidueField (Fin n) i := fun i =>
      funext fun j => by simp [CoordinateSystem.gradient, Pi.single_apply]
    simp only [f₀, h]
    exact (Pi.basisFun _ _).linearIndependent.comp _ (Subtype.val_injective.comp ι.injective)
  obtain ⟨g, r, d, h, hg, hn, -, hf, hc⟩ := c₁.exists_adapted_extending p p f₀ hf₀ hli
    fun f hf hspan => by
      rw [c₁.span_eq_maximalIdeal p f hf hspan, Localization.AtPrime.map_eq_maximalIdeal]
  choose j hj using hf
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin n ≃ Fin r ⊕ Fin d, ∀ s, σ (ι s).1 = .inr (j s) := by
    let e₀ : Fin n ≃ Fin r ⊕ Fin d := (finCongr hn.symm).trans finSumFinEquiv.symm
    have ha : Function.Injective fun s => (ι s).1 := Subtype.val_injective.comp ι.injective
    have hb : Function.Injective fun s => e₀.symm (.inr (j s)) := fun s t hst =>
      hli.injective (congrArg (c₁.gradient p)
        (by rw [← hj s, ← hj t, Sum.inr_injective (e₀.symm.injective hst)]))
    let E := (Equiv.ofInjective _ ha).symm.trans (Equiv.ofInjective _ hb)
    refine ⟨E.extendSubtype.trans e₀, fun s => ?_⟩
    rw [Equiv.trans_apply, Equiv.extendSubtype_apply_of_mem E _ ⟨s, rfl⟩]
    simp [E, Equiv.ofInjective_symm_apply ha]
  let U := X.left.basicOpen g
  have hU : IsAffineOpen U := hU₁.basicOpen g
  have hη : η ∈ U := (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU₁ ⟨η, hη₁⟩ g).2 hg
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization.Away g Γ(X.left, U) := hU₁.isLocalization_basicOpen g
  obtain ⟨c', hc'₀, hc'⟩ := hc Γ(X.left, U)
  let q := (hU.primeIdealOf ⟨η, hη⟩).asIdeal
  have hqp : q.comap (algebraMap Γ(X.left, U₁) Γ(X.left, U)) = p := by
    ext a
    rw [Ideal.mem_comap, iff_not_comm.1 (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨η, hη⟩ _),
      iff_not_comm.1
        (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU₁ ⟨η, hη₁⟩ a)]
    change η ∉ X.left.basicOpen ((X.left.presheaf.map (homOfLE (X.left.basicOpen_le g)).op).hom a)
      ↔ _
    rw [Scheme.basicOpen_res]
    exact not_congr ⟨fun h => h.2, fun h => ⟨hη, h⟩⟩
  have hsub : c'.subspaceIdeal = q := by
    rw [hc', ← hqp, IsLocalization.map_under (Submonoid.powers g)]
  let c := c'.reindex σ.symm
  let e : Fin d ↪ Fin n := Function.Embedding.inr.trans σ.symm.toEmbedding
  have hspan : Ideal.span (Set.range fun j => c.coord (e j)) = q := by
    rw [← hsub, CoordinateSystem.subspaceIdeal]
    simp [c, e]
  have heq : (U : Set X.left) ∩ Z =
      (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))) := by
    have hcl : (U : Set X.left) ∩ Z = (U : Set X.left) ∩ closure {η} := by
      rw [← Set.inter_eq_left.2 (show (U : Set X.left) ⊆ U₁ from X.left.basicOpen_le g),
        Set.inter_assoc, hZ, ← Set.inter_assoc]
    rw [hcl, inter_closure_eq_zeroLocus hU hη, show (hU.primeIdealOf ⟨η, hη⟩).asIdeal = _ from
      hspan.symm, Scheme.zeroLocus_span]
    ext y
    simp [Scheme.mem_zeroLocus_iff, and_comm]
  have hSe : ∀ i ∈ S, ∃ s, σ i = .inr (j s) ∧ c₁.coord i = f₀ s := fun i hi => by
    obtain ⟨s, hs⟩ : ∃ s, (ι s).1 = i :=
      ⟨ι.symm ⟨i, Set.mem_toFinset.2 hi⟩, by rw [Equiv.apply_symm_apply]⟩
    subst hs
    exact ⟨s, hσ s, rfl⟩
  refine ⟨g, hη, c, d, e, fun i hi => ?_, fun i hi => ?_, heq,
    hspan ▸ (hU.primeIdealOf ⟨η, hη⟩).isPrime, ?_⟩
  · obtain ⟨s, hs, hs'⟩ := hSe i hi
    simp [c, hs, hs', hc'₀, hj]
    rfl
  · obtain ⟨s, hs, -⟩ := hSe i hi
    exact ⟨j s, by simp [e, ← hs]⟩
  have : c'.subspaceIdeal.IsPrime := hsub ▸ (hU.primeIdealOf ⟨η, hη⟩).isPrime
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  rw [show n - d = r by omega, ← c'.quotient.ringKrullDim_eq,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  let φ := Ideal.Quotient.mk c'.subspaceIdeal
  have hrange : ∀ y, hU.fromSpec (PrimeSpectrum.comap φ y) ∈ (U : Set X.left) ∩ Z := fun y => by
    rw [heq]
    have hyU : hU.fromSpec (PrimeSpectrum.comap φ y) ∈ U :=
      hU.range_fromSpec.subset (Set.mem_range_self _)
    refine ⟨hyU, fun hy => ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    have h : PrimeSpectrum.comap φ y ∈ hU.fromSpec ⁻¹ᵁ X.left.basicOpen (c.coord (e j)) := hj
    rw [hU.fromSpec_preimage_basicOpen] at h
    apply h
    change φ (c.coord (e j)) ∈ y.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2
      (by rw [hsub, ← hspan]; exact Ideal.subset_span ⟨j, rfl⟩)]
    exact zero_mem _
  exact ((hU.fromSpec.isOpenEmbedding.isEmbedding.comp
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ φ
      Ideal.Quotient.mk_surjective).isEmbedding).codRestrict _
        hrange).isInducing.topologicalKrullDim_le

/-- Adapted coordinates at a point of a locally closed subset whose closure is the subset near it:
in the given family there is an affine open around it meeting the subset in the zero locus of some
of the coordinates, which generate a prime ideal. -/
theorem exists_piece [NoetherianSpace X.left]
    {Z : Set X.left}
    (hQ : ∀ x ∈ Z, IsClosed ({x} : Set X.left) → ∀ W : X.left.Opens, x ∈ W →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧ Q U)
    (hQ' : ∀ U : X.left.Opens, IsAffineOpen U → Q U → ∀ g : Γ(X.left, U), Q (X.left.basicOpen g))
    {η : X.left} {W : Set X.left} (hW : IsOpen W) (hηW : η ∈ W)
    (hWZ : W ∩ Z = W ∩ closure {η}) :
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (m : ℕ) (e : Fin m ↪ Fin n),
      Q U ∧ η ∈ U ∧
        (U : Set X.left) ∩ Z = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))) ∧
        (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime ∧
        ((n - m : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim ↥((U : Set X.left) ∩ Z) := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, ⟨hxW, hxη⟩, hx⟩ := nonempty_inter_closedPoints
    (Z := W ∩ closure {η}) ⟨η, hηW, subset_closure rfl⟩
    (hW.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  obtain ⟨U₀, hU₀, hxU₀, hU₀W, hQ₀⟩ := hQ x (hWZ.ge ⟨hxW, hxη⟩).2 hx ⟨W, hW⟩ hxW
  have hη₀ : η ∈ U₀ := (specializes_iff_mem_closure.2 hxη).mem_open U₀.isOpen hxU₀
  have : Algebra.Smooth k Γ(X.left, U₀) := smooth_sections (k := k) hU₀
  obtain ⟨f, hf, hcf⟩ := exists_coordinateSystem_away (k := k) (A := Γ(X.left, U₀))
    (hU₀.primeIdealOf ⟨η, hη₀⟩).asIdeal
  let U₁ := X.left.basicOpen f
  have hU₁ : IsAffineOpen U₁ := hU₀.basicOpen f
  have hη₁ : η ∈ U₁ := (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU₀ ⟨η, hη₀⟩ f).2 hf
  obtain ⟨n₁, ⟨c₁⟩⟩ : ∃ n : ℕ, Nonempty (CoordinateSystem k Γ(X.left, U₁) (Fin n)) := by
    let := restrictionAlgebra X (X.left.basicOpen_le f)
    have := isScalarTower_restriction X (X.left.basicOpen_le f)
    have : IsLocalization.Away f Γ(X.left, U₁) := hU₀.isLocalization_basicOpen f
    exact hcf _
  have hU₁W : (U₁ : Set X.left) ⊆ W := fun y hy => hU₀W (X.left.basicOpen_le f hy)
  obtain ⟨g, hη, c, d, e, -, -, heq, hI, hdim⟩ := exists_adapted_piece hU₁ c₁ hη₁ (Z := Z)
    (by rw [← Set.inter_eq_left.2 hU₁W, Set.inter_assoc, hWZ, ← Set.inter_assoc]) ∅
    (fun _ h => absurd h (Set.notMem_empty _))
  exact ⟨_, hU₁.basicOpen g, n₁, c, d, e, hQ' U₁ hU₁ (hQ' U₀ hU₀ hQ₀ f) g, hη, heq, hI, hdim⟩

omit [CharZero k] [Smooth X.hom] in
/-- **Noetherian induction on generic points.** A property of locally closed subsets holding for
the empty set and passing from an open piece and its complement to the union holds inside a subset
once every point of which a subset is near it the closure has an open neighbourhood on which it
holds for the trace of that subset. -/
theorem induction_on_generic_points [NoetherianSpace X.left] {Z₀ : Set X.left}
    {P : Set X.left → Prop} (empty : P ∅)
    (glue : ∀ Z O : Set X.left, IsLocallyClosed Z → IsOpen O → P (O ∩ Z) → P (Z \ O) → P Z)
    (step : ∀ (Z : Set X.left), Z ⊆ Z₀ → ∀ η ∈ Z, ∀ W : Set X.left, IsOpen W → η ∈ W →
      W ∩ Z = W ∩ closure {η} → ∃ O : Set X.left, IsOpen O ∧ η ∈ O ∧ P (O ∩ Z))
    (hZ₀ : IsLocallyClosed Z₀) : P Z₀ := by
  suffices ∀ (C : Closeds X.left) (Z : Set X.left), IsLocallyClosed Z → Z ⊆ Z₀ → closure Z = C →
      P Z from this (.closure Z₀) Z₀ hZ₀ subset_rfl rfl
  intro C
  induction C using WellFoundedLT.induction with
  | ind C ih =>
    intro Z hZ hsub hC
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact empty
    obtain ⟨η, hηZ, W, hW, hηW, hWZ⟩ := exists_generic_point hZ hne
    obtain ⟨O, hO, hηO, hPO⟩ := step Z hsub η hηZ W hW hηW hWZ
    refine glue Z O hZ hO hPO
      (ih (.closure (Z \ O)) ?_ _ (hZ.inter hO.isClosed_compl.isLocallyClosed)
        (Set.sdiff_subset.trans hsub) rfl)
    refine lt_of_le_not_ge (fun y hy => hC.subset (closure_mono Set.sdiff_subset hy)) fun hle => ?_
    exact closure_minimal (fun y hy => hy.2) hO.isClosed_compl
      (hle (hC.subset (subset_closure hηZ))) hηO

/-- **Decomposition into coordinate subspaces.** A property of locally closed subsets holding for
the empty set and for coordinate subspaces in the given family, and passing from an open piece and
its complement to the union, holds for all locally closed subsets. -/
theorem induction_on_pieces [NoetherianSpace X.left]
    {Z₀ : Set X.left}
    (hQ : ∀ x ∈ Z₀, IsClosed ({x} : Set X.left) → ∀ W : X.left.Opens, x ∈ W →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧ Q U)
    (hQ' : ∀ U : X.left.Opens, IsAffineOpen U → Q U → ∀ g : Γ(X.left, U), Q (X.left.basicOpen g))
    {P : Set X.left → Prop} (empty : P ∅)
    (glue : ∀ Z O : Set X.left, IsLocallyClosed Z → IsOpen O → P (O ∩ Z) → P (Z \ O) → P Z)
    (piece : ∀ (U : X.left.Opens) (_ : IsAffineOpen U) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (m : ℕ) (e : Fin m ↪ Fin n) (Y : Set X.left),
      Q U → Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))) →
        (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime →
        ((n - m : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Y → P Y)
    (hZ₀ : IsLocallyClosed Z₀) : P Z₀ :=
  induction_on_generic_points empty glue (fun Z hsub η _ W hW hηW hWZ => by
    obtain ⟨U, hU, n, c, m, e, hQU, hηU, heq, hI, hdim⟩ :=
      exists_piece (fun x hx => hQ x (hsub hx)) hQ' hW hηW hWZ
    exact ⟨U, U.isOpen, hηU, piece U hU n c m e _ hQU heq hI hdim⟩) hZ₀

variable {R : Sheaf (Opens.grothendieckTopology X.left) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)]

/-- **Gluing over a decomposition.** If extensions out of the extension by zero vanish below a
degree for every coordinate subspace inside a locally closed subset, they do for the subset. -/
theorem subsingleton_ext_of_pieces [NoetherianSpace X.left]
    {Z : Set X.left}
    (hQ : ∀ x ∈ Z, IsClosed ({x} : Set X.left) → ∀ W : X.left.Opens, x ∈ W →
      ∃ U : X.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧ Q U)
    (hQ' : ∀ U : X.left.Opens, IsAffineOpen U → Q U → ∀ g : Γ(X.left, U), Q (X.left.basicOpen g))
    (M N : SheafOfModules.{u} R) {b : ℕ} (hZ : IsLocallyClosed Z)
    (h : ∀ (U : X.left.Opens) (_ : IsAffineOpen U) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (m : ℕ) (e : Fin m ↪ Fin n) (Y : Set X.left)
      (hY : IsLocallyClosed Y), Q U →
        Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))) → Y ⊆ Z →
        (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime →
        ((n - m : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z →
        ∀ q, q < b → Subsingleton (Ext.{u} ((extendByZero hY).obj M) N q))
    {q : ℕ} (hq : q < b) : Subsingleton (Ext.{u} ((extendByZero hZ).obj M) N q) := by
  refine induction_on_pieces hQ hQ'
    (P := fun Z' => ∀ hZ' : IsLocallyClosed Z', Z' ⊆ Z →
      Subsingleton (Ext.{u} ((extendByZero hZ').obj M) N q))
    ?_ ?_ ?_ hZ hZ subset_rfl
  · intro h₀ _
    refine subsingleton_of_forall_eq 0 fun α => ?_
    rw [← Ext.mk₀_id_comp α, (isZero_extendByZero_of_empty h₀ rfl M).eq_of_src (𝟙 _) 0,
      Ext.mk₀_zero, Ext.zero_comp]
  · intro Z' O hZ' hO hopen hclosed _ hsub
    have hY : IsLocallyClosed (O ∩ Z') := hO.isLocallyClosed.inter hZ'
    have hR : IsLocallyClosed (Z' \ O) := hZ'.inter hO.isClosed_compl.isLocallyClosed
    obtain ⟨f, hf⟩ := exists_isCanonical_of_open hY hZ' Set.inter_subset_right hO rfl M
    obtain ⟨g, hg⟩ := exists_isCanonical_of_closed hZ' hR Set.sdiff_subset hO.isClosed_compl
      (Set.inter_comm _ _) M
    have hS := shortExact_of_isCanonical hf hg
      (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1)
      (by rw [Set.inter_comm]; exact Set.inter_union_sdiff Z' O)
    have := hopen hY (Set.inter_subset_right.trans hsub)
    have := hclosed hR (Set.sdiff_subset.trans hsub)
    refine subsingleton_of_forall_eq 0 fun α => ?_
    obtain ⟨α', rfl⟩ := Ext.contravariant_sequence_exact₂ hS N α (Subsingleton.elim _ _)
    rw [Subsingleton.elim α' 0, Ext.comp_zero]
  · intro U hU n c m e Y hQU hYeq hI hdim hY hYZ
    exact h U hU n c m e Y hY hQU hYeq hYZ hI
      (hdim.trans (IsEmbedding.inclusion hYZ).isInducing.topologicalKrullDim_le) q hq

end Semipurity
