/-
The dimension of a closed set by its image and fibres.
-/
import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.KrullDimensionMinimal
import Canon.Lemmas.Topology.KrullDimensionCover
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Dimension from the image and the closed fibres

For a morphism `f` of schemes locally of finite type over a field, a closed set `T` that goes into
a closed set `S` of dimension at most `e` and meets the fibres over the closed points of `S` in
dimension at most `d` has dimension at most `e + d`.  On affine charts this is an induction on `e`:
a function that vanishes at a closed point of the image, and not on all of it, cuts the dimension
of the image down, and that of the source by at most one.

## Main results

* `LanglandsSatake.ringKrullDim_le_add_of_fibres`: the bound for algebras of finite type.
* `LanglandsSatake.topologicalKrullDim_le_add_of_fibres`: the bound for schemes.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace PrimeSpectrum

namespace LanglandsSatake

section Rings

variable (k : Type u) [Field k]

/-- A maximal ideal of an algebra of finite type over a field contracts to a maximal ideal. -/
theorem isMaximal_comap_algHom {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra.FiniteType k B] (φ : A →ₐ[k] B) (m : Ideal B) [m.IsMaximal] :
    (m.comap φ).IsMaximal := by
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let ψ : (A ⧸ m.comap φ) →ₐ[k] B ⧸ m := Ideal.quotientMapₐ m φ le_rfl
  have hψ : Function.Injective ψ := Ideal.quotientMap_injective (f := φ.toRingHom)
  have : Algebra.IsIntegral k (A ⧸ m.comap φ) := Algebra.IsIntegral.of_injective ψ hψ
  have : (m.comap φ).IsPrime := Ideal.IsPrime.comap φ
  exact Ideal.Quotient.maximal_of_isField _
    (isField_of_isIntegral_of_isField' (R := k) (Field.toIsField k))

/-- **Dimension from fibres, for algebras.** If `dim A ≤ e` and the fibres of `φ : A → B` at the
maximal ideals have dimension at most `d`, then `dim B ≤ e + d`. -/
theorem ringKrullDim_le_add_of_fibres (d : ℕ) :
    ∀ (e : ℕ) (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      [Algebra.FiniteType k A] [Algebra.FiniteType k B] (φ : A →ₐ[k] B),
      ringKrullDim A ≤ e →
      (∀ m : Ideal A, m.IsMaximal → ringKrullDim (B ⧸ m.map φ) ≤ d) →
      ringKrullDim B ≤ (e + d : ℕ) := by
  intro e
  induction e with
  | zero =>
    intro A B _ _ _ _ _ _ φ hA h
    refine ringKrullDim_le_of_forall_minimalPrimes fun q hq => ?_
    have := hq.1.1
    have hk : (q.comap φ).IsPrime := Ideal.IsPrime.comap φ
    have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.2 (by simpa using hA)
    have hmax : (q.comap φ).IsMaximal := hk.isMaximal'
    rw [zero_add]
    exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor (Ideal.map_comap_le (f := φ)))
      (Ideal.Quotient.factor_surjective _)).trans (h _ hmax)
  | succ e ih =>
    intro A B _ _ _ _ _ _ φ hA h
    refine ringKrullDim_le_of_forall_minimalPrimes fun q hq => ?_
    have := hq.1.1
    have := Algebra.FiniteType.isNoetherianRing k B
    have hp : (q.comap φ).IsPrime := Ideal.IsPrime.comap φ
    have hfin : Algebra.FiniteType k (A ⧸ q.comap φ) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
    have hfinB : Algebra.FiniteType k (B ⧸ q) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k q) Ideal.Quotient.mk_surjective
    let ψ : (A ⧸ q.comap φ) →ₐ[k] B ⧸ q := Ideal.quotientMapₐ q φ le_rfl
    have hψ : Function.Injective ψ := Ideal.quotientMap_injective (f := φ.toRingHom)
    -- the fibres of the image lie in those of `φ`
    have hfib : ∀ m : Ideal (A ⧸ q.comap φ), m.IsMaximal →
        ringKrullDim ((B ⧸ q) ⧸ m.map ψ) ≤ d := fun m hm => by
      have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (q.comap φ))
        Ideal.Quotient.mk_surjective (K := m)
      refine (ringKrullDim_le_of_surjective (Ideal.Quotient.lift
        ((m.comap (Ideal.Quotient.mk (q.comap φ))).map φ)
        ((Ideal.Quotient.mk (m.map ψ)).comp (Ideal.Quotient.mk q)) fun x hx => ?_)
        (Ideal.Quotient.lift_surjective_of_surjective _ _
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))).trans (h _ this)
      have hle : (m.comap (Ideal.Quotient.mk (q.comap φ))).map φ ≤
          (m.map ψ).comap (Ideal.Quotient.mk q) :=
        Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_map_of_mem ψ ha
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hle hx)
    by_cases hsmall : ringKrullDim (A ⧸ q.comap φ) ≤ e
    · exact (ih _ _ ψ hsmall hfib).trans (by exact_mod_cast (by omega : e + d ≤ e + 1 + d))
    -- a function vanishing at a closed point of the image
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (B ⧸ q)
    have hm : (M.comap ψ).IsMaximal := isMaximal_comap_algHom k ψ M
    have hne : M.comap ψ ≠ ⊥ := fun h0 => hsmall (by
      have hfield : IsField (A ⧸ q.comap φ) := by
        rw [Ring.isField_iff_maximal_bot, ← h0]
        exact hm
      let := hfield.toField
      rw [ringKrullDim_eq_zero_of_field]
      exact_mod_cast Nat.zero_le e)
    obtain ⟨f, hfm, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hψf : ψ f ≠ 0 := (map_ne_zero_iff ψ hψ).2 hf
    obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {ψ f}) (J := M)
      ((Ideal.span_singleton_le_iff_mem M).2 hfm)
    have := hP.1.1
    have hfP : ψ f ∈ P := hP.1.2 (Ideal.mem_span_singleton_self _)
    have hheight : P.height = 1 := by
      refine le_antisymm
        (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {ψ f}) P hP) ?_
      rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      rintro rfl
      exact hψf hfP
    rw [← Algebra.FiniteType.ringKrullDim_quotient_add_one k P hheight]
    have : Algebra.FiniteType k ((A ⧸ q.comap φ) ⧸ Ideal.span {f}) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
    have : Algebra.FiniteType k ((B ⧸ q) ⧸ P) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
    let χ : ((A ⧸ q.comap φ) ⧸ Ideal.span {f}) →ₐ[k] (B ⧸ q) ⧸ P :=
      Ideal.quotientMapₐ P ψ ((Ideal.span_singleton_le_iff_mem _).2 hfP)
    have hdimA : ringKrullDim ((A ⧸ q.comap φ) ⧸ Ideal.span {f}) ≤ e := by
      have h1 := (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
        (mem_nonZeroDivisors_of_ne_zero hf)).trans
        ((ringKrullDim_le_of_surjective (Ideal.Quotient.mk (q.comap φ))
          Ideal.Quotient.mk_surjective).trans hA)
      exact ENat.WithBot.add_le_add_one_right_iff.1 (h1.trans (le_of_eq (by norm_cast)))
    have := ih _ _ χ hdimA fun n hn => by
      have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (Ideal.span {f}))
        Ideal.Quotient.mk_surjective (K := n)
      refine (ringKrullDim_le_of_surjective (Ideal.Quotient.lift
        ((n.comap (Ideal.Quotient.mk (Ideal.span {f}))).map ψ)
        ((Ideal.Quotient.mk (n.map χ)).comp (Ideal.Quotient.mk P)) fun x hx => ?_)
        (Ideal.Quotient.lift_surjective_of_surjective _ _
          (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))).trans (hfib _ this)
      have hle : (n.comap (Ideal.Quotient.mk (Ideal.span {f}))).map ψ ≤
          (n.map χ).comap (Ideal.Quotient.mk P) :=
        Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_map_of_mem χ ha
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hle hx)
    calc ringKrullDim ((B ⧸ q) ⧸ P) + 1 ≤ ((e + d : ℕ) : WithBot ℕ∞) + 1 := by gcongr
      _ = ((e + 1 + d : ℕ) : WithBot ℕ∞) := by
        rw [show e + 1 + d = e + d + 1 by omega]; norm_cast

/-- **Dimension from fibres, for closed subsets of spectra.** -/
theorem topologicalKrullDim_zeroLocus_le_add_of_fibres {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] (φ : A →ₐ[k] B)
    {T : Set (PrimeSpectrum B)} (hT : IsClosed T) {S : Set (PrimeSpectrum A)} (hS : IsClosed S)
    (hTS : ∀ x ∈ T, PrimeSpectrum.comap φ.toRingHom x ∈ S) {e d : ℕ}
    (he : topologicalKrullDim S ≤ e)
    (hfib : ∀ y ∈ S, y.asIdeal.IsMaximal →
      topologicalKrullDim ↑(T ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y}) ≤ d) :
    topologicalKrullDim T ≤ (e + d : ℕ) := by
  set J := vanishingIdeal T
  set I := J.comap φ
  have hJ : T = zeroLocus (J : Set B) := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hT.closure_eq]
  have hI : zeroLocus (I : Set A) ⊆ S := by
    have hI' : I = vanishingIdeal (PrimeSpectrum.comap φ.toRingHom '' T) := by
      ext a
      simp [I, J, mem_vanishingIdeal]
    rw [hI', zeroLocus_vanishingIdeal_eq_closure]
    exact closure_minimal (Set.image_subset_iff.2 hTS) hS
  have hA : ringKrullDim (A ⧸ I) ≤ e := by
    rw [← topologicalKrullDim_zeroLocus]
    exact (topologicalKrullDim_mono hI).trans he
  have : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k (B ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  rw [hJ, topologicalKrullDim_zeroLocus]
  refine ringKrullDim_le_add_of_fibres k d e _ _ (Ideal.quotientMapₐ J φ le_rfl) hA fun m hm => ?_
  set n := m.comap (Ideal.Quotient.mk I)
  have hn : n.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hIn : I ≤ n := fun a ha => by
    change Ideal.Quotient.mk I a ∈ m
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact m.zero_mem
  have hsurj : m.map (Ideal.quotientMapₐ J φ le_rfl) = (n.map φ).map (Ideal.Quotient.mk J) := by
    conv_lhs => rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective m]
    exact Eq.trans (Ideal.map_map _ _) (Eq.trans (congrArg (fun g => Ideal.map g n)
      (RingHom.ext fun a => rfl)) (Ideal.map_map φ.toRingHom (Ideal.Quotient.mk J)).symm)
  rw [hsurj, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup J (n.map φ)),
    ← topologicalKrullDim_zeroLocus]
  refine (topologicalKrullDim_mono ?_).trans
    (hfib ⟨n, hn.isPrime⟩ (hI (show (I : Set A) ⊆ n from hIn)) hn)
  intro x hx
  refine ⟨hJ ▸ fun b hb => hx (Ideal.mem_sup_left hb), PrimeSpectrum.ext ?_⟩
  refine (hn.eq_of_le ?_ fun a ha => hx (Ideal.mem_sup_right (Ideal.mem_map_of_mem φ ha))).symm
  exact (Ideal.IsPrime.comap φ).ne_top

end Rings

variable {k : Type u} [Field k] {Z Y : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType Y.hom]

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- **Dimension from the image and the closed fibres.** -/
theorem topologicalKrullDim_le_add_of_fibres (f : Z ⟶ Y) {T : Set Z.left} (hT : IsClosed T)
    {S : Set Y.left} (hS : IsClosed S) (hTS : ∀ x ∈ T, x ∈ closedPoints Z.left → f.left x ∈ S)
    {e d : ℕ} (he : topologicalKrullDim S ≤ e)
    (hfib : ∀ y ∈ S, y ∈ closedPoints Y.left →
      topologicalKrullDim ↑(T ∩ f.left ⁻¹' {y}) ≤ d) :
    topologicalKrullDim T ≤ (e + d : ℕ) := by
  have := LocallyOfFiniteType.jacobsonSpace Z.hom
  have := LocallyOfFiniteType.jacobsonSpace Y.hom
  have hall : T ⊆ f.left ⁻¹' S := by
    rw [← JacobsonSpace.closure_inter_closedPoints hT]
    exact closure_minimal (fun x hx => hTS x hx.1 hx.2) (hS.preimage f.left.continuous)
  refine topologicalKrullDim_le_of_subset_iUnion_range
    (fun p : Σ' (V : Y.left.Opens) (_ : IsAffineOpen V) (U : Z.left.Opens) (_ : IsAffineOpen U),
      U ≤ f.left ⁻¹ᵁ V => p.2.2.2.1.fromSpec)
    (fun p => p.2.2.2.1.fromSpec.isOpenEmbedding) (fun x _ => ?_) ?_
  · obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.left.Opens))
      (x := f.left x) trivial
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := f.left ⁻¹ᵁ V) hxV
    exact Set.mem_iUnion.2 ⟨⟨V, hV, U, hU, hUV⟩, hU.range_fromSpec.ge hxU⟩
  rintro ⟨V, hV, U, hU, hUV⟩
  have : Algebra.FiniteType k Γ(Y.left, V) :=
    RingHom.FiniteType.comp (Y.hom.finiteType_appLE (isAffineOpen_top _) hV _)
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  have : Algebra.FiniteType k Γ(Z.left, U) :=
    RingHom.FiniteType.comp (Z.hom.finiteType_appLE (isAffineOpen_top _) hU _)
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let φ : Γ(Y.left, V) →ₐ[k] Γ(Z.left, U) :=
    { (f.left.appLE V U hUV).hom with
      commutes' := fun c => by
        change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appLE ⊤ V _ ≫
          f.left.appLE V U hUV).hom c = _
        rw [Scheme.Hom.appLE_comp_appLE]
        simp only [Over.w f]
        rfl }
  have hcomm : ∀ x, f.left (hU.fromSpec x) = hV.fromSpec (PrimeSpectrum.comap φ.toRingHom x) :=
    fun x => congrArg (fun g => g.base x) (hV.SpecMap_appLE_fromSpec f.left hU hUV).symm
  refine topologicalKrullDim_zeroLocus_le_add_of_fibres k φ (hT.preimage hU.fromSpec.continuous)
    (hS.preimage hV.fromSpec.continuous) (fun x hx => ?_)
    ((IsInducing.topologicalKrullDim_le (f := S.restrictPreimage hV.fromSpec)
      (hV.fromSpec.isOpenEmbedding.isInducing.restrictPreimage _)).trans he) fun y hy hmax => ?_
  · exact Set.mem_preimage.2 ((congrArg (· ∈ S) (hcomm x)).mp (hall hx))
  have hyc : hV.fromSpec y ∈ closedPoints Y.left := by
    have := (isClosed_singleton_iff_isMaximal y).2 hmax
    exact (hV.fromSpec.isOpenEmbedding.preimage_closedPoints).superset this
  refine le_trans ?_ (hfib _ hy hyc)
  let g : ↑(hU.fromSpec ⁻¹' T ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y}) →
      ↑(T ∩ f.left ⁻¹' {hV.fromSpec y}) :=
    fun z => ⟨hU.fromSpec z.1, z.2.1, (hcomm z.1).trans (congrArg hV.fromSpec z.2.2)⟩
  have hg : IsInducing g :=
    IsInducing.of_comp (by fun_prop) continuous_subtype_val
      (hU.fromSpec.isOpenEmbedding.isInducing.comp IsInducing.subtypeVal)
  exact hg.topologicalKrullDim_le

end LanglandsSatake

end
