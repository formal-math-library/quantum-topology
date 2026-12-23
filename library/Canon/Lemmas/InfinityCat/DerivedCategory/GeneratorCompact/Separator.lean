import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.Refinements
import Mathlib.CategoryTheory.Generator.Basic

/-!
# Isomorphisms on cohomology are detected by a separator

A map of cochain complexes along which the homotopy classes of maps out of a separator, placed in
one degree, correspond bijectively is an isomorphism on cohomology in this degree.  For
K-injective complexes these classes may be read out of a complex quasi-isomorphic to the one
concentrated in this degree.

## Main results

* `CochainComplex.isIso_homologyMap_of_separator`: the criterion.
* `CochainComplex.isIso_homologyMap_of_bijective_comp`: the criterion for K-injective complexes.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

open HomComplex

variable {A : Type u} [Category.{v} A] [Abelian A] {G : A} {K L : CochainComplex A ℤ}
  (φ : K ⟶ L)

/-- A map is an isomorphism on cohomology in a degree if cycles out of a separator lift up to
boundaries in this degree, and bound when their images do. -/
theorem isIso_homologyMap_of_separator (hG : IsSeparator G) (n : ℤ)
    (hs : ∀ y : G ⟶ L.X n, y ≫ L.d n (n + 1) = 0 →
      ∃ (x : G ⟶ K.X n) (h : G ⟶ L.X (n - 1)),
        x ≫ K.d n (n + 1) = 0 ∧ y = x ≫ φ.f n + h ≫ L.d (n - 1) n)
    (hi : ∀ (x : G ⟶ K.X n) (h : G ⟶ L.X (n - 1)), x ≫ K.d n (n + 1) = 0 →
      x ≫ φ.f n = h ≫ L.d (n - 1) n → ∃ k : G ⟶ K.X (n - 1), x = k ≫ K.d (n - 1) n) :
    IsIso (HomologicalComplex.homologyMap φ n) := by
  have : Epi (HomologicalComplex.homologyMap φ n) := Preadditive.epi_of_cancel_zero _
    fun g hg => by
      refine (cancel_epi (L.homologyπ n)).1 ?_
      rw [comp_zero]
      refine IsSeparator.def hG _ _ fun t => ?_
      rw [comp_zero]
      obtain ⟨x, h, hx, hy⟩ := hs (t ≫ L.iCycles n) (by simp)
      have e : t = K.liftCycles x (n + 1) (by simp) hx ≫ HomologicalComplex.cyclesMap φ n +
          h ≫ L.toCycles (n - 1) n := by
        rw [← cancel_mono (L.iCycles n), hy]
        simp
      rw [e, Preadditive.add_comp, Category.assoc, Category.assoc,
        L.toCycles_comp_homologyπ_assoc, zero_comp, comp_zero, add_zero,
        ← HomologicalComplex.homologyπ_naturality_assoc, hg, comp_zero, comp_zero]
  have : Mono (HomologicalComplex.homologyMap φ n) := Preadditive.mono_of_cancel_zero _
    fun {W} g hg => by
      obtain ⟨W', π, _, z, hz, e⟩ := K.eq_liftCycles_homologyπ_up_to_refinements g (n + 1) (by simp)
      have h0 : L.liftCycles (z ≫ φ.f n) (n + 1) (by simp) (by simp [reassoc_of% hz]) ≫
          L.homologyπ n = 0 := by
        rw [← HomologicalComplex.liftCycles_comp_cyclesMap (K := K) (φ := φ) z (n + 1) (by simp) hz,
          Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← reassoc_of% e, hg,
          comp_zero]
      obtain ⟨W'', π', _, h, hh⟩ :=
        (L.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements (n - 1) n (n + 1)
          (by simp) (by simp) (z ≫ φ.f n) (by simp [reassoc_of% hz])).1 h0
      refine (cancel_epi π).1 ((cancel_epi π').1 ?_)
      rw [e, comp_zero, comp_zero]
      refine IsSeparator.def hG _ _ fun t => ?_
      obtain ⟨k, hk⟩ := hi (t ≫ π' ≫ z) (t ≫ h) (by simp [hz]) (by simp [hh])
      rw [comp_zero]
      refine Eq.trans ?_ (show (k ≫ K.toCycles (n - 1) n) ≫ K.homologyπ n = 0 by simp)
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (K.iCycles n)]
      simpa using hk
  exact isIso_of_mono_of_epi _

/-- The value at `n` of a map out of a complex concentrated in degree `n`. -/
noncomputable abbrev singleValue {n : ℤ} (f : (singleFunctor A n).obj G ⟶ K) : G ⟶ K.X n :=
  Cochain.fromSingleEquiv (add_zero n) (Cochain.ofHom f)

/-- The values of maps out of a complex concentrated in one degree are the cycles. -/
theorem exists_singleValue_eq {n : ℤ} (x : G ⟶ K.X n) (hx : x ≫ K.d n (n + 1) = 0) :
    ∃ f : (singleFunctor A n).obj G ⟶ K, singleValue f = x := by
  refine ⟨Cocycle.homOf (Cocycle.fromSingleMk x (add_zero n) (n + 1) rfl hx), ?_⟩
  rw [singleValue, Cocycle.cochain_ofHom_homOf_eq_coe]
  exact Cochain.fromSingleEquiv_fromSingleMk x (add_zero n)

/-- The value of a composite. -/
theorem singleValue_comp {n : ℤ} (f : (singleFunctor A n).obj G ⟶ K) :
    singleValue (f ≫ φ) = singleValue f ≫ φ.f n := by
  simp [singleValue, Cochain.fromSingleEquiv]
  exact (Category.assoc _ _ _).symm

/-- The value at `n` of a map out of a complex concentrated in degree `n` is a cycle. -/
theorem singleValue_d {n : ℤ} (f : (singleFunctor A n).obj G ⟶ K) :
    singleValue f ≫ K.d n (n + 1) = 0 := by
  have h : f.f n ≫ K.d n (n + 1) = 0 := by rw [f.comm, singleFunctor_obj_d, zero_comp]
  simp [singleValue, Cochain.fromSingleEquiv]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans comp_zero)

/-- Two maps out of a complex concentrated in one degree have the same class exactly when their
values differ by a boundary. -/
theorem quotient_map_eq_iff_singleValue {n : ℤ} (f g : (singleFunctor A n).obj G ⟶ K) :
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f =
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map g ↔
      ∃ h : G ⟶ K.X (n - 1), singleValue f = h ≫ K.d (n - 1) n + singleValue g := by
  have hδ : ∀ h : G ⟶ K.X (n - 1), Cochain.fromSingleEquiv (add_zero n)
      (δ (-1) 0 (Cochain.fromSingleMk (p := n) (n := -1) h (by omega))) = h ≫ K.d (n - 1) n :=
    fun h => by
      rw [Cochain.δ_fromSingleMk _ _ _ n (add_zero n), Cochain.fromSingleEquiv_fromSingleMk]
  refine ⟨fun e => ?_, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Cochain.equivHomotopy f g (HomotopyCategory.homotopyOfEq _ _ e)
    obtain ⟨h, rfl⟩ := Cochain.fromSingleMk_surjective z (n - 1) (by omega)
    exact ⟨h, by rw [singleValue, hz, map_add, hδ]⟩
  · refine HomotopyCategory.eq_of_homotopy _ _ ((Cochain.equivHomotopy f g).symm
      ⟨Cochain.fromSingleMk (p := n) (n := -1) h (by omega),
        (Cochain.fromSingleEquiv (add_zero n)).injective ?_⟩)
    rw [map_add, hδ]
    exact e

attribute [local instance] HasDerivedCategory.standard in
/-- Composition with a quasi-isomorphism is bijective on homotopy classes of maps into a
K-injective complex. -/
theorem bijective_precomp_quotient_map {S R : CochainComplex A ℤ} (i : S ⟶ R) [QuasiIso i]
    [K.IsKInjective] : Function.Bijective
      (fun g : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj R ⟶
          (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K =>
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map i ≫ g) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have : IsIso (DerivedCategory.Qh.map (q.map i)) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso A) i).2 inferInstance
  refine ⟨fun g g' e => ?_, fun f => ?_⟩
  · refine (IsKInjective.Qh_map_bijective (q.obj R) K).1 ?_
    rw [← cancel_epi (DerivedCategory.Qh.map (q.map i)), ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg DerivedCategory.Qh.map e
  · obtain ⟨g, hg⟩ := (IsKInjective.Qh_map_bijective (q.obj R) K).2
      (inv (DerivedCategory.Qh.map (q.map i)) ≫ DerivedCategory.Qh.map f)
    refine ⟨g, (IsKInjective.Qh_map_bijective (q.obj S) K).1 ?_⟩
    rw [Functor.map_comp, hg, IsIso.hom_inv_id_assoc]

/-- **A map of K-injective complexes along which the classes of maps out of a replacement of a
separator in one degree correspond bijectively is an isomorphism on cohomology in this degree.** -/
theorem isIso_homologyMap_of_bijective_comp [K.IsKInjective] [L.IsKInjective] (hG : IsSeparator G)
    {n : ℤ} {R : CochainComplex A ℤ} (i : (singleFunctor A n).obj G ⟶ R) [QuasiIso i]
    (h : Function.Bijective
      (fun g : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj R ⟶
          (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K =>
        g ≫ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ)) :
    IsIso (HomologicalComplex.homologyMap φ n) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  refine isIso_homologyMap_of_separator φ hG n (fun y hy => ?_) fun x y hx hxy => ?_
  · obtain ⟨f, rfl⟩ := exists_singleValue_eq y hy
    obtain ⟨u, hu⟩ := (bijective_precomp_quotient_map i).2 (q.map f)
    obtain ⟨g, hg⟩ := h.2 u
    obtain ⟨g', hg'⟩ := q.map_surjective (q.map i ≫ g)
    obtain ⟨k, hk⟩ := (quotient_map_eq_iff_singleValue f (g' ≫ φ)).1 (by
      rw [Functor.map_comp, hg', Category.assoc]
      exact hu.symm.trans (congrArg (q.map i ≫ ·) hg.symm))
    exact ⟨singleValue g', k, singleValue_d g', by rw [hk, singleValue_comp, add_comm]⟩
  · obtain ⟨f, rfl⟩ := exists_singleValue_eq x hx
    have e : q.map f ≫ q.map φ = 0 := by
      rw [← Functor.map_comp, ← q.map_zero]
      refine (quotient_map_eq_iff_singleValue (f ≫ φ) 0).2 ⟨y, ?_⟩
      rw [singleValue_comp, hxy]
      simp [singleValue]
    obtain ⟨g, hg⟩ := (bijective_precomp_quotient_map i).2 (q.map f)
    have hg₀ : g = 0 := h.1 <| (bijective_precomp_quotient_map i).1 <| by
      show q.map i ≫ g ≫ q.map φ = q.map i ≫ 0 ≫ q.map φ
      rw [reassoc_of% hg, e, zero_comp, comp_zero]
    obtain ⟨k, hk⟩ := (quotient_map_eq_iff_singleValue f 0).1 (by
      rw [q.map_zero]
      exact hg.symm.trans (by rw [hg₀]; exact comp_zero))
    exact ⟨k, by rw [hk]; simp [singleValue]⟩

end CochainComplex
