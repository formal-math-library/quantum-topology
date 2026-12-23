/-
Bigraded complexes over a polynomial ring in one variable as chain complexes of modules.
-/
import Canon.Lemmas.FurtherNotions.BigradedHomotopy
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Homotopy

/-!
# Bigraded complexes as chain complexes of modules

The variable `v` has Maslov degree zero, so the elements of one Maslov grading in a bigraded complex
over `F[v]` are a module over `F[v]`, and the differential makes these modules a chain complex in
the sense of Mathlib.  Bigraded homotopy equivalences are the homotopy equivalences of these chain
complexes whose maps keep the Alexander grading.

## Main results

* `FurtherNotions.BigradedChainComplex.homotopyEquivalent_iff`.
-/

namespace FurtherNotions

namespace BigradedChainComplex

open BorderedKnot BigradedVComplex CategoryTheory Polynomial

set_option maxSynthPendingDepth 3

attribute [local instance] Classical.propDecidable

variable {w : ℚ} {C C' : BigradedVComplex w}

/-- The elements of Maslov grading `i`, a module over `F[v]` as `v` has Maslov degree zero. -/
noncomputable def maslovModule (C : BigradedVComplex w) (i : ℤ) :
    Submodule (ZMod 2)[X] (C.Gen →₀ (ZMod 2)[X]) :=
  Finsupp.supported _ _ {g | C.maslov g = i}

/-- The generators of an element of one Maslov grading. -/
theorem mem_maslovModule_iff {i : ℤ} {z : C.Gen →₀ (ZMod 2)[X]} :
    z ∈ maslovModule C i ↔ ∀ g, z g ≠ 0 → C.maslov g = i :=
  (Finsupp.mem_supported' (R := (ZMod 2)[X]) z).trans (forall_congr' fun _ => not_imp_comm)

/-- The component of a linear map between two Maslov gradings. -/
noncomputable def component (f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X])
    (i j : ℤ) : maslovModule C i →ₗ[(ZMod 2)[X]] maslovModule C' j :=
  Finsupp.restrictDom _ _ {g | C'.maslov g = j} ∘ₗ f ∘ₗ (maslovModule C i).subtype

/-- The coordinates of a component. -/
theorem component_apply (f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X])
    (i j : ℤ) (z : maslovModule C i) (g : C'.Gen) :
    (component f i j z : C'.Gen →₀ (ZMod 2)[X]) g = if C'.maslov g = j then f z g else 0 :=
  Finsupp.filter_apply _ _ _

/-- A map of one Maslov degree between the modules of one Maslov grading. -/
theorem _root_.FurtherNotions.HasMaslovDegree.mem_maslovModule {e : ℤ}
    {f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]}
    (hf : HasMaslovDegree C C' e f) {i : ℤ} {z : C.Gen →₀ (ZMod 2)[X]}
    (hz : z ∈ maslovModule C i) : f z ∈ maslovModule C' (i + e) := by
  obtain ⟨P, rfl⟩ := exists_bigradedMap_eq f
  refine mem_maslovModule_iff.2 fun h hh => ?_
  rw [linearMap_apply] at hh
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨n, hn⟩ : ∃ n, (P g h).coeff n ≠ 0 := by
    by_contra! h0
    exact right_ne_zero_of_mul hg (Polynomial.ext h0)
  rw [(hasMaslovDegree_matrix_iff.1 hf g h n hn).1,
    mem_maslovModule_iff.1 hz g (left_ne_zero_of_mul hg)]

/-- The components of a map of one Maslov degree are the map or zero. -/
theorem _root_.FurtherNotions.HasMaslovDegree.component_apply {e : ℤ}
    {f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]}
    (hf : HasMaslovDegree C C' e f) {i j : ℤ} (hij : i + e = j) (z : maslovModule C i) :
    (component f i j z : C'.Gen →₀ (ZMod 2)[X]) = f z := by
  subst hij
  refine Finsupp.ext fun g => (BigradedChainComplex.component_apply f i _ z g).trans
    (ite_eq_left_iff.2 ?_)
  exact fun hg => (not_not.1 fun h => hg
    (mem_maslovModule_iff.1 (hf.mem_maslovModule z.2) g h)).symm

/-- The other components of a map of one Maslov degree are zero. -/
theorem _root_.FurtherNotions.HasMaslovDegree.component_eq_zero {e : ℤ}
    {f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]}
    (hf : HasMaslovDegree C C' e f) {i j : ℤ} (hij : i + e ≠ j) : component f i j = 0 := by
  refine LinearMap.ext fun z => Subtype.ext (Finsupp.ext fun g => ?_)
  refine (BigradedChainComplex.component_apply f i j z g).trans (ite_eq_right_iff.2 fun hg => ?_)
  exact not_not.1 fun h => hij
    ((mem_maslovModule_iff.1 (hf.mem_maslovModule z.2) g h).symm.trans hg)

/-- The differential of a complex lowers the Maslov grading by one. -/
theorem hasMaslovDegree_differential (h : C.IsComplex) :
    HasMaslovDegree C C (-1) C.differential := by
  rw [differential_eq_linearMap]
  exact hasMaslovDegree_matrix_iff.2 fun g k n hn =>
    ⟨(h.2 g k n hn).1.trans (sub_eq_add_neg _ _), (h.2 g k n hn).2⟩

/-- The differential of a complex squares to zero. -/
theorem differential_differential (h : C.IsComplex) (z : C.Gen →₀ (ZMod 2)[X]) :
    C.differential (C.differential z) = 0 := by
  rw [differential_eq_linearMap, ← linearMap_mul,
    show C.matrix * C.matrix = 0 from Matrix.ext fun g k => h.1 g k]
  exact Finsupp.ext fun g => by rw [linearMap_apply]; simp

/-- A bigraded complex as a chain complex of modules over `F[v]`: in degree `i` stand the elements
of Maslov grading `i`. -/
noncomputable def chainComplex (C : BigradedVComplex w) (h : C.IsComplex) :
    ChainComplex (ModuleCat.{0} (ZMod 2)[X]) ℤ where
  X i := ModuleCat.of _ (maslovModule C i)
  d i j := ModuleCat.ofHom (component C.differential i j)
  shape i j hij := by
    rw [(hasMaslovDegree_differential h).component_eq_zero fun h => hij (by simp [← h])]
    rfl
  d_comp_d' i j k hij hjk := by
    refine ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext ?_)
    change (component C.differential j k (component C.differential i j z)).1 = 0
    have hj : i + -1 = j := by rw [← show j + 1 = i from hij, add_neg_cancel_right]
    have hk : j + -1 = k := by rw [← show k + 1 = j from hjk, add_neg_cancel_right]
    rw [(hasMaslovDegree_differential h).component_apply hk,
      (hasMaslovDegree_differential h).component_apply hj, differential_differential h]

/-- A morphism between modules of the chain complexes as a linear map. -/
noncomputable def linear {hC : C.IsComplex} {hC' : C'.IsComplex} {i j : ℤ}
    (φ : (chainComplex C hC).X i ⟶ (chainComplex C' hC').X j) :
    maslovModule C i →ₗ[(ZMod 2)[X]] maslovModule C' j :=
  φ.hom

/-- A morphism between modules of the chain complexes that keeps the Alexander grading. -/
def KeepsAlexander {hC : C.IsComplex} {hC' : C'.IsComplex} {i j : ℤ}
    (φ : (chainComplex C hC).X i ⟶ (chainComplex C' hC').X j) : Prop :=
  ∀ s (z : maslovModule C i), C.IsHomogeneous i s z → C'.IsHomogeneous j s (linear φ z)

/-- The component of a linear map between two Maslov gradings, in the chain complexes. -/
noncomputable def chainComponent (hC : C.IsComplex) (hC' : C'.IsComplex)
    (f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]) (i j : ℤ) :
    (chainComplex C hC).X i ⟶ (chainComplex C' hC').X j :=
  ModuleCat.ofHom (component f i j)

/-- The components of a map of one Maslov degree keep the Alexander grading. -/
theorem _root_.FurtherNotions.HasMaslovDegree.keepsAlexander (hC : C.IsComplex)
    (hC' : C'.IsComplex) {e : ℤ}
    {f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]}
    (hf : HasMaslovDegree C C' e f) (i j : ℤ) : KeepsAlexander (chainComponent hC hC' f i j) := by
  intro s z hz
  change C'.IsHomogeneous j s (component f i j z).1
  by_cases hij : i + e = j
  · rw [hf.component_apply hij, ← hij]
    exact hf i s z hz
  · rw [hf.component_eq_zero hij]
    exact fun g n hn => absurd (coeff_zero n) hn

/-- The linear map with given components on the modules of the Maslov gradings. -/
noncomputable def glue {t : ℤ → ℤ}
    (φ : ∀ i, maslovModule C i →ₗ[(ZMod 2)[X]] maslovModule C' (t i)) :
    (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X] :=
  Finsupp.linearCombination _ fun g =>
    (φ (C.maslov g) ⟨Finsupp.single g 1, Finsupp.single_mem_supported _ _ rfl⟩).1

/-- Linear maps are equal if they agree on the modules of the Maslov gradings. -/
theorem linearMap_ext_maslov {f f' : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]}
    (h : ∀ i, ∀ z ∈ maslovModule C i, f z = f' z) : f = f' :=
  Finsupp.lhom_ext fun g _ => h (C.maslov g) _ (Finsupp.single_mem_supported _ _ rfl)

/-- The glued map on one of the modules. -/
theorem glue_apply {t : ℤ → ℤ}
    (φ : ∀ i, maslovModule C i →ₗ[(ZMod 2)[X]] maslovModule C' (t i)) {i : ℤ}
    {z : C.Gen →₀ (ZMod 2)[X]} (hz : z ∈ maslovModule C i) : glue φ z = φ i ⟨z, hz⟩ := by
  have h := Finsupp.supported_eq_span_single (ZMod 2)[X] {g | C.maslov g = i}
  have hz' : z ∈ Submodule.span (ZMod 2)[X]
      ((fun g => Finsupp.single g (1 : (ZMod 2)[X])) '' {g | C.maslov g = i}) := h ▸ hz
  induction hz' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl, rfl⟩ := hx
    rw [glue, Finsupp.linearCombination_single, one_smul]
  | zero => exact (map_zero _).trans (congrArg Subtype.val (φ i).map_zero).symm
  | add x y hx hy ihx ihy =>
    rw [← h] at hx hy
    rw [map_add, ihx hx, ihy hy]
    exact (congrArg Subtype.val ((φ i).map_add ⟨x, hx⟩ ⟨y, hy⟩)).symm
  | smul a x hx ih =>
    rw [← h] at hx
    rw [map_smul, ih hx]
    exact (congrArg Subtype.val ((φ i).map_smul a ⟨x, hx⟩)).symm

/-- Gluing maps that keep the Alexander grading gives a map of one Maslov degree. -/
theorem hasMaslovDegree_glue {hC : C.IsComplex} {hC' : C'.IsComplex} {t : ℤ → ℤ} {e : ℤ}
    (ht : ∀ i, i + e = t i) {φ : ∀ i, (chainComplex C hC).X i ⟶ (chainComplex C' hC').X (t i)}
    (hφ : ∀ i, KeepsAlexander (φ i)) : HasMaslovDegree C C' e (glue fun i => linear (φ i)) := by
  intro d s z hz
  have hz' : z ∈ maslovModule C d := mem_maslovModule_iff.2 fun g hg => by
    obtain ⟨n, hn⟩ : ∃ n, (z g).coeff n ≠ 0 := by
      by_contra! h0
      exact hg (Polynomial.ext h0)
    exact (hz g n hn).1
  rw [glue_apply _ hz', ht]
  exact hφ d s ⟨z, hz'⟩ hz

/-- A bigraded chain map as a map of chain complexes. -/
noncomputable def chainMap (hC : C.IsComplex) (hC' : C'.IsComplex)
    {f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]}
    (hf : HasMaslovDegree C C' 0 f) (hf' : C'.differential ∘ₗ f = f ∘ₗ C.differential) :
    chainComplex C hC ⟶ chainComplex C' hC' where
  f i := chainComponent hC hC' f i i
  comm' i j hij := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (z : maslovModule C i) => Subtype.ext ?_)
    change (component C'.differential i j (component f i i z)).1 =
      (component f j j (component C.differential i j z)).1
    have hj : i + -1 = j := by rw [← show j + 1 = i from hij, add_neg_cancel_right]
    rw [(hasMaslovDegree_differential hC').component_apply hj, hf.component_apply (add_zero i),
      hf.component_apply (add_zero j), (hasMaslovDegree_differential hC).component_apply hj]
    exact LinearMap.congr_fun hf' z.1

/-- A bigraded homotopy to the identity as a homotopy of chain complexes. -/
noncomputable def chainHomotopy (hC : C.IsComplex) (hC' : C'.IsComplex)
    {f : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X]}
    {g : (C'.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C.Gen →₀ (ZMod 2)[X]}
    {h : (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C.Gen →₀ (ZMod 2)[X]}
    (hf : HasMaslovDegree C C' 0 f) (hf' : C'.differential ∘ₗ f = f ∘ₗ C.differential)
    (hg : HasMaslovDegree C' C 0 g) (hg' : C.differential ∘ₗ g = g ∘ₗ C'.differential)
    (hh : HasMaslovDegree C C 1 h)
    (hh' : g ∘ₗ f - LinearMap.id = C.differential ∘ₗ h + h ∘ₗ C.differential) :
    Homotopy (chainMap hC hC' hf hf' ≫ chainMap hC' hC hg hg') (𝟙 (chainComplex C hC)) where
  hom i j := chainComponent hC hC h i j
  zero i j hij := by
    rw [chainComponent, hh.component_eq_zero fun e => hij e]
    rfl
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) from sub_add_cancel i 1),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i from rfl)]
    refine ModuleCat.hom_ext (LinearMap.ext fun (z : maslovModule C i) => Subtype.ext ?_)
    change (component g i i (component f i i z)).1 =
      (component h (i - 1) i (component C.differential i (i - 1) z)).1 +
        (component C.differential (i + 1) i (component h i (i + 1) z)).1 + z.1
    rw [hg.component_apply (add_zero i), hf.component_apply (add_zero i),
      hh.component_apply (sub_add_cancel i 1),
      (hasMaslovDegree_differential hC).component_apply (sub_eq_add_neg i 1).symm,
      (hasMaslovDegree_differential hC).component_apply (add_neg_cancel_right i 1),
      hh.component_apply rfl]
    have := LinearMap.congr_fun hh' z.1
    rw [LinearMap.sub_apply, sub_eq_iff_eq_add] at this
    exact this.trans (congrArg (· + z.1) (add_comm _ _))

/-- The linear map glued from the components of a map of chain complexes is a chain map. -/
theorem glue_comm {hC : C.IsComplex} {hC' : C'.IsComplex}
    (φ : chainComplex C hC ⟶ chainComplex C' hC') :
    C'.differential ∘ₗ glue (t := id) (fun i => linear (φ.f i)) =
      glue (t := id) (fun i => linear (φ.f i)) ∘ₗ C.differential := by
  refine linearMap_ext_maslov fun i z hz => ?_
  have hdz := (hasMaslovDegree_differential hC).mem_maslovModule hz
  have h : (component C'.differential i (i + -1) (linear (φ.f i) ⟨z, hz⟩)).1 =
      (linear (φ.f (i + -1)) (component C.differential i (i + -1) ⟨z, hz⟩)).1 :=
    congrArg (fun m => (m.hom ⟨z, hz⟩).1) (φ.comm i (i + -1))
  rw [(hasMaslovDegree_differential hC').component_apply rfl] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, glue_apply _ hz, glue_apply _ hdz]
  refine h.trans (congrArg (fun y => (linear (φ.f (i + -1)) y).1) (Subtype.ext ?_))
  exact (hasMaslovDegree_differential hC).component_apply rfl ⟨z, hz⟩

/-- The linear map glued from the components of a homotopy to the identity is a homotopy. -/
theorem glue_homotopy {hC : C.IsComplex} {hC' : C'.IsComplex}
    {φ : chainComplex C hC ⟶ chainComplex C' hC'} {ψ : chainComplex C' hC' ⟶ chainComplex C hC}
    (k : Homotopy (φ ≫ ψ) (𝟙 _)) :
    glue (t := id) (fun i => linear (ψ.f i)) ∘ₗ glue (t := id) (fun i => linear (φ.f i)) -
        LinearMap.id =
      C.differential ∘ₗ glue (t := (· + 1)) (fun i => linear (k.hom i (i + 1))) +
        glue (t := (· + 1)) (fun i => linear (k.hom i (i + 1))) ∘ₗ C.differential := by
  refine linearMap_ext_maslov fun i z hz => ?_
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  have hdz : C.differential z ∈ maslovModule C j := by
    simpa using (hasMaslovDegree_differential hC).mem_maslovModule hz
  have h := k.comm (j + 1)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (j + 1) j from rfl),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (j + 1 + 1) (j + 1) from rfl)] at h
  have h1 : (linear (ψ.f (j + 1)) (linear (φ.f (j + 1)) ⟨z, hz⟩)).1 =
      (linear (k.hom j (j + 1)) (component C.differential (j + 1) j ⟨z, hz⟩)).1 +
        (component C.differential (j + 1 + 1) (j + 1)
          (linear (k.hom (j + 1) (j + 1 + 1)) ⟨z, hz⟩)).1 + z :=
    congrArg (fun m => (m.hom ⟨z, hz⟩).1) h
  rw [(hasMaslovDegree_differential hC).component_apply (add_neg_cancel_right (j + 1) 1)] at h1
  rw [LinearMap.sub_apply, LinearMap.comp_apply, glue_apply _ hz, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, glue_apply _ hz, glue_apply _ hdz,
    sub_eq_iff_eq_add, glue_apply _ (linear (φ.f (j + 1)) ⟨z, hz⟩).2]
  refine h1.trans (congrArg (· + z) ((add_comm _ _).trans (congrArg (HAdd.hAdd _) ?_)))
  refine congrArg (fun y => (linear (k.hom j (j + 1)) y).1) (Subtype.ext ?_)
  exact (hasMaslovDegree_differential hC).component_apply (add_neg_cancel_right j 1) ⟨z, hz⟩

/-- **Bigraded homotopy equivalences** are the homotopy equivalences, in the sense of Mathlib, of
the chain complexes of modules over `F[v]` whose maps all keep the Alexander grading. -/
theorem homotopyEquivalent_iff (hC : C.IsComplex) (hC' : C'.IsComplex) :
    BigradedHomotopyEquivalent C C' ↔
      ∃ e : HomotopyEquiv (chainComplex C hC) (chainComplex C' hC'),
        ((∀ i, KeepsAlexander (e.hom.f i)) ∧ ∀ i, KeepsAlexander (e.inv.f i)) ∧
          (∀ i j, KeepsAlexander (e.homotopyHomInvId.hom i j)) ∧
            ∀ i j, KeepsAlexander (e.homotopyInvHomId.hom i j) := by
  constructor
  · rintro ⟨-, -, f, g, h, h', ⟨hf, hf'⟩, ⟨hg, hg'⟩, ⟨hh, hh'⟩, hk, hk'⟩
    exact ⟨⟨chainMap hC hC' hf hf', chainMap hC' hC hg hg',
      chainHomotopy hC hC' hf hf' hg hg' hh hh', chainHomotopy hC' hC hg hg' hf hf' hk hk'⟩,
      ⟨fun i => hf.keepsAlexander hC hC' i i, fun i => hg.keepsAlexander hC' hC i i⟩,
      hh.keepsAlexander hC hC, hk.keepsAlexander hC' hC'⟩
  · rintro ⟨e, ⟨hf, hg⟩, hh, hk⟩
    exact ⟨hC, hC', glue (t := id) fun i => linear (e.hom.f i),
      glue (t := id) fun i => linear (e.inv.f i),
      glue (t := (· + 1)) fun i => linear (e.homotopyHomInvId.hom i (i + 1)),
      glue (t := (· + 1)) fun i => linear (e.homotopyInvHomId.hom i (i + 1)),
      ⟨hasMaslovDegree_glue add_zero hf, glue_comm e.hom⟩,
      ⟨hasMaslovDegree_glue add_zero hg, glue_comm e.inv⟩,
      ⟨hasMaslovDegree_glue (fun _ => rfl) fun i => hh i (i + 1), glue_homotopy _⟩,
      hasMaslovDegree_glue (fun _ => rfl) fun i => hk i (i + 1), glue_homotopy _⟩

end BigradedChainComplex

end FurtherNotions
