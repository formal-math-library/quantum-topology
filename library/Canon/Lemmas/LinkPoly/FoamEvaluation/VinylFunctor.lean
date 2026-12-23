/-
From generated bimodule maps to state spaces at zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylElementary
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorSpecial

/-!
# The trace quotient of a word and the state space of its web

Give to a word a web with rows for the invariant elements of its bimodule, and to the empty word
one whose row of the unit is that of a cup and that has a column reading off the top coefficient.
Suppose that the generated maps from and to the empty word have matrices between the colourings
that pair to symmetric polynomials and act on these rows as the maps act.  If these maps span the
trace quotient and detect its kernel, and its dimension is the number of colourings, then the
trace quotient is the state space at zero of the web, naturally and with the degrees.

* `GlFoam.Vinyl.generatedValues`: the invariant elements from generated maps.
* `GlFoam.Vinyl.WordRows`: a web with rows for a word, `GlFoam.Vinyl.WordRows.IsRealised`: a
  matrix for a map, `GlFoam.Vinyl.WordRows.IsFoamRows`: the hypotheses.
* `GlFoam.Vinyl.WordRows.traceClass`: the class of an element, and
  `GlFoam.Vinyl.WordRows.exists_traceEquiv`: the isomorphism.
* `GlFoam.Vinyl.WordRows.apply_traceMap`, `GlFoam.Vinyl.WordRows.map_tracePart`: naturality and
  degrees.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Vinyl

variable {N k : ℕ}

/-- The unit of the bimodule of the empty word. -/
noncomputable def unitElement (k : ℕ) : invariants (bottSamelson k []) :=
  ⟨toPolynomial.symm 1, mem_invariants.2 fun p => by
    refine toPolynomial.injective ?_
    show fold k (X (.inl p)) * _ = fold k (X (.inr p)) * _
    simp [fold]⟩

/-- The invariant elements that come from the unit by generated maps. -/
noncomputable def generatedValues (k : ℕ) (v : List ℕ) :
    Submodule ℚ (invariants (bottSamelson k v)) :=
  Submodule.span ℚ {m | ∃ f : bottSamelson k [] →ₗ[Sides k] bottSamelson k v,
    Generated k f ∧ f (unitElement k).1 = m.1}

/-- A map on the invariant elements. -/
noncomputable def invariantsMap {v v' : List ℕ}
    (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v') :
    invariants (bottSamelson k v) →ₗ[Sides k] invariants (bottSamelson k v') :=
  f.restrict fun _ => map_mem_invariants f

/-- The map of invariant elements is the map of their underlying elements. -/
@[simp]
theorem invariantsMap_coe {v v' : List ℕ}
    (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v') (m : invariants (bottSamelson k v)) :
    (invariantsMap f m).1 = f m.1 := rfl

/-- Generated maps keep the generated values. -/
theorem invariantsMap_mem_generatedValues {v v' : List ℕ}
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'} (hf : Generated k f)
    {m : invariants (bottSamelson k v)} (hm : m ∈ generatedValues k v) :
    invariantsMap f m ∈ generatedValues k v' := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨g, hg, hgm⟩ := hm
    exact Submodule.subset_span ⟨f.comp g, hg.comp hf, congrArg f hgm⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul q x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ q hx

/-- Only the top degree has a top coefficient. -/
theorem topCoefficient_eq_zero {D : ℤ} {x : bottSamelson k []}
    (hx : x ∈ homogeneousPart [] D) (hD : D ≠ ((2 * (k * (N - 1)) : ℕ) : ℤ)) :
    topCoefficient N k x = 0 := by
  rw [mem_homogeneousPart_nil, Soergel.polyPiece, mem_weightedHomogeneousSubmodule] at hx
  refine not_not.1 fun h => hD ?_
  rw [← hx h]
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  ring

/-- A sum of homogeneous elements that has one degree is its component of that degree. -/
theorem eq_of_sum_mem {V : Type*} [AddCommGroup V] [Module ℚ V] {Q : ℤ → Submodule ℚ V}
    (hQ : iSupIndep Q) {s : Finset ℤ} (f : ℤ → V) {d o : ℤ} (hf : ∀ D, f D ∈ Q (D - o))
    (hs : ∀ D ∉ s, f D = 0) (hy : ∑ D ∈ s, f D ∈ Q d) : ∑ D ∈ s, f D = f (d + o) := by
  have hd : f (d + o) ∈ Q d := by simpa using hf (d + o)
  refine sub_eq_zero.1 (Submodule.disjoint_def.1 (hQ d) _ (sub_mem hy hd) ?_)
  rcases Decidable.em (d + o ∈ s) with h | h
  · rw [← Finset.add_sum_erase _ _ h, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun D hD => Submodule.mem_iSup_of_mem (D - o)
      (Submodule.mem_iSup_of_mem (by have := Finset.ne_of_mem_erase hD; omega) (hf D))
  · rw [hs _ h, sub_zero]
    exact Submodule.sum_mem _ fun D hD => Submodule.mem_iSup_of_mem (D - o)
      (Submodule.mem_iSup_of_mem (by
        have : D ≠ d + o := fun e => h (e ▸ hD)
        omega) (hf D))

/-- A web with rows for the invariant elements of the bimodule of a word. -/
structure WordRows (N k : ℕ) (v : List ℕ) where
  /-- The web. -/
  web : PlaneWeb
  /-- It has dual families. -/
  hasDualFamilies : HasDualFamilies N web
  /-- The row of an invariant element. -/
  row : invariants (bottSamelson k v) →ₗ[ℚ] ColouringFunction N web

namespace WordRows

variable {v v' v'' : List ℕ}

/-- The map shifts the degrees by `s` and a matrix of degree `s` acts on the rows as it does. -/
def IsRealised (Φ : WordRows N k v) (Φ' : WordRows N k v')
    (f : bottSamelson k v →ₗ[Sides k] bottSamelson k v') (s : ℤ) : Prop :=
  (∀ D, ∀ m ∈ homogeneousPart v D, f m ∈ homogeneousPart v' (D + s)) ∧
    ∃ M, IsMatrixOfDegree s M ∧
      ∀ m, Φ'.row (invariantsMap f m) = Matrix.vecMul (Φ.row m) M

/-- The identity is realised. -/
theorem isRealised_id (Φ : WordRows N k v) :
    Φ.IsRealised Φ (LinearMap.id : bottSamelson k v →ₗ[Sides k] bottSamelson k v) 0 :=
  ⟨fun D m hm => by rw [add_zero]; exact hm, 1, .one, fun m => by
    rw [Matrix.vecMul_one]
    rfl⟩

/-- Composites are realised. -/
theorem IsRealised.comp {Φ : WordRows N k v} {Φ' : WordRows N k v'} {Φ'' : WordRows N k v''}
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'}
    {g : bottSamelson k v' →ₗ[Sides k] bottSamelson k v''} {s t : ℤ}
    (hf : Φ.IsRealised Φ' f s) (hg : Φ'.IsRealised Φ'' g t) :
    Φ.IsRealised Φ'' (g.comp f) (s + t) := by
  obtain ⟨hfd, M, hM, hfr⟩ := hf
  obtain ⟨hgd, M', hM', hgr⟩ := hg
  refine ⟨fun D m hm => ?_, M * M', hM.mul hM' Φ'.hasDualFamilies, fun m => ?_⟩
  · rw [← add_assoc]
    exact hgd _ _ (hfd D m hm)
  · rw [← Matrix.vecMul_vecMul, ← hfr, ← hgr]
    rfl

/-- The rows are those of foams: the unit has the row of a cup, a column reads off the top
coefficient, and the generated maps from and to the empty word are realised. -/
structure IsFoamRows (Φ₀ : WordRows N k []) (Φ : WordRows N k v) : Prop where
  /-- The row of the unit. -/
  cup : Φ₀.row (unitElement k) ∈ rowsOfDegree N Φ₀.web (-(((N : ℤ) - 1) * k))
  /-- The column of the cap. -/
  cap : ∃ κ ∈ columnsOfDegree N Φ₀.web (-(((N : ℤ) - 1) * k)),
    ∀ m : invariants (bottSamelson k []), ∃ s, symPolyMap N s = Φ₀.row m ⬝ᵥ κ ∧
      evalZero N ℚ s = topCoefficient N k m.1
  /-- The matrices of the maps from the empty word. -/
  realised_from : ∀ f : bottSamelson k [] →ₗ[Sides k] bottSamelson k v,
    Generated k f → ∃ s, Φ₀.IsRealised Φ f s
  /-- The matrices of the maps to the empty word. -/
  realised_to : ∀ g : bottSamelson k v →ₗ[Sides k] bottSamelson k [],
    Generated k g → ∃ s, Φ.IsRealised Φ₀ g s

/-- The generated values of degree `D` with rows of the shifted degree. -/
noncomputable def gradedValues (Φ : WordRows N k v) (D : ℤ) :
    Submodule ℚ (invariants (bottSamelson k v)) :=
  generatedValues k v ⊓
    ((homogeneousPart v D).comap ((invariants (bottSamelson k v)).subtype.restrictScalars ℚ) ⊓
      (rowsOfDegree N Φ.web (D - ((N : ℤ) - 1) * k)).comap Φ.row)

variable {Φ₀ : WordRows N k []} {Φ : WordRows N k v} (hΦ : IsFoamRows Φ₀ Φ)

/-- The unit has degree zero. -/
theorem unitElement_mem_homogeneousPart :
    (unitElement k).1 ∈ homogeneousPart (k := k) [] 0 := by
  rw [mem_homogeneousPart_nil]
  show toPolynomial (k := k) (toPolynomial.symm 1) ∈ _
  rw [AddEquiv.apply_symm_apply]
  exact Soergel.one_mem_polyPiece ℚ k

include hΦ

/-- The generated values are spanned by elements of one degree with rows of the shifted degree. -/
theorem generatedValues_le : generatedValues k v ≤ ⨆ D : ℤ, Φ.gradedValues D := by
  refine Submodule.span_le.2 fun m hm => ?_
  obtain ⟨f, hf, hfm⟩ := hm
  obtain ⟨s, hfd, M, hM, hfr⟩ := hΦ.realised_from f hf
  refine Submodule.mem_iSup_of_mem s ⟨Submodule.subset_span ⟨f, hf, hfm⟩, ?_, ?_⟩
  · show m.1 ∈ homogeneousPart v s
    rw [← hfm, ← zero_add s]
    exact hfd 0 _ unitElement_mem_homogeneousPart
  · show Φ.row m ∈ rowsOfDegree N Φ.web _
    obtain rfl : invariantsMap f (unitElement k) = m := Subtype.ext hfm
    rw [hfr, sub_eq_neg_add]
    exact hM.vecMul_mem Φ.hasDualFamilies hΦ.cup

/-- The rows of generated values are rows of foams. -/
theorem row_mem_allRows {m : invariants (bottSamelson k v)}
    (hm : m ∈ generatedValues k v) : Φ.row m ∈ allRows N Φ.web :=
  (generatedValues_le hΦ).trans (iSup_le fun _ => inf_le_right.trans (inf_le_right.trans
    (Submodule.comap_mono rowsOfDegree_le_allRows))) hm

/-- The class at zero of the web of a generated value. -/
noncomputable def traceClass : generatedValues k v →ₗ[ℚ] StateSpace.AtZero N ℚ Φ.web :=
  (specialClass N Φ.web).comp
    (Φ.row.restrict fun _ hm => row_mem_allRows hΦ hm)

/-- Detection carries the zero classes into the kernel of the pairing. -/
theorem mem_pairingKernel_of_traceClass_eq_zero
    (hdetect : ∀ m : invariants (bottSamelson k v),
      (∀ g : bottSamelson k v →ₗ[Sides k] bottSamelson k [], Generated k g →
        topCoefficient N k (g m.1) = 0) → m ∈ pairingKernel N (bottSamelson k v))
    {m : generatedValues k v} (hm : traceClass hΦ m = 0) :
    m.1 ∈ pairingKernel N (bottSamelson k v) := by
  refine hdetect _ fun g hg => ?_
  obtain ⟨κ, hκ, hcap⟩ := hΦ.cap
  obtain ⟨t, -, M, hM, hgr⟩ := hΦ.realised_to g hg
  obtain ⟨w, hw, hwe⟩ := hM.mulVec_mem Φ.hasDualFamilies hκ
  obtain ⟨s, hs, hs0⟩ := hcap (invariantsMap g m.1)
  rw [← invariantsMap_coe, ← hs0]
  refine (specialClass_eq_zero_iff Φ.hasDualFamilies _).1 hm _ w hw s ?_
  rw [hs, hgr, ← Matrix.dotProduct_mulVec, ← hwe]
  rfl

/-- **The isomorphism.**  If the generated values span the trace quotient, generated maps detect
its kernel and its dimension is the number of colourings, it is the state space at zero. -/
theorem exists_traceEquiv
    (hspan : ∀ x : traceQuotient N (bottSamelson k v),
      ∃ m ∈ generatedValues k v, Submodule.Quotient.mk m = x)
    (hdetect : ∀ m : invariants (bottSamelson k v),
      (∀ g : bottSamelson k v →ₗ[Sides k] bottSamelson k [], Generated k g →
        topCoefficient N k (g m.1) = 0) → m ∈ pairingKernel N (bottSamelson k v))
    (hrank : Module.finrank ℚ (traceQuotient N (bottSamelson k v)) =
      (Φ.web.colourings N).card) :
    ∃ T : traceQuotient N (bottSamelson k v) ≃ₗ[ℚ] StateSpace.AtZero N ℚ Φ.web,
      ∀ m : generatedValues k v, T (Submodule.Quotient.mk m.1) = traceClass hΦ m := by
  have hfin := Φ.hasDualFamilies.finiteDimensional_specialStateSpace
  set F := traceClass hΦ
  let G : generatedValues k v →ₗ[ℚ] traceQuotient N (bottSamelson k v) :=
    ((pairingKernel N (bottSamelson k v)).mkQ.restrictScalars ℚ).comp
      (generatedValues k v).subtype
  have hG : Function.Surjective G := fun x => by
    obtain ⟨m, hm, hmx⟩ := hspan x
    exact ⟨⟨m, hm⟩, hmx⟩
  have hle : LinearMap.ker F ≤ LinearMap.ker G := fun m hm => by
    show Submodule.Quotient.mk m.1 = 0
    exact (Submodule.Quotient.mk_eq_zero _).2
      (mem_pairingKernel_of_traceClass_eq_zero hΦ hdetect hm)
  let H : LinearMap.range F →ₗ[ℚ] traceQuotient N (bottSamelson k v) :=
    ((LinearMap.ker F).liftQ G hle).comp F.quotKerEquivRange.symm.toLinearMap
  have hHF : ∀ m, H ⟨F m, LinearMap.mem_range_self F m⟩ = G m := fun m => by
    have e : F.quotKerEquivRange.symm ⟨F m, LinearMap.mem_range_self F m⟩ =
        Submodule.Quotient.mk m := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [H, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
    rfl
  have hH : Function.Surjective H := fun x => by
    obtain ⟨m, rfl⟩ := hG x
    exact ⟨_, hHF m⟩
  have : FiniteDimensional ℚ (traceQuotient N (bottSamelson k v)) :=
    Module.Finite.of_surjective H hH
  have htop : LinearMap.range F = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [Φ.hasDualFamilies.finrank_specialStateSpace, ← hrank]
    exact LinearMap.finrank_le_finrank_of_surjective hH
  let e : StateSpace.AtZero N ℚ Φ.web ≃ₗ[ℚ] LinearMap.range F :=
    (LinearEquiv.ofTop _ htop).symm
  have hdim : Module.finrank ℚ (StateSpace.AtZero N ℚ Φ.web) =
      Module.finrank ℚ (traceQuotient N (bottSamelson k v)) := by
    rw [Φ.hasDualFamilies.finrank_specialStateSpace, hrank]
  have hS : Function.Surjective (H.comp e.toLinearMap) := hH.comp e.surjective
  refine ⟨(LinearEquiv.ofBijective (H.comp e.toLinearMap)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hS, hS⟩).symm,
    fun m => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  exact (hHF m).symm

omit hΦ in
/-- **Naturality.**  A generated map whose rows a matrix gives up to a scalar corresponds to the
map of the matrix times the scalar. -/
theorem apply_traceMap (hΦ : IsFoamRows Φ₀ Φ) {Φ₀' : WordRows N k []} {Φ' : WordRows N k v'}
    (hΦ' : IsFoamRows Φ₀' Φ')
    (hspan : ∀ x : traceQuotient N (bottSamelson k v),
      ∃ m ∈ generatedValues k v, Submodule.Quotient.mk m = x)
    {T : traceQuotient N (bottSamelson k v) ≃ₗ[ℚ] StateSpace.AtZero N ℚ Φ.web}
    (hT : ∀ m : generatedValues k v, T (Submodule.Quotient.mk m.1) = traceClass hΦ m)
    {T' : traceQuotient N (bottSamelson k v') ≃ₗ[ℚ] StateSpace.AtZero N ℚ Φ'.web}
    (hT' : ∀ m : generatedValues k v', T' (Submodule.Quotient.mk m.1) = traceClass hΦ' m)
    {f : bottSamelson k v →ₗ[Sides k] bottSamelson k v'} (hf : Generated k f) {s : ℤ} {c : ℚ}
    {M : Matrix {γ // γ ∈ Φ.web.colourings N} {γ // γ ∈ Φ'.web.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ))}
    (hM : IsMatrixOfDegree s M)
    (hfM : ∀ m, Φ'.row (invariantsMap f m) = c • Matrix.vecMul (Φ.row m) M)
    (x : traceQuotient N (bottSamelson k v)) :
    T' (traceMap N f x) =
      c • specialMatrixMap hM Φ.hasDualFamilies Φ'.hasDualFamilies (T x) := by
  obtain ⟨m, hm, rfl⟩ := hspan x
  rw [hT ⟨m, hm⟩, traceMap_mk]
  refine (hT' ⟨invariantsMap f m, invariantsMap_mem_generatedValues hf hm⟩).trans ?_
  show specialClass N Φ'.web _ =
    c • specialMatrixMap hM _ _ (specialClass N Φ.web _)
  rw [specialMatrixMap_specialClass, ← map_smul]
  exact congrArg _ (Subtype.ext (hfM m))

/-- A graded value has a class of its degree. -/
theorem apply_mk_mem_partAtZero
    {T : traceQuotient N (bottSamelson k v) ≃ₗ[ℚ] StateSpace.AtZero N ℚ Φ.web}
    (hT : ∀ m : generatedValues k v, T (Submodule.Quotient.mk m.1) = traceClass hΦ m) {D : ℤ}
    {a : invariants (bottSamelson k v)} (ha : a ∈ Φ.gradedValues D) :
    T (Submodule.Quotient.mk a) ∈
      StateSpace.partAtZero N ℚ Φ.web (D - ((N : ℤ) - 1) * k) := by
  rw [hT ⟨a, ha.1⟩]
  exact specialClass_mem_partAtZero ha.2.2

/-- An invariant element of one degree is, up to the kernel, a generated value of that degree. -/
theorem exists_gradedValue
    (hspan : ∀ x : traceQuotient N (bottSamelson k v),
      ∃ m ∈ generatedValues k v, Submodule.Quotient.mk m = x)
    (hdetect : ∀ m : invariants (bottSamelson k v),
      (∀ g : bottSamelson k v →ₗ[Sides k] bottSamelson k [], Generated k g →
        topCoefficient N k (g m.1) = 0) → m ∈ pairingKernel N (bottSamelson k v))
    {j : ℤ} {a : invariants (bottSamelson k v)} (ha : a.1 ∈ homogeneousPart v j) :
    ∃ z ∈ Φ.gradedValues j,
      (Submodule.Quotient.mk z : traceQuotient N (bottSamelson k v)) = Submodule.Quotient.mk a := by
  obtain ⟨m, hm, hmx⟩ := hspan (Submodule.Quotient.mk a)
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp (Φ.gradedValues) _).1
    (generatedValues_le hΦ hm)
  refine ⟨c j, hc j, ?_⟩
  have hzero : ∀ D, D ≠ j → c D ∈ pairingKernel N (bottSamelson k v) := fun D hD => by
    refine hdetect _ fun g hg => ?_
    obtain ⟨t, hgd, -⟩ := hΦ.realised_to g hg
    by_cases hDt : D + t = ((2 * (k * (N - 1)) : ℕ) : ℤ)
    · let φ : invariants (bottSamelson k v) →+ ℚ :=
        (topCoefficient N k).comp (g.toAddMonoidHom.comp (Submodule.subtype _).toAddMonoidHom)
      have hvanish : ∀ E, E + t ≠ ((2 * (k * (N - 1)) : ℕ) : ℤ) →
          ∀ y : invariants (bottSamelson k v), y.1 ∈ homogeneousPart v E → φ y = 0 :=
        fun E hE y hy => topCoefficient_eq_zero (hgd E _ hy) hE
      have hker : φ (c.sum (fun _ z => z) - a) = 0 :=
        ((Submodule.Quotient.eq _).1 hmx) (g : bottSamelson k v →ₗ[Sides k] regular k)
      rw [map_sub, hvanish j (by omega) a ha, sub_zero, map_finsuppSum,
        Finsupp.sum_eq_single D (fun E _ hE => hvanish E (by omega) _ (hc E).2.1)
          (fun _ => map_zero φ)] at hker
      exact hker
    · exact topCoefficient_eq_zero (hgd D _ (hc D).2.1) hDt
  rw [← hmx]
  show (pairingKernel N (bottSamelson k v)).mkQ (c j) =
    (pairingKernel N (bottSamelson k v)).mkQ (c.sum fun _ z => z)
  rw [map_finsuppSum]
  refine Eq.symm ?_
  refine Finsupp.sum_eq_single j (fun D _ hD => ?_) fun _ => map_zero _
  exact (Submodule.Quotient.mk_eq_zero _).2 (hzero D hD)

/-- The classes of one degree come from generated values of that degree. -/
theorem exists_gradedValue_of_mem_partAtZero
    (hspan : ∀ x : traceQuotient N (bottSamelson k v),
      ∃ m ∈ generatedValues k v, Submodule.Quotient.mk m = x)
    {T : traceQuotient N (bottSamelson k v) ≃ₗ[ℚ] StateSpace.AtZero N ℚ Φ.web}
    (hT : ∀ m : generatedValues k v, T (Submodule.Quotient.mk m.1) = traceClass hΦ m) {d : ℤ}
    {y : StateSpace.AtZero N ℚ Φ.web} (hy : y ∈ StateSpace.partAtZero N ℚ Φ.web d) :
    ∃ z ∈ Φ.gradedValues (d + ((N : ℤ) - 1) * k), T (Submodule.Quotient.mk z) = y := by
  obtain ⟨x, rfl⟩ := T.surjective y
  obtain ⟨m, hm, rfl⟩ := hspan x
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp (Φ.gradedValues) _).1
    (generatedValues_le hΦ hm)
  refine ⟨c (d + ((N : ℤ) - 1) * k), hc _, ?_⟩
  have hsum : T (Submodule.Quotient.mk (c.sum fun _ z => z)) =
      ∑ D ∈ c.support, T (Submodule.Quotient.mk (c D)) := by
    rw [Finsupp.sum, ← Submodule.mkQ_apply, map_sum, map_sum]
    rfl
  rw [hsum] at hy ⊢
  refine (eq_of_sum_mem Φ.hasDualFamilies.iSupIndep_partAtZero
    (fun D => T (Submodule.Quotient.mk (c D)))
    (fun D => apply_mk_mem_partAtZero hΦ hT (hc D)) (fun D hD => ?_) hy).symm
  rw [Finsupp.notMem_support_iff.1 hD, Submodule.Quotient.mk_zero, map_zero]

/-- **The degrees.** -/
theorem map_tracePart
    (hspan : ∀ x : traceQuotient N (bottSamelson k v),
      ∃ m ∈ generatedValues k v, Submodule.Quotient.mk m = x)
    (hdetect : ∀ m : invariants (bottSamelson k v),
      (∀ g : bottSamelson k v →ₗ[Sides k] bottSamelson k [], Generated k g →
        topCoefficient N k (g m.1) = 0) → m ∈ pairingKernel N (bottSamelson k v))
    {T : traceQuotient N (bottSamelson k v) ≃ₗ[ℚ] StateSpace.AtZero N ℚ Φ.web}
    (hT : ∀ m : generatedValues k v, T (Submodule.Quotient.mk m.1) = traceClass hΦ m) (d : ℤ) :
    (tracePart N v d).map T.toLinearMap = StateSpace.partAtZero N ℚ Φ.web d := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨z, hz, hza⟩ := exists_gradedValue hΦ hspan hdetect ha
    show T (Submodule.Quotient.mk a) ∈ _
    rw [← hza]
    have := apply_mk_mem_partAtZero hΦ hT hz
    rwa [add_sub_cancel_right] at this
  · obtain ⟨z, hz, hzy⟩ := exists_gradedValue_of_mem_partAtZero hΦ hspan hT hy
    exact ⟨_, Submodule.mem_map_of_mem
      (f := (pairingKernel N (bottSamelson k v)).mkQ.restrictScalars ℚ) hz.2.1, hzy⟩

end WordRows

end Vinyl

end GlFoam
