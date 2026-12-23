/-
Complex framings of the operators on weighted Sobolev spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestSections

/-!
# Complex framings with compact support

A unit vector field makes the pairs of a section and a 1-form a complex space.  An operator over a
cylinder can have the same framings on the weighted Sobolev spaces, for all small weights, and on
smooth sections.  Then it has the same complex framings there.  They exist if the operator is
complex linear.

## Main results

* `FurtherProofs.InstantonKnot.Official.isComplexFraming_iff_of_isFraming_iff`: smooth sections.
* `FurtherProofs.InstantonKnot.Official.exists_isComplexFraming_weightedSections`: existence.
* `FurtherProofs.InstantonKnot.Official.relSign_weightedSections_eq_one`: relative signs.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border relSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

/-- The index of the part `x` (real or imaginary) of the complex coordinate `a`. -/
private abbrev part {k : ℕ} (a : Fin k) (x : Fin 2) : Fin (k * 2) :=
  finProdFinEquiv (a, x)

private theorem divNat_part {k : ℕ} (a : Fin k) (x : Fin 2) : (part a x).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, x))

/-- A complex framing is a framing by a complex border. -/
private theorem isComplexFraming_iff_and {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {b : Border U T} {D : U → T} {J : U → U} {J' : T → T}
    {U₀ : Set U} {T₀ : Set T} {Q₀ : Set (U → ℝ)} : b.IsComplexFraming D J J' U₀ T₀ Q₀ ↔
      (∃ k l ψ Q N, b = .ofComplex J' k l ψ Q N ∧ ∀ u ∈ U₀, ∀ i, Q (J u) i = Complex.I * Q u i) ∧
        b.IsFraming D U₀ T₀ Q₀ := by
  simp only [Border.IsComplexFraming, ← and_assoc, exists_and_right]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {g : BifoldMetric A} {ξ : UnitField g}

/-- The complex structure on classes. -/
private theorem mapClass_pairI (u : FramePairPath A) :
    mapClass (fun u t => ξ.pairI (u t)) (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk fun t => ξ.pairI (u t) := by
  refine (Submodule.Quotient.eq _).2 fun i => ?_
  filter_upwards [(Submodule.Quotient.eq (nullPaths A)).1
    (Quotient.out_eq (Submodule.Quotient.mk u : SectionClass A)) i] with p hp
  have h1 : valueAt (Quotient.out (Submodule.Quotient.mk u : SectionClass A)) i p = valueAt u i p :=
    sub_eq_zero.1 hp
  obtain ⟨h2, h3⟩ := pairI_congr ξ (congrArg Prod.fst h1) (congrFun (congrArg Prod.snd h1))
  exact Prod.ext (sub_eq_zero.2 h2) (funext fun μ => sub_eq_zero.2 (h3 μ))

/-- Smooth sections are determined by their classes. -/
private theorem eq_of_mk_eq {u v : FramePairPath A} (hu : u ∈ weightedSections P)
    (hv : v ∈ weightedSections P)
    (h : (Submodule.Quotient.mk u : SectionClass A) = Submodule.Quotient.mk v) : u = v :=
  sub_eq_zero.1 (eq_zero_of_testForms ((weightedSubmodule (P := P)).sub_mem hu hv) fun _ hq =>
    ((isLinearMap_testForms hq).map_sub (⟨u, hu⟩ : weightedSubmodule (P := P)) ⟨v, hv⟩).trans
      (sub_eq_zero.2 (testForms_congr hq ((Submodule.Quotient.eq _).1 h))))

section Forms

variable {ε : ℝ} (h0 : ∀ q ∈ testForms A,
  (∀ u ∈ sobolevSpace P ε 1, q u.out = 0) ↔ ∀ u ∈ weightedSections P, q u = 0)

include h0

/-- An identity of forms after the complex structure holds on the Sobolev space if it holds on
smooth sections. -/
private theorem testForms_pairI_eq_iff {q r : FramePairPath A → ℝ} (hq : q ∈ testForms A)
    (hr : r ∈ testForms A) :
    (∀ u ∈ sobolevSpace P ε 1, q (mapClass (fun u t => ξ.pairI (u t)) u).out = r u.out) ↔
      ∀ u ∈ weightedSections P, q (fun t => ξ.pairI (u t)) = r u := by
  have h1 : (fun u => q (fun t => ξ.pairI (u t)) - r u) ∈ testForms A := by
    convert sub_mem (neg_mem (neg_comp_pairI_mem_testForms ξ hq)) hr using 1
    exact funext fun u => by simp
  refine (forall₂_congr fun u hu => ?_).trans ((h0 _ h1).trans
    (forall₂_congr fun u hu => sub_eq_zero))
  rw [sub_eq_zero, show q (mapClass (fun u t => ξ.pairI (u t)) u).out = q _ from
    testForms_congr hq ((Submodule.Quotient.eq _).1 (Quotient.out_eq _))]

/-- Functions are complex linear on the Sobolev space if they are so on smooth sections. -/
private theorem complexLinear_iff {l : ℕ} {Q : FramePairPath A → Fin l → ℂ}
    (h₁ : ∀ i, (fun u => (Q u i).re) ∈ testForms A)
    (h₂ : ∀ i, (fun u => (Q u i).im) ∈ testForms A) :
    (∀ u ∈ sobolevSpace P ε 1, ∀ i,
        Q (mapClass (fun u t => ξ.pairI (u t)) u).out i = Complex.I * Q u.out i) ↔
      ∀ u ∈ weightedSections P, ∀ i, Q (fun t => ξ.pairI (u t)) i = Complex.I * Q u i := by
  have h3 (i : Fin l) := testForms_pairI_eq_iff (ξ := ξ) h0 (h₁ i) (neg_mem (h₂ i))
  have h4 (i : Fin l) := testForms_pairI_eq_iff (ξ := ξ) h0 (h₂ i) (h₁ i)
  simp only [Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, zero_add, forall_and]
  exact and_congr ⟨fun h u hu i => (h3 i).1 (fun u hu => h u hu i) u hu,
    fun h u hu i => (h3 i).2 (fun u hu => h u hu i) u hu⟩
    ⟨fun h u hu i => (h4 i).1 (fun u hu => h u hu i) u hu,
      fun h u hu i => (h4 i).2 (fun u hu => h u hu i) u hu⟩

/-- The classes of a border are a complex border if the border is one. -/
private theorem exists_classBorder_eq_iff (ho : A.IsOriented)
    {b : Border (FramePairPath A) (FramePairPath A)} (hb : IsTestBorder P b) :
    (∃ k l ψ Q N, classBorder b = .ofComplex (mapClass fun u t => ξ.pairI (u t)) k l ψ Q N ∧
      ∀ u ∈ sobolevSpace P ε 1, ∀ i,
        Q (mapClass (fun u t => ξ.pairI (u t)) u) i = Complex.I * Q u i) ↔
      ∃ k l ψ Q N, b = .ofComplex (fun u t => ξ.pairI (u t)) k l ψ Q N ∧
        ∀ u ∈ weightedSections P, ∀ i, Q (fun t => ξ.pairI (u t)) i = Complex.I * Q u i := by
  constructor
  · rintro ⟨k, l, ψ', Q', N', h1, h2⟩
    obtain ⟨m, n, ψ, Q, N⟩ := b
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h1)
    obtain ⟨h3, h1⟩ := Prod.mk_inj.1 (eq_of_heq h1)
    obtain ⟨h4, rfl⟩ := Prod.mk_inj.1 h1
    replace h3 (j : Fin (k * 2)) : Submodule.Quotient.mk (ψ j) = if (j.modNat : ℕ) = 0 then
        ψ' j.divNat else mapClass (fun u t => ξ.pairI (u t)) (ψ' j.divNat) := congrFun h3 j
    replace h4 (u : SectionClass A) (i : Fin (l * 2)) : Q u.out i = if (i.modNat : ℕ) = 0 then
        (Q' u i.divNat).re else (Q' u i.divNat).im := congrFun (congrFun h4 u) i
    let Q₀ (u : FramePairPath A) (i : Fin l) : ℂ := ⟨Q u (part i 0), Q u (part i 1)⟩
    have h5 (u : SectionClass A) : Q' u = Q₀ u.out := funext fun i => Complex.ext
      (by simp [Q₀, h4, divNat_part]) (by simp [Q₀, h4, divNat_part])
    refine ⟨k, l, fun a => ψ (part a 0), Q₀, N', congrArg
      (fun x => (⟨k * 2, l * 2, x⟩ : Border (FramePairPath A) (FramePairPath A)))
        (Prod.ext (funext fun j => ?_) (Prod.ext (funext₂ fun u i => ?_) rfl)), ?_⟩
    · obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective j
      fin_cases x
      · simp [divNat_part]
      · have h6 : ψ (part a 1) = fun t => ξ.pairI (ψ (part a 0) t) :=
          eq_of_mk_eq (testSections_subset (hb.1 _))
            (testSections_subset (pairI_mem_testSections ho ξ (hb.1 (part a 0))))
              (by rw [← mapClass_pairI, h3, h3]; simp [divNat_part])
        simpa [divNat_part] using h6
    · obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective i
      fin_cases x <;> simp [divNat_part, Q₀]
    · exact (complexLinear_iff h0 (fun i => hb.2 (part i 0)) fun i => hb.2 (part i 1)).1
        fun u hu i => by simpa only [h5] using h2 u hu i
  · rintro ⟨k, l, ψ, Q, N, rfl, h⟩
    refine ⟨k, l, fun a => Submodule.Quotient.mk (ψ a), fun u => Q u.out, N, congrArg
      (fun x => (⟨k * 2, l * 2, x⟩ : Border (SectionClass A) (SectionClass A)))
        (Prod.ext (funext fun j => ?_) rfl), ?_⟩
    · change Submodule.Quotient.mk (ite _ _ _) = ite _ _ _
      split_ifs
      exacts [rfl, (mapClass_pairI _).symm]
    · refine (complexLinear_iff h0 (fun i => ?_) fun i => ?_).2 h
      · simpa [Border.ofComplex, Border.Q, divNat_part] using hb.2 (part i 0)
      · simpa [Border.ofComplex, Border.Q, divNat_part] using hb.2 (part i 1)

end Forms

variable {D : FramePairPath A → FramePairPath A} {b c : Border (FramePairPath A) (FramePairPath A)}

/-- **Complex framings** on the Sobolev spaces are complex framings on smooth sections if this holds
for framings. -/
theorem isComplexFraming_iff_of_isFraming_iff (ho : A.IsOriented)
    (h0 : ∀ (ε : ℝ), ∀ q ∈ testForms A,
      (∀ u ∈ sobolevSpace P ε 1, q u.out = 0) ↔ ∀ u ∈ weightedSections P, q u = 0)
    (hD : IsFraming P D b ↔ IsTestBorder P b ∧
      b.IsFraming D (weightedSections P) (weightedSections P) (testForms A)) :
    IsComplexFraming P D (fun u t => ξ.pairI (u t)) b ↔ IsTestBorder P b ∧
      b.IsComplexFraming D (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
        (weightedSections P) (weightedSections P) (testForms A) := by
  refine and_congr_right fun hb => ?_
  have h1 (ε : ℝ) := exists_classBorder_eq_iff (ξ := ξ) (h0 ε) ho hb
  simp only [isComplexFraming_iff_and, h1, eventually_and, eventually_const]
  exact and_congr_right fun _ => ⟨fun h2 => (hD.1 ⟨hb, h2⟩).2, fun h2 => (hD.2 ⟨hb, h2⟩).2⟩

variable (ξ) in
/-- The complex structure as a linear map. -/
private def pairIHom : FramePairPath A →ₗ[ℝ] FramePairPath A where
  toFun u t := ξ.pairI (u t)
  map_add' u v := funext fun t => by simpa using pairI_add_smul ξ (u t) (v t) 1
  map_smul' c u := funext fun t => by
    have h : ξ.pairI 0 = 0 := by simpa using pairI_add_smul ξ 0 0 1
    simpa [h] using pairI_add_smul ξ 0 (u t) c

variable (hξ : ∀ u ∈ weightedSections P, (fun t => ξ.pairI (u t)) ∈ weightedSections P ∧
    (fun t => ξ.pairI (ξ.pairI (u t))) = -u)
  (hD : IsLinearMap ℝ fun u : weightedSubmodule (P := P) => D u)
  (hJ : ∀ u ∈ weightedSections P, D (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (D u t))

include hξ hD hJ

/-- **Complex framings exist** if the operator is complex linear and has a framing. -/
theorem exists_isComplexFraming_weightedSections (ho : A.IsOriented) (hb : IsTestBorder P b)
    (hb' : b.IsFraming D (weightedSections P) (weightedSections P) (testForms A)) :
    ∃ c, IsTestBorder P c ∧ c.IsComplexFraming D (fun u t => ξ.pairI (u t))
      (fun u t => ξ.pairI (u t)) (weightedSections P) (weightedSections P) (testForms A) := by
  obtain ⟨c, hc, hc'⟩ := InstantonKnot.exists_isComplexFraming_of_mem (Ψ := testSubmodule P)
    (U := weightedSubmodule (P := P)) (J := pairIHom ξ) hb' hb.1 hD
    ((pairIHom ξ) ∘ₗ (weightedSubmodule (P := P)).subtype).isLinear (fun u hu => (hξ u hu).1)
    (fun u hu => (hξ u hu).2) (fun u hu => pairI_mem_testSections ho ξ hu) hJ
    (fun q hq => isLinearMap_testForms hq) (fun u hu => eq_zero_of_testForms hu)
    fun q hq => neg_comp_pairI_mem_testForms ξ hq
  exact ⟨c, ⟨hc', (isComplexFraming_iff_and.1 hc).2.2.1⟩, hc⟩

/-- **Two complex framings** of a complex linear operator have the relative sign one. -/
theorem relSign_weightedSections_eq_one
    (hb : b.IsComplexFraming D (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
      (weightedSections P) (weightedSections P) (testForms A))
    (hc : c.IsComplexFraming D (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
      (weightedSections P) (weightedSections P) (testForms A)) :
    relSign D (weightedSections P) (weightedSections P) (testForms A) b c = 1 :=
  FarFloer.Taubes.relSign_eq_one_of_isComplexFraming_of_mem (U0 := weightedSubmodule (P := P))
    (T0 := weightedSubmodule (P := P)) (JT := pairIHom ξ) hD (fun u hu => (hξ u hu).1) hJ
    (fun u hu => (hξ u hu).1) (fun u hu => (hξ u hu).2) hb hc
      (Border.IsFraming.index_eq (T0 := weightedSubmodule (P := P)) hD
        (isComplexFraming_iff_and.1 hb).2 (isComplexFraming_iff_and.1 hc).2)

end FurtherProofs.InstantonKnot.Official
