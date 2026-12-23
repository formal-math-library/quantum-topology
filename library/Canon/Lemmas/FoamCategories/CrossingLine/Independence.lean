/-
The differentials of a crossing are unique up to homotopy and scalars.
-/
import Canon.Lemmas.FoamCategories.Comparison.CrossingFamilies
import Canon.Lemmas.FoamCategories.Comparison.CrossingUnique
import Canon.Lemmas.FoamCategories.CrossingLine.ClosedMiddle
import Canon.Lemmas.FoamCategories.CrossingLine.SquareModules
import Canon.Lemmas.FoamCategories.Comparison.SplitTrace

/-!
# The differentials of a crossing are unique up to homotopy and scalars

The cochains of a resolution of a crossing with values in the module of a neighbouring one are
concentrated at the empty set: the resolution is cut at its middle, and the neighbour is read
with its rungs in the other order.  So every morphism of a step is homotopic to one that does not
lower sizes, these form a line, and the homology of a diagram is that of any differentials at its
crossings.

## Main results

* `FoamCat.hasConcentratedCochains_crossingWeb`: the concentration.
* `FoamCat.exists_atLeast_homotopic`: **the morphism that does not lower sizes**.
* `FoamCat.ColouredKR.nonempty_totalHomology_equiv_of_differentials`: **independence**.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

/-- A ring map with dual bases makes its target free. -/
theorem HasDualBases.free {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (h : HasDualBases φ) :
    letI := φ.toAlgebra
    Module.Free R S := by
  let _ := φ.toAlgebra
  obtain ⟨ι, _, _, ε, u, v, hlin, hrec, hdual⟩ := h
  let εR : S →ₗ[R] R :=
    { ε with map_smul' := fun r f => hlin r f }
  exact (exists_casimir_of_dualBases εR u v hrec hdual).1

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col} {k : Type} [CommRing k] {N : ℕ}
  {f g : W.Space k →ₗ[k] W'.Space k} {j : ℤ}

/-- Differences of null-homotopic maps are null-homotopic. -/
theorem IsNullHomotopic.sub (hf : IsNullHomotopic N f j) (hg : IsNullHomotopic N g j) :
    IsNullHomotopic N (f - g) j := by
  obtain ⟨h, hlin, hhom, rfl⟩ := hf
  obtain ⟨h', hlin', hhom', rfl⟩ := hg
  exact ⟨h - h', fun q x => by simp [hlin q x, hlin' q x, smul_sub],
    fun ε i x hx => sub_mem (hhom ε i x hx) (hhom' ε i x hx), by
    simp only [LinearMap.sub_comp, LinearMap.comp_sub]; abel⟩

/-- Multiples of null-homotopic maps are null-homotopic. -/
theorem IsNullHomotopic.smul (hf : IsNullHomotopic N f j) (c : k) :
    IsNullHomotopic N (c • f) j := by
  obtain ⟨h, hlin, hhom, rfl⟩ := hf
  exact ⟨c • h, fun q x => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hlin q x, smul_comm],
    fun ε i x hx => Submodule.smul_mem _ c (hhom ε i x hx), by
    rw [smul_add, LinearMap.smul_comp, LinearMap.comp_smul]⟩

/-- The zero map is null-homotopic. -/
theorem isNullHomotopic_zero : IsNullHomotopic N (0 : W.Space k →ₗ[k] W'.Space k) j :=
  ⟨0, fun q x => by simp, fun ε i x _ => Submodule.zero_mem _, by simp⟩

end MarkedWeb

/-- A crossing with a step has no colour zero. -/
theorem CrossingStep.pos {a b : ℕ} {t t' : CrossingState a b} {positive : Bool}
    (h : CrossingStep positive t t') : 0 < a ∧ 0 < b := by
  have := Nat.lt_succ_iff.1 t.1.isLt
  have := Nat.lt_succ_iff.1 t'.1.isLt
  have := t.2
  have := t'.2
  unfold CrossingStep at h
  cases positive <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;> omega

section Step

variable {k : Type} [Field k] [CharZero k] {a b N : ℕ} {t t' : CrossingState a b}

omit [CharZero k] in
/-- A morphism homotopic to one that is not null-homotopic is not null-homotopic. -/
theorem not_isNullHomotopic_of_sub {f g : (crossingWeb a b t).Space k →ₗ[k]
    (crossingWeb a b t').Space k} (hfg : MarkedWeb.IsNullHomotopic N (f - g) 1)
    (hf : ¬ MarkedWeb.IsNullHomotopic N f 1) : ¬ MarkedWeb.IsNullHomotopic N g 1 := fun hg =>
  hf (by
    convert hfg.sub ((MarkedWeb.isNullHomotopic_zero (k := k)).sub hg) using 1
    exact LinearMap.ext fun x => by simp)

/-- Concentration passes from the cut web to the web. -/
theorem hasConcentratedCochains_of_cutWeb (N : ℕ) {M : Type} [AddCommGroup M]
    [Module (MvPolynomial (Σ c, Fin (cornerColour a b c)) k) M]
    (h : letI := (cutInclusion t k).toRingHom.toAlgebra
      Koszul.HasConcentratedCochains (MvPolynomial (Σ c, Fin (cornerColour a b c)) k)
        ((cutWeb a b t).rowLeft k N) ((cutWeb a b t).rowRight k) M) :
    letI := ((crossingWeb a b t).boundaryInclusion k).toRingHom.toAlgebra
    Koszul.HasConcentratedCochains (MvPolynomial (Σ c, Fin (cornerColour a b c)) k)
      ((crossingWeb a b t).rowLeft k N) ((crossingWeb a b t).rowRight k) M := by
  let _ := (cutInclusion t k).toRingHom.toAlgebra
  let _ := ((crossingWeb a b t).boundaryInclusion k).toRingHom.toAlgebra
  have : Module.Free (MvPolynomial (Σ c, Fin (cornerColour a b c)) k)
      (MvPolynomial (crossingWeb a b t).Var k) := (crossingWeb a b t).free_boundary k
  have : Module.Free (MvPolynomial (Σ c, Fin (cornerColour a b c)) k)
      (MvPolynomial (cutWeb a b t).Var k) := (hasDualBases_cutInclusion t).free
  obtain ⟨e, he⟩ := exists_cutQuotientEquiv (K := k) t
  refine h.of_quotientEquiv (w := cornerPotential a b k N) (isExact_crossingWeb t)
    (isExact_cutWeb t) (sum_rowLeft_mul_rowRight_crossingWeb N t)
    (sum_rowLeft_mul_rowRight_cutWeb t N) (LinearEquiv.ofBijective
      { toFun := e, map_add' := e.map_add, map_smul' := fun r x => ?_ } e.bijective)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  show e (Ideal.Quotient.mk _ ((crossingWeb a b t).boundaryInclusion k r * x)) =
    Ideal.Quotient.mk _ (cutInclusion t k r) * e (Ideal.Quotient.mk _ x)
  rw [map_mul, map_mul, he, cutSegments_boundaryInclusion]

/-- **The cochains of a resolution with values in a neighbouring one are concentrated.** -/
theorem hasConcentratedCochains_crossingWeb {positive : Bool} (h : CrossingStep positive t t')
    (N : ℕ) :
    letI := ((crossingWeb a b t).boundaryInclusion k).toRingHom.toAlgebra
    letI := ((crossingWeb a b t').boundaryInclusion k).toRingHom.toAlgebra
    Koszul.HasConcentratedCochains (MvPolynomial (crossingWeb a b t).BoundaryVar k)
      ((crossingWeb a b t).rowLeft k N) ((crossingWeb a b t).rowRight k)
      (MvPolynomial (crossingWeb a b t').Var k ⧸
        Ideal.span (Set.range ((crossingWeb a b t').rowRight k))) := by
  let _ := ((crossingWeb a b t).boundaryInclusion k).toRingHom.toAlgebra
  let _ := ((crossingWeb a b t').boundaryInclusion k).toRingHom.toAlgebra
  obtain ⟨ha, hb⟩ := h.pos
  let cc := mirrorState t'
  let ι := (((crossingWeb b a cc).boundaryInclusion k).comp
    (ColouredKR.boundaryAt k mirrorCorner (cornerColour_mirrorCorner a b))).toRingHom
  obtain ⟨e, he⟩ := exists_squareModuleEquiv (k := k) ha hb t'
  let _ := ((Ideal.Quotient.mk (Ideal.span (Set.range ((crossingWeb b a cc).rowRight k)))).comp
    ι).toAlgebra
  have hM : Koszul.HasConcentratedCochains (MvPolynomial (Σ c, Fin (cornerColour a b c)) k)
      ((crossingWeb a b t).rowLeft k N) ((crossingWeb a b t).rowRight k)
      (MvPolynomial (crossingWeb b a cc).Var k ⧸
        Ideal.span (Set.range ((crossingWeb b a cc).rowRight k))) :=
    hasConcentratedCochains_of_cutWeb N (by
      let _ := (cutInclusion t k).toRingHom.toAlgebra
      refine hasConcentratedCochains_cutWeb t cc N (fun r => rfl) (fun z => ?_) (fun j => ?_)
        (fun j => ?_) (fun j => ?_) fun j => ?_
      all_goals
        show Ideal.Quotient.mk _ (ι _) = _
        simp [ι, ColouredKR.boundaryAt, MarkedWeb.boundaryInclusion]
        try rfl)
  refine hM.congr (LinearEquiv.symm
    { e with
      map_smul' := fun r x => ?_ })
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact he r x

/-- **Every morphism between two resolutions of a crossing is homotopic to one that does not
lower sizes.** -/
theorem exists_atLeast_homotopic {positive : Bool} (h : CrossingStep positive t t') {j : ℤ}
    {f : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hf : MarkedWeb.IsMorphism N f j) :
    ∃ g : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k,
      MarkedWeb.IsMorphism N g j ∧ (∀ i x, Koszul.InCard i x → Koszul.AtLeast i (g x)) ∧
        MarkedWeb.IsNullHomotopic N (f - g) j :=
  MarkedWeb.exists_isMorphism_atLeast (isExact_crossingWeb t')
    (sum_rowLeft_mul_rowRight_crossingWeb N t) (sum_rowLeft_mul_rowRight_crossingWeb N t')
    (hasConcentratedCochains_crossingWeb h N) hf

/-- **The morphisms of degree one of a step form a line up to homotopy.** -/
theorem exists_unit_sub_smul_isNullHomotopic_of_isMorphism {positive : Bool}
    (h : CrossingStep positive t t')
    {f g : (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hf : MarkedWeb.IsMorphism N f 1) (hg : MarkedWeb.IsMorphism N g 1)
    (hfN : a + t.1 ≤ N → a + t'.1 ≤ N → ¬ MarkedWeb.IsNullHomotopic N f 1)
    (hgN : a + t.1 ≤ N → a + t'.1 ≤ N → ¬ MarkedWeb.IsNullHomotopic N g 1) :
    ∃ c : kˣ, MarkedWeb.IsNullHomotopic N (f - (c : k) • g) 1 := by
  obtain ⟨f', hf', hf'', hff⟩ := exists_atLeast_homotopic h hf
  obtain ⟨g', hg', hg'', hgg⟩ := exists_atLeast_homotopic h hg
  obtain ⟨c, hc⟩ := exists_unit_sub_smul_isNullHomotopic h hf' hf'' hg' hg''
    (fun h₁ h₂ => not_isNullHomotopic_of_sub hff (hfN h₁ h₂))
    (fun h₁ h₂ => not_isNullHomotopic_of_sub hgg (hgN h₁ h₂))
  refine ⟨c, ?_⟩
  have e := hff.sub ((hgg.smul (c : k)).sub hc)
  convert e using 1
  exact LinearMap.ext fun x => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub]
    abel

end Step

namespace ColouredKR

variable {k : Type} [Field k] [CharZero k]

/-- **The homology of a diagram does not depend on the choice of the differentials at its
crossings.** -/
theorem nonempty_totalHomology_equiv_of_differentials {n : ℕ} (D : LinkDiagram n)
    {χ χ' : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hχ : ∀ a b positive, IsCrossingDifferential k n a b positive (χ a b positive))
    (hχ' : ∀ a b positive, IsCrossingDifferential k n a b positive (χ' a b positive))
    (ε : ZMod 2) (i j : ℤ) :
    Nonempty (totalHomology (fun f : Fin (factors k D χ).length => (factors k D χ)[(f : ℕ)])
        MarkedWeb.varDegree ε i j ≃ₗ[k]
      totalHomology (fun f : Fin (factors k D χ').length => (factors k D χ')[(f : ℕ)])
        MarkedWeb.varDegree ε i j) :=
  nonempty_totalHomology_factors_equiv D χ χ' (fun a b p t t' hs => ((hχ a b p).1 t t' hs).1)
    (fun a b p t t' hs => exists_unit_sub_smul_isNullHomotopic_of_isMorphism hs
      ((hχ' a b p).1 t t' hs).1 ((hχ a b p).1 t t' hs).1
      ((hχ' a b p).1 t t' hs).2 ((hχ a b p).1 t t' hs).2) ε i j

end ColouredKR

end FoamCat
