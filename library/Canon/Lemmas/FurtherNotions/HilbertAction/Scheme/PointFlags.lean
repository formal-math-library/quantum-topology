import Canon.Lemmas.FurtherNotions.HilbertAction.LocallyFreeIdeals
import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.Atlas

/-!
# Flags of ideals over an algebra

A point of a chart with values in an algebra `A` is a flag of ideals of `A[y, x]` with locally free
quotients, for which the members of the chart are bases.

## Main definitions and results

* `Supplements.HilbertKTheory.IdealFlag s A`: the flags of ideals of `A[y, x]`.
* `Supplements.HilbertKTheory.pointFlag`: the flag of a point of a chart.
* `Supplements.HilbertKTheory.exists_pointFlag_away`: locally every flag is that of a point.
-/

noncomputable section

universe u

open MvPolynomial

namespace Supplements.HilbertKTheory

open Functions

attribute [local instance] semilatticeSupChartSet

/-! ### The ideals of a point -/

section Ideals

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  {M N : Finset (Finset (ℕ × ℕ))}

/-- The relation that gives the monomial `m` at a point of a chart. -/
def pointRelation (g : Functions M →ₐ[ℂ] A) (C : M) (m : ℕ × ℕ) : MvPolynomial (Fin 2) A :=
  mon A m - ∑ b, g (coeff C m b) • mon A b

theorem map_pointRelation (φ : A →ₐ[ℂ] B) (g : Functions M →ₐ[ℂ] A) (C : M) (m : ℕ × ℕ) :
    MvPolynomial.map φ (pointRelation g C m) = pointRelation (φ.comp g) C m := by
  simp only [pointRelation, map_sub, map_sum, smul_eq_C_mul, map_mul, map_C, map_mon]
  rfl

/-- The ideals of a point of a chart. -/
def pointIdeal (g : Functions M →ₐ[ℂ] A) (n : ℕ) : Ideal (MvPolynomial (Fin 2) A) :=
  Ideal.span {x | ∃ (C : M) (m : ℕ × ℕ), C.1.card = n ∧ pointRelation g C m = x}

theorem pointRelation_mem (g : Functions M →ₐ[ℂ] A) (C : M) (m : ℕ × ℕ) :
    pointRelation g C m ∈ pointIdeal g C.1.card :=
  Ideal.subset_span ⟨C, m, rfl, rfl⟩

theorem map_pointIdeal (φ : A →ₐ[ℂ] B) (g : Functions M →ₐ[ℂ] A) (n : ℕ) :
    (pointIdeal g n).map (MvPolynomial.map φ) = pointIdeal (φ.comp g) n := by
  rw [pointIdeal, Ideal.map_span, pointIdeal]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨C, m, hC, rfl⟩, rfl⟩
    exact ⟨C, m, hC, (map_pointRelation φ g C m).symm⟩
  · rintro ⟨C, m, hC, rfl⟩
    exact ⟨_, ⟨C, m, hC, rfl⟩, map_pointRelation φ g C m⟩

/-- Ideals with bases of monomials that contain the relations are those of the point. -/
theorem pointIdeal_eq {g : Functions M →ₐ[ℂ] A} {I : M → Ideal (MvPolynomial (Fin 2) A)}
    (hI : ∀ C, HasMonomialBasis C.1 (I C)) (hle : ∀ C C' : M, C'.1.card ≤ C.1.card → I C ≤ I C')
    (hg : ∀ C m, pointRelation g C m ∈ I C) (C : M) : pointIdeal g C.1.card = I C := by
  refine le_antisymm (Ideal.span_le.2 ?_)
    (le_of_forall_sub_mem (hI C) (hg C) (pointRelation_mem g C))
  rintro _ ⟨C', m, hC, rfl⟩
  exact hle C' C hC.ge (hg C' m)

theorem hasMonomialBasis_pointIdeal (g : Functions M →ₐ[ℂ] A) (C : M) :
    HasMonomialBasis C.1 (pointIdeal g C.1.card) := by
  obtain ⟨I, hI, hle, hg⟩ := exists_ideals_of_algHom g
  exact pointIdeal_eq hI hle hg C ▸ hI C

/-- Larger quotients have smaller ideals. -/
theorem pointIdeal_le (g : Functions M →ₐ[ℂ] A) {C C' : M} (h : C'.1.card ≤ C.1.card) :
    pointIdeal g C.1.card ≤ pointIdeal g C'.1.card := by
  obtain ⟨I, hI, hle, hg⟩ := exists_ideals_of_algHom g
  rw [pointIdeal_eq hI hle hg, pointIdeal_eq hI hle hg]
  exact hle C C' h

/-- A point is given by its ideals. -/
theorem eq_of_pointIdeal_eq {g g' : Functions M →ₐ[ℂ] A}
    (h : ∀ C : M, pointIdeal g C.1.card = pointIdeal g' C.1.card) : g = g' :=
  algHom_ext fun C m => by
    have h1 := pointRelation_mem g' C m
    rw [← h C] at h1
    exact congrFun ((hasMonomialBasis_pointIdeal g C (mon A m)).unique (pointRelation_mem g C m) h1)

theorem pointIdeal_comp_res (h : M ⊆ N) (g : Functions N →ₐ[ℂ] A) (C : M) :
    pointIdeal (g.comp (res h)) C.1.card = pointIdeal g C.1.card :=
  pointIdeal_eq (I := fun C => pointIdeal g C.1.card)
    (fun C => hasMonomialBasis_pointIdeal g ⟨C.1, h C.2⟩)
    (fun C C' => pointIdeal_le g (C := ⟨C.1, h C.2⟩) (C' := ⟨C'.1, h C'.2⟩))
    (fun C m => by
      have h1 := pointRelation_mem g ⟨C.1, h C.2⟩ m
      simpa only [pointRelation, AlgHom.comp_apply, res_coeff] using h1) C

/-- Ideals with bases of monomials are those of a point. -/
theorem exists_pointIdeal_eq {I : M → Ideal (MvPolynomial (Fin 2) A)}
    (hI : ∀ C, HasMonomialBasis C.1 (I C)) (hle : ∀ C C' : M, C'.1.card ≤ C.1.card → I C ≤ I C') :
    ∃ g : Functions M →ₐ[ℂ] A, ∀ C, pointIdeal g C.1.card = I C := by
  obtain ⟨c, hb, hm, hc⟩ := exists_coeff_of_ideals hI hle
  refine ⟨lift c hb hm, pointIdeal_eq hI hle fun C m => ?_⟩
  simp only [pointRelation, lift_coeff]
  exact hc C m

end Ideals

/-! ### Flags of ideals -/

section Flags

variable {s : Finset ℕ} {A B : Type u} [CommRing A] [CommRing B]

variable (s A) in
/-- Ideals of `A[y, x]`, one for each `n` in `s`, whose quotients are locally free of rank `n`, such
that larger quotients have smaller ideals. -/
def IdealFlag : Type u :=
  {I : s → Ideal (MvPolynomial (Fin 2) A) // Antitone I ∧ ∀ n : s, IsOfColength n (I n)}

namespace IdealFlag

/-- The flag generated over another algebra. -/
def map (φ : A →+* B) (I : IdealFlag s A) : IdealFlag s B :=
  ⟨fun n => (I.1 n).map (MvPolynomial.map φ), fun _ _ h => Ideal.map_mono (I.2.1 h),
    fun n => (I.2.2 n).map φ⟩

theorem map_map {C : Type u} [CommRing C] (φ : A →+* B) (ψ : B →+* C) (I : IdealFlag s A) :
    (I.map φ).map ψ = I.map (ψ.comp φ) :=
  Subtype.ext (funext fun n => map_map_ideal φ ψ (I.1 n))

/-- Flags of ideals can be compared locally. -/
theorem eq_iff_of_cover {t : Set A} (ht : Ideal.span t = ⊤) {I J : IdealFlag s A} :
    I = J ↔ ∀ a ∈ t, I.map (algebraMap A (Localization.Away a)) =
      J.map (algebraMap A (Localization.Away a)) :=
  ⟨fun h _ _ => h ▸ rfl, fun h => Subtype.ext (funext fun n => le_antisymm
    (le_of_map_le ht fun a ha => (congrFun (congrArg Subtype.val (h a ha)) n).le)
    (le_of_map_le ht fun a ha => (congrFun (congrArg Subtype.val (h a ha)) n).ge))⟩

end IdealFlag

variable [Algebra ℂ A] [Algebra ℂ B] {M N : ChartSet s}

theorem exists_card_eq (M : ChartSet s) (n : s) : ∃ C : M.1, C.1.card = n :=
  have ⟨C, hC, h⟩ := Finset.mem_image.1 (M.2.symm ▸ n.2)
  ⟨⟨C, hC⟩, h⟩

/-- The flag of ideals of a point of a chart. -/
def pointFlag (g : Functions M.1 →ₐ[ℂ] A) : IdealFlag s A where
  val n := pointIdeal g n
  property := by
    refine ⟨fun n n' h => ?_, fun n => ?_⟩ <;> beta_reduce
    · obtain ⟨C, hC⟩ := exists_card_eq M n
      obtain ⟨C', hC'⟩ := exists_card_eq M n'
      rw [← hC, ← hC']
      exact pointIdeal_le g (by rw [hC, hC']; exact h)
    · obtain ⟨C, hC⟩ := exists_card_eq M n
      rw [← hC]
      exact (hasMonomialBasis_pointIdeal g C).isOfColength

theorem hasMonomialBasis_pointFlag (g : Functions M.1 →ₐ[ℂ] A) (C : M.1) {n : s}
    (hC : C.1.card = n) : HasMonomialBasis C.1 ((pointFlag g).1 n) := by
  change HasMonomialBasis C.1 (pointIdeal g n)
  rw [← hC]
  exact hasMonomialBasis_pointIdeal g C

theorem map_pointFlag (φ : A →ₐ[ℂ] B) (g : Functions M.1 →ₐ[ℂ] A) :
    (pointFlag g).map φ = pointFlag (φ.comp g) :=
  Subtype.ext (funext fun n => map_pointIdeal φ g n)

theorem pointFlag_comp_res (h : M ≤ N) (g : Functions N.1 →ₐ[ℂ] A) :
    pointFlag (M := M) (g.comp (res h)) = pointFlag g :=
  Subtype.ext (funext fun n => by
    obtain ⟨C, hC⟩ := exists_card_eq M n
    change pointIdeal _ n.1 = pointIdeal _ n.1
    rw [← hC]
    exact pointIdeal_comp_res h g C)

theorem pointFlag_injective :
    Function.Injective (pointFlag : (Functions M.1 →ₐ[ℂ] A) → IdealFlag s A) := fun _ _ h =>
  eq_of_pointIdeal_eq fun C => congrFun (congrArg Subtype.val h)
    ⟨C.1.card, M.2.subset (Finset.mem_image_of_mem _ C.2)⟩

/-- A flag with bases of monomials is that of a point. -/
theorem exists_pointFlag_eq {I : IdealFlag s A}
    (h : ∀ (C : M.1) (n : s), C.1.card = n → HasMonomialBasis C.1 (I.1 n)) :
    ∃ g : Functions M.1 →ₐ[ℂ] A, pointFlag g = I := by
  let size (C : M.1) : s := ⟨C.1.card, M.2.subset (Finset.mem_image_of_mem _ C.2)⟩
  obtain ⟨g, hg⟩ := exists_pointIdeal_eq (I := fun C => I.1 (size C)) (fun C => h C _ rfl)
    fun C C' hC => I.2.1 hC
  refine ⟨g, Subtype.ext (funext fun n => ?_)⟩
  obtain ⟨C, hC⟩ := exists_card_eq M n
  obtain rfl : size C = n := Subtype.ext hC
  exact hg C

/-- **Near every point of the spectrum a flag of ideals is that of a point of a chart.** -/
theorem exists_pointFlag_away (I : IdealFlag s A) (p : PrimeSpectrum A) :
    ∃ a ∉ p.asIdeal, ∃ (M : ChartSet s) (g : Functions M.1 →ₐ[ℂ] Localization.Away a),
      pointFlag g = I.map (algebraMap A (Localization.Away a)) := by
  choose a ha B hB hI using fun n => isOfColength_iff.1 (I.2.2 n) p
  let M : ChartSet s := ⟨Finset.univ.image B, by
    ext n
    simp [hB]⟩
  refine ⟨∏ n, a n, fun h => ?_, M, exists_pointFlag_eq fun C n hC => ?_⟩
  · obtain ⟨n, -, hn⟩ := (p.isPrime.prod_mem_iff).1 h
    exact ha n hn
  · obtain ⟨n', -, hn'⟩ := Finset.mem_image.1 C.2
    obtain rfl : n' = n := Subtype.ext (by rw [← hB n', hn', hC])
    have hu : IsUnit (algebraMap A (Localization.Away (∏ n, a n)) (a n')) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_univ n')))
        (IsLocalization.Away.algebraMap_isUnit _)
    have h1 := (hI n').map (IsLocalization.Away.lift (a n') hu)
    rwa [map_map_ideal, IsLocalization.Away.lift_comp, hn'] at h1

end Flags

end Supplements.HilbertKTheory

end
