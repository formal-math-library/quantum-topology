import Canon.Lemmas.LanglandsTheory.RunMul.SubtupleKernel
import Canon.Lemmas.LanglandsStatement.Hecke.PuncturedAt

/-!
# Functions on a disc punctured at the points of a subtuple

Functions on an affine open of a spectrum that contains the locus where some function is
invertible have poles bounded by a power of this function.  So on the disc of a tuple punctured at
the points of a subtuple the ideal of the subtuple generates the unit ideal, and every function
times a high power of this ideal extends to the disc.

## Main results

* `LanglandsTheory.RunMul.exists_pow_mul_mem_range_of_basicOpen_le`
* `LanglandsTheory.RunMul.map_subtupleIdeal_eq_top`
* `LanglandsTheory.RunMul.exists_pow_subtupleIdeal_mul_mem_range`
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands

namespace LanglandsTheory.RunMul

/-- The restriction of functions to an open of a spectrum. -/
abbrev specRestrict (R : CommRingCat.{u}) (U : (Spec R).Opens) : R ⟶ Γ(Spec R, U) :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op

/-- **On an affine open containing the locus where `t` is invertible poles are bounded by powers
of `t`.** -/
theorem exists_pow_mul_mem_range_of_basicOpen_le {R : CommRingCat.{u}} {U : (Spec R).Opens}
    (hU : IsAffineOpen U) {t : R} (ht : PrimeSpectrum.basicOpen t ≤ U) (c : Γ(Spec R, U)) :
    ∃ n : ℕ, (specRestrict R U).hom (t ^ n) * c ∈ (specRestrict R U).hom.range := by
  let t' : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom t
  let s : Γ(Spec R, U) := (specRestrict R U).hom t
  have hW : (Spec R).basicOpen t' ≤ U := (basicOpen_eq_of_affine t).trans_le ht
  have hW' : (Spec R).basicOpen s ≤ (Spec R).basicOpen t' :=
    ((Spec R).basicOpen_res t' (homOfLE (le_top : U ≤ ⊤)).op).trans_le inf_le_right
  have h₁ := (isAffineOpen_top (Spec R)).isLocalization_basicOpen t'
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t'
    (((Spec R).presheaf.map (homOfLE hW).op).hom c)
  have h₂ := hU.isLocalization_basicOpen s
  have e : algebraMap Γ(Spec R, U) Γ(Spec R, (Spec R).basicOpen s) (c * s ^ n) =
      algebraMap Γ(Spec R, U) Γ(Spec R, (Spec R).basicOpen s)
        (((Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a) := by
    have h := congrArg ((Spec R).presheaf.map (homOfLE hW').op).hom ha
    rw [map_mul, map_pow] at h
    simp only [RingHom.algebraMap_toAlgebra, s, t', map_mul, map_pow,
      ← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp, ← op_comp, homOfLE_comp]
      at h ⊢
    exact h
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq s e
  refine ⟨m + n, t ^ m * (Scheme.ΓSpecIso R).hom.hom a, ?_⟩
  have ea : (specRestrict R U).hom ((Scheme.ΓSpecIso R).hom.hom a) =
      ((Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a :=
    congrArg ((Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso R).hom_inv_id) a)
  rw [map_mul, map_pow, map_pow, ea, ← hm, pow_add]
  ring

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι κ : Type u} [Fintype ι] [Fintype κ] {R : Type u} [CommRing R]
  [Algebra k R] {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {x' : κ → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {a : (Spec (CommRingCat.of R)).asOver (Spec (.of k)) ⟶
    (Spec (CommRingCat.of R)).asOver (Spec (.of k))}
  (h : IsSubtuple a x x') (ha : a = 𝟙 _) {P : Set ι}
include h ha

/-- **Off the graphs of a subtuple its ideal generates the unit ideal.** -/
theorem map_subtupleIdeal_eq_top (σ : κ → ι) (hσ : ∀ j, x (σ j) = x' j) (hP : ∀ j, σ j ∈ P) :
    (subtupleIdeal h).map (toPuncturedAt x P).hom = ⊤ := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X)
    (S := (Spec (CommRingCat.of R)).asOver (Spec (.of k))) x
  have hU := hi.isAffineOpen_puncturedAt P
  by_contra hne
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
  let q' : Spec Γ(Spec (discRing x), puncturedAt x P) := ⟨q, hq.isPrime⟩
  have hmem : Spec.map (toPuncturedAt x P) q' ∈ puncturedAt x P := by
    have e : Spec.map (toPuncturedAt x P) = hU.fromSpec := by
      refine Eq.trans ?_ ((isAffineOpen_top (Spec (discRing x))).map_fromSpec hU
        (homOfLE le_top).op)
      rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
      exact Spec.map_comp _ _
    rw [e]
    exact hU.opensRange_fromSpec.le ⟨q', rfl⟩
  have hp : subtupleIdeal h ≤ (Spec.map (toPuncturedAt x P) q').asIdeal :=
    Ideal.map_le_iff_le_comap.1 hle
  obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_le (Spec.map (toPuncturedAt x P) q').isPrime).1
    ((prod_pointDiscIdeal_le_subtupleIdeal h ha σ hσ).trans hp)
  exact hmem (Set.mem_iUnion₂.2 ⟨σ j, hP j, hj⟩)

/-- **On the disc punctured at points of a subtuple poles are bounded by its ideal.** -/
theorem exists_pow_subtupleIdeal_mul_mem_range (hP : ∀ i ∈ P, ∃ j, x i = x' j)
    (c : puncturedAtFunctions x P) :
    ∃ E, ∀ t ∈ subtupleIdeal h ^ E,
      (toPuncturedAt x P).hom t * c ∈ (toPuncturedAt x P).hom.range := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve (X := X)
    (S := (Spec (CommRingCat.of R)).asOver (Spec (.of k))) x
  have hU := hi.isAffineOpen_puncturedAt P
  let 𝔠 : Ideal (discRing x) :=
    { carrier := {t | (toPuncturedAt x P).hom t * c ∈ (toPuncturedAt x P).hom.range}
      add_mem' := fun {t t'} ht ht' => by
        simp only [Set.mem_ofPred_eq, map_add, add_mul]
        exact add_mem ht ht'
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun d t ⟨b, hb⟩ => ⟨d * b, by
        simp only [smul_eq_mul, map_mul, hb, mul_assoc]⟩ }
  refine Ideal.exists_pow_le_of_le_radical_of_fg (J := 𝔠) (fun t ht => ?_)
    (fg_subtupleIdeal h ha)
  refine exists_pow_mul_mem_range_of_basicOpen_le hU (t := t) (fun q hq hmem => hq ?_) c
  obtain ⟨i', hi', hz⟩ := Set.mem_iUnion₂.1 hmem
  obtain ⟨j, hj⟩ := hP i' hi'
  exact hz (subtupleIdeal_le_pointDiscIdeal h ha hj ht)

end LanglandsTheory.RunMul

end
