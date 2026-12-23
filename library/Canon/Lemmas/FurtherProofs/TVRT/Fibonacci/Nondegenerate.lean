/-
Braided fusion categories with the Fibonacci fusion rules are non-degenerate.
-/
import Canon.FusionRules.SmallRank
import Canon.Lemmas.FrobeniusSchur.AxisTurn
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Every braiding on a Fibonacci category is non-degenerate

Let the simple objects of a braided fusion category be the unit and `τ`, with `τ ⊗ τ ≅ 𝟙 ⊕ τ`.  If
`τ` were transparent, the category would be symmetric, and every object would have a dimension for
the trivial twist.  The dimension `d` of `τ` satisfies `d ^ 2 = 1 + d`.  The symmetry of `τ ⊗ τ` is
a sign `s` on the unit and a sign `u` on `τ`, and its trace is `d`, so `d = s + u d`.  Both
equations together are impossible.

* `FurtherProofs.TVRT.isFusion_of_realisesFusionRules`: a multifusion category with fusion rules
  has a simple unit.
* `FurtherProofs.TVRT.exists_summands_of_fibonacci`: the decomposition of `τ ⊗ τ`.
* `FurtherProofs.TVRT.isNondegenerate_of_fibonacci`: the result.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u t

namespace FurtherProofs.TVRT

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- A multifusion category that realises fusion rules is a fusion category. -/
theorem isFusion_of_realisesFusionRules [IsMultifusion k C] {ι : Type t} [Zero ι]
    {N : ι → ι → ι → ℕ} {L : ι → C} (h : RealisesFusionRules k N L) : IsFusion k C :=
  have := h.simple_unit
  have := IsLocallyFinite.hasKernels k C
  { ‹IsMultifusion k C› with unit_end := IsLocallyFinite.bijective_algebraMap_end k (𝟙_ C) }

/-- In a fusion category with the Fibonacci rules, the square of the object `τ` with the label `1`
is the direct sum of the unit and of `τ`. -/
theorem exists_summands_of_fibonacci [IsFusion k C] {L : Fin 2 → C}
    (h : RealisesFusionRules k FusionRules.fibonacci L) :
    ∃ (i₀ : 𝟙_ C ⟶ L 1 ⊗ L 1) (p₀ : L 1 ⊗ L 1 ⟶ 𝟙_ C) (i₁ : L 1 ⟶ L 1 ⊗ L 1)
      (p₁ : L 1 ⊗ L 1 ⟶ L 1), i₀ ≫ p₀ = 𝟙 _ ∧ i₁ ≫ p₁ = 𝟙 _ ∧ p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 _ := by
  obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩, hc⟩ := h.exists_bicone 1 1
  obtain ⟨u⟩ := h.unit_iso
  have hone : ∀ l, Nat.card {a // c a = l} = 1 := fun l => by
    rw [hc l]
    fin_cases l <;> rfl
  have hbij : Function.Bijective c := by
    refine ⟨fun a a' haa => ?_, fun l => ?_⟩
    · have := (Nat.card_eq_one_iff_unique.1 (hone (c a'))).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨a, haa⟩ : {x // c x = c a'}) ⟨a', rfl⟩)
    · obtain ⟨a⟩ := (Nat.card_eq_one_iff_unique.1 (hone l)).2
      exact ⟨a.1, a.2⟩
  let σ := Equiv.ofBijective c hbij
  have key : ∀ l, ∃ (i : L l ⟶ L 1 ⊗ L 1) (p : L 1 ⊗ L 1 ⟶ L l), i ≫ p = 𝟙 _ ∧
      p ≫ i = e.hom ≫ (b.π (σ.symm l) ≫ b.ι (σ.symm l)) ≫ e.inv := fun l => by
    obtain ⟨a, rfl⟩ := hbij.2 l
    rw [show σ.symm (c a) = a from σ.symm_apply_apply a]
    exact ⟨b.ι a ≫ e.inv, e.hom ≫ b.π a, by simp, by simp⟩
  obtain ⟨i₀, p₀, h₀, h₀'⟩ := key 0
  obtain ⟨i₁, p₁, h₁, h₁'⟩ := key 1
  refine ⟨u.inv ≫ i₀, p₀ ≫ u.hom, i₁, p₁, by simp [reassoc_of% h₀], h₁, ?_⟩
  rw [Category.assoc, Iso.hom_inv_id_assoc, h₀', h₁', ← Preadditive.comp_add,
    ← Preadditive.add_comp, ← Fin.sum_univ_two fun l => b.π (σ.symm l) ≫ b.ι (σ.symm l),
    σ.symm.sum_comp fun a => b.π a ≫ b.ι a, IsBilimit.total hb]
  simp

omit [MonoidalCategory C] in
/-- An involution of a direct sum that does not mix the two summands restricts to an involution of
each of them. -/
private theorem comp_self_eq_id {X Y Y' : C} {b : X ⟶ X} (hb : b ≫ b = 𝟙 X) {i : Y ⟶ X} {p : X ⟶ Y}
    {i' : Y' ⟶ X} {p' : X ⟶ Y'} (hp : i ≫ p = 𝟙 Y) (hs : p ≫ i + p' ≫ i' = 𝟙 X)
    (h0 : i ≫ b ≫ p' = 0) : (i ≫ b ≫ p) ≫ i ≫ b ≫ p = 𝟙 Y := by
  have h1 : (i ≫ b ≫ p) ≫ i ≫ b ≫ p = i ≫ b ≫ (p ≫ i) ≫ b ≫ p := by simp
  have h2 : i ≫ b ≫ (p' ≫ i') ≫ b ≫ p = 0 := by
    rw [Category.assoc, reassoc_of% h0, zero_comp]
  rw [h1, eq_sub_of_add_eq hs, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, h2,
    sub_zero, Category.id_comp, reassoc_of% hb, hp]

/-- A symmetric fusion category does not have the Fibonacci rules. -/
private theorem not_realisesFusionRules_fibonacci [CharZero k] {S : Type u} [Category.{v} S]
    [Preadditive S] [Linear k S] [MonoidalCategory S] [SymmetricCategory S] [IsFusion k S]
    (L : Fin 2 → S) : ¬ RealisesFusionRules k FusionRules.fibonacci L := by
  intro h
  obtain ⟨i₀, p₀, i₁, p₁, h₀, h₁, hsum⟩ := exists_summands_of_fibonacci h
  obtain ⟨u₀⟩ := h.unit_iso
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := S)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have : MonoidalLinear k S := IsMultitensor.monoidalLinear
  have := IsLocallyFinite.hasKernels k S
  have := h.simple 1
  have := h.simple_unit
  have hθ : IsRibbon (Iso.refl (𝟭 S)) := isRibbon_refl_of_symmetric
  have hU := IsFusion.unit_end (k := k) (C := S)
  have hL := IsLocallyFinite.bijective_algebraMap_end k (L 1)
  have hne : ∀ f : 𝟙_ S ⟶ L 1, f = 0 := fun f => by
    by_contra hf
    have := isIso_of_hom_simple hf
    exact zero_ne_one (h.eq_of_iso (u₀ ≪≫ asIso f))
  have hne' : ∀ f : L 1 ⟶ 𝟙_ S, f = 0 := fun f => by
    by_contra hf
    have := isIso_of_hom_simple hf
    exact one_ne_zero (h.eq_of_iso (asIso f ≪≫ u₀.symm))
  obtain ⟨d, hd⟩ := hU.2 (ribbonDim (Iso.refl (𝟭 S)) (L 1))
  obtain ⟨s, hs⟩ := hU.2 (i₀ ≫ (β_ (L 1) (L 1)).hom ≫ p₀)
  obtain ⟨u, hu⟩ := hL.2 (i₁ ≫ (β_ (L 1) (L 1)).hom ≫ p₁)
  rw [Algebra.algebraMap_eq_smul_one, End.one_def] at hd hs hu
  have hθ1 : ribbonTrace (Iso.refl (𝟭 S)) (𝟙 (𝟙_ S)) = 𝟙 _ := ribbonDim_unit _ hθ.1.app_unit
  have hd' : ribbonTrace (Iso.refl (𝟭 S)) (𝟙 (L 1)) = d • 𝟙 _ := hd.symm
  -- the dimension of the product, and the trace of the symmetry
  have hdim : d * d = 1 + d := hU.1 (by
    have h2 := ribbonDim_tensor hθ.1 (L 1) (L 1)
    rw [ribbonDim, ← hsum, ribbonTrace_add, ribbonTrace_comm, h₀, ribbonTrace_comm _ p₁, h₁,
      hθ1, hd', ← hd] at h2
    simp only [Algebra.algebraMap_eq_smul_one, End.one_def, add_smul, one_smul]
    rw [h2, Linear.smul_comp, Category.id_comp, mul_smul])
  have htr : d = s + u * d := hU.1 (by
    have h2 := hθ.ribbonTrace_eq_ribbonTrace_leftPartialTrace (β_ (L 1) (L 1)).hom
    rw [hθ.leftPartialTrace_braiding_self, ← Category.comp_id (β_ (L 1) (L 1)).hom, ← hsum,
      Preadditive.comp_add, ribbonTrace_add, ← Category.assoc, ribbonTrace_comm, ← hs,
      ← Category.assoc, ribbonTrace_comm _ _ i₁, ← hu, ribbonTrace_smul, ribbonTrace_smul, hθ1,
      hd'] at h2
    simp only [Algebra.algebraMap_eq_smul_one, End.one_def, add_smul, mul_smul]
    exact hd'.symm.trans h2.symm)
  -- the symmetry is a sign on each summand
  have hβ := SymmetricCategory.symmetry (L 1) (L 1)
  have hs2 : s * s = 1 := hU.1 (by
    have h2 := comp_self_eq_id hβ h₀ hsum (hne _)
    rw [← hs, Linear.smul_comp, Category.id_comp, smul_smul] at h2
    rw [Algebra.algebraMap_eq_smul_one, map_one]
    exact h2)
  have hu2 : u * u = 1 := hL.1 (by
    have h2 := comp_self_eq_id hβ h₁ ((add_comm _ _).trans hsum) (hne' _)
    rw [← hu, Linear.smul_comp, Category.id_comp, smul_smul] at h2
    rw [Algebra.algebraMap_eq_smul_one, map_one]
    exact h2)
  rcases mul_self_eq_one_iff.1 hu2 with rfl | rfl
  · have h3 : s = 0 := by linear_combination -htr
    rw [h3, mul_zero] at hs2
    exact zero_ne_one hs2
  · have h3 : s = 2 * d := by linear_combination -htr
    have h4 : (5 : k) = 0 := by
      rw [h3] at hs2
      linear_combination (7 - 4 * d) * hs2 + (16 * d - 12) * hdim
    exact (by norm_num : (5 : k) ≠ 0) h4

/-- **Fibonacci categories are non-degenerate.** A braided multifusion category with the Fibonacci
fusion rules, over an algebraically closed field of characteristic zero, is a non-degenerate braided
fusion category, whatever its associator and its braiding. -/
theorem isNondegenerate_of_fibonacci [CharZero k] [BraidedCategory C] [IsMultifusion k C]
    {L : Fin 2 → C} (h : RealisesFusionRules k FusionRules.fibonacci L) :
    IsNondegenerate k C := by
  have := isFusion_of_realisesFusionRules h
  have := h.simple_unit
  refine (isNondegenerate_iff_hasTrivialMugerCenter k).2
    ((hasTrivialMugerCenter_iff_forall_simple k).2 fun X hX hT => ?_)
  obtain ⟨u⟩ := h.unit_iso
  obtain ⟨l, ⟨e⟩⟩ := h.exists_iso X
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · exact ⟨e ≪≫ u⟩
  · exfalso
    have h1 : ∀ Y : C, mugerCenter C Y := fun Y =>
      h.mugerCenter_of_forall_centralize Y fun l => by
        obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
        · exact (centralize_unit_right Y).of_iso_right u.symm
        · exact (((mugerCenter_iff C).1 hT Y).of_iso_left e).symm
    let _ : SymmetricCategory C := { symmetry := fun Y Z => h1 Y Z trivial }
    exact not_realisesFusionRules_fibonacci (k := k) L h

end FurtherProofs.TVRT
