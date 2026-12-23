/-
The maps of the nested Hilbert schemes of the plane on the K-theory.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.NestedOperator
import Canon.Lemmas.FurtherNotions.HilbertAction.TautologicalWeights

/-!
# Pull-back, line bundle and push-forward

The classes of the skyscraper sheaves at the fixed points are a basis of the K-theory.  In this
basis the pull-back to the nested Hilbert scheme and the product with the line bundle are linear
maps of the K-theory, and so is the push-forward.

## Main results

* `Supplements.HilbertKTheory.exists_nestedMaps`: the three maps.
* `Supplements.HilbertKTheory.nestedMaps_apply`: the operators of the nested Hilbert schemes are
  composed of them.
* `Supplements.HilbertKTheory.exists_linearCombination_eq`: every class is a combination of those
  of the fixed points.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site YoungDiagram FurtherNotions.HilbertAction

variable {K : Type*} [Field K] [CharZero K] {q t : K}

/-- The classes of the skyscraper sheaves are a basis of the K-theory. -/
theorem exists_skyscraperBasis (hqt : AlgebraicIndependent ℚ ![q, t]) (s : Finset ℕ) :
    ∃ b : Module.Basis (FixedFlag s) K (KTheory q t s), ∀ c, b c = sheafClass q t c.skyscraper := by
  classical
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt s
  choose ψ hψ using fun c => (hχ c).1.exists_linearMap
  have h (c c' : FixedFlag s) : ψ c (sheafClass q t c'.skyscraper) = if c = c' then 1 else 0 := by
    rw [hψ c _ c'.isCoherent_skyscraper, (hχ c).2.2]
  exact ⟨.mk (.of_pairwise_dual_eq_zero_one _ ψ (fun c c' hc => (h c c').trans (if_neg hc))
    fun c => (h c c).trans (if_pos rfl)) (span_sheafClass_skyscraper
      (eq_zero_of_character_eq_one hqt) (hqt.ne_zero 0) (hqt.ne_zero 1)).ge, fun c =>
    Module.Basis.mk_apply _ _ c⟩

variable {d : ℕ}

/-- The product with the line bundle on the K-theory of the nested Hilbert scheme. -/
theorem exists_lineMap (hqt : AlgebraicIndependent ℚ ![q, t]) (d : ℕ) :
    ∃ L : KTheory q t {d, d + 1} ≃ₗ[K] KTheory q t {d, d + 1},
      ∀ F, IsCoherent F → L (sheafClass q t (lineForms d F)) = sheafClass q t F := by
  classical
  have := Fintype.ofFinite (FixedFlag {d, d + 1})
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt {d, d + 1}
  obtain ⟨b, hb⟩ := exists_skyscraperBasis hqt {d, d + 1}
  have hd : d ∈ ({d, d + 1} : Finset ℕ) := by simp
  have hd' : d + 1 ∈ ({d, d + 1} : Finset ℕ) := by simp
  have L (c : FixedFlag {d, d + 1}) : LineFrame d c.frames :=
    (nonempty_lineFrame c.image_card_frames hd hd').some
  let w (c : FixedFlag {d, d + 1}) : Kˣ := Units.mk0 (q ^ (L c).weight.1 * t ^ (L c).weight.2)
    (mul_ne_zero (zpow_ne_zero _ (hqt.ne_zero 0)) (zpow_ne_zero _ (hqt.ne_zero 1)))
  have h {F : Site {d, d + 1} ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F) :=
    (isAdditive_sheafClass _).eq_sum_skyscraper hqt (fun c => (hχ c).1) (fun c => (hχ c).2.2) hF
  refine ⟨(b.equiv (b.unitsSMul w) (Equiv.refl _)).symm, fun F hF =>
    (LinearEquiv.symm_apply_eq _).2 ?_⟩
  rw [h (hF.lineForms hd hd'), h hF, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(hχ c).1.eq_lineForms (hχ c).2.1 hF hd hd' (L c), map_smul, ← hb, Module.Basis.equiv_apply,
    Equiv.refl_apply, Module.Basis.unitsSMul_apply, smul_eq_mul, mul_comm, ← smul_smul]
  rfl

/-- The pull-back to the nested Hilbert scheme on the K-theory. -/
theorem exists_pullBack (hqt : AlgebraicIndependent ℚ ![q, t]) (d : ℕ) :
    ∃ pull : KTheory q t {d} →ₗ[K] KTheory q t {d, d + 1},
      ∀ k, pull (sheafClass q t ((forms d)^[k] (structureSheaf _))) =
        sheafClass q t ((forms d)^[k] (structureSheaf _)) := by
  classical
  have := Fintype.ofFinite (FixedFlag {d})
  have := Fintype.ofFinite (FixedFlag {d, d + 1})
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt {d}
  obtain ⟨χ', hχ'⟩ := exists_pointFunctions hqt {d, d + 1}
  obtain ⟨b, hb⟩ := exists_skyscraperBasis hqt {d}
  have hd : d ∈ ({d, d + 1} : Finset ℕ) := by simp
  have hO := isCoherent_structureSheaf {d}
  have hO' := isCoherent_structureSheaf {d, d + 1}
  let e := Equiv.ofBijective _ (bijective_diagramFlag (d := d))
  refine ⟨(b.reindex e.symm).constr K fun ν => ∑ μ : ν.1.upperCovers,
    (tangentClass q t ν.1 * χ' (coverFlag ⟨ν, μ⟩) (structureSheaf _)) •
      sheafClass q t (coverFlag ⟨ν, μ⟩).skyscraper, fun k => ?_⟩
  rw [(isAdditive_sheafClass _).eq_sum_skyscraper hqt (fun c => (hχ c).1) (fun c => (hχ c).2.2)
      (hO.iterate_forms (Finset.mem_singleton_self d) k),
    (isAdditive_sheafClass _).eq_sum_skyscraper hqt (fun c => (hχ' c).1) (fun c => (hχ' c).2.2)
      (hO'.iterate_forms hd k), map_sum, ← e.sum_comp,
    ← (Equiv.ofBijective _ bijective_coverFlag).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hν : b (e ν) = b.reindex e.symm ν := by rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  rw [map_smul, ← hb, hν, Module.Basis.constr_basis, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h0 : tangentClass q t ν.1 ≠ 0 := cotangentFactor_ne_zero hqt ν.1 ν.1
  have hB : ν.1.cells.card = d := mem_ofCard.1 ν.2
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply,
    (hχ _).1.eq_iterate_forms (hχ _).2.1 hO (Finset.mem_singleton_self d)
      ⟨_, mem_frames (Finset.mem_singleton_self ν.1)⟩ hB,
    (hχ' _).1.eq_iterate_forms (hχ' _).2.1 hO' hd ⟨_, mem_frames (mem_coverFlag.2 (.inl rfl))⟩ hB,
    eq_structureSheaf_singleton hqt ν (hχ _).1 (hχ _).2.2, smul_smul, smul_eq_mul, smul_eq_mul,
    mul_assoc, inv_mul_cancel_left₀ h0]

/-- Linear maps that agree on the classes of the fixed points agree on all classes, written in
these. -/
theorem exists_linearCombination_and (hqt : AlgebraicIndependent ℚ ![q, t]) {V : Type*}
    [AddCommGroup V] [Module K V] (R : (YoungDiagram →₀ K) →ₗ[K] V) (T : KTheory q t {d} →ₗ[K] V)
    (h : ∀ ν : ofCard d, R (Finsupp.single ν.1 1) = T (sheafClass q t (diagramFlag ν).skyscraper))
    (c : KTheory q t {d}) : ∃ v, Finsupp.linearCombination K (fixedPointClass q t) v =
      DirectSum.of (fun d => KTheory q t {d}) d c ∧ R v = T c := by
  have key : (⊤ : Submodule K (KTheory q t {d})) ≤
      ((LinearMap.range ((Finsupp.linearCombination K (fixedPointClass q t)).prod R)).comap
        ((DirectSum.lof K ℕ (fun d => KTheory q t {d}) d).prod T)) := by
    rw [← span_sheafClass_skyscraper (eq_zero_of_character_eq_one hqt) (hqt.ne_zero 0)
      (hqt.ne_zero 1), Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    obtain ⟨ν, rfl⟩ := bijective_diagramFlag.2 c
    refine ⟨Finsupp.single ν.1 1, Prod.ext ?_ (h ν)⟩
    exact (Finsupp.linearCombination_single _ _ _).trans
      ((one_smul _ _).trans (lof_skyscraper ν).symm)
  obtain ⟨v, hv⟩ := key (Submodule.mem_top (x := c))
  exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩

/-- Every class is a combination of those of the fixed points. -/
theorem exists_linearCombination_eq (hqt : AlgebraicIndependent ℚ ![q, t]) (c : KTheory q t {d}) :
    ∃ v, Finsupp.linearCombination K (fixedPointClass q t) v =
      DirectSum.of (fun d => KTheory q t {d}) d c :=
  (exists_linearCombination_and hqt (V := K) 0 0 (fun _ => rfl) c).imp fun _ => And.left

/-- The pull-back to the nested Hilbert scheme, the product with the line bundle and the
push-forward as linear maps of the K-theory. -/
theorem exists_nestedMaps (hqt : AlgebraicIndependent ℚ ![q, t]) (d : ℕ) :
    ∃ (pull : KTheory q t {d} →ₗ[K] KTheory q t {d, d + 1})
      (L : KTheory q t {d, d + 1} ≃ₗ[K] KTheory q t {d, d + 1})
      (push : KTheory q t {d, d + 1} →ₗ[K] KTheory q t {d + 1}),
      (∀ k, pull (sheafClass q t ((forms d)^[k] (structureSheaf _))) =
        sheafClass q t ((forms d)^[k] (structureSheaf _))) ∧
      ∀ F, IsCoherent F → L (sheafClass q t (lineForms d F)) = sheafClass q t F ∧
        push (sheafClass q t F) = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F) := by
  obtain ⟨pull, hpull⟩ := exists_pullBack hqt d
  obtain ⟨L, hL⟩ := exists_lineMap hqt d
  obtain ⟨push, hpush⟩ := (isAdditive_directImage (q := q) (t := t) (n := d)).exists_linearMap
  exact ⟨pull, L, push, hpull, fun F hF => ⟨hL F hF, hpush F hF⟩⟩

/-- **The operators of the nested Hilbert schemes** are the pull-back, followed by the product with
a power of the line bundle and the push-forward. -/
theorem nestedMaps_apply (hqt : AlgebraicIndependent ℚ ![q, t])
    {pull : KTheory q t {d} →ₗ[K] KTheory q t {d, d + 1}}
    {L : KTheory q t {d, d + 1} ≃ₗ[K] KTheory q t {d, d + 1}}
    {push : KTheory q t {d, d + 1} →ₗ[K] KTheory q t {d + 1}}
    (hpull : ∀ k, pull (sheafClass q t ((forms d)^[k] (structureSheaf _))) =
      sheafClass q t ((forms d)^[k] (structureSheaf _)))
    (hL : ∀ F, IsCoherent F → L (sheafClass q t (lineForms d F)) = sheafClass q t F ∧
      push (sheafClass q t F) = ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F))
    (m : ℤ) {c : KTheory q t {d}} {v : YoungDiagram →₀ K}
    (hv : Finsupp.linearCombination K (fixedPointClass q t) v =
      DirectSum.of (fun d => KTheory q t {d}) d c) :
    Finsupp.linearCombination K (fixedPointClass q t) (nestedOperator q t (-m) v) =
      DirectSum.of (fun d => KTheory q t {d}) (d + 1) (push ((L ^ m) (pull c))) := by
  have hd : d ∈ ({d, d + 1} : Finset ℕ) := by simp
  have hd' : d + 1 ∈ ({d, d + 1} : Finset ℕ) := by simp
  have hO := isCoherent_structureSheaf {d, d + 1}
  have hLn (n : ℕ) {F : Site {d, d + 1} ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F) :
      (L ^ n) (sheafClass q t ((lineForms d)^[n] F)) = sheafClass q t F := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, LinearEquiv.mul_apply,
        (hL _ (hF.iterate_lineForms hd hd' n)).1, ih]
  let R := Finsupp.linearCombination K (fixedPointClass q t) ∘ₗ nestedOperator q t (-m)
  let T := DirectSum.lof K ℕ (fun d => KTheory q t {d}) (d + 1) ∘ₗ push ∘ₗ
    (L ^ m).toLinearMap ∘ₗ pull
  have h (k : ℕ) : ∑ ν : ofCard d, ((∑ b ∈ ν.1.cells, q ^ b.2 * t ^ b.1) ^ k *
      (tangentClass q t ν.1)⁻¹) • (R (Finsupp.single ν.1 1) -
        T (sheafClass q t (diagramFlag ν).skyscraper)) = 0 := by
    have hG := hO.iterate_forms hd k
    obtain ⟨F, hF, ⟨i⟩⟩ := exists_iterate_lineForms_iso
      (hG.iterate_lineForms hd hd' (-m).toNat) hd hd' m.toNat
    have h1 : (L ^ m) (sheafClass q t ((forms d)^[k] (structureSheaf _))) = sheafClass q t F := by
      have h2 := (isAdditive_sheafClass (q := q) (t := t) _).eq_of_bijective
        (hF.iterate_lineForms hd hd' m.toNat) (hG.iterate_lineForms hd hd' (-m).toNat) i.hom
        fun A => (i.app A).toLinearEquiv.bijective
      rw [← hLn m.toNat hF, h2, ← hLn (-m).toNat hG, ← LinearEquiv.mul_apply, ← zpow_natCast,
        ← zpow_add, ← zpow_natCast]
      congr 3
      omega
    have h2 := congrArg Prod.snd (pair_sheafClass_eq_sum hqt hF i)
    have h3 : sheafClass q t ((forms d)^[k] (structureSheaf {d})) = ∑ ν : ofCard d,
        ((∑ b ∈ ν.1.cells, q ^ b.2 * t ^ b.1) ^ k * (tangentClass q t ν.1)⁻¹) •
          sheafClass q t (diagramFlag ν).skyscraper := by
      refine DirectSum.of_injective (β := fun d => KTheory q t {d}) d ?_
      rw [← DirectSum.lof_eq_of K, ← DirectSum.lof_eq_of K, lof_sheafClass_forms hqt, map_sum]
      exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, lof_skyscraper]
    have h4 : T (sheafClass q t ((forms d)^[k] (structureSheaf {d}))) =
        DirectSum.of (fun d => KTheory q t {d}) (d + 1)
          (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F)) := by
      rw [← (hL F hF).2, ← h1, ← hpull]
      rfl
    have hm : ((-m).toNat : ℤ) - m.toNat = -m := by omega
    rw [h3, map_sum] at h4
    rw [Prod.snd_sum, hm] at h2
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    simp only [map_smul] at h4
    exact h2.symm.trans h4.symm
  obtain ⟨v', hv', hR⟩ := exists_linearCombination_and hqt R T (fun ν => sub_eq_zero.1 <| by
    have h1 := mem_span_sum_pow_smul ((injective_sum_cells hqt).comp Subtype.val_injective)
      (fun ν : ofCard d => inv_ne_zero (cotangentFactor_ne_zero hqt ν.1 ν.1)) (fun ν =>
        R (Finsupp.single ν.1 1) - T (sheafClass q t (diagramFlag ν).skyscraper)) ν
    refine (Submodule.span_le (p := ⊥)).2 ?_ h1
    rintro _ ⟨k, rfl⟩
    exact h k) c
  rw [linearIndependent_fixedPointClass hqt (hv.trans hv'.symm)]
  exact hR

end Supplements.HilbertKTheory

end
