import Canon.FoamCategories.Kirby.ColouredExtension
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Variables
import Canon.Lemmas.FoamCategories.Kirby.DottedTLVanishing
import Canon.Lemmas.FoamCategories.Kirby.KirbyColourNonzero
import Canon.Lemmas.FoamCategories.Kirby.PolSymmetrised
import Canon.Lemmas.PrTensor.IndObjects
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Symmetric powers in the polynomial representation

The value of the polynomial representation on the image of the symmetriser of `n` strands consists
of the vectors whose signed coefficients depend on the degree alone, one dimension in each of the
degrees `0, …, n` (Hogancamp–Rose–Wedrich, Proposition Pol of symobj). The maps `U` are injective
there, so no composite of transition maps of a half of the Kirby colour vanishes, and halves of
different parity are not isomorphic. Putting one colour back among the others is an equivalence of
tuples.

## Main results

* `FoamCat.sign_mul_symmetrised`: the signed coefficients of an image of the symmetriser.
* `FoamCat.finrank_symmetrised`: its dimension is `n + 1`.
* `FoamCat.eq_zero_of_map_symPowerStep`, `FoamCat.kirbySystem_map_injective`,
  `FoamCat.kirbySystem_map_ne_zero_of_le`: the maps `U` and their composites.
* `FoamCat.not_nonempty_iso_kirbyColourPart`: colours of different parity differ.
* `FoamCat.isEquivalence_colourInsert`, `FoamCat.colourInsert_map_apply`: tuples of colours.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace FoamCat

/-- The signed count without strands is the only coefficient. -/
theorem Kirby.Pol.signedCount_fin_zero {k : Type*} [CommRing k] (F : (Fin 0 → Bool) → k) (r : ℕ) :
    Kirby.Pol.signedCount k r F = if r = 0 then F default else 0 := by
  simp [Kirby.Pol.signedCount, Kirby.Pol.weight, Kirby.Pol.sign, eq_comm (a := r)]
  exact if_congr Iff.rfl (congrArg F (Subsingleton.elim _ _)) rfl

section Representation

variable {k : Type} [Field k] [CharZero k] (t : ℤ)

/-- The symmetriser on the polynomial representation is idempotent. -/
theorem symmetrised_idem (n : ℕ) (f : (DottedTL.pol k).obj (DottedTL.obj k n)) :
    (DottedTL.pol k).map (dottedSymmetrizer k t n).1
        ((DottedTL.pol k).map (dottedSymmetrizer k t n).1 f) =
      (DottedTL.pol k).map (dottedSymmetrizer k t n).1 f := by
  have h := congrArg Subtype.val (isIdempotentElem_dottedSymmetrizer k t n)
  change (dottedSymmetrizer k t n).1 ≫ (dottedSymmetrizer k t n).1 = _ at h
  conv_rhs => rw [← h, Functor.map_comp, ConcreteCategory.comp_apply]

omit [CharZero k] in
/-- The image of the symmetriser is killed by every turnback. -/
theorem turn_symmetrised (n : ℕ) {f : (DottedTL.pol k).obj (DottedTL.obj k (n + 1))}
    (hf : (DottedTL.pol k).map (dottedSymmetrizer k t (n + 1)).1 f = f) (i : Fin n) :
    Kirby.Pol.turn k i.castSucc i.succ (DottedTL.flat (n + 1) f) = 0 := by
  have h := congrArg Subtype.val (Kirby.TLTwo.e_mul_symmetrizer k
    (ShiftedDottedTL.tlTwo_turnback (k := k) t (n := n)) i)
  change (dottedSymmetrizer k t (n + 1)).1 ≫ DottedTL.turnback i = 0 at h
  rw [← DottedTL.flat_turn, ← hf, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h,
    Functor.map_zero]
  simp

omit [CharZero k] in
/-- **A vector of `Symⁿ` is signed-symmetric**: its signed coefficients depend on the degree of
the monomial alone. -/
theorem sign_mul_symmetrised (n : ℕ) {f : (DottedTL.pol k).obj (DottedTL.obj k n)}
    (hf : (DottedTL.pol k).map (dottedSymmetrizer k t n).1 f = f) {x y : Fin n → Bool}
    (h : Kirby.Pol.weight x = Kirby.Pol.weight y) :
    Kirby.Pol.sign k y * DottedTL.flat n f y = Kirby.Pol.sign k x * DottedTL.flat n f x := by
  cases n with
  | zero => rw [Subsingleton.elim x y]
  | succ n => exact Kirby.Pol.invariant_apply (turn_symmetrised t n hf) h

/-- A vector of `Symⁿ` is zero when its signed counts in the degrees up to `n` vanish. -/
theorem eq_zero_of_count {n : ℕ} {f : (DottedTL.pol k).obj (DottedTL.obj k n)}
    (hf : (DottedTL.pol k).map (dottedSymmetrizer k t n).1 f = f)
    (h : ∀ r ≤ n, DottedTL.count n r f = 0) : f = 0 := by
  have hcount : ∀ r, DottedTL.count n r f = 0 := fun r => by
    rcases le_or_gt r n with hr | hr
    · exact h r hr
    · refine Finset.sum_eq_zero fun x _ => if_neg fun hx => ?_
      have : Kirby.Pol.weight x ≤ n :=
        (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by split_ifs <;> simp).trans (by simp)
      omega
  refine (DottedTL.flat_bijective n).1 (Eq.trans ?_ (map_zero _).symm)
  cases n with
  | zero =>
    funext x
    have h0 := hcount 0
    change Kirby.Pol.signedCount k 0 (DottedTL.flat 0 f) = 0 at h0
    rw [Kirby.Pol.signedCount_fin_zero, if_pos rfl] at h0
    rwa [Subsingleton.elim x default]
  | succ n => exact Kirby.Pol.eq_zero_of_signedCount (turn_symmetrised t n hf) hcount

/-- In each degree up to `n` every scalar is the count of a vector of `Symⁿ` of that degree. -/
theorem exists_symmetrised {n r : ℕ} (hr : r ≤ n) (c : k) :
    ∃ f, (DottedTL.pol k).map (dottedSymmetrizer k t n).1 f = f ∧ DottedTL.count n r f = c ∧
      ∀ r', r' ≠ r → DottedTL.count n r' f = 0 := by
  obtain ⟨f₀, hf₀⟩ : ∃ F : (Fin n → Bool) → k, Kirby.Pol.signedCount k r F = c ∧
      ∀ r', r' ≠ r → Kirby.Pol.signedCount k r' F = 0 := by
    rcases n with _ | n
    · obtain rfl : r = 0 := by omega
      exact ⟨fun _ => c, by rw [Kirby.Pol.signedCount_fin_zero, if_pos rfl], fun r' hr' => by
        rw [Kirby.Pol.signedCount_fin_zero, if_neg hr']⟩
    · obtain ⟨F, -, hF⟩ := Kirby.Pol.exists_signedCount hr c
      exact ⟨F, hF⟩
  obtain ⟨f, rfl⟩ := (DottedTL.flat_bijective (k := k) n).2 f₀
  exact ⟨_, symmetrised_idem t n f, (count_dottedSymmetrizer t n r f).trans hf₀.1,
    fun r' hr' => (count_dottedSymmetrizer t n r' f).trans (hf₀.2 r' hr')⟩

/-- **The polynomial representation of `Symⁿ` has dimension `n + 1`.** -/
theorem finrank_symmetrised (n : ℕ) :
    Module.finrank k
      (LinearMap.range ((DottedTL.pol k).map (dottedSymmetrizer k t n).1).hom) = n + 1 := by
  let C : LinearMap.range ((DottedTL.pol k).map (dottedSymmetrizer k t n).1).hom →ₗ[k]
      Fin (n + 1) → k :=
    LinearMap.pi fun r => DottedTL.count n r ∘ₗ Submodule.subtype _
  have fixed : ∀ x : LinearMap.range ((DottedTL.pol k).map (dottedSymmetrizer k t n).1).hom,
      (DottedTL.pol k).map (dottedSymmetrizer k t n).1 x.1 = x.1 := by
    rintro ⟨_, g, rfl⟩
    exact symmetrised_idem t n g
  have hC : Function.Bijective C := by
    refine ⟨(injective_iff_map_eq_zero C).2 fun x hx => Subtype.ext ?_, fun v => ?_⟩
    · exact eq_zero_of_count t (fixed x) fun r hr => congrFun hx ⟨r, by omega⟩
    · choose g hg hgc hgc' using fun r : Fin (n + 1) =>
        exists_symmetrised t (k := k) (Nat.le_of_lt_succ r.2) (v r)
      refine ⟨∑ r, ⟨g r, g r, hg r⟩, funext fun r => ?_⟩
      simp only [map_sum, C, LinearMap.pi_apply, LinearMap.comp_apply,
        Submodule.subtype_apply]
      rw [Finset.sum_eq_single r (fun b _ hb => hgc' b r fun h => hb (Fin.ext h.symm))
        fun h => absurd (Finset.mem_univ r) h]
      exact hgc r
  rw [(LinearEquiv.ofBijective C hC).finrank_eq, Module.finrank_fin_fun]

/-- **The maps `U` are injective on `Symⁿ`.** -/
theorem eq_zero_of_map_symPowerStep {t s : ℤ} (n : ℕ) (h : t - s = 2)
    {f : (DottedTL.pol k).obj (DottedTL.obj k n)}
    (hf : (DottedTL.pol k).map (dottedSymmetrizer k t n).1 f = f)
    (hU : (DottedTL.pol k).map ((symPowerStep (k := k) n h).f PUnit.unit PUnit.unit).1 f = 0) :
    f = 0 :=
  eq_zero_of_count t hf fun r _ => by
    have := count_transition n r h f
    change DottedTL.count (n + 2) (r + 2) _ = _ at this
    erw [hU, map_zero] at this
    simpa using this.symm

/-- A composite of transition maps raises the degree of the signed count by two at each step and
changes its sign as often. -/
theorem count_kirbySystem_map (m a i : ℕ) :
    ∃ g : ShiftedDottedTL.obj k (-((m + 2 * a : ℕ) : ℤ)) (m + 2 * a) ⟶
        ShiftedDottedTL.obj k (-((m + 2 * (a + i) : ℕ) : ℤ)) (m + 2 * (a + i)),
      ((kirbySystem k m).map (homOfLE (Nat.le_add_right a i))).f = (Mat_.embedding _).map g ∧
      ∀ r f, DottedTL.count (m + 2 * (a + i)) (r + 2 * i) ((DottedTL.pol k).map g.1 f) =
        (-1 : k) ^ i * DottedTL.count (m + 2 * a) r f := by
  induction i with
  | zero =>
    refine ⟨dottedSymmetrizer k _ _, ?_, fun r f => ?_⟩
    · rw [Subsingleton.elim (homOfLE (Nat.le_add_right a 0)) (𝟙 a), CategoryTheory.Functor.map_id]
      rfl
    · rw [pow_zero, one_mul]
      exact count_dottedSymmetrizer _ _ _ f
  | succ i ih =>
    obtain ⟨g, hg, hc⟩ := ih
    refine ⟨g ≫ (symPowerStep (k := k) (t := -((m + 2 * (a + i) : ℕ) : ℤ))
      (s := -((m + 2 * (a + i + 1) : ℕ) : ℤ)) (m + 2 * (a + i)) (by push_cast; ring)).f
        PUnit.unit PUnit.unit, ?_, fun r f => ?_⟩
    · rw [← homOfLE_comp (Nat.le_add_right a i) (Nat.le_succ (a + i)), Functor.map_comp,
        Idempotents.Karoubi.comp_f, hg]
      refine Eq.trans ?_ ((Mat_.embedding _).map_comp _ _).symm
      exact congrArg _ (congrArg Idempotents.Karoubi.Hom.f (Functor.ofSequence_map_homOfLE_succ
        (X := fun i : ℕ => symPower k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i))
        (fun i => symPowerStep (m + 2 * i) (by push_cast; ring)) (a + i)))
    · change DottedTL.count _ _ ((DottedTL.pol k).map (g.1 ≫ _) f) = _
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
      refine (count_transition (m + 2 * (a + i)) (r + 2 * i) _ _).trans ?_
      rw [hc r f, pow_succ]
      ring

/-- **The transition maps are injective on the symmetric powers.** -/
theorem kirbySystem_map_injective (m : ℕ) {a b : ℕ} (hab : a ≤ b)
    {f : (DottedTL.pol k).obj (DottedTL.obj k (m + 2 * a))}
    (hf : (DottedTL.pol k).map (dottedSymmetrizer k (-((m + 2 * a : ℕ) : ℤ)) (m + 2 * a)).1 f = f)
    (h : (DottedTL.pol k).map
      (((kirbySystem k m).map (homOfLE hab)).f PUnit.unit PUnit.unit).1 f = 0) : f = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨g, hg, hc⟩ := count_kirbySystem_map (k := k) m a i
  refine eq_zero_of_count _ hf fun r _ => ?_
  have := hc r f
  rw [hg] at h
  erw [h, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- No composite of transition maps vanishes. -/
theorem kirbySystem_map_ne_zero_of_le (m : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (kirbySystem k m).map (homOfLE hab) ≠ 0 := by
  intro h
  obtain ⟨f, hf, hc, -⟩ :=
    exists_symmetrised (k := k) (-((m + 2 * a : ℕ) : ℤ)) (Nat.zero_le (m + 2 * a)) 1
  have hz : (DottedTL.pol k).map
      (((kirbySystem k m).map (homOfLE hab)).f PUnit.unit PUnit.unit).1 f = 0 := by
    rw [h]
    exact ConcreteCategory.congr_hom ((DottedTL.pol k).map_zero _ _) f
  have hf0 := kirbySystem_map_injective m hab hf hz
  rw [hf0, map_zero] at hc
  exact zero_ne_one hc

end Representation

section Colours

variable (k : Type) [Field k] [CharZero k]

/-- **Halves of different parity are different colours.** -/
theorem not_nonempty_iso_kirbyColourPart {m n : ℕ} (h : m % 2 ≠ n % 2) :
    ¬ Nonempty (kirbyColourPart k m ≅ kirbyColourPart k n) := by
  rintro ⟨e⟩
  obtain ⟨u, v, huv⟩ := exists_ne_kirbyColourPart k m
  have := PrTensorLemmas.isFinitelyPresentable_indYoneda_obj ((kirbySystem k m).obj 0)
  have factor : ∀ w : Ind.yoneda.obj ((kirbySystem k m).obj 0) ⟶ kirbyColourPart k n, ∃ c,
      w = Ind.yoneda.map (0 : (kirbySystem k m).obj 0 ⟶ (kirbySystem k n).obj c) ≫
        colimit.ι (kirbySystem k n ⋙ Ind.yoneda) c := fun w => by
    obtain ⟨c, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (colimit.isColimit (kirbySystem k n ⋙ Ind.yoneda)) w
    refine ⟨c, hp.symm.trans (congrArg (· ≫ _) ?_)⟩
    obtain ⟨p, rfl⟩ := Ind.yoneda.map_surjective p
    refine congrArg _ (Karoubi.hom_ext _ _ ?_)
    funext x y
    exact ShiftedDottedTL.eq_zero_of_parity (t := -((m + 2 * 0 : ℕ) : ℤ))
      (s := -((n + 2 * c : ℕ) : ℤ)) (n := m + 2 * 0) (m := n + 2 * c) (by omega) (p.f x y)
  refine huv ((cancel_mono e.hom).1 ?_)
  obtain ⟨a, ha⟩ := factor (u ≫ e.hom)
  obtain ⟨b, hb⟩ := factor (v ≫ e.hom)
  have shift : ∀ {c d : ℕ} (_ : c ≤ d),
      Ind.yoneda.map (0 : (kirbySystem k m).obj 0 ⟶ (kirbySystem k n).obj c) ≫
          colimit.ι (kirbySystem k n ⋙ Ind.yoneda) c =
        Ind.yoneda.map (0 : (kirbySystem k m).obj 0 ⟶ (kirbySystem k n).obj d) ≫
          colimit.ι (kirbySystem k n ⋙ Ind.yoneda) d := fun {c d} hcd => by
    rw [← colimit.w (kirbySystem k n ⋙ Ind.yoneda) (homOfLE hcd), ← Category.assoc,
      Functor.comp_map, ← Ind.yoneda.map_comp, zero_comp]
  rw [ha, hb, shift (Nat.le_add_right a b), shift (Nat.le_add_left b a)]

end Colours

section Tuples

variable {C : Type*} [Category C] {r : ℕ} (i : Fin r)

/-- **Putting one entry among the others is an equivalence.** -/
theorem isEquivalence_colourInsert : (colourInsert (C := C) i).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (colourInsert (C := C) i)
    ((Functor.pi' fun j : {j // j ≠ i} => Pi.eval (fun _ : Fin r => C) j.1).prod'
      (Pi.eval (fun _ : Fin r => C) i))
    (NatIso.ofComponents
      (fun X : ({j : Fin r // j ≠ i} → C) × C =>
        Iso.prod (Pi.isoMk fun j : {j : Fin r // j ≠ i} =>
          (colourInsertEvalOther i j.1 j.2).app X) ((colourInsertEvalSelf i).app X))
      fun f => Prod.hom_ext (funext fun j => (colourInsertEvalOther i j.1 j.2).hom.naturality f)
        ((colourInsertEvalSelf i).hom.naturality f)).symm
    (NatIso.ofComponents (colourInsertRestrictIso i) fun f =>
      colourInsertRestrictIso_naturality i f)).isEquivalence_functor

/-- The insertion acts on each factor of a morphism at its own places. -/
theorem colourInsert_map_apply {P Q : ({j : Fin r // j ≠ i} → C) × C} (f : P ⟶ Q) :
    ((colourInsert i).map f i ≫ (colourInsertEvalSelf i).hom.app Q =
      (colourInsertEvalSelf i).hom.app P ≫ f.2) ∧
      ∀ (j : Fin r) (h : j ≠ i), (colourInsert i).map f j ≫
        (colourInsertEvalOther i j h).hom.app Q =
          (colourInsertEvalOther i j h).hom.app P ≫ f.1 ⟨j, h⟩ :=
  ⟨(colourInsertEvalSelf i).hom.naturality f,
    fun j h => (colourInsertEvalOther i j h).hom.naturality f⟩

end Tuples

end FoamCat

end
