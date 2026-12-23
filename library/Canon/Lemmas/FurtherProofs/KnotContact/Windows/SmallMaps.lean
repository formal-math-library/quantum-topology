/-
Small maps of semifree algebras count their generators.
-/
import Canon.Lemmas.NgDGA.IntegerTame
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Small maps and generators of degree one

A map of a semifree algebra to the dual numbers that sends the generators to multiples of `ε` sees
the linear part of the differential.  Suppose that it vanishes on all differentials for any small
values of some generators `C` of degree one.  Then a stable tame isomorphic algebra has as many
independent maps of this kind, and the pairs of a stabilisation are counted by their degrees.  So
the numbers of generators of degrees zero and one bound the number of elements of `C`.

## Main results

* `KnotContact.Windows.card_le_of_smallMap`: the bound.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA
open scoped DualNumber

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {X Y : Type*}

/-- The map of algebras with small values on the generators. -/
def smallMap (R : Type*) [CommRing R] [Algebra R S] (v : X → S) : FreeAlgebra R X →ₐ[R] S[ε] :=
  FreeAlgebra.lift R fun x => v x • ε

@[simp]
theorem smallMap_ι (v : X → S) (x : X) : smallMap R v (FreeAlgebra.ι R x) = v x • ε :=
  FreeAlgebra.lift_ι_apply ..

/-- Small values are linear in those of the generators. -/
theorem exists_smallMap_eq (u : FreeAlgebra R X) :
    ∃ (c : S) (l : (X → S) →ₗ[S] S), ∀ v, smallMap R v u = algebraMap S S[ε] c + l v • ε := by
  induction u using FreeAlgebra.induction with
  | grade0 r => exact ⟨algebraMap _ _ r, 0, fun v => by
      rw [AlgHom.commutes, LinearMap.zero_apply, zero_smul, add_zero]
      rfl⟩
  | grade1 x => exact ⟨0, LinearMap.proj x, fun v => by simp⟩
  | mul a b ha hb =>
    obtain ⟨c, l, h⟩ := ha
    obtain ⟨c', l', h'⟩ := hb
    refine ⟨c * c', c • l' + c' • l, fun t => ?_⟩
    rw [map_mul, h, h', map_mul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Algebra.smul_def, map_add, map_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination algebraMap S S[ε] (l t) * algebraMap S S[ε] (l' t) *
      DualNumber.eps_mul_eps (R := S)
  | add a b ha hb =>
    obtain ⟨c, l, h⟩ := ha
    obtain ⟨c', l', h'⟩ := hb
    refine ⟨c + c', l + l', fun t => ?_⟩
    rw [map_add, h, h', map_add, LinearMap.add_apply, add_smul]
    abel

/-- If only generators of degree one have values, then no others have small parts. -/
theorem snd_smallMap_eq_zero {deg : X → ℤ} {v : X → S} (hv : ∀ x, deg x ≠ 1 → v x = 0) {k : ℤ}
    (hk : k ≠ 1) {u : FreeAlgebra R X} (hu : u ∈ homog R deg k) : (smallMap R v u).snd = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
    · simp
    · rw [List.map_singleton, List.sum_singleton] at hw
      simp [hv a (hw.trans_ne hk)]
    · have h : (ε : S[ε]) * ε = 0 := DualNumber.eps_mul_eps
      simp [← mul_assoc, h]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

/-- The numbers of pairs in negative degrees agree if those of the generators do. -/
private theorem card_eq_of_neg {m m' : ℕ} {k : Fin m → ℤ} {k' : Fin m' → ℤ}
    (h : ∀ j < 0, Nat.card {i // k i + 1 = j} + Nat.card {i // k i = j} =
      Nat.card {i // k' i + 1 = j} + Nat.card {i // k' i = j}) {j : ℤ} (hj : j < 0) :
    Nat.card {i // k i = j} = Nat.card {i // k' i = j} := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (∀ i, b ≤ k i) ∧ ∀ i, b ≤ k' i := by
    obtain ⟨a, ha⟩ := (Set.finite_range k).bddBelow
    obtain ⟨a', ha'⟩ := (Set.finite_range k').bddBelow
    exact ⟨min a a', fun i => (min_le_left _ _).trans (ha ⟨i, rfl⟩),
      fun i => (min_le_right _ _).trans (ha' ⟨i, rfl⟩)⟩
  have h0 (j : ℤ) (hjb : j < b) : Nat.card {i // k i = j} = Nat.card {i // k' i = j} := by
    have : IsEmpty {i // k i = j} := ⟨fun i => by have := hb.1 i; have := i.2; omega⟩
    have : IsEmpty {i // k' i = j} := ⟨fun i => by have := hb.2 i; have := i.2; omega⟩
    simp
  have h1 (l : ℕ) : ∀ j < 0, j < b + l → Nat.card {i // k i = j} = Nat.card {i // k' i = j} := by
    induction l with
    | zero => exact fun j _ hj => h0 j (by simpa using hj)
    | succ l ih =>
      intro j hj hj'
      have h2 := h j hj
      have h3 := ih (j - 1) (by omega) (by push_cast at hj'; omega)
      simp only [← eq_sub_iff_add_eq] at h2
      omega
  exact h1 (j - b + 1).toNat j hj (by omega)

/-- The generators of a stabilisation in one degree. -/
private theorem card_degree [Finite X] (deg : X → ℕ) {m : ℕ} (k : Fin m → ℤ) (j : ℤ) :
    Nat.card {z // intStabDeg (fun x => (deg x : ℤ)) k z = j} =
      Nat.card {x // (deg x : ℤ) = j} +
        (Nat.card {i // k i + 1 = j} + Nat.card {i // k i = j}) := by
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl

/-- Generators of an algebra together with the first ones of some pairs. -/
private theorem card_union [Finite X] (P : Set X) {m : ℕ} (k : Fin m → ℤ) :
    Nat.card (Sum.inl '' P ∪ (Sum.inr ∘ Sum.inl) '' {i | k i = 0} : Set (X ⊕ (Fin m ⊕ Fin m))) =
      Nat.card P + Nat.card {i // k i = 0} := by
  rw [Nat.card_coe_set_eq, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective)]
  · rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨i, -, h⟩
    cases h

variable [Finite X] [Finite Y] {deg : X → ℕ} {d : X → FreeAlgebra R X} {deg' : Y → ℕ}
  {d' : Y → FreeAlgebra R Y}

/-- **Small maps count generators.**  If all small values of the generators `C` of degree one give
maps that vanish on the differentials, then a stable tame isomorphic algebra has enough generators
of degree one. -/
theorem card_le_of_smallMap [Nontrivial S] (h : IsStableTameIsomorphic deg d deg' d') {C : Set X}
    (hC : ∀ x ∈ C, deg x = 1)
    (hd : ∀ v : X → S, (∀ x, x ∉ C → v x = 0) → ∀ x, smallMap R v (d x) = 0) :
    Nat.card C + Nat.card {y // deg' y = 0} ≤
      Nat.card {y // deg' y = 1} + Nat.card {x // deg x = 0} := by
  obtain ⟨m, m', k, k', σ, hσ, l, hl, hc⟩ := isStableTameIsomorphic_iff.1 h
  obtain ⟨l', hl', h₁, h₂⟩ := exists_intProd_inverse hl
  let D := intStabDeg (fun x => (deg x : ℤ)) k
  let D' := intStabDeg (fun y => (deg' y : ℤ)) k'
  let Φ := l.prod.comp (rename R σ)
  let Ψ := (rename R σ.symm).comp l'.prod
  have hΨΦ (p) : Ψ (Φ p) = p := by
    change rename R σ.symm (l'.prod (l.prod (rename R σ p))) = p
    rw [← AlgHom.mul_apply, h₂, AlgHom.one_apply, rename_symm_rename]
  have hΦΨ (p) : Φ (Ψ p) = p := by
    change l.prod (rename R σ (rename R σ.symm (l'.prod p))) = p
    have e : rename R σ (rename R σ.symm (l'.prod p)) = l'.prod p := by simp
    rw [e, ← AlgHom.mul_apply, h₁, AlgHom.one_apply]
  have hΨd (w) : Ψ (FreeAlgebra.ι R w) ∈ homog R D (D' w) := by
    refine map_mem_homog (F := rename R σ.symm) (fun z => ?_) (intProd_mem_homog hl' w)
    have h2 := hσ (σ.symm z)
    rw [σ.apply_symm_apply] at h2
    rw [h2, rename_ι]
    exact ι_mem_homog D (σ.symm z)
  have hΨc (p) : intDer D (stabGen d) (Ψ p) = Ψ (intDer D' (stabGen d') p) := by
    have h2 : Φ (intDer D (stabGen d) (Ψ p)) = intDer D' (stabGen d') (Φ (Ψ p)) := hc (Ψ p)
    rw [← hΨΦ (intDer D (stabGen d) (Ψ p)), h2, hΦΨ]
  let G : Set (X ⊕ (Fin m ⊕ Fin m)) := Sum.inl '' C ∪ (Sum.inr ∘ Sum.inl) '' {i | k i = 0}
  let G' : Set (Y ⊕ (Fin m' ⊕ Fin m')) :=
    Sum.inl '' {y | deg' y = 1} ∪ (Sum.inr ∘ Sum.inl) '' {i | k' i = 0}
  let V : (G → S) →ₗ[S] X ⊕ (Fin m ⊕ Fin m) → S := Function.ExtendByZero.linearMap S Subtype.val
  have hV (v : G → S) (z : G) : V v z = v z := Subtype.val_injective.extend_apply v 0 z
  have hV' (v : G → S) (z) (hz : z ∉ G) : V v z = 0 :=
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hz (ha ▸ a.2)
  have hdeg (v : G → S) (z) (hz : D z ≠ 1) : V v z = 0 := hV' v z (by
    rintro (⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hz (by simp [D, intStabDeg, hC x hx])
    · exact hz (by simpa [D, intStabDeg] using hi))
  have hS (v : G → S) (p) : smallMap R (V v) (intDer D (stabGen d) p) = 0 := by
    induction p using FreeAlgebra.induction with
    | grade0 r => simp [intDer]
    | grade1 z =>
      rw [intDer, signedDer_ι]
      rcases z with x | i | i
      · have h2 : (smallMap R (V v)).comp (stabIncl R X (Fin m)) =
            smallMap R fun x => V v (.inl x) :=
          FreeAlgebra.hom_ext (funext fun x => by simp [stabIncl])
        refine (DFunLike.congr_fun h2 (d x)).trans (hd _ (fun x hx => hV' v _ ?_) x)
        rintro (⟨x', hx', h3⟩ | ⟨i, -, h3⟩)
        · exact hx (Sum.inl_injective h3 ▸ hx')
        · cases h3
      · rw [stabGen, smallMap_ι, hV' v _ (by rintro (⟨x, -, h2⟩ | ⟨i, -, h2⟩) <;> cases h2),
          zero_smul]
      · exact map_zero _
    | mul a b ha hb =>
      rw [intDer] at ha hb ⊢
      simp [signedDer_mul, ha, hb]
    | add a b ha hb => simp [ha, hb]
  choose c L hL using fun z => exists_smallMap_eq (S := S) (Ψ (FreeAlgebra.ι R z))
  have hL0 (v : G → S) (hv : ∀ z : G', L z (V v) = 0) (z) : L z (V v) = 0 := by
    have h2 : (smallMap R (V v) (Ψ (FreeAlgebra.ι R z))).snd = L z (V v) := by
      simp [hL, TrivSqZeroExt.algebraMap_eq_inl]
    by_cases hz : D' z = 1
    · rcases z with y | i | i
      · exact hv ⟨_, .inl ⟨y, by simpa [D', intStabDeg] using hz, rfl⟩⟩
      · exact hv ⟨_, .inr ⟨i, by simpa [D', intStabDeg] using hz, rfl⟩⟩
      · have h3 := hΨc (FreeAlgebra.ι R (.inr (.inl i)))
        rw [intDer, intDer, signedDer_ι, stabGen] at h3
        rw [← h2, ← h3]
        exact congrArg TrivSqZeroExt.snd (hS v _)
    · rw [← h2, snd_smallMap_eq_zero (hdeg v) hz (hΨd z)]
  have hinj : Function.Injective (LinearMap.pi fun z : G' => (L z).comp V) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h2 : (smallMap R (V v)).comp Ψ = (smallMap R 0).comp Ψ :=
      FreeAlgebra.hom_ext (funext fun z => by simp [hL, hL0 v (congrFun hv)])
    funext z
    have h3 := DFunLike.congr_fun h2 (Φ (FreeAlgebra.ι R z))
    simpa [hΨΦ, hV] using congrArg TrivSqZeroExt.snd h3
  have hcard : Nat.card G ≤ Nat.card G' := by
    have := Fintype.ofFinite G
    have := Fintype.ofFinite G'
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact card_le_of_injective S _ hinj
  rw [card_union, card_union] at hcard
  have hσ' (j : ℤ) := (Nat.card_congr (σ.subtypeEquiv (p := fun z => D z = j)
    (q := fun z => D' z = j) fun z => (congrArg (· = j) (hσ z).symm).to_iff)).symm
  simp only [D, D', card_degree] at hσ'
  have hneg : Nat.card {i // k i = -1} = Nat.card {i // k' i = -1} := by
    refine card_eq_of_neg (fun j hj => ?_) (by omega)
    have h2 := hσ' j
    have : IsEmpty {x // (deg x : ℤ) = j} := ⟨fun x => by have := x.2; omega⟩
    have : IsEmpty {y // (deg' y : ℤ) = j} := ⟨fun y => by have := y.2; omega⟩
    simpa using h2.symm
  have h0 := hσ' 0
  simp only [Nat.cast_eq_zero, ← eq_neg_iff_add_eq_zero] at h0
  have h1 : Nat.card {y | deg' y = 1} = Nat.card {y // deg' y = 1} := rfl
  omega

end KnotContact.Windows
