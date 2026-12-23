/-
The fusion label sets have parameters in the family of their column bound.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionUnique
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Model
import Mathlib.Logic.Small.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.Shrink

/-!
# Realisation of the fusion label sets

* `TubaWenzl.BraidedCategorification.changeRing`: the identification of the Grothendieck ring
  composed with an isomorphism of rings.
* `TubaWenzl.small_grothendieckRing`: the Grothendieck ring of a semisimple category labelled by
  diagrams is small, so the ring of a model may be taken in any universe.
* `TubaWenzl.exists_isFusionTriple_symplecticLabels`,
  `TubaWenzl.exists_isFusionTriple_orthoSymplecticLabels`,
  `TubaWenzl.exists_isFusionTriple_orthogonalLabels`: a fusion triple of these label sets, with
  `γ = 1` and `(q, r)` in the family of the column bound.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

namespace TubaWenzl

universe w' w v u

/-- The categorification of an isomorphic ring, with the same category. -/
noncomputable def BraidedCategorification.changeRing {k : Type*} [Field k] [IsAlgClosed k]
    {A : Type w} [Ring A] {B : Set A} (𝒞 : BraidedCategorification.{_, w, v, u} k B)
    {A' : Type w'} [Ring A'] (e : A' ≃+* A) :
    BraidedCategorification.{_, w', v, u} k (e ⁻¹' B) where
  C := 𝒞.C
  category := 𝒞.category
  abelian := 𝒞.abelian
  isSemisimple := 𝒞.isSemisimple
  linear := 𝒞.linear
  monoidal := 𝒞.monoidal
  braided := 𝒞.braided
  isTensor := 𝒞.isTensor
  iso := ⟨e.trans 𝒞.iso.1, (Set.image_comp 𝒞.iso.1 e _).trans
    ((congrArg (Set.image 𝒞.iso.1) (Set.image_preimage_eq B e.surjective)).trans 𝒞.iso.2)⟩

section Small

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [IsSemisimple C]
  {S : Set YoungDiagram} {X : YoungDiagram → C}

/-- The Grothendieck ring of a semisimple category with simple objects labelled by diagrams is
small in every universe. -/
theorem small_grothendieckRing (h : IsBoxRuleLabelling S X) :
    Small.{w} (GrothendieckRing C) := by
  have hex : ∀ Q : Skeleton C, ∃ l : Σ n, Fin n → S, ∃ b : Bicone fun i => X (l.2 i).1,
      Nonempty b.IsBilimit ∧ Nonempty ((fromSkeleton C).obj Q ≅ b.pt) := fun Q => by
    obtain ⟨n, T, b, hT, ⟨hb⟩, e⟩ := IsSemisimple.isSemisimpleObject ((fromSkeleton C).obj Q)
    choose lab hlab _ using fun i => h.2.2.2.2.1 (T i) (hT i)
    let e' := fun i => (hlab i).2.some
    refine ⟨⟨n, fun i => ⟨lab i, (hlab i).1⟩⟩,
      { pt := b.pt
        π := fun i => b.π i ≫ (e' i).hom
        ι := fun i => (e' i).inv ≫ b.ι i
        ι_π := fun i j => ?_ }, ?_, e⟩
    · by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    · exact ⟨isBilimitOfTotal _ (by simpa using IsBilimit.total hb)⟩
  choose lab b hb he using hex
  have hinj : Function.Injective lab := fun Q Q' hQ => by
    have key : ∀ (l l' : Σ n, Fin n → S) (c : Bicone fun i => X (l.2 i).1)
        (c' : Bicone fun i => X (l'.2 i).1), l = l' → c.IsBilimit → c'.IsBilimit →
        Nonempty (c.pt ≅ c'.pt) := by
      rintro l _ c c' rfl hc hc'
      exact ⟨hc.isColimit.coconePointUniqueUpToIso hc'.isColimit⟩
    obtain ⟨e⟩ := key _ _ (b Q) (b Q') hQ (hb Q).some (hb Q').some
    exact skeleton_skeletal C ⟨(fromSkeleton C).preimageIso
      ((he Q).some ≪≫ e ≪≫ (he Q').some.symm)⟩
  have : Small.{w} (Skeleton C) := small_of_injective hinj
  have : Small.{w} (MonoidAlgebra ℤ (Skeleton C)) :=
    small_of_injective (DFunLike.coe_injective.comp
      (MonoidAlgebra.coeff_injective (R := ℤ) (M := Skeleton C)))
  exact small_of_surjective GrothendieckRing.ofMonoidAlgebra_surjective

omit [IsSemisimple C] in
/-- A labelling stays one when its objects are replaced by isomorphic ones. -/
theorem IsBoxRuleLabelling.congr_iso [HasFiniteBiproducts C] (h : IsBoxRuleLabelling S X)
    {Y : YoungDiagram → C} (e : ∀ μ, Nonempty (X μ ≅ Y μ)) : IsBoxRuleLabelling S Y := by
  obtain ⟨h0, h1, ⟨e0⟩, hs, hu, hr⟩ := h
  refine ⟨h0, h1, ⟨e0 ≪≫ (e ⊥).some⟩, fun μ hμ => ?_, fun Z hZ => ?_, fun μ hμ => ?_⟩
  · have := hs μ hμ
    exact Simple.of_iso (e μ).some.symm
  · obtain ⟨μ, ⟨hμ, ⟨f⟩⟩, huniq⟩ := hu Z hZ
    exact ⟨μ, ⟨hμ, ⟨f ≪≫ (e μ).some⟩⟩,
      fun ν ⟨hν, ⟨g⟩⟩ => huniq ν ⟨hν, ⟨g ≪≫ (e ν).some.symm⟩⟩⟩
  · have : Finite {ν : YoungDiagram // ν ∈ S ∧ Adjacent μ ν} :=
      ((YoungDiagram.finite_setOf_oneBox μ).subset fun ν hν => hν.2).to_subtype
    obtain ⟨_, ⟨f⟩⟩ := hr μ hμ
    exact ⟨inferInstance, ⟨tensorIso (e μ).some.symm (e _).some.symm ≪≫ f ≪≫
      biproduct.mapIso fun ν => (e ν.1).some⟩⟩

end Small

/-- The loop value of a pair with `r ≠ -q` and `q r ≠ 1` does not vanish. -/
theorem loop_ne_zero {q r : ℂ} (hq : q ≠ 0) (hr : r ≠ 0) (hq2 : q ^ 2 ≠ 1) (h1 : r ≠ -q)
    (h2 : q * r ≠ 1) : (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0 := by
  have hd : q - q⁻¹ ≠ 0 := fun h => hq2 (by
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ hq)
  intro h
  rw [div_add_one hd, div_eq_zero_iff] at h
  have e : (r + q) * (q * r - 1) = (r - r⁻¹ + (q - q⁻¹)) * (q * r) := by field_simp; ring
  rw [h.resolve_right hd, zero_mul] at e
  rcases mul_eq_zero.1 e with e | e
  exacts [h1 (eq_neg_of_add_eq_zero_left e), h2 (sub_eq_zero.1 e)]

/-- A fusion triple of a symplectic label set in its family, with `γ = 1`. -/
theorem exists_isFusionTriple_symplecticLabels {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    ∃ q : ℂ, IsFusionTriple (symplecticLabels N M) q (-q ^ (2 * N + 1)) 1 ∧
      IsFusionParameter (symplecticLabels N M) q (familyValue false N q) := by
  set L := 2 * N + 2 * M + 2 with hL
  obtain ⟨q, hq⟩ : ∃ q : ℂ, IsPrimitiveRoot q (2 * L) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 * L) (by omega)⟩
  have h2 : IsPrimitiveRoot (q ^ 2) L := hq.pow (by omega) rfl
  have hm1 : q ^ L = -1 := (hq.pow (by omega) (mul_comm 2 L)).eq_neg_one_of_two_right
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hne : q ^ 2 ≠ 1 := h2.ne_one (by omega)
  have hp : IsFusionParameter (symplecticLabels N M) q (-q ^ (2 * N + 1)) := by
    refine ⟨L, N, M, h2, loop_ne_zero hq0 (neg_ne_zero.2 (pow_ne_zero _ hq0)) hne (fun h => ?_)
      (fun h => ?_), Or.inr (Or.inr (Or.inr ⟨rfl, ⟨by omega, rfl⟩, by omega, ?_⟩))⟩
    · refine h2.pow_ne_one_of_pos_of_lt hN.ne' (by omega) ?_
      rw [← pow_mul]
      refine mul_right_cancel₀ hq0 ?_
      rw [one_mul, ← pow_succ]
      exact neg_injective h
    · refine h2.pow_ne_one_of_pos_of_lt (l := 2 * N + 2) (by omega) (by omega) ?_
      rw [← pow_mul, show 2 * (2 * N + 2) = 2 * N + 2 + (2 * N + 2) by ring, pow_add,
        pow_succ' q (2 * N + 1)]
      linear_combination (q * q ^ (2 * N + 1) - 1) * (-h)
    · rw [inv_neg, neg_neg]
      apply inv_eq_of_mul_eq_one_right
      rw [mul_neg, ← pow_add, show 2 * N + 1 + (2 * M + 1) = L by omega, hm1, neg_neg]
  refine ⟨q, ⟨Or.inl rfl, isOfFinOrder_iff_pow_eq_one.2 ⟨2 * L, by omega, hq.pow_eq_one⟩,
    fun h => hne (by rw [h, one_pow]), fun h => hne (by rw [h, neg_one_sq]),
    ⟨(2 * N + 1 : ℕ), Or.inr (by rw [zpow_natCast])⟩, Or.inl hp⟩, hp⟩

/-- A fusion triple of an ortho-symplectic label set with odd `N` in its family, with `γ = 1`. -/
theorem exists_isFusionTriple_orthoSymplecticLabels {N M : ℕ} (hN : 3 ≤ N) (hodd : Odd N)
    (hM : 0 < M) :
    ∃ q : ℂ, IsFusionTriple (orthoSymplecticLabels N M) q (q ^ (N - 1)) 1 ∧
      IsFusionParameter (orthoSymplecticLabels N M) q (familyValue true N q) := by
  set L := N + 2 * M with hL
  obtain ⟨q, hq⟩ : ∃ q : ℂ, IsPrimitiveRoot q L := ⟨_, Complex.isPrimitiveRoot_exp L (by omega)⟩
  have hco : Nat.Coprime 2 L := Nat.coprime_two_left.2 (hodd.add_even (even_two_mul M))
  have h2 : IsPrimitiveRoot (q ^ 2) L := hq.pow_of_coprime 2 hco
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hne : q ^ 2 ≠ 1 := h2.ne_one (by omega)
  have hp : IsFusionParameter (orthoSymplecticLabels N M) q (q ^ (N - 1)) := by
    refine ⟨L, N, M, h2, loop_ne_zero hq0 (pow_ne_zero _ hq0) hne (fun h => ?_) (fun h => ?_),
      Or.inr (Or.inl ⟨rfl, ⟨by omega, by omega, Or.inl rfl⟩, by omega, ?_⟩)⟩
    · refine h2.pow_ne_one_of_pos_of_lt (l := N - 2) (by omega) (by omega) ?_
      rw [show N - 1 = N - 2 + 1 by omega, pow_succ] at h
      have e : q ^ (N - 2) = -1 := mul_right_cancel₀ hq0 (by rw [h, neg_one_mul])
      rw [← pow_mul, mul_comm, pow_mul, e, neg_one_sq]
    · refine hq.pow_ne_one_of_pos_of_lt (l := N) (by omega) (by omega) ?_
      rwa [← pow_succ', show N - 1 + 1 = N by omega] at h
    · rw [neg_inj]
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, show N - 1 + (2 * M + 1) = L by omega, hq.pow_eq_one]
  refine ⟨q, ⟨Or.inl rfl, isOfFinOrder_iff_pow_eq_one.2 ⟨L, by omega, hq.pow_eq_one⟩,
    fun h => hne (by rw [h, one_pow]), fun h => hne (by rw [h, neg_one_sq]),
    ⟨(N - 1 : ℕ), Or.inl (by rw [zpow_natCast])⟩, Or.inl hp⟩, hp⟩

/-- A fusion triple of an orthogonal label set in its family, with `γ = 1`. -/
theorem exists_isFusionTriple_orthogonalLabels {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ∃ q : ℂ, IsFusionTriple (orthogonalLabels N M) q (q ^ (N - 1)) 1 ∧
      IsFusionParameter (orthogonalLabels N M) q (familyValue true N q) := by
  set L := N + M - 2 with hL
  obtain ⟨q, hq⟩ : ∃ q : ℂ, IsPrimitiveRoot q (2 * L) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 * L) (by omega)⟩
  have h2 : IsPrimitiveRoot (q ^ 2) L := hq.pow (by omega) rfl
  have hm1 : q ^ L = -1 := (hq.pow (by omega) (mul_comm 2 L)).eq_neg_one_of_two_right
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hne : q ^ 2 ≠ 1 := h2.ne_one (by omega)
  have hp : IsFusionParameter (orthogonalLabels N M) q (q ^ (N - 1)) := by
    refine ⟨L, N, M, h2, loop_ne_zero hq0 (pow_ne_zero _ hq0) hne (fun h => ?_) (fun h => ?_),
      Or.inl ⟨rfl, ⟨by omega, by omega, Or.inl rfl⟩, ⟨by omega, by omega, Or.inl ?_⟩⟩⟩
    · refine h2.pow_ne_one_of_pos_of_lt (l := N - 2) (by omega) (by omega) ?_
      rw [show N - 1 = N - 2 + 1 by omega, pow_succ] at h
      have e : q ^ (N - 2) = -1 := mul_right_cancel₀ hq0 (by rw [h, neg_one_mul])
      rw [← pow_mul, mul_comm, pow_mul, e, neg_one_sq]
    · refine hq.pow_ne_one_of_pos_of_lt (l := N) (by omega) (by omega) ?_
      rwa [← pow_succ', show N - 1 + 1 = N by omega] at h
    · rw [← inv_neg]
      apply inv_eq_of_mul_eq_one_right
      rw [neg_mul, ← pow_add, show N - 1 + (M - 1) = L by omega, hm1, neg_neg]
  refine ⟨q, ⟨Or.inl rfl, isOfFinOrder_iff_pow_eq_one.2 ⟨2 * L, by omega, hq.pow_eq_one⟩,
    fun h => hne (by rw [h, one_pow]), fun h => hne (by rw [h, neg_one_sq]),
    ⟨(N - 1 : ℕ), Or.inl (by rw [zpow_natCast])⟩, Or.inl hp⟩, hp⟩

end TubaWenzl
