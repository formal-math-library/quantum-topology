/-
Categories with the fusion rules of O(1): one invertible self-dual generator.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientModel
import Canon.Lemmas.Grothendieck.ClassIso
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.UnitEndTrace.Simple

/-!
# The rank one case

Let `X` be an object with `X ⊗ X ≅ 𝟙`, `X` not isomorphic to `𝟙`, and let `𝟙` and `X` be the
simple objects of a semisimple braided tensor category.

* `TubaWenzl.exists_rankOne_scalars`: the braiding of `X` with itself is a scalar `c` with
  `c ^ 4 = 1` and the loop value is `c ^ 2`.
* `TubaWenzl.isBoxRuleLabelling_rankOne`: `𝟙` and `X` are labelled by the diagrams of at most one
  box.
* `TubaWenzl.isKauffmanQuotient_rankOne`: for the scalar `c` the category is the quotient of the
  Kauffman category with kink value `c`, loop value `c ^ 2` and every skein parameter `z` with
  `z (1 - c ^ 2) = c - c⁻¹`.
* `TubaWenzl.IsKauffmanQuotient.exists_rankOne_of_iso`: a category with the Grothendieck ring of
  a quotient with invertible generator has such an object.
* `TubaWenzl.Tower.IsPowerTower.nonempty_tensor_self_iso`: for loop value `1` and `r ^ 2 = 1` the
  generator of a nondegenerate generated power tower is invertible.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl Module

namespace TubaWenzl

universe w v u v' u'

/-- Tangles join powers of the same parity only. -/
theorem IsTangleValue.modEq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {X : C} {p : ExactPairing X X} {n m : ℕ}
    {f : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m} (h : IsTangleValue p n m f) :
    n ≡ m [MOD 2] := by
  induction h with
  | id => exact rfl
  | comp _ _ h h' => exact h.trans h'
  | strand _ h => exact h.add_right 1
  | cup n => simp [Nat.ModEq]
  | cap n => simp [Nat.ModEq]
  | crossing => exact rfl
  | crossingInv => exact rfl

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C]

include k in
/-- The object of a self-inverse class is simple. -/
theorem simple_of_tensor_self {X : C} (h : Nonempty (X ⊗ X ≅ 𝟙_ C)) : Simple X := by
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have hi : IsInvertible X := IsInvertible.of_tensorIso h.some h.some
  have := hi.simple_tensor_left k (𝟙_ C)
  exact Simple.of_iso (ρ_ X).symm

include k in
/-- Two classes of simple objects are those of two diagrams. -/
theorem isBoxRuleLabelling_rankOne {X : C} (h : Nonempty (X ⊗ X ≅ 𝟙_ C))
    (hX : IsEmpty (𝟙_ C ≅ X)) (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ X))
    (L : YoungDiagram → C) (h0 : L ⊥ = 𝟙_ C) (h1 : L oneBox = X) :
    IsBoxRuleLabelling {⊥, oneBox} L := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := simple_of_tensor_self (k := k) h
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  have hne : (⊥ : YoungDiagram) ≠ oneBox := fun e => by
    have := congrArg YoungDiagram.card e
    rw [YoungDiagram.card_bot] at this
    exact absurd this (by decide)
  refine ⟨Or.inl rfl, Or.inr rfl, ⟨eqToIso h0.symm⟩, ?_, fun Y hY => ?_, ?_⟩
  · rintro μ (rfl | rfl)
    · rw [h0]; infer_instance
    · rw [h1]; infer_instance
  · rcases hall Y hY with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · refine ⟨⊥, ⟨Or.inl rfl, ⟨e ≪≫ eqToIso h0.symm⟩⟩, ?_⟩
      rintro ν ⟨rfl | rfl, ⟨e'⟩⟩
      · rfl
      · exact (hX.false (e.symm ≪≫ e' ≪≫ eqToIso h1)).elim
    · refine ⟨oneBox, ⟨Or.inr rfl, ⟨e ≪≫ eqToIso h1.symm⟩⟩, ?_⟩
      rintro ν ⟨rfl | rfl, ⟨e'⟩⟩
      · exact (hX.false ((e.symm ≪≫ e' ≪≫ eqToIso h0).symm)).elim
      · rfl
  · intro μ hμ
    obtain ⟨ρ, hρ, hadj, huniq, ⟨e⟩⟩ : ∃ ρ ∈ ({⊥, oneBox} : Set YoungDiagram), Adjacent μ ρ ∧
        (∀ ν ∈ ({⊥, oneBox} : Set YoungDiagram), Adjacent μ ν → ν = ρ) ∧
        Nonempty (L μ ⊗ L oneBox ≅ L ρ) := by
      rcases hμ with rfl | rfl
      · refine ⟨oneBox, Or.inr rfl, (YoungDiagram.oneBox_bot_iff _).2 rfl,
          fun ν _ hν => (YoungDiagram.oneBox_bot_iff ν).1 hν, ⟨?_⟩⟩
        exact whiskerRightIso (eqToIso h0) _ ≪≫ λ_ _
      · refine ⟨⊥, Or.inl rfl, (YoungDiagram.oneBox_box_iff _).2 (Or.inl rfl), ?_,
          ⟨(eqToIso h1 ⊗ᵢ eqToIso h1) ≪≫ h.some ≪≫ eqToIso h0.symm⟩⟩
        rintro ν (rfl | rfl) hν
        · rfl
        · rcases (YoungDiagram.oneBox_box_iff _).1 hν with e | e | e
          exacts [e, absurd (congrArg YoungDiagram.card e) (by decide),
            absurd (congrArg YoungDiagram.card e) (by decide)]
    let : Unique {ν // ν ∈ ({⊥, oneBox} : Set YoungDiagram) ∧ Adjacent μ ν} :=
      { default := ⟨ρ, hρ, hadj⟩, uniq := fun ν => Subtype.ext (huniq ν.1 ν.2.1 ν.2.2) }
    exact ⟨inferInstance, ⟨e ≪≫ (biproductUniqueIso
      fun ν : {ν // ν ∈ ({⊥, oneBox} : Set YoungDiagram) ∧ Adjacent μ ν} => L ν).symm⟩⟩

variable [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

include k in
/-- **The scalars of an object with `X ⊗ X ≅ 𝟙`.** It is dual to itself, its braiding with
itself is a scalar `c` with `c ^ 4 = 1`, and the cup over a cap and the loop are `c ^ 2`. -/
theorem exists_rankOne_scalars {X : C} (h : Nonempty (X ⊗ X ≅ 𝟙_ C)) :
    ∃ (p : ExactPairing X X) (c : k), c ^ 4 = 1 ∧ (β_ X X).hom = c • 𝟙 (X ⊗ X) ∧
      p.coevaluation' ≫ p.evaluation' = c ^ 2 • 𝟙 (𝟙_ C) ∧
      p.evaluation' ≫ p.coevaluation' = c ^ 2 • 𝟙 (X ⊗ X) := by
  have := IsLocallyFinite.hasKernels k C
  have := simple_of_tensor_self (k := k) h
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  obtain ⟨φ⟩ := h
  have : Simple (X ⊗ X) := Simple.of_iso φ
  have hend : ∀ f : X ⊗ X ⟶ X ⊗ X, ∃ a : k, f = a • 𝟙 (X ⊗ X) := fun f =>
    FSymbol.exists_eq_smul_id_of_simple (k := k) (X ⊗ X) f
  obtain ⟨p⟩ := nonempty_exactPairing_of_hom k (A := X) (B := X)
    ⟨φ.inv, fun h0 => id_nonzero (𝟙_ C) (by rw [← φ.inv_hom_id, h0, zero_comp])⟩
  let := p
  obtain ⟨c, hc⟩ := hend (β_ X X).hom
  obtain ⟨δ, hδ⟩ := FSymbol.exists_eq_smul_id_of_simple (k := k) (𝟙_ C) (η_ X X ≫ ε_ X X)
  obtain ⟨s, hs⟩ := hend (ε_ X X ≫ η_ X X)
  have hF : SelfDual.capFirst X ≫ SelfDual.cupFirst X = δ • 𝟙 X := by
    simp only [SelfDual.capFirst, SelfDual.cupFirst, Category.assoc]
    rw [← comp_whiskerRight_assoc, hδ, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  have hcc : SelfDual.onFirst (β_ X X).hom = c • 𝟙 ((X ⊗ X) ⊗ X) ∧
      SelfDual.onLast (β_ X X).hom = c • 𝟙 ((X ⊗ X) ⊗ X) := by
    constructor
    · rw [SelfDual.onFirst, hc, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
    · rw [SelfDual.onLast, hc, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  have h1 : c * c = δ := by
    have e := congrArg (· ≫ SelfDual.cupFirst X) (SelfDual.capLast_braiding X)
    simp only [hcc.1, hcc.2, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      SelfDual.capLast_cupFirst, smul_smul, hF] at e
    exact smul_left_injective k (id_nonzero X) e
  have h2 : c * c * δ = 1 := by
    have e := congrArg (· ≫ SelfDual.cupFirst X) (SelfDual.capFirst_braiding X)
    simp only [hcc.1, hcc.2, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      SelfDual.capLast_cupFirst, smul_smul, hF] at e
    exact smul_left_injective k (id_nonzero X) (e.trans (one_smul k _).symm)
  have hη : η_ X X ≠ 0 := fun h0 => id_nonzero X <| by
    rw [← SelfDual.capFirst_cupLast (X := X), SelfDual.capFirst, h0,
      MonoidalPreadditive.zero_whiskerRight, comp_zero, zero_comp]
  have hsδ : s = δ := by
    refine smul_left_injective k hη ?_
    change s • η_ X X = δ • η_ X X
    calc s • η_ X X = η_ X X ≫ (ε_ X X ≫ η_ X X) := by
          rw [hs, Linear.comp_smul, Category.comp_id]
      _ = δ • η_ X X := by rw [reassoc_of% hδ, Linear.smul_comp, Category.id_comp]
  refine ⟨p, c, ?_, hc, ?_, ?_⟩
  · linear_combination h2 + c ^ 2 * h1
  · rw [sq, h1]; exact hδ
  · rw [sq, h1, ← hsδ]; exact hs

include k in
/-- **The rank one quotient.** With the scalar `c` of the braiding the category is the quotient of
the Kauffman category with kink value `c`, loop value `c ^ 2` and any skein parameter `z` for
which `z (1 - c ^ 2) = c - c⁻¹`. -/
theorem isKauffmanQuotient_rankOne {X : C} (h : Nonempty (X ⊗ X ≅ 𝟙_ C))
    (hX : IsEmpty (𝟙_ C ≅ X)) (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ X))
    {c z : k} (hc : (β_ X X).hom = c • 𝟙 (X ⊗ X)) (hz : z * (1 - c ^ 2) = c - c⁻¹) :
    IsKauffmanQuotient k X z c⁻¹ (c ^ 2) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  have hsX := simple_of_tensor_self (k := k) h
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  obtain ⟨p, c', hc4, hc', hloop, hcap⟩ := exists_rankOne_scalars (k := k) h
  have : Simple (X ⊗ X) := Simple.of_iso h.some
  obtain rfl : c' = c := smul_left_injective k (id_nonzero (X ⊗ X)) (hc'.symm.trans hc)
  have hc0 : c' ≠ 0 := fun h0 => by simp [h0] at hc4
  have hinv : (β_ X X).inv = c'⁻¹ • 𝟙 (X ⊗ X) := by
    rw [← cancel_mono (β_ X X).hom, Iso.inv_hom_id, hc, Linear.smul_comp, Linear.comp_smul,
      smul_smul, inv_mul_cancel₀ hc0, one_smul, Category.id_comp]
  obtain ⟨L, h0, h1⟩ : ∃ L : YoungDiagram → C, L ⊥ = 𝟙_ C ∧ L oneBox = X :=
    ⟨fun μ => if μ = oneBox then X else 𝟙_ C, if_neg fun e => by
      have := congrArg YoungDiagram.card e
      rw [YoungDiagram.card_bot] at this
      exact absurd this (by decide), if_pos rfl⟩
  have hL := isBoxRuleLabelling_rankOne (k := k) h hX hall L h0 h1
  have hS : IsConnectedBelow ({⊥, oneBox} : Set YoungDiagram) := by
    rintro μ (rfl | rfl) hμ
    · exact absurd YoungDiagram.card_bot hμ
    · exact ⟨⊥, Or.inl rfl, bot_le, by rw [YoungDiagram.card_bot]; decide⟩
  have hpow : ∀ n, Simple (BraidRep.tensorPow X n) := fun n => by
    have key : ∀ n, Nonempty (BraidRep.tensorPow X n ≅ 𝟙_ C) ∨
        Nonempty (BraidRep.tensorPow X n ≅ X) := by
      intro n
      induction n with
      | zero => exact Or.inl ⟨Iso.refl _⟩
      | succ n ih =>
        rcases ih with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
        · exact Or.inr ⟨whiskerLeftIso X e ≪≫ ρ_ X⟩
        · exact Or.inl ⟨whiskerLeftIso X e ≪≫ h.some⟩
    rcases key n with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact Simple.of_iso e
    · exact Simple.of_iso e
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have : IsIdempotentComplete C :=
    letI := IsLocallyFinite.toAbelian k C
    inferInstance
  refine ⟨inv_ne_zero hc0, by rw [inv_inv]; linear_combination hz,
    finrank_end_simple k _, ⟨p, ?_, ?_, ?_, ?_, ?_⟩, ‹_›, ‹_›, fun Z => ?_,
    fun f hf => exists_comp_ne_zero k f hf⟩
  · rw [hc, hinv, hcap, ← sub_smul, ← hz, mul_smul, sub_smul, one_smul]
  · rw [hc, Linear.comp_smul, Category.comp_id, inv_inv]
  · rw [hc, Linear.smul_comp, Category.id_comp, inv_inv]
  · exact hloop
  · intro n m
    rw [range_tangleValue]
    refine span_isTangleValue_of_end hloop (pow_ne_zero 2 hc0)
      (fun n => Submodule.eq_top_iff'.2 fun f => ?_) (fun n m hnm f => ?_) n m
    · have := hpow n
      obtain ⟨a, rfl⟩ := FSymbol.exists_eq_smul_id_of_simple (k := k) (BraidRep.tensorPow X n) f
      exact Submodule.smul_mem _ a (Submodule.subset_span (IsTangleValue.id n))
    · subst h1
      have h' := hom_lpow_eq_zero_of_not_modEq k hL hnm
        ((lpowTensorPowIso _ n).hom ≫ f ≫ (lpowTensorPowIso _ m).inv)
      simpa using congrArg ((lpowTensorPowIso _ n).inv ≫ · ≫ (lpowTensorPowIso _ m).hom) h'
  · subst h1
    obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Z
    choose m hm using fun j => exists_retract_lpow k hL hS (Q j) (hQ j)
    refine ⟨l, m, fun j => e.hom ≫ b.π j ≫ (hm j).some.i ≫ (lpowTensorPowIso _ (m j)).hom,
      fun j => (lpowTensorPowIso _ (m j)).inv ≫ (hm j).some.r ≫ b.ι j ≫ e.inv, ?_⟩
    calc _ = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 Z := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A category with the ring of a rank one quotient.** If the generator of a quotient of the
Kauffman category squares to the unit object, a category with an isomorphic Grothendieck ring has two
simple objects `𝟙` and `X` with `X ⊗ X ≅ 𝟙`. -/
theorem IsKauffmanQuotient.exists_rankOne_of_iso {D : Type u'} [Category.{v'} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [BraidedCategory D] [IsTensor k D] [IsSemisimple D] {V : D} {z r d : k}
    (hV : IsKauffmanQuotient k V z r d) (hVV : Nonempty (V ⊗ V ≅ 𝟙_ D))
    (i : GrothendieckRing D ≃+* GrothendieckRing C)
    (hi : i '' GrothendieckRing.simpleClasses D = GrothendieckRing.simpleClasses C) :
    ∃ X : C, i (GrothendieckRing.mk V) = GrothendieckRing.mk X ∧ Nonempty (X ⊗ X ≅ 𝟙_ C) ∧
      IsEmpty (𝟙_ C ≅ X) ∧
      ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ X) := by
  obtain ⟨p, -, -, -, -, hspan⟩ := hV.exists_pairing_span
  have := IsLocallyFinite.hasKernels k D
  obtain ⟨φ⟩ := hVV
  have hV1 := simple_of_tensor_self (k := k) ⟨φ⟩
  have : Simple (𝟙_ D) := TensorCat.simple_unit k
  obtain ⟨X, hX, hXV⟩ : i (GrothendieckRing.mk V) ∈ GrothendieckRing.simpleClasses C :=
    hi ▸ ⟨_, ⟨V, hV1, rfl⟩, rfl⟩
  have hunit : IsEmpty (𝟙_ D ≅ V) := ⟨fun e => by
    have hz : Submodule.span k {f | IsTangleValue p 0 1 f} = ⊥ :=
      Submodule.span_eq_bot.2 fun f hf => absurd (IsTangleValue.modEq hf) (by decide)
    have h0 : e.hom ≫ (ρ_ V).inv = 0 := by
      have : (e.hom ≫ (ρ_ V).inv : BraidRep.tensorPow V 0 ⟶ BraidRep.tensorPow V 1) ∈
          (⊥ : Submodule k _) := hz ▸ (hspan 0 1).symm ▸ Submodule.mem_top
      exact (Submodule.mem_bot k).1 this
    refine id_nonzero (𝟙_ D) ?_
    rw [← e.hom_inv_id]
    simpa using congrArg (· ≫ (ρ_ V).hom ≫ e.inv) h0⟩
  refine ⟨X, hXV, GrothendieckRing.nonempty_iso_of_mk_eq k ?_, ⟨fun e => ?_⟩, fun Y hY => ?_⟩
  · rw [GrothendieckRing.mk_tensor, ← hXV, ← map_mul, ← GrothendieckRing.mk_tensor,
      GrothendieckRing.mk_eq_of_iso φ, GrothendieckRing.mk_unit, map_one,
      GrothendieckRing.mk_unit]
  · refine hunit.false (GrothendieckRing.nonempty_iso_of_mk_eq k (i.injective ?_)).some
    rw [hXV, ← GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit, map_one,
      GrothendieckRing.mk_unit]
  · obtain ⟨_, ⟨Z, hZ, rfl⟩, hZY⟩ : GrothendieckRing.mk Y ∈
        i '' GrothendieckRing.simpleClasses D := hi.symm ▸ ⟨Y, hY, rfl⟩
    obtain ⟨l, e, ι, π, hsum⟩ := hV.exists_retract Z
    obtain ⟨j, hj⟩ : ∃ j, ι j ≠ 0 := by
      by_contra hne
      push Not at hne
      refine id_nonzero Z ?_
      rw [← hsum]
      exact Finset.sum_eq_zero fun j _ => by rw [hne j, zero_comp]
    have hpow : ∀ n, Nonempty (BraidRep.tensorPow V n ≅ 𝟙_ D) ∨
        Nonempty (BraidRep.tensorPow V n ≅ V) := by
      intro n
      induction n with
      | zero => exact Or.inl ⟨Iso.refl _⟩
      | succ n ih =>
        rcases ih with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · exact Or.inr ⟨whiskerLeftIso V f ≪≫ ρ_ V⟩
        · exact Or.inl ⟨whiskerLeftIso V f ≪≫ φ⟩
    rcases hpow (e j) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · have hne : ι j ≫ f.hom ≠ 0 := fun h0 => hj (by
        rwa [← cancel_mono f.hom, zero_comp])
      have := isIso_of_hom_simple hne
      refine Or.inl (GrothendieckRing.nonempty_iso_of_mk_eq k ?_)
      rw [← hZY, GrothendieckRing.mk_eq_of_iso (asIso (ι j ≫ f.hom)), GrothendieckRing.mk_unit,
        map_one, GrothendieckRing.mk_unit]
    · have hne : ι j ≫ f.hom ≠ 0 := fun h0 => hj (by
        rwa [← cancel_mono f.hom, zero_comp])
      have := isIso_of_hom_simple hne
      refine Or.inr (GrothendieckRing.nonempty_iso_of_mk_eq k ?_)
      rw [← hZY, GrothendieckRing.mk_eq_of_iso (asIso (ι j ≫ f.hom)), hXV]

omit [IsTensor k C] [IsSemisimple C] [IsAlgClosed k] in
/-- In a nondegenerate generated power tower with loop value `1` and `r ^ 2 = 1` the cup over a
cap is the identity, so the generator squares to the unit object. -/
theorem Tower.IsPowerTower.nonempty_tensor_self_iso {X : C} {P : Param k}
    {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : k}
    (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hnd : ∀ x : End (lpow X 2), (∀ y, T.trace 2 (x * y) = 0) → x = 0)
    (hgen : ∀ n, Function.Surjective (T.genHom n)) (hd : P.d = 1) (hr : (P.r : k) ^ 2 = 1) :
    Nonempty (X ⊗ X ≅ 𝟙_ C) := by
  have he : T.e 0 = 1 := by
    refine (sub_eq_zero.1 (hnd _ fun y => ?_)).symm
    obtain ⟨x, rfl⟩ := hgen 2 y
    have hri : (P.r : k)⁻¹ = P.r := inv_eq_of_mul_eq_one_right (by rw [← sq, hr])
    have one : T.trace 2 (1 - T.e 0) = 0 := by
      change T.cond 0 (T.cond 1 (1 - T.e 0)) = 0
      rw [map_sub, T.cond_e, show (1 : End (lpow X 2)) = T.incl 1 1 from (map_one _).symm,
        T.cond_incl, hd, one_smul, sub_self, map_zero]
    induction x using BWMAlgebra.induction_last with
    | hone u v =>
      obtain ⟨a, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl u
      obtain ⟨b, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl v
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        mul_smul_comm, mul_one, one, smul_zero]
    | hg u v =>
      obtain ⟨a, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl u
      obtain ⟨b, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl v
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        genHom_gLast, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      have : T.trace 2 ((1 - T.e 0) * T.g 0) = 0 := by
        rw [sub_mul, one_mul, T.e_mul_g, hri]
        change T.cond 0 (T.cond 1 _) = 0
        rw [map_sub, map_smul, T.cond_g, T.cond_e, sub_self, map_zero]
      rw [this, smul_zero, smul_zero]
    | he u v =>
      obtain ⟨a, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl u
      obtain ⟨b, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl v
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        genHom_eLast, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      rw [sub_mul, one_mul, T.e_mul_e, hd, one_smul, sub_self, map_zero, smul_zero, smul_zero]
    | hadd a b ha hb => rw [map_add, mul_add, map_add, ha, hb, add_zero]
    | hsmul a b hb => rw [map_smul, mul_smul_comm, map_smul, hb, smul_zero]
  have hcap : γ ^ 2 • (p.evaluation' ≫ p.coevaluation') = 𝟙 (X ⊗ X) := by
    refine lastTwo_tensorUnit_injective ?_
    rw [← lastTwoAlgHom_apply k, map_smul, lastTwoAlgHom_apply, lastTwo_id]
    exact (hT.e_eq 0).symm.trans he
  refine ⟨⟨p.evaluation', γ ^ 2 • p.coevaluation', ?_, ?_⟩⟩
  · rw [Linear.comp_smul]; exact hcap
  · rw [Linear.smul_comp, hT.loop, hd, smul_smul, mul_one_div_cancel (pow_ne_zero 2 hγ), one_smul]

end TubaWenzl
