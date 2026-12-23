/-
The tensor square of the vector representation of `so(7)` at level three.
-/
import Canon.KazhdanWenzl.HookObject
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination
import Canon.Lemmas.KazhdanWenzl.VectorFusion.QuantumGroup
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.Semisimple.SchurClass

/-!
# The square of the vector representation of `so(7)`

At level three the simple objects without spinors have the labels `(a, b, c)` with
`0 ≤ c ≤ b ≤ a` and `a + b ≤ 3`. So the square of the vector representation `V = (1, 0, 0)` is the
sum of the unit, of `(2, 0, 0)` and of `(1, 1, 0)`, and `(2, 1, 0)` occurs in the cube.

* `TensorCat.nonempty_iso_biprod_of_finrank`: a sum of three simple objects by its multiplicities.
* `TubaWenzl.IsVectorSublabelling.exists_square`: the square of `V`.
-/

open CategoryTheory Limits MonoidalCategory Module

universe w v u

namespace TensorCat

/-- An object in which three simple objects occur once each and no other simple object occurs is
their direct sum. -/
theorem nonempty_iso_biprod_of_finrank (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]
    [HasBinaryBiproducts C] {X A B D : C} [Simple A] [Simple B] [Simple D] (hAB : IsEmpty (A ≅ B))
    (hAD : IsEmpty (A ≅ D)) (hBD : IsEmpty (B ≅ D)) (hA : finrank k (A ⟶ X) = 1)
    (hB : finrank k (B ⟶ X) = 1) (hD : finrank k (D ⟶ X) = 1)
    (h : ∀ S : C, Simple S → Nontrivial (S ⟶ X) →
      Nonempty (S ≅ A) ∨ Nonempty (S ≅ B) ∨ Nonempty (S ≅ D)) : Nonempty (X ≅ A ⊞ (B ⊞ D)) := by
  have := IsLocallyFinite.hasKernels k C
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := hfin
  obtain ⟨d⟩ := nonempty_decomposition_out k X
  obtain ⟨d'⟩ := nonempty_decomposition_out k (A ⊞ (B ⊞ D))
  refine d.nonempty_iso_of_finrank_hom_eq d' SimpleClass.homOrthogonal_out (k := k) (fun i f => ?_)
    (fun i => SimpleClass.id_out_ne_zero i) fun i => ?_
  · obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, hc.symm⟩
  · have hz : ∀ {S T : C} [Simple S] [Simple T], IsEmpty (S ≅ T) → finrank k (S ⟶ T) = 0 :=
      fun h => (finrank_hom_simple_simple_eq_zero_iff k _ _).2 h
    have ho : ∀ {S T : C} [Simple S] [Simple T], Nonempty (S ≅ T) → finrank k (S ⟶ T) = 1 :=
      fun h => (finrank_hom_simple_simple_eq_one_iff k _ _).2 h
    rw [(homBiprodRightEquiv k _ _ _).finrank_eq, finrank_prod,
      (homBiprodRightEquiv k _ _ _).finrank_eq, finrank_prod]
    by_cases hX : Nontrivial (i.out ⟶ X)
    · rcases h i.out inferInstance hX with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · rw [ho ⟨e⟩, hz ⟨fun e' => hAB.false (e.symm ≪≫ e')⟩,
          hz ⟨fun e' => hAD.false (e.symm ≪≫ e')⟩,
          (Linear.homCongr k e (Iso.refl X)).finrank_eq, hA]
      · rw [ho ⟨e⟩, hz ⟨fun e' => hAB.false (e'.symm ≪≫ e)⟩,
          hz ⟨fun e' => hBD.false (e.symm ≪≫ e')⟩,
          (Linear.homCongr k e (Iso.refl X)).finrank_eq, hB]
      · rw [ho ⟨e⟩, hz ⟨fun e' => hAD.false (e'.symm ≪≫ e)⟩,
          hz ⟨fun e' => hBD.false (e'.symm ≪≫ e)⟩,
          (Linear.homCongr k e (Iso.refl X)).finrank_eq, hD]
    · have hn : ∀ {T : C} [Simple T], finrank k (T ⟶ X) = 1 → IsEmpty (i.out ≅ T) :=
        fun hT => ⟨fun e => hX (Module.nontrivial_of_finrank_pos (R := k)
          ((Linear.homCongr k e (Iso.refl X)).finrank_eq.trans hT ▸ one_pos))⟩
      have := not_nontrivial_iff_subsingleton.1 hX
      rw [hz (hn hA), hz (hn hB), hz (hn hD), finrank_zero_of_subsingleton]

end TensorCat

open TensorCat

namespace TubaWenzl

/-- The labels of the objects without spinors at level three. -/
theorem mem_weightsB_three_iff {a b c : ℤ} :
    ![a, b, c] ∈ weightsB 3 true 3 ↔ 0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a + b ≤ 3 := by
  rw [mem_weightsB_iff (by decide), if_pos rfl, simpleRoot_dotProduct_nonneg_iff_typeB]
  simp [Fin.forall_fin_succ]
  omega

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [IsFusion ℂ A] {L : (Fin 3 → ℤ) → A} {V : A}

/-- The steps from one label to another. -/
theorem exists_eq_add_or_sub_single_iff {a b c a' b' c' : ℤ} :
    (∃ i, ![a', b', c'] = ![a, b, c] + Pi.single i 1 ∨
      ![a', b', c'] = ![a, b, c] - Pi.single i 1) ↔
    (a' = a + 1 ∨ a' = a - 1) ∧ b' = b ∧ c' = c ∨ a' = a ∧ (b' = b + 1 ∨ b' = b - 1) ∧ c' = c ∨
      a' = a ∧ b' = b ∧ (c' = c + 1 ∨ c' = c - 1) := by
  have h : ∀ (x : Fin 3 → ℤ), ![a', b', c'] = x ↔ a' = x 0 ∧ b' = x 1 ∧ c' = x 2 := fun x =>
    ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ => by
      funext i
      fin_cases i
      exacts [h0, h1, h2]⟩
  have e0 : ![a, b, c] 0 = a := rfl
  have e1 : ![a, b, c] 1 = b := rfl
  have e2 : ![a, b, c] 2 = c := rfl
  constructor
  · rintro ⟨i, hi⟩
    simp only [h, Pi.add_apply, Pi.sub_apply, Pi.single_apply, e0, e1, e2] at hi
    fin_cases i <;> simp at hi <;> omega
  · intro hi
    simp only [h, Pi.add_apply, Pi.sub_apply, Pi.single_apply, e0, e1, e2]
    rcases hi with ⟨hi, h1, h2⟩ | ⟨h0, hi, h2⟩ | ⟨h0, h1, hi⟩
    · exact ⟨0, by simp; omega⟩
    · exact ⟨1, by simp; omega⟩
    · exact ⟨2, by simp; omega⟩

/-- **The square of the vector representation** of `so(7)` at level three, and the object of the
diagram `[2, 1]`. -/
theorem IsVectorSublabelling.exists_square
    (h : IsVectorSublabelling (weightsB 3 true 3) {x | x 2 ≠ 0} L V) [Simple V] :
    ∃ Y Z W : A, HasThreeSummandSquare V Y Z ∧ IsHookObject V W := by
  classical
  let := IsLocallyFinite.toAbelian ℂ A
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := A)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := A)
  have step : ∀ {a b c a' b' c' : ℤ}, ![a, b, c] ∈ weightsB 3 true 3 →
      ![a', b', c'] ∈ weightsB 3 true 3 → ((a' = a + 1 ∨ a' = a - 1) ∧ b' = b ∧ c' = c ∨
        a' = a ∧ (b' = b + 1 ∨ b' = b - 1) ∧ c' = c ∨
        a' = a ∧ b' = b ∧ (c' = c + 1 ∨ c' = c - 1)) →
      finrank ℂ (L ![a', b', c'] ⟶ L ![a, b, c] ⊗ V) = 1 := fun hx hy hs => by
    rw [h.finrank_hom _ hx _ hy, if_neg, if_pos (exists_eq_add_or_sub_single_iff.2 hs)]
    intro h0
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    have h3 := congrFun h0 2
    simp at h1 h2 h3
    omega
  have m0 : ![0, 0, 0] ∈ weightsB 3 true 3 := mem_weightsB_three_iff.2 (by decide)
  have m1 : ![1, 0, 0] ∈ weightsB 3 true 3 := mem_weightsB_three_iff.2 (by decide)
  have m2 : ![2, 0, 0] ∈ weightsB 3 true 3 := mem_weightsB_three_iff.2 (by decide)
  have m11 : ![1, 1, 0] ∈ weightsB 3 true 3 := mem_weightsB_three_iff.2 (by decide)
  have m21 : ![2, 1, 0] ∈ weightsB 3 true 3 := mem_weightsB_three_iff.2 (by decide)
  have hs := fun x hx => h.simple x hx
  have := hs _ m0
  have := hs _ m1
  have := hs _ m2
  have := hs _ m11
  have := hs _ m21
  -- the vector representation has the label of the first basis vector
  obtain ⟨u⟩ : Nonempty (𝟙_ A ≅ L ![0, 0, 0]) :=
    (show (0 : Fin 3 → ℤ) = ![0, 0, 0] by decide) ▸ h.unit
  obtain ⟨v⟩ : Nonempty (L ![1, 0, 0] ≅ V) := by
    have h1 := step m0 m1 (by decide)
    rw [(Linear.homCongr ℂ (Iso.refl _) (whiskerRightIso u.symm V ≪≫ λ_ V)).finrank_eq] at h1
    have := IsLocallyFinite.finite_hom (k := ℂ) (L ![1, 0, 0]) (L ![1, 0, 0])
    have := IsLocallyFinite.finite_hom (k := ℂ) (L ![1, 0, 0]) V
    exact (finrank_hom_simple_simple_eq_one_iff ℂ _ _).1 h1
  have hne : ∀ {x y}, x ∈ weightsB 3 true 3 → y ∈ weightsB 3 true 3 → x ≠ y →
      IsEmpty (L x ≅ L y) := fun hx hy hxy => ⟨fun e => hxy (h.eq_of_iso _ hx _ hy ⟨e⟩)⟩
  have hnt : ∀ {S T : A}, finrank ℂ (S ⟶ T) = 1 → Nontrivial (S ⟶ T) := fun h1 =>
    Module.nontrivial_of_finrank_pos (R := ℂ) (h1 ▸ one_pos)
  have hsq : ∀ S : A, finrank ℂ (S ⟶ V ⊗ V) = finrank ℂ (S ⟶ L ![1, 0, 0] ⊗ V) := fun S =>
    (Linear.homCongr ℂ (Iso.refl S) (whiskerRightIso v.symm V)).finrank_eq
  have s2 := (hsq _).trans (step m1 m2 (by decide))
  have s11 := (hsq _).trans (step m1 m11 (by decide))
  have n02 := hne m0 m2 (by decide)
  have n011 := hne m0 m11 (by decide)
  have n211 := hne m2 m11 (by decide)
  suffices hiso : Nonempty (V ⊗ V ≅ 𝟙_ A ⊞ (L ![2, 0, 0] ⊞ L ![1, 1, 0])) from
    ⟨L ![2, 0, 0], L ![1, 1, 0], L ![2, 1, 0], .of_decomposition inferInstance inferInstance n211
      ⟨fun e => n02.false (e ≪≫ u).symm⟩ ⟨fun e => n011.false (e ≪≫ u).symm⟩ hiso.some,
      inferInstance, ⟨fun e => (hne m21 m1 (by decide)).false (e ≪≫ v.symm)⟩, L ![2, 0, 0],
      L ![1, 1, 0], inferInstance, inferInstance, n211, hnt s2, hnt s11,
      hnt (step m2 m21 (by decide)), hnt (step m11 m21 (by decide))⟩
  have : Simple (𝟙_ A) := Simple.of_iso u
  refine nonempty_iso_biprod_of_finrank ℂ ⟨fun e => n02.false (u.symm ≪≫ e)⟩
    ⟨fun e => n011.false (u.symm ≪≫ e)⟩ n211 ((Linear.homCongr ℂ u (Iso.refl _)).finrank_eq.trans
      ((hsq _).trans (step m1 m0 (by decide)))) s2 s11 fun S hS hST => ?_
  have hST' : Nontrivial (S ⟶ L ![1, 0, 0] ⊗ V) :=
    (Linear.homCongr ℂ (Iso.refl S) (whiskerRightIso v V)).toEquiv.nontrivial
  obtain ⟨y, hy, ⟨e⟩⟩ := h.exists_iso _ m1 S hS hST'
  have hfin := IsLocallyFinite.finite_hom (k := ℂ) (L y) (L ![1, 0, 0] ⊗ V)
  have : Nontrivial (L y ⟶ L ![1, 0, 0] ⊗ V) :=
    (Linear.homCongr ℂ e.symm (Iso.refl (L ![1, 0, 0] ⊗ V))).toEquiv.nontrivial
  have h1 := (Module.finrank_pos (R := ℂ) (M := L y ⟶ L ![1, 0, 0] ⊗ V)).ne'
  rw [h.finrank_hom _ m1 _ hy] at h1
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, y = ![a, b, c] := ⟨y 0, y 1, y 2, by
    funext i; fin_cases i <;> rfl⟩
  rw [mem_weightsB_three_iff] at hy
  split_ifs at h1 with h2 h3 h4
  · exact absurd rfl h3
  · exact absurd rfl h1
  · rw [exists_eq_add_or_sub_single_iff] at h4
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ : (a = 0 ∧ b = 0 ∧ c = 0) ∨
        (a = 2 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) := by omega
    exacts [.inl ⟨e ≪≫ u.symm⟩, .inr (.inl ⟨e⟩), .inr (.inr ⟨e⟩)]
  · exact absurd rfl h1

end TubaWenzl
