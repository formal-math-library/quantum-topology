/-
Lemmas only: two branches of layers with nonzero counts make a homology group bigger than the
integers.
-/
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Two branches of layers

A *refinement* (`Grid.Diagram.RefinesTo`) leads from forbidden cells and a closed set of states
through finitely many layers.  The homology of its end injects into that of its start
(`Grid.Diagram.RefinesTo.exists_injective`), and an end of nonzero signed count carries an
element of infinite order.  So if two disjoint closed subsets of the states of a refinement both
refine to ends of nonzero count, the homology of the start, summed over the degrees, is not
infinite cyclic (`Grid.Diagram.RefinesTo.not_addEquiv_int`).
-/

open Finsupp
open scoped DirectSum nonZeroDivisors

namespace Grid.Diagram

variable {n : ℕ} {G : Diagram n}

/-- Forbidden cells and a closed set of states reached from `Q`, `C` by layers of tiles. -/
inductive RefinesTo (G : Diagram n) (Q : Set (Fin n × Fin n)) (C : Set (Equiv.Perm (Fin n))) :
    Set (Fin n × Fin n) → Set (Equiv.Perm (Fin n)) → Prop
  /-- No layer. -/
  | refl : RefinesTo G Q C Q C
  /-- The corners and top states of one more layer. -/
  | layer {Q' : Set (Fin n × Fin n)} {C' : Set (Equiv.Perm (Fin n))} {r : ℕ}
      (T : Fin r → RectB n) (σ : Fin r → ℤˣ) (a : Fin r → ℤ) (h : RefinesTo G Q C Q' C')
      (hL : IsLayer Q' T σ a) :
      RefinesTo G Q C (Q' ∪ cornerCells T) (topStates T σ C')

variable {Q Q' : Set (Fin n × Fin n)} {C C' : Set (Equiv.Perm (Fin n))}

/-- A top family is a refinement of the decorations. -/
theorem IsTopFamily.refinesTo {s : ℤ} (h : G.IsTopFamily s Q C) :
    G.RefinesTo G.markCells {x | G.alexander x = fun _ => (s : ℚ)} Q C := by
  induction h with
  | start => exact .refl
  | layer T σ a _ hL ih => exact .layer T σ a ih hL

/-- The cells of a refinement contain the decorations. -/
theorem RefinesTo.containsMarks (h : G.RefinesTo Q C Q' C') (hQ : G.ContainsMarks Q) :
    G.ContainsMarks Q' := by
  induction h with
  | refl => exact hQ
  | layer T σ a _ _ ih => exact ih.union _

/-- The states of a refinement are closed. -/
theorem RefinesTo.isClosedUnder (h : G.RefinesTo Q C Q' C') (hC : IsClosedUnder Q C) :
    IsClosedUnder Q' C' := by
  induction h with
  | refl => exact hC
  | layer T σ a _ _ ih => exact isClosedUnder_topStates ih

variable {k : Type*} [CommRing k] {S : EmptyRectB n → ℤˣ}

/-- **The homology of the end of a refinement injects into that of its start.** -/
theorem RefinesTo.exists_injective (hG : ∀ i j, G.comp i = G.comp j) (hS : IsSignFunction k S)
    (h : G.RefinesTo Q C Q' C') (hQ : G.ContainsMarks Q) (hC : IsClosedUnder Q C) (d : ℤ) :
    ∃ f : G.avoidingHomology k S Q' C' d →ₗ[k] G.avoidingHomology k S Q C d,
      Function.Injective f := by
  induction h with
  | refl => exact ⟨LinearMap.id, Function.injective_id⟩
  | @layer Q₁ C₁ r T σ a h' hL ih =>
    obtain ⟨f, hf⟩ := ih
    have hC₁ := h'.isClosedUnder hC
    obtain ⟨e⟩ := nonempty_avoidingHomology_topStates_equiv (k := k) hG (h'.containsMarks hQ) hS
      hL hC₁ d
    set A : Equiv.Perm (Fin n) → ℤ := fun x => ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card
    set P : ℤ := ((Finset.univ.filter fun t => σ t = 1).card : ℤ)
    obtain ⟨e'⟩ := nonempty_avoidingHomology_prod_equiv (k := k) (S := S) (h'.containsMarks hQ)
      (B := {x | x ∈ C₁ ∧ A x = P}) (N := {x | x ∈ C₁ ∧ A x ≠ P})
      (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
      (fun r hr => by
        simp only [Set.mem_ofPred_eq, hC₁ r hr, A, hL.sum_sign_card_eq r hr])
      (fun r hr => by
        simp only [Set.mem_ofPred_eq, hC₁ r hr, A, hL.sum_sign_card_eq r hr]) d
    rw [show {x | x ∈ C₁ ∧ A x = P} ∪ {x | x ∈ C₁ ∧ A x ≠ P} = C₁ by
      ext x
      by_cases hx : A x = P <;> simp [hx]] at e'
    exact ⟨f ∘ₗ e'.toLinearMap ∘ₗ LinearMap.inl k _ _ ∘ₗ e.toLinearMap,
      hf.comp (e'.injective.comp (LinearMap.inl_injective.comp e.injective))⟩

/-- The differential commutes with the change of coefficients from the integers. -/
theorem mapRange_avoidingBoundary (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Q : Set (Fin n × Fin n)) (z : Equiv.Perm (Fin n) →₀ ℤ) :
    mapRange.addMonoidHom (Int.castAddHom k) (avoidingBoundary ℤ S Q z) =
      avoidingBoundary k S Q (mapRange.addMonoidHom (Int.castAddHom k) z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single x a =>
    rw [show single x a = a • single x (1 : ℤ) by rw [smul_single, smul_eq_mul, mul_one],
      map_zsmul (avoidingBoundary ℤ S Q), map_zsmul, map_zsmul, map_zsmul,
      avoidingBoundary_single]
    congr 1
    rw [map_sum]
    simp [avoidingBoundary_single, Finsupp.mapRange_single]

open Classical in
/-- **An end of nonzero count carries an element of infinite order.** -/
theorem exists_not_isTorsion_avoidingHomology (hQ : G.ContainsMarks Q) {S : SignAssignment n}
    (hC : IsClosedUnder Q C)
    (hcount : ∑ x ∈ Finset.univ.filter (fun x => x ∈ C), ((G.maslov x).negOnePow : ℤ) ≠ 0) :
    ∃ d, ¬ Module.IsTorsion ℤ (G.avoidingHomology ℤ S.sign Q C d) := by
  by_contra hc
  push Not at hc
  refine hcount (sum_negOnePow_eq_zero_of_isExactAt (k := ℚ) hQ (S.isSignFunction ℚ) hC
    fun d z hz hdz => ?_)
  set φ : (Equiv.Perm (Fin n) →₀ ℤ) →+ (Equiv.Perm (Fin n) →₀ ℚ) :=
    mapRange.addMonoidHom (Int.castAddHom ℚ) with hφ
  have hφinj : Function.Injective φ := mapRange_injective _ (map_zero _) Int.cast_injective
  obtain ⟨⟨b, hb⟩, hbz⟩ := IsLocalization.exist_integer_multiples_of_finset (ℤ⁰)
    (z.support.image fun x => z x)
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hb)
  choose! c hc' using fun x (hx : x ∈ z.support) => hbz (z x) (Finset.mem_image_of_mem _ hx)
  set z' : Equiv.Perm (Fin n) →₀ ℤ := ∑ x ∈ z.support, single x (c x) with hz'def
  have hz' : φ z' = (b : ℚ) • z := by
    rw [hz'def, map_sum]
    conv_rhs => rw [← z.sum_single, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hφ, mapRange.addMonoidHom_apply, mapRange_single, smul_single]
    simpa [Algebra.smul_def] using congrArg (single x) (hc' x hx)
  have hz'mem : z' ∈ supported ℤ ℤ (G.degreePart C d) :=
    Submodule.sum_mem _ fun x hx => single_mem_supported ℤ _ (hz hx)
  have hz'D : avoidingBoundary ℤ S.sign Q z' = 0 := hφinj (by
    rw [map_zero, hφ, mapRange_avoidingBoundary, ← hφ, hz', map_smul, hdz, smul_zero])
  obtain ⟨⟨m, hm⟩, hmz⟩ := @hc d (Submodule.Quotient.mk
    ⟨z', LinearMap.mem_ker.2 hz'D, hz'mem⟩)
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, supportedHomology_mk_eq_zero] at hmz
  obtain ⟨w, hw, hwz⟩ := hmz
  change avoidingBoundary ℤ S.sign Q w = m • z' at hwz
  have hm0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hm)
  refine ⟨((m : ℚ) * b)⁻¹ • φ w, Submodule.smul_mem _ _ fun x hx => hw ?_, ?_⟩
  · rw [Finset.mem_coe, mem_support_iff] at hx ⊢
    intro h
    simp [hφ, h] at hx
  · rw [map_smul, hφ, ← mapRange_avoidingBoundary, hwz, map_zsmul, ← hφ, hz',
      ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ (mul_ne_zero hm0 hb0), one_smul]

open Classical in
/-- **Two branches.**  If two disjoint closed subsets of the states of a refinement both refine to
ends of nonzero signed count, the homology of the start is not infinite cyclic. -/
theorem RefinesTo.not_addEquiv_int (hG : ∀ i j, G.comp i = G.comp j) {S : SignAssignment n}
    (hQ : G.ContainsMarks Q) (hC : IsClosedUnder Q C) (h : G.RefinesTo Q C Q' C')
    {B B' : Set (Equiv.Perm (Fin n))} (hdisj : Disjoint B B') (hBC : B ∪ B' ⊆ C')
    (hB : IsClosedUnder Q' B) (hB' : IsClosedUnder Q' B')
    {Q₁ Q₂ : Set (Fin n × Fin n)} {C₁ C₂ : Set (Equiv.Perm (Fin n))}
    (h₁ : G.RefinesTo Q' B Q₁ C₁) (h₂ : G.RefinesTo Q' B' Q₂ C₂)
    (hcount₁ : ∑ x ∈ Finset.univ.filter (fun x => x ∈ C₁),
      ((G.maslov x).negOnePow : ℤ) ≠ 0)
    (hcount₂ : ∑ x ∈ Finset.univ.filter (fun x => x ∈ C₂),
      ((G.maslov x).negOnePow : ℤ) ≠ 0) :
    IsEmpty ((⨁ d, G.avoidingHomology ℤ S.sign Q C d) ≃+ ℤ) := by
  have hQ' := h.containsMarks hQ
  have hC' := h.isClosedUnder hC
  have hrest : IsClosedUnder Q' (C' \ (B ∪ B')) := fun r hr => by
    simp only [Set.mem_sdiff, Set.mem_union, hC' r hr, hB r hr, hB' r hr]
  have key : ∀ d, ∃ f : (G.avoidingHomology ℤ S.sign Q' B d × G.avoidingHomology ℤ S.sign Q' B' d)
      →ₗ[ℤ] G.avoidingHomology ℤ S.sign Q C d, Function.Injective f := by
    intro d
    obtain ⟨f, hf⟩ := h.exists_injective hG (S.isSignFunction ℤ) hQ hC d
    obtain ⟨e₁⟩ := nonempty_avoidingHomology_prod_equiv (k := ℤ) (S := S.sign) hQ' hdisj hB hB' d
    obtain ⟨e₂⟩ := nonempty_avoidingHomology_prod_equiv (k := ℤ) (S := S.sign) hQ'
      (B := B ∪ B') (N := C' \ (B ∪ B')) disjoint_sdiff_self_right
      (fun r hr => or_congr (hB r hr) (hB' r hr)) hrest d
    rw [Set.union_sdiff_cancel hBC] at e₂
    exact ⟨f ∘ₗ e₂.toLinearMap ∘ₗ LinearMap.inl ℤ _ _ ∘ₗ e₁.toLinearMap,
      hf.comp (e₂.injective.comp (LinearMap.inl_injective.comp e₁.injective))⟩
  -- elements of infinite order in the two parts
  have free : ∀ {B₀ : Set (Equiv.Perm (Fin n))} {Q₀ C₀}, IsClosedUnder Q' B₀ →
      G.RefinesTo Q' B₀ Q₀ C₀ →
      (∑ x ∈ Finset.univ.filter (fun x => x ∈ C₀), ((G.maslov x).negOnePow : ℤ)) ≠ 0 →
      ∃ d, ∃ x : G.avoidingHomology ℤ S.sign Q' B₀ d, ∀ m : ℤ, m • x = 0 → m = 0 := by
    intro B₀ Q₀ C₀ hB₀ h₀ hc₀
    obtain ⟨d, hd⟩ := exists_not_isTorsion_avoidingHomology (S := S) (h₀.containsMarks hQ')
      (h₀.isClosedUnder hB₀) hc₀
    obtain ⟨f, hf⟩ := h₀.exists_injective hG (S.isSignFunction ℤ) hQ' hB₀ d
    simp only [Module.IsTorsion, not_forall, not_exists] at hd
    obtain ⟨x, hx⟩ := hd
    refine ⟨d, f x, fun m hm => by_contra fun hm0 => hx ⟨m, mem_nonZeroDivisors_of_ne_zero hm0⟩ ?_⟩
    exact hf (by rw [Submonoid.smul_def, map_smul, map_zero]; exact hm)
  obtain ⟨d₁, x, hx⟩ := free hB h₁ (by convert hcount₁)
  obtain ⟨d₂, y, hy⟩ := free hB' h₂ (by convert hcount₂)
  refine ⟨fun φ => ?_⟩
  choose f hf using key
  set a := DirectSum.of (fun d => G.avoidingHomology ℤ S.sign Q C d) d₁ (f d₁ (x, 0)) with ha
  set b := DirectSum.of (fun d => G.avoidingHomology ℤ S.sign Q C d) d₂ (f d₂ (0, y)) with hb
  have hab : φ b • a = φ a • b := φ.injective (by
    rw [map_zsmul φ, map_zsmul φ, smul_eq_mul, smul_eq_mul, mul_comm])
  have hb0 : φ b ≠ 0 := fun h0 => by
    have h1 : f d₂ (0, y) = 0 := DirectSum.of_injective d₂
      (by rw [map_zero]; exact φ.injective (h0.trans (map_zero φ).symm))
    have h2 : y = 0 := congrArg Prod.snd (hf d₂ (h1.trans (map_zero (f d₂)).symm))
    exact one_ne_zero (hy 1 (by rw [h2, smul_zero]))
  refine hb0 (hx _ ?_)
  have hat := congrArg (DFinsupp.evalAddMonoidHom
    (β := fun d => G.avoidingHomology ℤ S.sign Q C d) d₁) hab
  rw [map_zsmul, map_zsmul] at hat
  rw [show DFinsupp.evalAddMonoidHom (β := fun d => G.avoidingHomology ℤ S.sign Q C d) d₁ a =
    f d₁ (x, 0) from DirectSum.of_eq_same d₁ _, ← map_zsmul (f d₁)] at hat
  by_cases hd : d₁ = d₂
  · subst hd
    rw [show DFinsupp.evalAddMonoidHom (β := fun d => G.avoidingHomology ℤ S.sign Q C d) d₁ b =
      f d₁ (0, y) from DirectSum.of_eq_same d₁ _, ← map_zsmul (f d₁)] at hat
    exact (congrArg Prod.fst (hf d₁ hat)).trans (zsmul_zero _)
  · rw [show DFinsupp.evalAddMonoidHom (β := fun d => G.avoidingHomology ℤ S.sign Q C d) d₁ b =
      0 from DirectSum.of_eq_of_ne _ _ _ hd, zsmul_zero] at hat
    exact congrArg Prod.fst (hf d₁ (hat.trans (map_zero (f d₁)).symm))

end Grid.Diagram
