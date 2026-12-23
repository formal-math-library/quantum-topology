/-
The frame of a square is a basis of its exponents.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.SquareLattice

/-!
# A basis of the exponents of a square

The exponents of the frame of a square span its exponents, and there are no more of them than small
vertices with the two sides of the diagonal identified.  So they form a basis.

## Main results

* `FurtherTheorems.SLnNaturality.exists_frameBasis`: the basis.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open SLnTriangle Surface

variable {n : ℕ} {F : Type*} {f₁ f₂ : F}

/-- The small vertices map onto the members of the frame, with the same values at vertices that are
identified along the diagonal. -/
theorem exists_frameIndex (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) :
    ∃ t : F × SmallVertex n → FrameIndex n f₁ f₂, Function.Surjective t ∧
      ∀ b c : SmallVertex n, (b.1 (k₁ + 2) : ℕ) = 0 → (c.1 (k₂ + 2) : ℕ) = 0 →
        (c.1 k₂ : ℕ) = b.1 (k₁ + 1) → t (f₁, b) = t (f₂, c) := by
  classical
  have hs := fun (k : Fin 3) (b : SmallVertex n) => SLnTriangle.coord_sum k b
  have hlt := fun (k : Fin 3) (b : SmallVertex n) => (b.1 k).2
  let t : F × SmallVertex n → FrameIndex n f₁ f₂ := fun p =>
    if h₁ : p.1 = f₁ then
      if h : (p.2.1 (k₁ + 2) : ℕ) = 0 then .diagonal (p.2.1 (k₁ + 1))
        (by have := hs k₁ p.2; have := hlt k₁ p.2; omega) (hlt _ _)
      else .left (p.2.1 k₁) (p.2.1 (k₁ + 2)) (by omega) (hlt _ _) (by have := hs k₁ p.2; omega)
    else if h₂ : p.1 = f₂ then
      if h : (p.2.1 (k₂ + 2) : ℕ) = 0 then .diagonal (p.2.1 k₂)
        (by have := hs k₂ p.2; have := hlt (k₂ + 1) p.2; omega) (hlt _ _)
      else .right (p.2.1 k₂) (p.2.1 (k₂ + 2)) (by omega) (hlt _ _) (by have := hs k₂ p.2; omega)
    else .other p.1 p.2 h₁ h₂
  have hex : ∀ (k : Fin 3) (i m : ℕ), m < n → i < n → i + m ≤ n → 0 < i + m →
      ∃ b : SmallVertex n, (b.1 k : ℕ) = i ∧ (b.1 (k + 2) : ℕ) = m := by
    intro k i m hm hi h h0
    obtain ⟨b, hb⟩ := exists_cornerPair (n := n) k (show m ≤ i + m by omega) h
      (by simp only [mem_corners, Prod.mk.injEq]; omega)
    simp only [cornerPair, Prod.mk.injEq] at hb
    have := hs k b
    exact ⟨b, by omega, hb.2⟩
  refine ⟨t, ?_, fun b c hb hc h => ?_⟩
  · rintro (⟨i, m, hm, hmn, h⟩ | ⟨i, m, hm, hmn, h⟩ | ⟨l, hl, hln⟩ | ⟨f, b, h₁, h₂⟩)
    · obtain ⟨b, rfl, rfl⟩ := hex k₁ i m hmn (by omega) h (by omega)
      exact ⟨(f₁, b), (dif_pos rfl).trans (dif_neg hm.ne')⟩
    · obtain ⟨b, rfl, rfl⟩ := hex k₂ i m hmn (by omega) h (by omega)
      exact ⟨(f₂, b), (dif_neg hf.symm).trans ((dif_pos rfl).trans (dif_neg hm.ne'))⟩
    · obtain ⟨b, rfl, hb⟩ := hex k₂ l 0 (by omega) hln (by omega) (by omega)
      exact ⟨(f₂, b), (dif_neg hf.symm).trans ((dif_pos rfl).trans (dif_pos hb))⟩
    · exact ⟨(f, b), (dif_neg h₁).trans (dif_neg h₂)⟩
  · refine ((dif_pos rfl).trans (dif_pos hb)).trans (Eq.trans ?_
      ((dif_neg hf.symm).trans ((dif_pos rfl).trans (dif_pos hc))).symm)
    congr 1
    exact h.symm

/-- **The frame of a square is a basis of its exponents.** -/
theorem exists_frameBasis [Finite F] (hn : 2 ≤ n) (hf : f₁ ≠ f₂) (k₁ k₂ : Fin 3) :
    ∃ b : Module.Basis (FrameIndex n f₁ f₂) ℤ (squareLattice n f₁ f₂ k₁ k₂),
      ∀ a, (b a : F × SmallVertex n → ℤ) = frameExponent k₁ k₂ a := by
  obtain ⟨t, ht, htd⟩ := exists_frameIndex (n := n) hf k₁ k₂
  have := Fintype.ofFinite F
  have := Finite.of_surjective t ht
  have := Fintype.ofFinite (FrameIndex n f₁ f₂)
  set L := squareLattice n f₁ f₂ k₁ k₂
  let v : FrameIndex n f₁ f₂ → L := fun a => ⟨frameExponent k₁ k₂ a, frameExponent_mem hf k₁ k₂ a⟩
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have h := squareLattice_le_closure hn hf k₁ k₂ hx
    rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup] at h
    have hr : Set.range (frameExponent (n := n) (f₁ := f₁) (f₂ := f₂) k₁ k₂) =
        L.subtype.toIntLinearMap '' Set.range v := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image] at h
    obtain ⟨y, hy, hyx⟩ := h
    rwa [show (⟨x, hx⟩ : L) = y from Subtype.ext hyx.symm]
  have : Module.Finite ℤ L := Module.Finite.of_surjective _
    (LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination ℤ).trans (top_le_iff.1 hspan)))
  let g : (FrameIndex n f₁ f₂ → ℤ) →ₗ[ℤ] L := AddMonoidHom.toIntLinearMap
    { toFun := fun u => ⟨fun p => n * u (t p), ⟨0, fun b => by simp⟩, ⟨0, fun b => by simp⟩,
        fun b c hb hc h => congrArg (fun a => n * u a) (htd b c hb hc h)⟩
      map_zero' := Subtype.ext (funext fun p => mul_zero _)
      map_add' := fun u w => Subtype.ext (funext fun p => mul_add _ _ _) }
  have hg : Function.Injective g := by
    intro u w h
    funext a
    obtain ⟨p, rfl⟩ := ht a
    have h1 : (n : ℤ) * u (t p) = n * w (t p) := congrFun (congrArg Subtype.val h) p
    exact mul_left_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)) h1
  have hcard : Fintype.card (FrameIndex n f₁ f₂) ≤ Module.finrank ℤ L := by
    rw [← Module.finrank_fintype_fun_eq_card ℤ]
    exact LinearMap.finrank_le_finrank_of_injective hg
  exact ⟨Module.Basis.mk (linearIndependent_of_top_le_span_of_card_le_finrank hspan hcard) hspan,
    fun a => congrArg Subtype.val (Module.Basis.mk_apply _ _ a)⟩

end FurtherTheorems.SLnNaturality
