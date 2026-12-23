/-
Rising normal forms agree with normal forms with falling arcs.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Agreement

/-!
# Rising and falling arcs

Normal forms of one code and one numbering of the exits differ only at crossings of an arc with
itself, so the smoothings met between them are layered insides with the same pairing and order.
If all normal forms with fewer crossings agree, and the normal form with some falling arcs agrees
on an outside with the smaller normal forms, it agrees there with the rising one.

## Main statements

* `LinkPoly.Mutation.MarkedCode.agreeAt_rising`: rising and falling normal forms agree.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

namespace MarkedCode

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R} {N : ℕ} [NeZero N] {T : MarkedCode N}

/-- Two normal forms with one numbering differ only between passages of one rank. -/
theorem rankOf_eq_of_keyOver_ne {κ : ZMod N → ℕ} {φ ψ : ZMod N → Bool} {f : T.code.Dart → ℕ}
    {top : ℕ} {c : T.code.Crossing} (hc : T.OnSide true c)
    (hne : T.keyOver κ (T.blockStart φ) (T.place φ) f c ≠
      T.keyOver κ (T.blockStart ψ) (T.place ψ) f c) :
    T.rankOf κ top (c, 1) = T.rankOf κ top (c, 0) := by
  have hk : ∀ (χ : ZMod N → Bool) j,
      T.innerKey κ (T.blockStart χ) (T.place χ) f (c, j) = if T.OnArc (c, j) then
        stackKey 1 (κ (T.exitPoint (c, j))) ((1 : ZMod 4) - T.blockStart χ (T.exitPoint (c, j))).val
          (T.place χ (c, j))
      else stackKey 2 0 0 (f (c, j)) := fun χ j => by
    by_cases ha : T.OnArc (c, j)
    · rw [if_pos ha, innerKey_onSide (d := (c, j)) hc ha]
    · rw [if_neg ha, innerKey_free (by rw [T.region_of_onSide (d := (c, j)) hc]; simp) ha]
  unfold keyOver at hne
  rw [hk, hk, hk, hk] at hne
  unfold rankOf
  by_cases h1 : T.OnArc (c, 1) <;> by_cases h0 : T.OnArc (c, 0) <;>
    simp only [if_pos, if_neg, h1, h0, not_false_iff, stackKey_lt_iff, lt_irrefl, true_and,
      false_or] at hne ⊢
  · by_contra h
    refine hne (decide_eq_decide.2 ?_)
    omega
  · exact absurd (decide_eq_decide.2 (by omega)) hne
  · exact absurd (decide_eq_decide.2 (by omega)) hne

/-- **Rising and falling normal forms agree**, on every outside on which the falling one agrees
with the smaller normal forms. -/
theorem agreeAt_rising [IsDomain R] (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0) {n : ℕ}
    (hn : SmallAgree N a z δ n) (hTn : T.code.numCrossings ≤ n) {κ : ZMod N → ℕ}
    {φ : ZMod N → Bool} {f : T.code.Dart → ℕ}
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q')
    (hf : IsStacking T.code f) {U : MarkedCode N}
    (hU : ∀ X : MarkedCode N, X.code.numCrossings < T.code.numCrossings →
      X.HasPairing T.dir (fun p => T.exitPoint (T.mark p, 0)) → ∀ fX, IsStacking X.code fX →
      AgreeAt a z δ U (T.normalCode κ φ f) (X.normalCode κ (fun _ => false) fX)) :
    AgreeAt a z δ U (T.normalCode κ (fun _ => false) f) (T.normalCode κ φ f) := by
  let ψ : ZMod N → Bool := fun _ => false
  let o := T.keyOver κ (T.blockStart ψ) (T.place ψ) f
  let o' := T.keyOver κ (T.blockStart φ) (T.place φ) f
  by_cases hdiff : ∃ c, T.OnSide true c ∧ o c ≠ o' c
  swap
  · have e : T.setOver true o = T.setOver true o' := by
      refine T.withOver_congr (funext fun d => ?_) _ _ _ _
      unfold overOf
      split_ifs with hd
      · congr 1
        by_contra hne
        exact hdiff ⟨d.1, hd, hne⟩
      · rfl
    show AgreeAt a z δ U (T.setOver true o) (T.setOver true o')
    rw [e]
    rfl
  obtain ⟨c₀, hc₀, hne₀⟩ := hdiff
  let top := Finset.univ.sup κ
  have htop : ∀ q, κ q ≤ top := fun q => Finset.le_sup (Finset.mem_univ q)
  have hlay : ∀ χ : ZMod N → Bool,
      (T.setOver true (T.keyOver κ (T.blockStart χ) (T.place χ) f)).IsLayering
        (T.rankOf κ top) := fun χ => by
    have h : (T.setOver true (T.keyOver κ (T.blockStart χ) (T.place χ) f)).IsLayering
        ((T.setOver true (T.keyOver κ (T.blockStart χ) (T.place χ) f)).rankOf κ top) :=
      (isShaped_normalCode (φ := χ) hκ hf).isLayering htop
    have e : (T.setOver true (T.keyOver κ (T.blockStart χ) (T.place χ) f)).rankOf κ top =
        T.rankOf κ top := funext fun d =>
      rankOf_setOver (T := T) (T.keyOver κ (T.blockStart χ) (T.place χ) f) κ top d
    rwa [e] at h
  have hmixed : ∀ o'' : T.code.Crossing → Bool, (∀ x, o'' x = o x ∨ o'' x = o' x) →
      (T.setOver true o'').IsLayering (T.rankOf κ top) := fun o'' hmix => by
    refine IsLayering.of_setOver (isStrandFun_rankOf κ top) (hlay ψ).injOn fun x hx => ?_
    have h1 := (hlay ψ).oddOver_le (c := x) hx
    have h2 := (hlay φ).oddOver_le (c := x) hx
    rw [oddOver_setOver T hx] at h1 h2
    rcases hmix x with e | e <;> rw [e]
    exacts [h1, h2]
  have hmr : ∀ q, T.dir q = false → T.markRank (T.rankOf κ top) q = κ q := fun q hq => by
    unfold markRank rankOf
    rw [if_pos (onArc_mark q), (toExit_mark hq).2]
  -- the smoothings are small layered insides with the pairing of `T`
  have hsmall : ∀ (o'' : T.code.Crossing → Bool) c (hc : T.OnSide true c), o c ≠ o' c →
      (∀ x, o'' x = o x ∨ o'' x = o' x) → ∀ fX,
      IsStacking ((T.setOver true o'').smoothAt c hc.1).code fX →
      ((T.setOver true o'').smoothAt c hc.1).code.numCrossings < T.code.numCrossings ∧
      ((T.setOver true o'').smoothAt c hc.1).HasPairing T.dir
          (fun p => T.exitPoint (T.mark p, 0)) ∧
      IsMultiple a z δ Set.univ ((T.setOver true o'').smoothAt c hc.1)
        (((T.setOver true o'').smoothAt c hc.1).normalCode κ ψ fX) := by
    intro o'' c hc hne hmix fX hfX
    have hl := hmixed o'' hmix
    obtain ⟨r', hr', e'⟩ :=
      isLayering_smoothAt_setOver hl hc (rankOf_eq_of_keyOver_ne hc hne)
    have hd := fun p => (T.setOver true o'').dir_smoothAt c hc.1 p
    have hcard :
        ((T.setOver true o'').smoothAt c hc.1).code.numCrossings < T.code.numCrossings := by
      have := numCrossings_smoothed_add_one (T.setOver true o'').diagram c
      change ((T.setOver true o'').smoothAt c hc.1).code.numCrossings + 1 = T.code.numCrossings
        at this
      omega
    have hp : ((T.setOver true o'').smoothAt c hc.1).HasPairing T.dir
        (fun p => T.exitPoint (T.mark p, 0)) :=
      hl.hasPairing hr' hd fun p q => by rw [e']; exact Iff.rfl
    refine ⟨hcard, hp, IsLayering.isMultiple_normalCode hδ hn _ r' (by omega) hr' κ fX
      (fun q q' hq hq' => ?_) hfX fun Y hY hYp fY hfY => isMultiple_of_agreeAt fun V _ => ?_⟩
    · rw [e', hmr q ((hd q).symm.trans hq), hmr q' ((hd q').symm.trans hq')]
    · exact hn T.dir _ κ Y _ fY fX (by omega) (by omega)
        ⟨fun p => (hYp.dir_eq p).trans (hd p),
          fun p => (hYp.exit_eq p).trans (hp.exit_eq p)⟩ hp hκ hfY hfX V
  obtain ⟨f₀, hf₀⟩ :=
    KauffmanDescent.exists_isStacking ((T.setOver true o).smoothAt c₀ hc₀.1).code
  obtain ⟨hX₀, hp₀, -⟩ := hsmall o c₀ hc₀ hne₀ (fun _ => Or.inl rfl) f₀ hf₀
  let X := ((T.setOver true o).smoothAt c₀ hc₀.1).normalCode κ ψ f₀
  have hW : ∀ χ : ZMod N → Bool, AgreeAt a z δ (T.fallTarget κ f) (T.normalCode κ χ f) X :=
    fun χ => (isShaped_normalCode hκ hf).agreeAt_fallTarget hδ hf₀ hp₀
  have hm : IsMultiple a z δ {U, T.fallTarget κ f} (T.setOver true o) X := by
    refine IsMultiple.of_setOver (o' := o') hδ (fun o'' c hc hne hmix => ?_)
      (isMultiple_of_agreeAt ?_)
    · obtain ⟨fX, hfX⟩ :=
        KauffmanDescent.exists_isStacking ((T.setOver true o'').smoothAt c hc.1).code
      obtain ⟨hcard, hp, hmul⟩ := hsmall o'' c hc hne hmix fX hfX
      exact (hmul.mono (Set.subset_univ _)).trans (isMultiple_of_agreeAt fun V _ =>
        hn T.dir _ κ _ _ fX f₀ (by omega) (by omega) hp hp₀ hκ hfX hf₀ V)
    · rintro V (rfl | rfl)
      · exact hU _ hX₀ hp₀ f₀ hf₀
      · exact hW φ
  have hW0 : value a z δ X (T.fallTarget κ f) ≠ 0 := by
    rw [IsStacked.value_eq_pow (isStacked_normalCode_fallTarget hκ hf hf₀ hp₀ fun p =>
      (hp₀.dir_eq p).trans (matches_fallTarget κ f p)) hδ]
    exact pow_ne_zero _ hδ0
  exact (hm.agreeAt hδ0 (Or.inr rfl) hW0 (hW ψ) (Or.inl rfl)).trans hδ0
    (hU _ hX₀ hp₀ f₀ hf₀).symm

end MarkedCode

end Mutation

end LinkPoly
