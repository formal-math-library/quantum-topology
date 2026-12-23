/-
Signs in dense subspaces of unknowns and right-hand sides.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Signs in smaller spaces

Take some of the right-hand sides, and the unknowns that all operators of a family carry to these.
If the former are dense in the Banach space, then the operators have the same framings by them, and
the signs along the family are the same.

## Main definitions

* `FloerAnalysis.Orientation.Realisation.IsDense`: the smaller spaces.

## Main results

* `FloerAnalysis.Orientation.Realisation.IsDense.transportSign_iff`: the signs are the same.
-/

open Set SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 U1 : Submodule ℝ U} {T0 T1 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Realisation U0 T0 Q0 W E}

/-- Subspaces of the good unknowns and right-hand sides, the latter dense. -/
structure IsDense (R : Realisation U0 T0 Q0 W E) (U1 : Submodule ℝ U) (T1 : Submodule ℝ T) :
    Prop where
  unknowns_le : U1 ≤ U0
  targets_le : T1 ≤ T0
  exists_near : ∀ (y : E) (η : ℝ), 0 < η → ∃ f : T0, f.1 ∈ T1 ∧ ‖R.tgt f - y‖ < η

namespace IsDense

variable (h : R.IsDense U1 T1)
include h

/-- The Banach spaces serve for the smaller spaces, too. -/
def restrict : Realisation U1 T1 Q0 W E where
  emb := R.emb ∘ₗ Submodule.inclusion h.unknowns_le
  tgt := R.tgt ∘ₗ Submodule.inclusion h.targets_le
  emb_injective := R.emb_injective.comp (Submodule.inclusion_injective _)
  tgt_injective := R.tgt_injective.comp (Submodule.inclusion_injective _)
  denseRange_tgt := Metric.denseRange_iff.2 fun y η hη => by
    obtain ⟨f, hf, hy⟩ := h.exists_near y η hη
    exact ⟨⟨f, hf⟩, by rwa [dist_eq_norm, norm_sub_rev]⟩
  exists_form q hq := by
    obtain ⟨ℓ, hℓ⟩ := R.exists_form q hq
    exact ⟨ℓ, fun u => hℓ (Submodule.inclusion h.unknowns_le u)⟩
  forms_separate u hu := Submodule.inclusion_injective h.unknowns_le
    (R.forms_separate (Submodule.inclusion h.unknowns_le u) hu)

variable {D : U → T} {L : W →L[ℝ] E}

theorem realises (hR : R.Realises D L) (hD : ∀ u ∈ U0, D u ∈ T1 ↔ u ∈ U1) :
    h.restrict.Realises D L where
  isLinearMap :=
    { map_add := fun u v => hR.isLinearMap.map_add ⟨u, h.unknowns_le u.2⟩ ⟨v, h.unknowns_le v.2⟩
      map_smul := fun c u => hR.isLinearMap.map_smul c ⟨u, h.unknowns_le u.2⟩ }
  mapsTo u := (hD u (h.unknowns_le u.2)).2 u.2
  comm u := hR.comm ⟨u, h.unknowns_le u.2⟩
  regular w f hw := by
    obtain ⟨u, rfl⟩ := hR.regular w ⟨f, h.targets_le f.2⟩ hw
    have h1 : D u = f := congrArg Subtype.val (R.tgt_injective ((hR.comm u).symm.trans hw))
    exact ⟨⟨u, (hD u u.2).1 (h1 ▸ f.2)⟩, rfl⟩

variable [CompleteSpace W] [CompleteSpace E]

/-- The operator has the same framings. -/
theorem isFraming_iff (hR : R.Realises D L) (hL : L.IsFredholm) (hD : ∀ u ∈ U0, D u ∈ T1 ↔ u ∈ U1)
    {b : Border U T} (hψ : ∀ j, b.ψ j ∈ T1) :
    b.IsFraming D U1 T1 Q0 ↔ b.IsFraming D U0 T0 Q0 := by
  by_cases hQ : ∀ i, (fun u => b.Q u i) ∈ Q0
  · obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hQ
    rw [h.restrict.isFraming_iff (h.realises hR hD) hL b hψ hQ ℓ fun i u =>
        hℓ i ⟨u, h.unknowns_le u.2⟩,
      R.isFraming_iff hR hL b (fun j => h.targets_le (hψ j)) hQ ℓ hℓ]
    rfl
  · exact iff_of_false (fun hb => hQ hb.2.1) fun hb => hQ hb.2.1

omit [CompleteSpace W] [CompleteSpace E] in
/-- Equations with a right-hand side in the smaller space have the same solutions. -/
theorem solve_eq (hD : ∀ u ∈ U0, D u ∈ T1 ↔ u ∈ U1) {m n : ℕ} {ψ : Fin m → T}
    (hψ : ∀ j, ψ j ∈ T1) (Q : U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    {w : T × (Fin n → ℝ)} (hw : w.1 ∈ T1) :
    Border.solve D (U1 : Set U) ψ Q M w = Border.solve D (U0 : Set U) ψ Q M w := by
  refine congrArg Classical.epsilon (funext fun x => propext
    ⟨fun hx => ⟨h.unknowns_le hx.1, hx.2⟩, fun hx => ⟨(hD _ hx.1).1 ?_, hx.2⟩⟩)
  have h1 : D x.1 + ∑ j, x.2 j • ψ j = w.1 := congrArg Prod.fst hx.2
  exact eq_sub_of_add_eq h1 ▸ T1.sub_mem hw (T1.sum_mem fun j _ => T1.smul_mem _ (hψ j))

/-- Framings have the same relative sign. -/
theorem relSign_eq (hR : R.Realises D L) (hL : L.IsFredholm) (hD : ∀ u ∈ U0, D u ∈ T1 ↔ u ∈ U1)
    {f g : Border U T} (hψ : ∀ j, f.ψ j ∈ T1) (hψ' : ∀ j, g.ψ j ∈ T1) :
    relSign D U1 T1 Q0 f g = relSign D U0 T0 Q0 f g := by
  have hpad {b : Border U T} (hb : ∀ j, b.ψ j ∈ T1) (μ : ℕ) (j : Fin μ) : b.padψ μ j ∈ T1 := by
    rw [Border.padψ]
    split_ifs
    · exact hb _
    · exact T1.zero_mem
  have h1 : Border.compMatrix D (U1 : Set U) (f.padψ (f.m + g.m)) (g.padψ (f.m + g.m))
      (f.padQ (f.n + g.m)) (g.padQ (f.n + g.m)) (f.padM (f.m + g.m) (f.n + g.m))
      (g.padM (f.m + g.m) (f.n + g.m)) = Border.compMatrix D (U0 : Set U) (f.padψ (f.m + g.m))
      (g.padψ (f.m + g.m)) (f.padQ (f.n + g.m)) (g.padQ (f.n + g.m))
      (f.padM (f.m + g.m) (f.n + g.m)) (g.padM (f.m + g.m) (f.n + g.m)) := by
    ext l k
    rw [Border.compMatrix, Border.compMatrix, Matrix.of_apply, Matrix.of_apply,
      h.solve_eq hD (hpad hψ' _)]
    cases k with
    | inl j => exact T1.sub_mem (hpad hψ _ j) (hpad hψ' _ j)
    | inr i => exact T1.zero_mem
  rw [relSign, relSign, h.isFraming_iff hR hL hD hψ, h.isFraming_iff hR hL hD hψ', h1]

/-- **The signs** along a family of operators are the same. -/
theorem transportSign_iff {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) (hL : ∀ t ∈ Icc (0 : ℝ) 1, (L t).IsFredholm)
    (hc : ContinuousOn L (Icc 0 1)) (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U0, D t u ∈ T1 ↔ u ∈ U1)
    {f g : Border U T} (hψ : ∀ j, f.ψ j ∈ T1) (hψ' : ∀ j, g.ψ j ∈ T1) {s : ℤ} :
    TransportSign D U1 T1 Q0 f g s ↔ TransportSign D U0 T0 Q0 f g s := by
  have key {s : ℤ} (hs : TransportSign D U1 T1 Q0 f g s) : TransportSign D U0 T0 Q0 f g s := by
    obtain ⟨-, N, r, b, h0, h1, hr, hb, -, rfl⟩ := hs
    have hr' (i : Fin (N + 2)) : r i ∈ Icc (0 : ℝ) 1 := mem_Icc_of_subdivision h0 h1 hr i
    have hsub (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (hr' _).1 (hr' _).2
    have hψb (i : Fin (N + 1)) (j) : (b i).ψ j ∈ T1 :=
      (hb i _ (left_mem_Icc.2 (hr i.castSucc_lt_succ).le)).1 j
    have hb' (i : Fin (N + 1)) : ∀ t ∈ Icc (r i.castSucc) (r i.succ),
        (b i).IsFraming (D t) U0 T0 Q0 := fun t ht =>
      (h.isFraming_iff (hR t (hsub i ht)) (hL t (hsub i ht)) (hD t (hsub i ht)) (hψb i)).1
        (hb i t ht)
    refine ⟨fun t ht => R.isLinearOn (hR t ht), N, r, b, h0, h1, hr, hb', fun i w hw y =>
      R.continuousOn_solve (fun t ht => hR t (hsub i ht)) (fun t ht => hL t (hsub i ht))
        (hc.mono (hsub i)) (hb' i) w hw y, ?_⟩
    have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    rw [h.relSign_eq (hR 0 e0) (hL 0 e0) (hD 0 e0) hψ (hψb 0),
      h.relSign_eq (hR 1 e1) (hL 1 e1) (hD 1 e1) (hψb _) hψ']
    refine congrArg (· * _) (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_))
    exact (h.relSign_eq (hR _ (hr' _)) (hL _ (hr' _)) (hD _ (hr' _)) (hψb _) (hψb _)).symm
  refine ⟨key, fun hs => ?_⟩
  obtain ⟨s', hs'⟩ := h.restrict.exists_transportSign (fun t ht => h.realises (hR t ht) (hD t ht))
    hL hc f g
  rwa [hs.eq_sign (key hs')]

end IsDense

end FloerAnalysis.Orientation.Realisation

end
