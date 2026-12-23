/-
The signs of operators over a cylinder which are constant off one part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoGlueings

/-!
# Signs over one part of a slice

A slice is divided into parts.  An operator over the cylinder which is constant off one part has a
sign, and so has its restriction to this part.

To compare them, both are glued to the same end of a four-orbifold: the first one to the whole end,
the second one to the end over the part.  This gives the same operator.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.signs_eq_of_corner`: **both
  signs**.
-/

open Function MeasureTheory Set
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm Pieces append corner endSign
  together together_apply)

noncomputable section

namespace FurtherProofs.Orbifold

private theorem eq_of_mul_eq {m s x x' : ℤ} {c c' : ℤˣ} (h : m * (c * s * x') = c' * (s * x))
    (hs : s * s = 1) : x = c * c' * m * x' := by
  linear_combination (-(c' : ℤ) * s) * h - x * s * s * Int.units_coe_mul_self c' -
    (x - c * c' * m * x') * hs


/-- The sign of a change of the limit at an outgoing end for an invertible operator. -/
private theorem endSign_inl {κ κ' : Type*} [Fintype κ] [Fintype κ'] {𝓛 : κ ⊕ κ' → Type*}
    {r : κ ⊕ κ' → ℕ} {d : ∀ k, 𝓛 k → ZMod 2} {a : (∀ k, 𝓛 k) → ZMod 2} {x : ∀ k, 𝓛 k}
    (ha : a x = 0) (k : κ) (t : 𝓛 (.inl k)) :
    endSign (Sum.elim (fun _ => 1) fun _ => -1) (fun k => OrderDual.toDual (r k)) d a x (.inl k) t =
      (-1) ^ ((d _ (x (.inl k)) + d _ t) *
        ∑ j with r (.inl k) < r (.inl j), d _ (x (.inl j))).val := by
  have h : (-1 : ℝ) ≠ 1 := by norm_num
  simp [endSign, ha, finsum_eq_if, finsum_eq_sum_of_fintype, Finset.sum_filter, h]

section Pieces

variable {E F E₁ F₁ E₀ F₀ E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : Pieces E F (E₁ × E₀) (F₁ × F₀)}
  {P' : Pieces E F (E₁ × E') (F₁ × F')} {ρ : E₀ →L[ℝ] E'} {e : F' →L[ℝ] F₀}
  (hc : ∀ x, ρ (P.cut x).2 = (P'.cut x).2) (hg : ∀ w, P.glueF (0, e w) = P'.glueF (0, w))
include hc hg

/-- The same operator is glued from operators over a cylinder and over a part of it. -/
private theorem glued_eq {p q : ℕ} {S₁ : E₁ × (Fin 0 → ℝ) →L[ℝ] F₁ × (Fin 0 → ℝ)}
    {S₂ : E₀ × (Fin p → ℝ) →L[ℝ] F₀ × (Fin q → ℝ)} {S₂' : E' × (Fin p → ℝ) →L[ℝ] F' × (Fin q → ℝ)}
    (h₁ : ∀ v, (S₂ (0, v)).1 = e (S₂' (0, v)).1)
    (h₂ : ∀ x v, (S₂ (x, v)).2 = (S₂' (ρ x, v)).2) (T : E →L[ℝ] F) :
    P.glued T (together S₁ S₂) = P'.glued T (together S₁ S₂') := by
  refine ContinuousLinearMap.ext fun ⟨x, u⟩ => ?_
  obtain ⟨⟨a, v⟩, rfl⟩ := (append 0 p).surjective u
  obtain rfl : a = 0 := Subsingleton.elim _ _
  rw [Pieces.glued_apply, Pieces.glued_apply, together_apply, together_apply, together_apply,
    together_apply]
  have h3 : (S₁ (0, 0)).1 = 0 := congrArg Prod.fst (map_zero S₁)
  refine Prod.ext (congrArg (T x + ·) ?_) (congrArg (append 0 q)
    (Prod.ext (Subsingleton.elim _ _) ?_))
  · change P.glueF ((S₁ (0, 0)).1, (S₂ (0, v)).1) = P'.glueF ((S₁ (0, 0)).1, (S₂' (0, v)).1)
    rw [h3, h₁, hg]
  · exact (h₂ _ _).trans (by rw [hc])

/-- The same operator is attached over a cylinder and over a part of it. -/
private theorem attach_eq {U : E₀ →L[ℝ] F₀} {U' : E' →L[ℝ] F'} (hU : ∀ u, U u = e (U' (ρ u))) :
    P.attach U = P'.attach U' :=
  ContinuousLinearMap.ext fun u => by
    rw [Pieces.attach_apply, Pieces.attach_apply, hU, hg, hc]

end Pieces

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

open SliceDatum (Label)
open FurtherProofs.Orbifold.LongNeck (bothLabels bothSigns)

namespace SliceDatum.AreLocalParts

variable {π : Type*} {P : π → SliceDatum J} {N : SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice}
  (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j) (a : π) {κ : Type*}
  {K : κ → SliceDatum J} {δ : ℝ} {ε : κ → ℝ}
  (W : F.Ends (Sum.elim (fun _ : Fin 1 => N) K) (Sum.elim (fun _ => δ) ε))
  (W' : F.Ends (Sum.elim P K) (Sum.elim (fun _ => δ) ε))
  (hW : ∀ p, (W'.endAt (.inl a)).map p = (W.endAt (.inl 0)).map (p.1, j a p.2)) (r : Ioi (0 : ℝ))
include hW

private theorem restrictJets_cut (u : F.imaginaryForms.jets) :
    h.restrictJets a ((W.pieces (.inl 0) r).cut u).2 = ((W'.pieces (.inl a) r).cut u).2 :=
  LongNeck.cutJets_cut (X := W.isEndSystem.neck (.inl 0) r.2)
    (X' := W'.isEndSystem.neck (.inl a) r.2) _ _ (fun _ => (hW _).trans rfl) (fun _ => rfl) u

private theorem glueF_extendLp (f : Lp (ImaginaryForm 4) 2 (P a).frame.cylinder.volume) :
    (W.pieces (.inl 0) r).glueF (0, h.extendLp a f) = (W'.pieces (.inl a) r).glueF (0, f) :=
  LongNeck.glueF_cutLp (FR := N.bundle.cylinder.imaginaryForms)
    (FR' := (P a).bundle.cylinder.imaginaryForms) (X := W.isEndSystem.neck (.inl 0) r.2)
    (X' := W'.isEndSystem.neck (.inl a) r.2)
    (h.areRestrictions.areParts.cylinder.isSharedCutoff a) (fun _ => (hW _).trans rfl)
    (fun _ => rfl) f

/-- Operators over the cylinder which live on the part `a` are attached to the end. -/
private theorem attach_eq {U : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    {U' : (P a).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (P a).frame.cylinder.volume}
    (hU : ∀ u, U u = h.extendLp a (U' (h.restrictJets a u))) :
    (W.pieces (.inl 0) r).attach U = (W'.pieces (.inl a) r).attach U' :=
  Orbifold.attach_eq (h.restrictJets_cut a W W' hW r) (h.glueF_extendLp a W W' hW r) hU

/-- The same with further unknowns and equations. -/
private theorem glued_together_eq {p q : ℕ} {S₁ : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin 0 → ℝ)}
    {S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
    {S' : (P a).bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (P a).frame.cylinder.volume × (Fin q → ℝ)}
    {C : N.bundle.cylinder.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    {C' : (P a).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (P a).frame.cylinder.volume}
    (h₁ : ∀ u v, (S (u, v)).1 = C u +
      h.extendLp a ((S' (h.restrictJets a u, v)).1 - C' (h.restrictJets a u)))
    (h₂ : ∀ u v, (S (u, v)).2 = (S' (h.restrictJets a u, v)).2)
    (U : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    (W.pieces (.inl 0) r).glued U (together S₁ S) =
      (W'.pieces (.inl a) r).glued U (together S₁ S') :=
  glued_eq (h.restrictJets_cut a W W' hW r) (h.glueF_extendLp a W W' hW r)
    (fun v => (h₁ 0 v).trans (by simp only [map_zero, zero_add, sub_zero]; rfl)) h₂ U

end SliceDatum.AreLocalParts

namespace SliceDatum.NormalSigns.HasParts

variable {π : Type*} {P : π → SliceDatum J} {N : SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice} {D : N.NormalSigns}
  {DP : ∀ a, (P a).NormalSigns} (h : D.HasParts DP j) [Fintype π] [DecidableEq π]
  (hN : N.term.IsRegular) (hP : ∀ a, (P a).term.IsRegular) {a : π}
  {b b' : {b // N.term.IsCritical b}}
  (hb : ∀ e ≠ a, h.restrict e b' = h.restrict e b) {p q : ℕ}
  {S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
  {S' : (P a).bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 (P a).frame.cylinder.volume × (Fin q → ℝ)}
  (h₂ : corner S ∈ N.lines 1 (Label.term (v := D.unitForm) (.inl b))
    (Label.term (v := D.unitForm) (.inl b')))
  (h₂' : corner S' ∈ (P a).lines 1 (Label.term (v := (DP a).unitForm) (.inl (h.restrict a b)))
    (Label.term (v := (DP a).unitForm) (.inl (h.restrict a b')))) (i₂ : S.IsInvertible)
  (i₂' : S'.IsInvertible)
  (hS : ∀ u v, (S (u, v)).1 = N.line (.const ℝ (Label.term (v := D.unitForm) (.inl b))) u +
    h.extendLp a ((S' (h.restrictJets a u, v)).1 - (P a).line (.const ℝ (Label.term
      (v := (DP a).unitForm) (.inl (h.restrict a b)))) (h.restrictJets a u)))
  (hS' : ∀ u v, (S (u, v)).2 = (S' (h.restrictJets a u, v)).2)
include hN hP hb h₂ h₂' i₂ i₂' hS hS'

/-- **The same operator over a four-orbifold** is glued from `S` and from `S'`. -/
private theorem exists_glued {κ : Type*} [Fintype κ] [DecidableEq κ] {L : κ → SliceDatum J}
    {DL : ∀ k, (L k).NormalSigns} (hL : ∀ k, (L k).term.IsRegular) {r₁ : Fin 1 ⊕ κ → ℕ}
    {r₁' : π ⊕ κ → ℕ} {w : F.TwoForm} {σ σ'}
    {W : F.Ends (Sum.elim (fun _ : Fin 1 => N) L) (Sum.elim (fun _ => 1) fun _ => -1)}
    {W' : F.Ends (Sum.elim P L) (Sum.elim (fun _ => 1) fun _ => -1)}
    (hW : ∀ p, (W'.endAt (.inl a)).map p = (W.endAt (.inl 0)).map (p.1, j a p.2))
    (hσ : W.AreFormSigns (bothSigns (fun _ : Fin 1 => D) DL) r₁ w σ)
    (hσ' : W'.AreFormSigns (bothSigns DP DL) r₁' w σ') {y : ∀ k, Label (DL k).unitForm}
    {S₁ : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin 0 → ℝ)}
    (h₁ : corner S₁ ∈ W.labelClass (bothLabels (DK := fun _ => D) (fun _ => .inl b) y) 1)
    (h₁' : corner S₁ ∈ W'.labelClass (bothLabels (DK := DP) (fun e => .inl (h.restrict e b)) y) 1)
    (i₁ : S₁.IsInvertible) :
    ∃ R : F.imaginaryForms.jets × (Fin (0 + p) → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin (0 + q) → ℝ), R.IsInvertible ∧
        corner R ∈ W.labelClass (bothLabels (DK := fun _ => D) (fun _ => .inl b') y) 1 ∧
        corner R ∈ W'.labelClass (bothLabels (DK := DP) (fun e => .inl (h.restrict e b')) y) 1 ∧
        σ (bothLabels (fun _ => .inl b') y) 1 R =
          σ (bothLabels (fun _ => .inl b) y) 1 S₁ * D.signs (.inl b') (.inl b) S ∧
        σ' (bothLabels (fun e => .inl (h.restrict e b')) y) 1 R =
          (-1) ^ (((DP a).degree (.inl (h.restrict a b)) + (DP a).degree (.inl (h.restrict a b'))) *
            ∑ e with r₁' (.inl a) < r₁' (.inl e), (DP e).degree (.inl (h.restrict e b))).val *
          (σ' (bothLabels (fun e => .inl (h.restrict e b)) y) 1 S₁ *
            (DP a).signs (.inl (h.restrict a b')) (.inl (h.restrict a b)) S') := by
  have hu : update (bothLabels (DK := fun _ : Fin 1 => D) (fun _ => .inl b) y) (.inl 0) (.inl b') =
      bothLabels (fun _ => .inl b') y := by
    refine funext (Sum.rec (fun k => ?_) fun k => ?_)
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact update_self ..
    · exact update_of_ne Sum.inr_ne_inl ..
  have hu' : update (bothLabels (DK := DP) (fun e => .inl (h.restrict e b)) y) (.inl a)
      (.inl (h.restrict a b')) = bothLabels (fun e => .inl (h.restrict e b')) y := by
    refine funext (Sum.rec (fun k => ?_) fun k => ?_)
    · rcases eq_or_ne k a with rfl | hk
      · exact update_self ..
      · exact (update_of_ne (Sum.inl_injective.ne hk) ..).trans (congrArg Sum.inl (hb k hk).symm)
    · exact update_of_ne Sum.inr_ne_inl ..
  have h3 := hσ.hasParity (bothLabels (fun _ => .inl b) y) 1 h₁ i₁
  have h3' := hσ'.hasParity (bothLabels (fun e => .inl (h.restrict e b)) y) 1 h₁' i₁
  obtain ⟨R, iR, h4, h4', h5, h5'⟩ := hσ.areLabelSigns.exists_glued (S := S) (S' := S')
    (k := .inl 0) (k' := .inl a) (t := .inl b') (t' := .inl (h.restrict a b'))
    (x := bothLabels (DK := fun _ => D) (fun _ => .inl b) y)
    (x' := bothLabels (DK := DP) (fun e => .inl (h.restrict e b)) y) (Sum.rec (fun _ => hN) hL)
    (Sum.rec hP hL) hσ'.areLabelSigns h₁ h₁' h₂ h₂' i₁ i₂ i₂'
    (fun i => h.attach_eq a W W' hW i fun u => sub_eq_of_eq_add' (hS u 0))
    fun i T => h.glued_together_eq a W W' hW i hS hS' T
  rw [hu] at h4 h5
  rw [hu'] at h4' h5'
  refine ⟨R, iR, h4, h4', h5.trans ?_, h5'.trans ?_⟩
  · rw [QuaternionBundle.Ends.labelSign, endSign_inl (by simpa using h3.symm),
      Finset.filter_false_of_mem fun k _ => by simp [Subsingleton.elim k 0], Finset.sum_empty,
      mul_zero, ZMod.val_zero, pow_zero, one_mul]
    exact congrArg (fun τ : BorderFunction _ _ => _ * τ S)
      (InstantonKnot.endSigns_one (σ := D.signs) _ _)
  · rw [QuaternionBundle.Ends.labelSign, endSign_inl (by simpa using h3'.symm)]
    exact congrArg (fun τ : BorderFunction _ _ => _ * (_ * τ S'))
      (InstantonKnot.endSigns_one (σ := (DP a).signs) _ _)

variable {h} {r : π → ℕ} {c : N.CriticalClass → ℤˣ} (hc : h.ArePartSigns r c) (hr : Injective r)
include hc hr

private theorem signs_eq_of_isStatic
    {V : N.bundle.cylinder.Ends (Sum.elim (fun _ : Fin 1 => N) fun _ : Fin 1 => N)
      (Sum.elim (fun _ => 1) fun _ => -1)} (hV : IsStatic V) :
    D.signs (.inl b') (.inl b) S = c ⟦b⟧ * c ⟦b'⟧ *
      (-1) ^ (((DP a).degree (.inl (h.restrict a b)) + (DP a).degree (.inl (h.restrict a b'))) *
        ∑ e with r a < r e, (DP e).degree (.inl (h.restrict e b))).val *
      (DP a).signs (.inl (h.restrict a b')) (.inl (h.restrict a b)) S' := by
  obtain ⟨σ, hσ⟩ := hV.exists_areFormSigns (by norm_num) D hN
  obtain ⟨σ', hσ'⟩ := hV.exists_areFormSigns_divide h (by norm_num) hr hN hP
  obtain ⟨S₁, hS₁, i₁⟩ : ∃ S₁ : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 0 → ℝ),
      corner S₁ = (N.family Unit).operator () (InstantonKnot.pathForm fun _ => b.1) ∧
        S₁.IsInvertible :=
    ⟨(N.limitLine b).prodMap (.id ℝ _), (N.operator_eq_limitLine b ()).symm,
      (SliceDatum.isInvertible_limitLine hN b).prodMap ⟨.refl ℝ _, rfl⟩⟩
  have h3 := hS₁ ▸ hV.operator_mem (D := D) b
  have h3' := hS₁ ▸ hV.operator_mem_divide h b
  obtain ⟨R, iR, h4, h4', h5, h5'⟩ := h.exists_glued hN hP hb h₂ h₂' i₂ i₂' hS hS'
    (fun _ => hN) ((h.isDivided V).map_inl a) hσ hσ' h3 h3' i₁
  have h6 := hc.eq_of_outgoing hr hN hP (fun _ => hN) (injective_of_subsingleton _) (by simp)
    (fun _ _ => .rfl) i₁ (h.isDivided V) hV.isAtEnds hσ hσ' h3 h3'
  have h7 := hc.eq_of_outgoing hr hN hP (fun _ => hN) (injective_of_subsingleton _) (by simp)
    (fun _ _ => .rfl) iR (h.isDivided V) hV.isAtEnds hσ hσ' h4 h4'
  have h8 := ((hσ.areLabelSigns.orientsMoving _).orients 1).mul_self h3 i₁
  rw [h5', h5, h6] at h7
  exact eq_of_mul_eq h7 h8

/-- **The signs of operators which are constant off one part.** -/
theorem ArePartSigns.signs_eq_of_corner :
    D.signs (.inl b') (.inl b) S = c ⟦b⟧ * c ⟦b'⟧ *
      (-1) ^ (((DP a).degree (.inl (h.restrict a b)) + (DP a).degree (.inl (h.restrict a b'))) *
        ∑ e with r a < r e, (DP e).degree (.inl (h.restrict e b))).val *
      (DP a).signs (.inl (h.restrict a b')) (.inl (h.restrict a b)) S' :=
  signs_eq_of_isStatic hN hP hb h₂ h₂' i₂ i₂' hS hS' hc hr (isStatic_swap_laterCylinder 0)

end SliceDatum.NormalSigns.HasParts

end FurtherProofs.Orbifold
