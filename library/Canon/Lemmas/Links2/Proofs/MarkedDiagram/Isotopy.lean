import Canon.Lemmas.Links2.Proofs.MarkedDiagram.Basic
import Canon.Lemmas.Links2.Proofs.MarkedDiagram.FamilyInverse
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.Isotopy
import Canon.Lemmas.Skein.MarkedReidemeister.Symmetry

/-!
# Isotopies of marked diagrams

The isotopies of the proofs, `Canon.MarkedDiagram.IsIsotopicVia`, carry marked pairs of opposite
corners to marked pairs; the official isotopies, `Diagram.MarkedDiagram.IsotopicVia`, carry marked
corners to marked corners.  An isotopy of the proofs is therefore an official one onto the second
diagram with some of its marked corners replaced by the opposite ones.

## Main results

* `Published2.Links.MarkedDiagram.isIsotopicVia_toPeriodOne_iff`: for two official diagrams.
* `Published2.Links.MarkedDiagram.isIsotopicVia_iff`: for any two diagrams of the proofs.
-/

noncomputable section

open scoped Manifold ContDiff Real

namespace Published2.Links.MarkedDiagram

open Diagram.PlaneDiagram (flipParam flipParam_involutive sameParam_flipParam)
open Published2.Links.PlaneDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {m n n' : ℕ}

/-! ### Equal or opposite marked corners -/

/-- Equal or opposite marked corners stay so when the components are numbered differently. -/
theorem flipEquivalent_reindex {D D' : Diagram.MarkedDiagram J F n} (h : D.FlipEquivalent D')
    (e : Fin m ≃ Fin n) : (D.reindex e).FlipEquivalent (D'.reindex e) :=
  ⟨fun i s => h.1 (e i) s, fun i j s t hs hne =>
    h.2 (e i) (e j) s t hs fun h' => hne ⟨e.injective h'.1, h'.2⟩⟩

/-- Comparing both sides with fixed statements does not change whether two comparisons agree. -/
private theorem iff_iff_iff_comm {A₁ A₂ B₁ B₂ : Prop} (a b : Prop)
    (h : (A₂ ↔ B₂) ↔ (A₁ ↔ B₁)) : ((A₂ ↔ a) ↔ (B₂ ↔ b)) ↔ ((A₁ ↔ a) ↔ (B₁ ↔ b)) := by
  classical
  have key : ∀ a₁ a₂ b₁ b₂ a b : Bool, ((a₂ ↔ b₂) ↔ (a₁ ↔ b₁)) →
      (((a₂ ↔ a) ↔ (b₂ ↔ b)) ↔ ((a₁ ↔ a) ↔ (b₁ ↔ b))) := by decide
  have := key (decide A₁) (decide A₂) (decide B₁) (decide B₂) (decide a) (decide b)
  simp only [decide_eq_true_eq] at this
  exact this h

/-- Equal or opposite marked corners stay so when components are reversed. -/
theorem flipEquivalent_reorient {D D' : Diagram.MarkedDiagram J F n} (h : D.FlipEquivalent D')
    (ε : Fin n → Bool) : (D.reorient ε).FlipEquivalent (D'.reorient ε) := by
  obtain ⟨h₁, h₂⟩ := flipEquivalent_iff.1 h
  refine flipEquivalent_iff.2 ⟨fun i s => h₁ i _, fun i j s t hs hne => ?_⟩
  have hne' : ¬ Diagram.SameParam i j (flipParam (ε i) s) (flipParam (ε j) t) :=
    fun h' => hne ((sameParam_flipParam ε).1 h')
  have hs' : D i (flipParam (ε i) s) = D j (flipParam (ε j) t) := hs
  have key := h₂ i j _ _ hs' hne'
  have v : ∀ {G : Diagram.MarkedDiagram J F n}, G i (flipParam (ε i) s) = G j (flipParam (ε j) t) →
      ((G.reorient ε).IsAhead i s ↔ (G.IsAhead i (flipParam (ε i) s) ↔ ε i = false)) ∧
      ((G.reorient ε).IsAhead j t ↔ (G.IsAhead j (flipParam (ε j) t) ↔ ε j = false)) :=
    fun {G} hG => ⟨and_iff_right ⟨j, _, hG, hne'⟩,
      and_iff_right ⟨i, _, hG.symm, fun h' => hne' h'.symm⟩⟩
  have v₁ := v hs'
  have v₂ := v (((h₁ _ _).trans hs').trans (h₁ _ _).symm)
  rw [v₁.1, v₁.2, v₂.1, v₂.2]
  exact iff_iff_iff_comm _ _ key

/-- The marked diagram with the same curves and other marked corners. -/
def withMarks (D : Diagram.MarkedDiagram J F n) (A : Fin n → ℝ → Prop)
    (hp : ∀ i t, A i (t + 2 * π) ↔ A i t)
    (hc : ∀ i s, A i s → ∃ j t, D i s = D j t ∧ ¬ Diagram.SameParam i j s t) :
    Diagram.MarkedDiagram J F n :=
  { D with IsAhead := A, isAhead_periodic' := hp, isAhead_crossing' := hc }

/-- The marked pairs of corners of a diagram of the proofs given by an official one. -/
theorem isMarked_toPeriodOne_iff [IsManifold J ∞ F] [T2Space F] {D : Diagram.MarkedDiagram J F n}
    {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hne : ¬ Diagram.SameParam i j s t) :
    (toPeriodOne D).IsMarked (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) ↔
      (D.IsAhead i s ↔ D.IsAhead j t) := by
  change (D i (2 * π * ((2 * π)⁻¹ * s)) = D j (2 * π * ((2 * π)⁻¹ * t)) ∧
    ¬ Canon.SameParam (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t)) ∧
      (D.IsAhead i (2 * π * ((2 * π)⁻¹ * s)) ↔ D.IsAhead j (2 * π * ((2 * π)⁻¹ * t))) ↔ _
  rw [mul_inv_cancel_left₀ (by positivity), mul_inv_cancel_left₀ (by positivity),
    sameParam_inv_iff]
  exact and_iff_right ⟨h, hne⟩

/-- The two ways to reverse a parameter. -/
theorem flipParam_eq (b : Bool) (t : ℝ) : Canon.PlaneDiagram.flipParam b t = flipParam b t := by
  cases b <;> rfl

/-- Reversal of a parameter commutes with a change of the period. -/
theorem mul_flipParam (c : ℝ) (b : Bool) (t : ℝ) : c * flipParam b t = flipParam b (c * t) := by
  cases b
  · rfl
  · exact mul_neg c t

/-- Two comparisons with the directions of two branches, in one. -/
private theorem iff_iff_eq_iff (A B : Prop) (a b : Bool) :
    ((A ↔ B) ↔ a = b) ↔ ((A ↔ a = false) ↔ (B ↔ b = false)) := by
  classical
  have key : ∀ x y a b : Bool, ((x ↔ y) ↔ a = b) ↔ ((x ↔ a = false) ↔ (y ↔ b = false)) := by
    decide
  simpa only [decide_eq_true_eq] using key (decide A) (decide B) a b

variable [IsManifold J ∞ F] [T2Space F] {D : Diagram.MarkedDiagram J F n}
  {D' : Diagram.MarkedDiagram J F n'} {e : Fin n ≃ Fin n'}

/-- An isotopy of the proofs is an official one, up to opposite marked corners. -/
theorem exists_isotopicVia_of_isIsotopicVia
    (h : (toPeriodOne D).IsIsotopicVia (toPeriodOne D') e) :
    ∃ X, D'.FlipEquivalent X ∧ D.IsotopicVia e X := by
  obtain ⟨ψ, χ, g, r, hψ, hχ, hinv, h0, h1, hm⟩ := h
  change Fin n → Canon.CircleReparam at g
  change Fin n → Bool at r
  let φ : Fin n → ℝ → ℝ := fun i => reparamOfPeriodOne (g i).symm
  let G : Diagram.MarkedDiagram J F n := (D'.reindex e).reorient r
  have hφ : ∀ i, Diagram.IsCircleReparam (φ i) := fun i => isCircleReparam_reparamOfPeriodOne _
  have hg : ∀ i t, Canon.PlaneDiagram.flipParam (r i) ((g i).toFun ((2 * π)⁻¹ * φ i t)) =
      (2 * π)⁻¹ * flipParam (r i) t := fun i t => by
    have key : (g i).toFun ((g i).symm.toFun ((2 * π)⁻¹ * t)) = (2 * π)⁻¹ * t :=
      (g i).toFun_symm _
    change Canon.PlaneDiagram.flipParam (r i)
      ((g i).toFun ((2 * π)⁻¹ * (2 * π * (g i).symm.toFun ((2 * π)⁻¹ * t)))) = _
    rw [inv_mul_cancel_left₀ (by positivity), key, flipParam_eq, mul_flipParam]
  let θ : ℝ → F ≃ₘ⟮J, J⟯ F := fun s =>
    { toFun := fun x => ψ (s, x)
      invFun := fun x => χ (s, x)
      left_inv := fun x => (hinv s x).1
      right_inv := fun x => (hinv s x).2
      contMDiff_toFun := hψ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hχ.comp (contMDiff_const.prodMk contMDiff_id) }
  have hiso : Knot.SmoothAmbientIsotopic J (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2))
      fun x : Fin n × ℝ => G x.1 x.2 := by
    refine ⟨inferInstance, inferInstance, θ, hψ, Diffeomorph.ext h0, funext fun x => ?_⟩
    have := h1 x.1 ((2 * π)⁻¹ * φ x.1 x.2)
    change ψ (1, D x.1 (2 * π * ((2 * π)⁻¹ * φ x.1 x.2))) = D' (e x.1)
      (2 * π * Canon.PlaneDiagram.flipParam (r x.1) ((g x.1).toFun ((2 * π)⁻¹ * φ x.1 x.2))) at this
    rw [mul_inv_cancel_left₀ (by positivity), hg, mul_inv_cancel_left₀ (by positivity)] at this
    exact this
  have hv := Diagram.MarkedDiagram.vertex_iff_of_smoothAmbientIsotopic hφ hiso
  let C : Diagram.MarkedDiagram J F n := withMarks G (fun i t => D.IsAhead i (φ i t))
    (fun i t => by rw [(hφ i).2.1, D.isAhead_periodic])
    fun i s h => (hv i s).2 (D.isAhead_crossing h)
  have hGC : G.FlipEquivalent C := by
    refine flipEquivalent_iff.2 ⟨fun _ _ => rfl, fun i j s t hst hne => ?_⟩
    have hne₁ : ¬ Diagram.SameParam i j (φ i s) (φ j t) := fun h =>
      hne ((Diagram.sameParam_reparam_iff hφ).1 h)
    have hne₂ : ¬ Diagram.SameParam i j (flipParam (r i) s) (flipParam (r j) t) :=
      fun h => hne ((sameParam_flipParam r).1 h)
    have hD : D i (φ i s) = D j (φ j t) := (hiso.apply_eq_iff (x := (i, s)) (y := (j, t))).1 hst
    have hD' : D' (e i) (flipParam (r i) s) = D' (e j) (flipParam (r j) t) := hst
    have key := hm (i, (2 * π)⁻¹ * φ i s) (j, (2 * π)⁻¹ * φ j t) ⟨by
      change D i (2 * π * ((2 * π)⁻¹ * φ i s)) = D j (2 * π * ((2 * π)⁻¹ * φ j t))
      rwa [mul_inv_cancel_left₀ (by positivity), mul_inv_cancel_left₀ (by positivity)],
      fun h => hne₁ (sameParam_inv_iff.1 h)⟩
    rw [hg, hg] at key
    replace key := (isMarked_toPeriodOne_iff hD hne₁).symm.trans
      (key.trans (iff_congr (isMarked_toPeriodOne_iff hD'
        fun h => hne₂ ⟨e.injective h.1, h.2⟩) (Iff.refl (r i = r j))))
    change (D.IsAhead i (φ i s) ↔ D.IsAhead j (φ j t)) ↔
      ((_ ∧ (D'.IsAhead (e i) (flipParam (r i) s) ↔ r i = false)) ↔
        (_ ∧ (D'.IsAhead (e j) (flipParam (r j) t) ↔ r j = false)))
    rw [and_iff_right ⟨j, flipParam (r j) t, hst, hne₂⟩,
      and_iff_right ⟨i, flipParam (r i) s, hst.symm, fun h => hne₂ h.symm⟩]
    exact key.trans (iff_iff_eq_iff _ _ _ _)
  have hD' : (G.reorient r).reindex e.symm = D' := by
    rw [Diagram.MarkedDiagram.reorient_reorient', Diagram.MarkedDiagram.reindex_reindex',
      Equiv.symm_trans_self, Diagram.MarkedDiagram.reindex_refl']
  have hC : (((C.reorient r).reindex e.symm).reindex e).reorient r = C := by
    rw [Diagram.MarkedDiagram.reindex_reindex', Equiv.self_trans_symm,
      Diagram.MarkedDiagram.reindex_refl', Diagram.MarkedDiagram.reorient_reorient']
  refine ⟨(C.reorient r).reindex e.symm, ?_, r, φ, hφ, ?_, ?_⟩
  · have := flipEquivalent_reindex (flipEquivalent_reorient hGC r) e.symm
    rwa [hD'] at this
  · rw [hC]
    exact hiso
  · rw [hC]
    exact fun i t => Iff.rfl

/-- An official isotopy is one of the proofs, whichever of the opposite marked corners are
chosen. -/
theorem isIsotopicVia_of_isotopicVia {X : Diagram.MarkedDiagram J F n'} (hX : D'.FlipEquivalent X)
    (h : D.IsotopicVia e X) : (toPeriodOne D).IsIsotopicVia (toPeriodOne D') e := by
  obtain ⟨r, φ, hφ, hiso, hm⟩ := h
  obtain ⟨-, -, θ, hθ, h0, h1⟩ := hiso
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ D.finrank_eq_two'
  let g : Fin n → Canon.CircleReparam := fun i => (reparamToPeriodOne (hφ i)).symm
  have hg : ∀ i t, φ i (2 * π * (g i).toFun t) = 2 * π * t := fun i t =>
    (mul_inv_cancel_left₀ (by positivity) _).symm.trans
      (congrArg (2 * π * ·) ((reparamToPeriodOne (hφ i)).toFun_symm t))
  have hf : ∀ i t, Canon.PlaneDiagram.flipParam (r i) ((g i).toFun t) =
      (2 * π)⁻¹ * flipParam (r i) (2 * π * (g i).toFun t) := fun i t => by
    rw [flipParam_eq, mul_flipParam, inv_mul_cancel_left₀ (by positivity)]
  -- the end of the isotopy, at a parameter of the first diagram
  have hc : ∀ i t, θ 1 (D i (2 * π * t)) =
      X (e i) (flipParam (r i) (2 * π * (g i).toFun t)) := fun i t => by
    rw [← hg i t]
    exact congrFun h1 (i, 2 * π * (g i).toFun t)
  refine ⟨fun q => θ q.1 q.2, fun q => (θ q.1).symm q.2, g, r, hθ, contMDiff_symm_family hθ,
    fun s x => ⟨by simp, by simp⟩, fun x => by simp [h0], fun (i : Fin n) t => ?_, ?_⟩
  · rw [hf]
    change θ 1 (D i (2 * π * t)) = D' (e i) (2 * π * ((2 * π)⁻¹ * _))
    rw [mul_inv_cancel_left₀ (by positivity), hc, hX.1]
  · rintro ⟨i, s⟩ ⟨j, t⟩ hpq
    change Fin n at i j
    change D i (2 * π * s) = D j (2 * π * t) ∧ ¬ Canon.SameParam (i, s) (j, t) at hpq
    have hX₁ : X (e i) (flipParam (r i) (2 * π * (g i).toFun s)) =
        X (e j) (flipParam (r j) (2 * π * (g j).toFun t)) := by
      rw [← hc, ← hc, hpq.1]
    have hne : ¬ Diagram.SameParam i j (flipParam (r i) (2 * π * (g i).toFun s))
        (flipParam (r j) (2 * π * (g j).toFun t)) := fun h => hpq.2 (sameParam_iff.2 (by
      have := (Diagram.sameParam_reparam_iff hφ).2 ((sameParam_flipParam r).1 h)
      rwa [hg, hg] at this))
    have hne' : ¬ Diagram.SameParam (e i) (e j) (flipParam (r i) (2 * π * (g i).toFun s))
        (flipParam (r j) (2 * π * (g j).toFun t)) := fun h => hne ⟨e.injective h.1, h.2⟩
    have h₁ := hm i (2 * π * (g i).toFun s)
    have h₂ := hm j (2 * π * (g j).toFun t)
    rw [hg, Diagram.MarkedDiagram.reorient_isAhead_iff, and_iff_right ⟨j, _, hX₁, hne⟩] at h₁
    rw [hg, Diagram.MarkedDiagram.reorient_isAhead_iff,
      and_iff_right ⟨i, _, hX₁.symm, fun h => hne h.symm⟩] at h₂
    have h₃ := (flipEquivalent_iff.1 hX).2 _ _ _ _ (by rw [← hX.1, hX₁, hX.1]) hne'
    have h₄ : (toPeriodOne D).IsMarked (i, s) (j, t) ↔
      (D.IsAhead i (2 * π * s) ↔ D.IsAhead j (2 * π * t)) := and_iff_right hpq
    rw [h₄, hf, hf, ← h₁, ← h₂]
    refine (iff_iff_eq_iff _ _ _ _).symm.trans (iff_congr ?_ Iff.rfl)
    exact h₃.trans (isMarked_toPeriodOne_iff (by rw [← hX.1, hX₁, hX.1]) hne').symm

/-- **The isotopies of marked diagrams of the proofs are the official ones**, up to the choice of
one of two opposite marked corners: an isotopy of the proofs carries one official marked diagram
onto another exactly when an official isotopy carries it onto a diagram with the same curves and,
at every vertex, the same or the opposite marked corner. -/
theorem isIsotopicVia_toPeriodOne_iff : (toPeriodOne D).IsIsotopicVia (toPeriodOne D') e ↔
    ∃ X, D'.FlipEquivalent X ∧ D.IsotopicVia e X :=
  ⟨exists_isotopicVia_of_isIsotopicVia, fun ⟨_, hX, h⟩ => isIsotopicVia_of_isotopicVia hX h⟩

/-- **The isotopies of marked diagrams of the proofs are the official ones, for any two diagrams**:
an isotopy of the proofs carries one diagram of the proofs onto another exactly when an official
isotopy carries an official diagram which gives the first onto one which gives the second, with the
same correspondence of components. -/
theorem isIsotopicVia_iff {C C' : Canon.MarkedDiagram J F}
    {e : Fin C.numComponents ≃ Fin C'.numComponents} :
    C.IsIsotopicVia C' e ↔ ∃ (D : Diagram.MarkedDiagram J F C.numComponents)
      (D' : Diagram.MarkedDiagram J F C'.numComponents),
      toPeriodOne D = C ∧ toPeriodOne D' = C' ∧ D.IsotopicVia e D' := by
  constructor
  · obtain ⟨n, D, rfl⟩ : ∃ n, ∃ D : Diagram.MarkedDiagram J F n, toPeriodOne D = C :=
      ⟨_, exists_toPeriodOne_eq C⟩
    obtain ⟨n', D', rfl⟩ : ∃ n', ∃ D' : Diagram.MarkedDiagram J F n', toPeriodOne D' = C' :=
      ⟨_, exists_toPeriodOne_eq C'⟩
    intro h
    obtain ⟨X, hX, h'⟩ := exists_isotopicVia_of_isIsotopicVia h
    exact ⟨D, X, rfl, (toPeriodOne_eq_iff.2 hX).symm, h'⟩
  · rintro ⟨D, D', hD, hD', h⟩
    have key : ∀ {n n'} {D : Diagram.MarkedDiagram J F n} {D' : Diagram.MarkedDiagram J F n'}
        {e : Fin n ≃ Fin n'}, D.IsotopicVia e D' → ∀ {C C' : Canon.MarkedDiagram J F}
        {e' : Fin C.numComponents ≃ Fin C'.numComponents}, toPeriodOne D = C →
        toPeriodOne D' = C' → HEq e e' → C.IsIsotopicVia C' e' := by
      rintro n n' D D' e h _ _ e' rfl rfl he
      obtain rfl := eq_of_heq he
      exact isIsotopicVia_of_isotopicVia ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => .inl (by simp)⟩ h
    exact key h hD hD' HEq.rfl

end Published2.Links.MarkedDiagram
