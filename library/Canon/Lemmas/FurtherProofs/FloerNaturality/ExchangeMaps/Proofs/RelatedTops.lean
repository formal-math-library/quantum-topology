/-
Top generators of related families on one surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.StepAdmissible
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Surface.TypeGenus

/-!
# Top generators of related families

When an admissible diagram has a top generator, or another property that is kept by changes, so has
every admissible diagram whose circles are related to the given ones, also on another surface.

## Main results

* `FurtherProofs.FloerNaturality.IsKeptByChanges.exists_families`: the circles on another surface.
* `FurtherProofs.FloerNaturality.IsKeptByChanges.of_areEquivalentFamilies`: related circles.
* `FurtherProofs.FloerNaturality.IsGuardedFamily.isAdmissible_upper`: upper families of a guarded
  one are admissible.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Diagrams with the same circles and basepoints. -/
theorem eq_of_fields_eq {E E' : PointedDiagram} (hg : E.genus = E'.genus) (hk : E.k = E'.k)
    (hd : E.d = E'.d) (hS : E.Surface = E'.Surface) (ht : HEq E.topology E'.topology)
    (hc : HEq E.chartedSpace E'.chartedSpace) (hl : HEq E.lower E'.lower)
    (hu : HEq E.upper E'.upper) (hw : HEq E.w E'.w) : E = E' := by
  obtain ⟨g, k, d, _, _, S, lo, up, w, _⟩ := E
  obtain ⟨g', k', d', _, _, S', lo', up', w', _⟩ := E'
  dsimp only at hg hk hd hS ht hc hl hu hw
  subst hg hk hd hS
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hw
  rfl

/-- Functions on equally many indices. -/
theorem heq_of_forall_cast {α : Type*} : ∀ {n n' : ℕ} (h : n = n') {f : Fin n → α} {g : Fin n' → α},
    (∀ i, f i = g (Fin.cast h i)) → HEq f g
  | _, _, rfl, _, _, h => heq_of_eq (funext h)

/-- Systems with another name for the number of circles. -/
theorem isSystem_comp_cast {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A : Set S} :
    ∀ {n n' : ℕ} (h : n = n') {γ : Fin n' → Circle → S}, MOV.IsSystem A γ →
      MOV.IsSystem A fun i => γ (Fin.cast h i)
  | _, _, rfl, _, hγ => hγ

section Guarded

variable {E : PointedDiagram} {m : Fin E.k} {ι : Type*} {N : ℕ}
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {β : ι → CircleFamily E} {o : ι}
  {c : Fin N → CircleFamily E} {σ : Fin N → ι}

/-- Two upper families of a guarded one make an admissible diagram. -/
theorem IsGuardedFamily.isAdmissible_upper (h : IsGuardedFamily χ m β o c σ) (hk : E.k = 1)
    (hχ : ∀ g, χ (realClass g) = 0) {a a' : Fin N} (ha : σ a ≠ o) (ha' : σ a' ≠ o) (haa : a ≠ a') :
    (h.areFamilies.pair haa).IsAdmissible :=
  isAdmissible_pair (D := h.areFamilies.multi) haa fun P hP =>
    h.isGuarded.eq_zero hk hχ h.areFamilies (U := σ ⁻¹' {o}ᶜ) subset_union_right
      (.inr IsGuardedFamily.disjoint) P (AddSubgroup.subset_closure ⟨a, ha, a', ha', haa, hP⟩)

end Guarded

namespace IsKeptByChanges

variable {Q : ∀ D : PointedDiagram, Fin D.k → Prop} (hQ : IsKeptByChanges Q) {E E₁ : PointedDiagram}
  {m : Fin E.k} {m₁ : Fin E₁.k}
include hQ

/-- A diagram with the property on another surface gives two families with it. -/
theorem exists_families (hk : E.k = 1) (hk₁ : E₁.k = 1)
    (ψ : E₁.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) (hψ : IsOrientationPreservingOn ψ univ)
    (hw : ψ (E₁.w m₁) = E.w m) (hE : E.IsAdmissible) (ht : Q E m) :
    ∃ (a b : CircleFamily E₁) (h : AreFamilies E₁ ![a, b]) (hd : E₁.d = E.d),
      (h.pair zero_ne_one).IsAdmissible ∧ Q (h.pair zero_ne_one) m₁ ∧
        (∀ i, ψ ∘ a i = E.lower (Fin.cast hd i)) ∧ ∀ i, ψ ∘ b i = E.upper (Fin.cast hd i) := by
  have hg : E₁.genus = E.genus :=
    (E₁.isOfType.of_homeomorph ψ.toHomeomorph).genus_unique E.isOfType
  have hd : E₁.d = E.d := by
    have := E.d_add_one
    have := E₁.d_add_one
    omega
  have hk' : E₁.k = E.k := hk₁.trans hk.symm
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have : Subsingleton (Fin E₁.k) := by rw [hk₁]; infer_instance
  let a : CircleFamily E₁ := fun i => ψ.symm ∘ E.lower (Fin.cast hd i)
  let b : CircleFamily E₁ := fun i => ψ.symm ∘ E.upper (Fin.cast hd i)
  have ha : ∀ i, ψ ∘ a i = E.lower (Fin.cast hd i) := fun i => funext fun t => ψ.apply_symm_apply _
  have hb : ∀ i, ψ ∘ b i = E.upper (Fin.cast hd i) := fun i => funext fun t => ψ.apply_symm_apply _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E.Surface := RiemannSurface.isManifold_real
  have : IsManifold 𝓘(ℝ, ℂ) ∞ E₁.Surface := RiemannSurface.isManifold_real
  have hfam : ∀ {γ : Fin E.d → Circle → E.Surface}, IsDiagramFamily E γ →
      IsDiagramFamily E₁ fun i => ψ.symm ∘ γ (Fin.cast hd i) := fun {γ} hγ => by
    have h1 := ((isDiagramFamily_iff_isSystem hk).1 hγ).map ψ.symm
    rw [range_w_eq_singleton hk E.w m, image_singleton, ← hw, ψ.symm_apply_apply] at h1
    exact (isDiagramFamily_iff_isSystem hk₁).2
      ((range_w_eq_singleton hk₁ E₁.w m₁).symm ▸ isSystem_comp_cast hd h1)
  have h : AreFamilies E₁ ![a, b] := areFamilies_pair (hfam (isDiagramFamily_lower E))
    (hfam (isDiagramFamily_upper E)) fun i j => MOV.crosses_comp ψ.symm
      (fun i => (E.lower_isSmoothEmbedding i).contMDiff)
      (fun i => (E.upper_isSmoothEmbedding i).contMDiff) E.transverse _ _
  have he : markedDiagram (h.pair zero_ne_one) ⟨E.Surface, ψ, hψ⟩ = E :=
    eq_of_fields_eq hg hk' hd rfl HEq.rfl HEq.rfl (heq_of_forall_cast hd ha)
      (heq_of_forall_cast hd hb) (heq_of_forall_cast hk' fun i => by
        rw [Subsingleton.elim (Fin.cast hk' i) m, ← hw, Subsingleton.elim i m₁]
        rfl)
  refine ⟨a, b, h, hd, ?_, ?_, ha, hb⟩
  · have h1 := E.isAdmissible_pushforward ψ.symm (MOV.isOrientationPreservingOn_symm hψ) hE
    refine (eq_of_fields_eq hg hk' hd rfl HEq.rfl HEq.rfl (heq_of_forall_cast hd fun i => rfl)
      (heq_of_forall_cast hd fun i => rfl) (heq_of_forall_cast hk' fun i => ?_) :
        h.pair zero_ne_one = E.pushforward ψ.symm _) ▸ h1
    rw [Subsingleton.elim (Fin.cast hk' i) m, Subsingleton.elim i m₁]
    exact (hw ▸ ψ.symm_apply_apply _).symm
  · refine hQ.of_marked (X := ⟨E.Surface, ψ, hψ⟩) ?_
    have key : ∀ {D : PointedDiagram} {l : Fin D.k}, D = E → Q D l := by
      rintro _ l rfl
      exact Subsingleton.elim m l ▸ ht
    exact key he

/-- **Related families** of admissible diagrams. -/
theorem of_areEquivalentFamilies {b b' c c' : CircleFamily E} (hk : E.k = 1)
    {h : AreFamilies E ![b, b']} (hadm : (h.pair zero_ne_one).IsAdmissible)
    (ht : Q (h.pair zero_ne_one) m) (h' : AreFamilies E ![c, c'])
    (hadm' : (h'.pair zero_ne_one).IsAdmissible) (hb : AreEquivalentFamilies (E.w m) b c)
    (hb' : AreEquivalentFamilies (E.w m) b' c') (hspan : HasExchangeSpan b' b b') :
    Q (h'.pair zero_ne_one) m := by
  obtain ⟨χ, hχ, hS⟩ := exists_isPairedSystem_chernTuples hk m 0
  have hβ : ∀ i, MOV.IsSystem {E.w m} ((![b', b, b'] : Fin 3 → CircleFamily E) i) := fun i => by
    have hsys := fun i => range_w_eq_singleton hk E.w m ▸
      (isDiagramFamily_iff_isSystem hk).1 (h.isDiagramFamily i)
    fin_cases i
    exacts [hsys 1, hsys 0, hsys 1]
  have hg : IsGuardedFamily χ m ![b', b, b'] (0 : Fin 3) ![c, c'] ![1, 2] := by
    refine ⟨h', Fin.forall_fin_two.2 ⟨hb, hb'⟩, ?_⟩
    have e : (![1, 2] : Fin 2 → Fin 3) ⁻¹' {0} = ∅ :=
      eq_empty_of_forall_notMem (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
    rw [e]
    exact h'.areGuarded_pair hk hadm' _
  exact hQ.of_isGuardedFamily (o := (0 : Fin 3)) (i := 1) (j := 2) hk hχ hβ (by decide) (by decide)
    (by decide) hspan (hS _ _) (hS _ _) hg .refl .refl h hadm ht rfl rfl zero_ne_one

end IsKeptByChanges

end FurtherProofs.FloerNaturality
