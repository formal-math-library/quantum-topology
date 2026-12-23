import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Unique

/-!
# Pullbacks of data

Homomorphisms of groups with central involutions pull the data of cocycles and their comparisons
back.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {K K' G : Type} [Group K] [Group K'] [Group G] {c : CentralInvolution K}
  {c' : CentralInvolution K'} {d : CentralInvolution G}

/-- An isomorphism modulo central involutions has an inverse. -/
theorem IsIsoModulo.exists_inverse {p : K → G} (h : IsIsoModulo c d p) :
    ∃ q : G → K, IsIsoModulo d c q ∧ (∀ a, d.Congruent (p (q a)) a) ∧
      ∀ k, c.Congruent (q (p k)) k := by
  choose q hq using h.exists_congruent
  have hk (k : K) : c.Congruent (q (p k)) k := h.congruent_iff.1 (hq _)
  refine ⟨q, ⟨fun a b => ?_, fun {a b} => ?_, fun k => ⟨p k, hk k⟩⟩, hq, hk⟩
  · exact h.congruent_iff.1 ((hq _).trans (((hq a).mul (hq b)).symm.trans (h.map_mul _ _).symm))
  · exact h.congruent_iff.symm.trans
      ⟨fun h' => (hq a).symm.trans (h'.trans (hq b)), fun h' => (hq a).trans (h'.trans (hq b).symm)⟩

theorem IsIsoModulo.comp_left {p : K' → G} (h : IsIsoModulo c' d p) (f : K ≃* K')
    (hf : f c.elt = c'.elt) : IsIsoModulo c d (p ∘ f) where
  map_mul k l := by
    rw [Function.comp, _root_.map_mul]
    exact h.map_mul _ _
  congruent_iff := h.congruent_iff.trans (CentralInvolution.congruent_map_iff f hf)
  exists_congruent a := by
    obtain ⟨k, hk⟩ := h.exists_congruent a
    exact ⟨f.symm k, by rwa [Function.comp, f.apply_symm_apply]⟩

variable (f : K →* K') (hf : f c.elt = c'.elt)
include hf

/-- Homomorphisms pull data back. -/
theorem IsDatum.pullback {z : Supersimplex K'} {i : K' → ZMod 2} {x : AssociatorCochain c'}
    {L : K' → K' → K' → K' → ℂˣ} (h : IsDatum z i x L) :
    IsDatum (Supersimplex.pullback f z) (i ∘ f) (x.pullback f hf)
      fun k l m n => L (f k) (f l) (f m) (f n) := by
  have hi (k l : K) : stepBit (i ∘ f) k l = stepBit i (f k) (f l) := by
    simp only [stepBit, Function.comp, map_mul, map_inv]
  refine ⟨fun e k => ?_, ?_, fun k l g => ?_, fun k l m g => ?_, fun k l m n g => ?_⟩
  · rw [Function.comp, CentralInvolution.map_shift f hf, h.bit_shift]
    rfl
  · funext a b e
    refine (h.majorana_apply (f a) (f b) (f e)).trans ?_
    simp only [Supercocycle.twist, hi]
  · have h1 := h.twist (f k) (f l) (f g)
    simp only [← map_mul] at h1
    exact h1
  · have h1 := h.charge (f k) (f l) (f m) (f g)
    simp only [← map_mul] at h1
    simp only [closedFermion, hi]
    exact h1
  · have h1 := h.phase (f k) (f l) (f m) (f n) (f g)
    simp only [← map_mul] at h1
    simp only [trivialisationRoot, closedFermion, hi]
    exact h1

theorem IsShiftInvariant.pullback {z : Supersimplex K'} (hz : IsShiftInvariant c' z) :
    IsShiftInvariant c (Supersimplex.pullback f z) where
  pullback_shift v e g := by
    obtain ⟨r, hr⟩ := hz.pullback_shift (fun a => f (v a)) e (f g)
    refine ⟨r, (congrArg (Supersimplex.pullback · z) (funext fun a => ?_)).trans hr⟩
    rw [CentralInvolution.map_shift f hf, map_mul]

/-- Homomorphisms pull comparisons back. -/
theorem AreComparable.pullback {x x' : AssociatorCochain c'} {L L' : K' → K' → K' → K' → ℂˣ}
    {t : K' → ZMod 2} {a : K' → K' → ZMod 2} {S : K' → K' → K' → ℂˣ}
    (h : AreComparable x L x' L' t a S) :
    AreComparable (x.pullback f hf) (fun k l m n => L (f k) (f l) (f m) (f n)) (x'.pullback f hf)
      (fun k l m n => L' (f k) (f l) (f m) (f n)) (fun k => t (f k)) (fun k l => a (f k) (f l))
      fun k l m => S (f k) (f l) (f m) := by
  obtain ⟨r, rfl, rfl, h₁, h₂, h₃⟩ := h
  have hf' := CentralInvolution.map_shift f hf
  let r' : ComparisonCochain c :=
    { twist := fun k => r.twist (f k)
      charge := fun k l => r.charge (f k) (f l)
      twist_shift := fun e k => by rw [hf', r.twist_shift]
      charge_shift := fun e e' k l => by rw [hf', hf', r.charge_shift] }
  refine ⟨r', rfl, rfl, ⟨fun k l => ?_, fun k l m => ?_⟩, fun e₁ e₂ e₃ k l m => ?_,
    fun k l m n => ?_⟩
  · have h := h₁.twist (f k) (f l)
    rw [← map_mul] at h
    exact h
  · have h := h₁.charge (f k) (f l) (f m)
    rw [← map_mul, ← map_mul] at h
    exact h
  · have h := h₂ e₁ e₂ e₃ (f k) (f l) (f m)
    rw [← hf', ← hf', ← hf', ← map_mul] at h
    exact h
  · have h := h₃ (f k) (f l) (f m) (f n)
    simp only [← map_mul] at h
    exact h

end FurtherProofs.EmergentFermions
