/-
The maps of the Deligne–Mumford spaces: existence and uniqueness.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph

/-!
# The maps of the Deligne–Mumford spaces

For each way to relabel marked points, to glue them or to forget the last one there is exactly one
continuous map of the spaces of stable curves that does so to the classes of curves.

## Main results

* `FurtherTheory.DeligneMumford.existsUnique_relabel`, `existsUnique_glueSep`,
  `existsUnique_glueNonsep`, `existsUnique_glueGraph`, `existsUnique_forget`.
-/

open StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory.DeligneMumford

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- One continuous map relabels stable curves. -/
theorem existsUnique_relabel (σ : Equiv.Perm (Fin n)) :
    ∃! f : C(Moduli g n, Moduli g n), ∀ C D : StableNodalCurve g n,
      D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) → f (.mk C) = .mk D := by
  refine ⟨relabelMap g σ, fun C D h => relabelMap_eq h, fun f hf => ContinuousMap.ext fun x => ?_⟩
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_relabel g σ) fun _ => C
  rw [hf C D hD, relabelMap_eq hD]

/-- One continuous map glues the last marked points of two stable curves. -/
theorem existsUnique_glueSep {g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) :
    ∃! f : C(Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1), Moduli g n),
      ∀ (Cs : ∀ b : Bool, StableNodalCurve (cond b g₂ g₁) (cond b n₂ n₁ + 1))
        (C : StableNodalCurve g n),
        C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)}
          (fun j => Sum.elim (fun a => ⟨false, Fin.castSucc a⟩) (fun b => ⟨true, Fin.castSucc b⟩)
            (finSumFinEquiv.symm (Fin.cast h'.symm j))) →
          f (.mk (Cs false), .mk (Cs true)) = .mk C := by
  refine ⟨glueSepMap h h', fun Cs C hC => glueSepMap_eq (gs := fun b => cond b g₂ g₁)
    (ns := fun b => cond b n₂ n₁) h h' hC, fun f hf => ContinuousMap.ext fun x => ?_⟩
  obtain ⟨C₁, h₁⟩ := exists_mk_eq x.1
  obtain ⟨C₂, h₂⟩ := exists_mk_eq x.2
  let Cs : ∀ b : Bool, StableNodalCurve (cond b g₂ g₁) (cond b n₂ n₁ + 1)
    | false => C₁
    | true => C₂
  obtain ⟨C, hC⟩ := exists_isGluing
    (isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) h h') Cs
  rw [show x = (.mk (Cs false), .mk (Cs true)) from Prod.ext h₁.symm h₂.symm, hf Cs C hC]
  exact (glueSepMap_eq (gs := fun b => cond b g₂ g₁) (ns := fun b => cond b n₂ n₁) h h' hC).symm

/-- One continuous map glues the last two marked points of a stable curve. -/
theorem existsUnique_glueNonsep {g' : ℕ} (h : g' + 1 = g) :
    ∃! f : C(Moduli g' (n + 2), Moduli g n), ∀ (C₀ : StableNodalCurve g' (n + 2))
      (C : StableNodalCurve g n),
      C.IsGluing (ι := Unit) (fun _ => C₀)
        {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
        (fun j => ⟨(), j.castSucc.castSucc⟩) → f (.mk C₀) = .mk C := by
  refine ⟨glueNonsepMap h, fun C₀ C hC => glueNonsepMap_eq h hC,
    fun f hf => ContinuousMap.ext fun x => ?_⟩
  obtain ⟨C₀, rfl⟩ := exists_mk_eq x
  obtain ⟨C, hC⟩ := exists_isGluing (isGluingPattern_nonsep (n := n) h) fun _ => C₀
  rw [hf C₀ C hC, glueNonsepMap_eq h hC]

/-- One continuous map glues stable curves along a stable graph. -/
theorem existsUnique_glueGraph (Γ : StableGraph g n) :
    ∃! f : C(∀ v, Moduli (Γ.genus v) (Γ.valence v), Moduli g n),
      ∀ (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) (C : StableNodalCurve g n)
        (leg : Fin n → Σ v, Fin (Γ.valence v)),
        (∀ j, Γ.slot (leg j).1 (leg j).2 = Sum.inl j) →
        C.IsGluing Cs {z | ∃ k a b, Γ.slot a.1 a.2 = Sum.inr (k, false) ∧
          Γ.slot b.1 b.2 = Sum.inr (k, true) ∧ z = s(a, b)} leg →
          f (fun v => .mk (Cs v)) = .mk C := by
  refine ⟨glueGraphMap Γ, fun Cs C leg hleg hC => glueGraphMap_eq hleg hC,
    fun f hf => ContinuousMap.ext fun x => ?_⟩
  choose Cs hCs using fun v => exists_mk_eq (x v)
  obtain ⟨C, hC⟩ := exists_isGluing (isGluingPattern_graph Γ) Cs
  obtain rfl : (fun v => Moduli.mk (Cs v)) = x := funext hCs
  exact (hf Cs C _ (slot_graphLeg Γ) hC).trans (glueGraphMap_eq (slot_graphLeg Γ) hC).symm

/-- One continuous map forgets the last marked point and stabilises. -/
theorem existsUnique_forget (h : 2 < 2 * g + n) :
    ∃! f : C(Moduli g (n + 1), Moduli g n), ∀ (C' : StableNodalCurve g (n + 1))
      (C : StableNodalCurve g n), C'.IsStabilisation C → f (.mk C') = .mk C := by
  refine ⟨⟨forgetClass h, continuous_forgetClass_moduli h⟩, fun _ _ => forgetClass_eq h,
    fun f hf => ContinuousMap.ext fun x => ?_⟩
  obtain ⟨C', rfl⟩ := exists_mk_eq x
  obtain ⟨C, hC⟩ := exists_isStabilisation h C'
  exact (hf C' C hC).trans (forgetClass_eq h hC).symm

end FurtherTheory.DeligneMumford
