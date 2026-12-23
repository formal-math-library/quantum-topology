/-
Lemmas only: stages with crossed systems have a stage without signed discs.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageSystems
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.LensDiagrams
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.LensPairs
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.OneHandles

/-!
# Stages of crossed systems

Isotopies and handleslides lead from the circles of a stage with crossed systems to a system with
waves about all its circles but one.  These are the circles of an admissible stage at the same side,
where the signed discs that avoid the basepoint cancel for a system of orientations.

## Main results

* `FurtherNotions.KnotFloer.exists_isSystemPair_waves`: the waves.
* `FurtherNotions.KnotFloer.exists_hatSigned_eq_zero_of_waves`: the discs of waves.
* `FurtherNotions.KnotFloer.exists_stage_hatSigned_eq_zero`: the stage.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV
open FarFloer.Based (Systems hatSigned)
open FarFloer.Signs (toBasedData)
open FloerAnalysis.Isotopy (IsBandFamily IsPositiveAt lensHeight)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

/-- Renumbered families agree but for a pair of circles that crosses once together. -/
theorem CrossesOnceAt.reindex {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n m : ℕ}
    {γ γ' : Fin m → Circle → X} {σ : Fin n ≃ Fin m} {i : Fin n} (h : CrossesOnceAt (σ i) γ γ') :
    CrossesOnceAt i (fun j => γ (σ j)) fun j => γ' (σ j) :=
  ⟨fun _ hj => h.eq_of_ne _ (σ.injective.ne hj), h.exists_inter_eq, h.transverse⟩

variable {M : Canon.ClosedOrientedManifold 3}

/-- **Waves.**  The circles of a stage with crossed systems are joined to those of a pair of systems
in which the second has waves about all circles of the first but the last. -/
theorem exists_isSystemPair_waves (C : Stage M) (h : HasCrossedSystems C.diagram) :
    ∃ (n : ℕ) (a b : Fin (n + 1) → Circle → C.diagram.Surface)
      (G : Fin n → ℝ × ℝ → C.diagram.Surface), C.IsSystemPair a b ∧
      (∃ q, range (a (Fin.last n)) ∩ range (b (Fin.last n)) = {q}) ∧
      IsBandFamily (range C.diagram.w ∪ (range (a (Fin.last n)) ∪ range (b (Fin.last n)))) G ∧
      (∀ i, IsPositiveAt (G i) 0) ∧
      (∀ i : Fin n, range (a i.castSucc) = range fun u => G i (u, 0)) ∧
      ∀ i : Fin n, range (b i.castSucc) = range fun u => G i (u, lensHeight u) := by
  obtain ⟨γ, γ', i, hl, hu, hc⟩ := h
  have hself := C.isSystemPair_self
  have hγ := isSystem_of_systemsJoined hl hself.lower
  have hγ' := isSystem_of_systemsJoined hu hself.upper
  have hγb := hself.lower_bounds.of_joined (fun x => (C.map_mem x).1) hl
  have hγb' := hself.upper_bounds.of_joined (fun x => (C.map_mem x).2) hu
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = C.diagram.d := ⟨C.diagram.d - 1, by
    have := C.diagram.d_pos
    omega⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : Fin (n + 1) ≃ Fin C.diagram.d, σ (Fin.last n) = i :=
    ⟨(finCongr hn).trans (Equiv.swap (finCongr hn (Fin.last n)) i), by simp⟩
  obtain ⟨q, hq⟩ := hc.exists_inter_eq
  obtain ⟨b, G, hbl, hb, hiso, hcr, hG, hpos, hlow, hup⟩ :=
    hc.reindex.exists_waves (finite_range C.diagram.w).isClosed (hγ.reindex σ) (hγ'.reindex σ)
  exact ⟨n, fun j => γ (σ j), b, G, ⟨hn, hγ.reindex σ, hb, hcr, fun j => hγb (σ j),
    Stage.BoundsIn.of_isotopy (fun x _ => (C.map_mem x).2) hiso fun j => hγb' (σ j)⟩,
    ⟨q, by rw [hbl, hq]⟩, hG, hpos, hlow, hup⟩

/-- **No signed discs of waves.**  The diagram of a system and waves about its circles but the last
is admissible.  Its generators have degrees and are the choices of one of two crossings on these
circles, and for a system of orientations the discs that avoid the basepoint cancel. -/
theorem exists_hatSigned_eq_zero_of_waves {C : Stage M} {n : ℕ}
    {a b : Fin (n + 1) → Circle → C.diagram.Surface} {G : Fin n → ℝ × ℝ → C.diagram.Surface}
    (g : C.IsSystemPair a b) (hq : ∃ q, range (a (Fin.last n)) ∩ range (b (Fin.last n)) = {q})
    (hG : IsBandFamily (range C.diagram.w ∪ (range (a (Fin.last n)) ∪ range (b (Fin.last n)))) G)
    (hpos : ∀ i, IsPositiveAt (G i) 0)
    (hlow : ∀ i : Fin n, range (a i.castSucc) = range fun u => G i (u, 0))
    (hup : ∀ i : Fin n, range (b i.castSucc) = range fun u => G i (u, lensHeight u)) :
    Nat.card g.diagram.Generator = 2 ^ n ∧ g.diagram.IsAdmissible ∧
      (∃ N : g.diagram.Generator → ℤ, ∀ {x y : g.diagram.Generator} {φ : WhitneyClass
          (torus (range ∘ g.diagram.lower)) (torus (range ∘ g.diagram.upper)) x.1 y.1}
        {μ : ℤ} {f : g.diagram.Surface → ℤ},
        IsMaslovIndex (range ∘ g.diagram.lower) (range ∘ g.diagram.upper) φ μ →
        IsDomain (range ∘ g.diagram.lower) (range ∘ g.diagram.upper) φ f →
          N x - N y = μ - 2 * ∑ i, f (g.diagram.w i)) ∧
      ∀ (B : AnalyticData g.diagram) {Good : EndomorphismPath 𝓘(ℝ, Fin g.diagram.d → ℂ)
        (SymmetricProductSpace g.diagram.Surface g.diagram.d) → Prop}, B.HoldsForGenericPath Good →
        ∃ J, B.IsPath J ∧ Good J ∧ ∃ o : Systems (toBasedData B), hatSigned o J = 0 := by
  obtain ⟨q, hq⟩ := hq
  obtain ⟨T, hT, hT', hTc, hTc'⟩ := exists_lensTable (W := range C.diagram.w)
    ⟨_, mem_range_self ⟨0, C.k_eq_one ▸ one_pos⟩⟩ g.lower g.upper g.crosses hq hG hpos hlow hup
  have hcard := Nat.card_eq_of_bijective _ (bijective_choiceTuple g.lower.disjoint hTc hTc')
  obtain ⟨hdeg, hzero⟩ := exists_degree_and_hatSigned_eq_zero C.k_eq_one g.card_eq g.lower g.upper
    g.crosses hT hT' hTc hTc'
  exact ⟨hcard.symm.trans (by simp),
    FloerTheory.TorsionNonvanishing.isAdmissible_of_lensTable (D := g.diagram) hT, hdeg,
    fun B _ hG => hzero B hG⟩

/-- **The stage without signed discs** of a stage with crossed systems.  Its generators have degrees
and are the choices of one of two crossings on all circles but one. -/
theorem exists_stage_hatSigned_eq_zero (C : Stage M) (h : HasCrossedSystems C.diagram) :
    ∃ A : Stage M, A.side = C.side ∧ Nat.card A.diagram.Generator = 2 ^ (C.diagram.d - 1) ∧
      A.diagram.IsAdmissible ∧
      (∃ N : A.diagram.Generator → ℤ, ∀ {x y : A.diagram.Generator} {φ : WhitneyClass
          (torus (range ∘ A.diagram.lower)) (torus (range ∘ A.diagram.upper)) x.1 y.1}
        {μ : ℤ} {f : A.diagram.Surface → ℤ},
        IsMaslovIndex (range ∘ A.diagram.lower) (range ∘ A.diagram.upper) φ μ →
        IsDomain (range ∘ A.diagram.lower) (range ∘ A.diagram.upper) φ f →
          N x - N y = μ - 2 * ∑ i, f (A.diagram.w i)) ∧
      ∀ (B : AnalyticData A.diagram) {Good : EndomorphismPath 𝓘(ℝ, Fin A.diagram.d → ℂ)
        (SymmetricProductSpace A.diagram.Surface A.diagram.d) → Prop}, B.HoldsForGenericPath Good →
        ∃ J, B.IsPath J ∧ Good J ∧ ∃ o : Systems (toBasedData B), hatSigned o J = 0 := by
  obtain ⟨n, a, b, G, g, hq, hG, hpos, hlow, hup⟩ := exists_isSystemPair_waves C h
  have := exists_hatSigned_eq_zero_of_waves g hq hG hpos hlow hup
  rw [← g.card_eq, Nat.add_sub_cancel]
  exact ⟨g.stage, rfl, this⟩

end FurtherNotions.KnotFloer

end
