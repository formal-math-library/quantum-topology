/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Turaev.LoopHom
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Links over given loops of a surface

Every finite family of loops of a surface `F`, with or without boundary, is, up to free homotopy,
the family of projections of the components of a framed oriented link of `F × ℝ`: the loops are
pushed into the interior and approximated by disjoint knots one at a time.

## Main results

* `Goldman.exists_isCoreSystem_over`: a core system over given loops.
* `Goldman.exists_link_over`: a link over given loops.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

open Skein Skein.Homotopy Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F]
  [IsManifold I ∞ F] [FiniteDimensional ℝ E]

/-- Every loop of a manifold is homotopic to a loop through interior points. -/
theorem exists_homotopic_isInteriorPoint (c : C(Circle, F)) :
    ∃ d : C(Circle, F), c.Homotopic d ∧ ∀ z, I.IsInteriorPoint (d z) := by
  have : Nonempty F := ⟨c 1⟩
  have : IsManifold I 1 F := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := (I.dense_interior (M := F)).nonempty
  obtain ⟨h, hc, h0, -, -, hK⟩ :=
    Manifold.exists_interiorPush (I := I) hx₀ (isCompact_range c.continuous)
  exact ⟨⟨fun z => h (1, c z), by fun_prop⟩,
    ⟨⟨⟨fun p => h (p.1, c p.2), by fun_prop⟩, fun z => h0 (c z), fun z => rfl⟩⟩,
    fun z => hK _ (mem_range_self z)⟩

/-- **Core systems over loops.**  Every finite family of loops of a surface is, up to homotopy,
the projection of a core system of the thickened surface. -/
theorem exists_isCoreSystem_over (hE : Module.finrank ℝ E = 2) :
    ∀ (n : ℕ) (c : Fin n → C(Circle, F)), ∃ κ : Fin n → C(Circle, F × ℝ),
      IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun i => loopCurve (κ i)) ∧
        ∀ i, (ContinuousMap.fst.comp (κ i)).Homotopic (c i) := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by rw [Module.finrank_prod, hE, Module.finrank_self]
  intro n
  induction n with
  | zero =>
    exact fun c => ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    intro c
    obtain ⟨κ, hκ, hκc⟩ := ih fun i => c i.castSucc
    obtain ⟨d, hcd, hd⟩ := exists_homotopic_isInteriorPoint (I := I) (c (Fin.last n))
    set d' : C(Circle, F × ℝ) := d.prodMk (ContinuousMap.const Circle 0) with hd'
    have hd'i : ∀ z, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (d' z) := fun z =>
      isInteriorPoint_prod_real_iff.2 (hd z)
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)
    obtain ⟨U, hU, hdU, hUh⟩ := FundamentalGroup.exists_isOpen_forall_homotopic
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) d'
    obtain ⟨k₀, κ₀, hk₀, hκ₀, hκU, hmiss⟩ :=
      exists_knot_mem_of_isOpen hE3 d' hd'i hU hdU (fun i => loopCurve (κ i)) hκ.1
    have hκk : loopCurve κ₀ = k₀ := funext hκ₀
    have hmiss' : ∀ j s t, k₀ t ≠ loopCurve (κ j) s := by
      intro j s t
      have h1 := hmiss j (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ t
      have h3 := hκ.apply_add_intCast j (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at h3
      rwa [← h3] at h1
    refine ⟨Fin.snoc κ κ₀, ?_, fun i => ?_⟩
    · have e : (fun i => loopCurve ((Fin.snoc κ κ₀ : Fin (n + 1) → C(Circle, F × ℝ)) i)) =
          Fin.snoc (α := fun _ => ℝ → F × ℝ) (fun i => loopCurve (κ i)) k₀ := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, Fin.snoc_last, hκk]
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [e]
      exact isCoreSystem_snoc hκ hk₀ hmiss'
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        have e : ContinuousMap.fst.comp d' = d := ContinuousMap.ext fun z => rfl
        exact (e ▸ (ContinuousMap.Homotopic.refl _).comp (hUh κ₀ hκU)).trans hcd.symm
      · rw [Fin.snoc_castSucc]
        exact hκc i

/-- **Links over loops.**  Every finite family of loops of a surface is, up to homotopy, the
projection of the components of a framed oriented link of the thickened surface. -/
theorem exists_link_over (hE : Module.finrank ℝ E = 2) (n : ℕ) (c : Fin n → C(Circle, F)) :
    ∃ (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
      ∀ i, FreeLoopClass.mk (ContinuousMap.fst.comp (hb.coreLoop i)) = FreeLoopClass.mk (c i) := by
  obtain ⟨κ, hκ, hκc⟩ := exists_isCoreSystem_over (I := I) hE n c
  obtain ⟨b, hb, hbc⟩ := hκ.exists_isBandFamily
    (show Module.finrank ℝ (E × ℝ) = 3 by rw [Module.finrank_prod, hE, Module.finrank_self])
  refine ⟨b, hb, fun i => ?_⟩
  rw [← hb.eq_coreLoop i (c := κ i) fun s => (hbc i s).symm]
  exact Quotient.sound (hκc i)

end Goldman
