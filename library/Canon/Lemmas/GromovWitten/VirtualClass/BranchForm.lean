/-
The branch divisor is continuous on the space of stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BinaryForm
import Canon.Lemmas.GromovWitten.VirtualClass.BranchLimit

/-!
# The branch map

A stable map of genus `g` and degree `d` to the sphere has `r = 2 g - 2 + 2 d` branch points.  The
branch map sends it to the polynomial with these zeros, a point of the projective space of dimension
`r`.  It is continuous and respects the action of the multiplicative group.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.Moduli.branchForm`: the branch map.

## Main results

* `GromovWitten.FixedMaps.StableMap.Moduli.smul_branchForm`: it is equivariant.
* `GromovWitten.FixedMaps.StableMap.Moduli.continuous_branchForm`: it is continuous.
-/

open Filter Function OnePoint Topology

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g d r : ℕ}

/-- The points with marked fibres are no branch points. -/
theorem IsFibreCurve.notMem_branchPoints {q : Fin 3 → OnePoint ℂ} (hq : Injective q)
    {f : StableMap g 0 d} {C : StableNodalCurve g (0 + 3 * d)} (h : IsFibreCurve f q C)
    (i : Fin 3) : q i ∉ f.toModuli.branchPoints := by
  obtain ⟨e, he, -, h⟩ := h.exists_isFibreMap
  exact fun hi => h.apply_notMem_branchPoints hq i
    ((congrArg (q i ∈ ·) (branchPoints_comp_right (C := unmarked C) he f.toFun)).mpr hi)

/-- There are points with marked fibres. -/
theorem exists_injective_isFibreCurve (hd : 0 < d) (f : StableMap g 0 d) :
    ∃ (q : Fin 3 → OnePoint ℂ) (C : StableNodalCurve g (0 + 3 * d)),
      Injective q ∧ IsFibreCurve f q C := by
  have hinf : {q | f.IsRegularValue q}.Infinite := fun h => Set.infinite_univ
    ((h.union f.finite_not_isRegularValue).subset fun q _ => em _)
  set E := hinf.natEmbedding
  have hq : Injective fun i : Fin 3 => (E i : OnePoint ℂ) :=
    Subtype.val_injective.comp (E.injective.comp Fin.val_injective)
  obtain ⟨C, hC⟩ := f.exists_isFibreCurve hd hq fun i => (E i).2
  exact ⟨_, C, hq, hC⟩

namespace Moduli

/-- The number of branch points. -/
theorem card_branchPoints (hd : 0 < d) (x : Moduli g 0 d) :
    Multiset.card x.branchPoints + 2 = 2 * g + 2 * d :=
  Quotient.inductionOn x fun f => f.card_branchPoints hd

/-- **The branch map**: the polynomial whose zeros are the branch points. -/
def branchForm (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) (x : Moduli g 0 d) : FormSpace r :=
  .ofPoints ⟨x.branchPoints, by
    have := x.card_branchPoints hd
    omega⟩

/-- The branch map is equivariant. -/
theorem smul_branchForm (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) (t : Unit → ℂˣ)
    (x : Moduli g 0 d) : branchForm hd hr (t • x) = t • branchForm hd hr x :=
  (congrArg FormSpace.ofPoints (Subtype.ext (branchPoints_gl_smul (dilation (t ())) x))).trans
    (FormSpace.smul_ofPoints t _).symm

/-- **The branch map is continuous.** -/
theorem continuous_branchForm (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) :
    Continuous (branchForm hd hr) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨f₀, rfl⟩ := Quotient.exists_rep x
  obtain ⟨q, C₀, hq, h₀⟩ := exists_injective_isFibreCurve hd f₀
  obtain ⟨A, hA, h1, h2⟩ := exists_gl_smul_eq hq
  have hfin : ∀ {f : StableMap g 0 d} {C}, IsFibreCurve f q C →
      f.toModuli.branchPoints.map (A • ·) =
        (f.toModuli.branchPoints.map fun b => coordinate (A • b)).map (↑) := fun {f C} h => by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun b hb => (coe_coordinate fun h' => ?_).symm
    exact h.notMem_branchPoints hq 0 (smul_left_cancel A (h'.trans hA.symm) ▸ hb)
  have key := FormSpace.tendsto_ofPoints (r := r) A
    (B := fun p : {p : StableMap g 0 d × StableNodalCurve g (0 + 3 * d) //
      IsFibreCurve p.1 q p.2} => ⟨p.1.1.toModuli.branchPoints, by
        have := p.1.1.toModuli.card_branchPoints hd
        omega⟩)
    (B₀ := ⟨f₀.toModuli.branchPoints, by
      have := f₀.toModuli.card_branchPoints hd
      omega⟩) (fun p => hfin p.2) (hfin h₀)
      (tendsto_powerSum_branchPoints hd (funext fun i => by fin_cases i; exacts [hA, h1, h2])
        (Eventually.of_forall fun p => p.2) h₀ tendsto_comap)
  intro V hV
  obtain ⟨O, hO, hOV⟩ := mem_comap.1 (key hV)
  obtain ⟨O', hO', hopen, hC₀⟩ := mem_nhds_iff.1 hO
  have hS : IsOpen {x : Moduli g 0 d | ∃ f C, f.toModuli = x ∧ IsFibreCurve f q C ∧
      StableNodalCurve.Moduli.mk C ∈ O'} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, O', hq, hopen, rfl⟩
  refine mem_map.2 (mem_of_superset (hS.mem_nhds ⟨f₀, C₀, rfl, h₀, hC₀⟩) ?_)
  rintro _ ⟨f, C, rfl, hC, hCO⟩
  exact hOV (a := ⟨(f, C), hC⟩) (hO' hCO)

end Moduli

end GromovWitten.FixedMaps.StableMap
