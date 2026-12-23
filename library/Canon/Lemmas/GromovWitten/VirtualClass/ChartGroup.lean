/-
The symmetries of a graph act on its chart.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChartFibres
import Canon.Lemmas.GromovWitten.VirtualClass.GraphSymmetry
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelLaws
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The group of the symmetries of a graph

An automorphism of a numbered graph of fixed maps and a root of unity for every edge are a symmetry
of the graph.  The symmetries are a finite group, which acts on the chart of the graph.  Its orbits
are the points with isomorphic stable maps.

## Main definitions

* `GromovWitten.FixedMaps.symmetryGroup`: the group.

## Main results

* `GromovWitten.FixedMaps.card_symmetryGroup`: its order.
* `GromovWitten.FixedMaps.IsChartMap.equiv_iff_exists_smul_eq`: its orbits in the chart.
-/

open Function Set StableMappingClass.Moduli GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e)

/-- The renumberings permute the numbers at the edges. -/
abbrev edgeAction (a b e : ℕ) : Renumbering a b e →* MulAut (Fin e → ℂˣ) :=
  (mulAutArrow (G := Equiv.Perm (Fin e))).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))

/-- The **symmetries of a numbered graph**: its automorphisms, together with a root of unity for
every edge, whose order divides the degree of the cover. -/
def symmetryGroup : Subgroup ((Fin e → ℂˣ) ⋊[edgeAction a b e] Renumbering a b e) where
  carrier := {s | IsRenumbering s.right Γ ![] Γ ![] ∧ ∀ k, s.left k ^ (Γ.degree k : ℕ) = 1}
  mul_mem' {s t} hs ht := ⟨hs.1.mul ht.1, fun k => by
    have h := ht.2 (s.right.2.2⁻¹ k)
    rw [← hs.1.degree, show s.right.2.2 (s.right.2.2⁻¹ k) = k from
      s.right.2.2.apply_symm_apply k] at h
    exact (mul_pow _ _ _).trans ((congrArg₂ (· * ·) (hs.2 k) h).trans (one_mul 1))⟩
  one_mem' := ⟨.one, fun _ => one_pow _⟩
  inv_mem' {s} hs := ⟨hs.1.symm, fun k => by
    have h := hs.2 (s.right.2.2 k)
    rw [hs.1.degree] at h
    exact (inv_pow _ _).trans (inv_eq_one.2 h)⟩

/-- **The number of symmetries**: a graph has as many as it has automorphisms, times the degrees of
its covers. -/
theorem card_symmetryGroup : Nat.card (symmetryGroup Γ) =
    Nat.card {ρ // IsRenumbering ρ Γ ![] Γ ![]} * ∏ k, (Γ.degree k : ℕ) := by
  have h : symmetryGroup Γ ≃ {ρ // IsRenumbering ρ Γ ![] Γ ![]} ×
      ∀ k, rootsOfUnity (Γ.degree k) ℂ :=
    { toFun s := (⟨s.1.right, s.2.1⟩, fun k => ⟨s.1.left k, s.2.2 k⟩)
      invFun p := ⟨⟨fun k => p.2 k, p.1⟩, p.1.2, fun k => (p.2 k).2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr h, Nat.card_prod, Nat.card_pi]
  refine congrArg _ (Finset.prod_congr rfl fun k _ => ?_)
  have : NeZero (Γ.degree k : ℕ) := ⟨(Γ.degree_pos k).ne'⟩
  exact Complex.card_rootsOfUnity _

variable {Γ} {hd : 0 < d}

/-- The numbers by which a symmetry multiplies the root vectors at the edges. -/
theorem symmetryGroup_pow (s : symmetryGroup Γ) (k : Fin e) :
    ((s.1.left (s.1.right.2.2 k) : ℂˣ) : ℂ) ^ (Γ.degree k : ℕ) = 1 := by
  have h := s.2.2 (s.1.right.2.2 k)
  rw [s.2.1.degree] at h
  exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val h)

/-- A symmetry as a continuous map of the chart. -/
theorem exists_symmetry (s : symmetryGroup Γ) : ∃ H : C(GraphChart Γ hd, GraphChart Γ hd),
    ∀ y, GraphChart.IsCarried s.2.1 y (H y) fun k => (s.1.left (s.1.right.2.2 k) : ℂˣ) :=
  exists_isCarried s.2.1 (fun _ => isComplete_graphModel hd) (fun _ => isComplete_graphModel hd)
    (symmetryGroup_pow s)

instance : SMul (symmetryGroup Γ) (GraphChart Γ hd) where
  smul s := (exists_symmetry s).choose

theorem isCarried_smul (s : symmetryGroup Γ) (y : GraphChart Γ hd) :
    GraphChart.IsCarried s.2.1 y (s • y) fun k => (s.1.left (s.1.right.2.2 k) : ℂˣ) :=
  (exists_symmetry s).choose_spec y

theorem smul_eq_iff {s : symmetryGroup Γ} {y y' : GraphChart Γ hd} : s • y = y' ↔
    GraphChart.IsCarried s.2.1 y y' fun k => (s.1.left (s.1.right.2.2 k) : ℂˣ) :=
  ⟨fun h => h ▸ isCarried_smul s y, (isCarried_smul s y).unique _
    (fun _ => isComplete_graphModel hd) fun _ => isComplete_graphModel hd⟩

/-- **The symmetries of a graph act on its chart.** -/
instance : MulAction (symmetryGroup Γ) (GraphChart Γ hd) where
  one_smul y := smul_eq_iff.2 (GraphChart.IsCarried.one y)
  mul_smul s t y := smul_eq_iff.2 (by
    refine (congrArg (GraphChart.IsCarried _ y _) (funext fun k => ?_)).mp
      ((isCarried_smul t y).mul _ s.2.1 (isCarried_smul s (t • y)))
    rw [← Units.val_mul]
    exact congrArg (fun l => ((s.1.left (s.1.right.2.2 (t.1.right.2.2 k)) * t.1.left l : ℂˣ) : ℂ))
      (s.1.right.2.2.symm_apply_apply (t.1.right.2.2 k)).symm)

instance : ContinuousConstSMul (symmetryGroup Γ) (GraphChart Γ hd) :=
  ⟨fun s => (exists_symmetry s).choose.continuous⟩

/-- A renumbering of the graph and a root of unity for every edge are a symmetry. -/
theorem exists_symmetryGroup_eq {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ ![] Γ ![])
    {ζ : Fin e → ℂ} (hζ : ∀ k, ζ k ^ (Γ.degree k : ℕ) = 1) : ∃ s : symmetryGroup Γ,
      s.1.right = ρ ∧ (fun k => ((s.1.left (s.1.right.2.2 k) : ℂˣ) : ℂ)) = ζ := by
  have h0 (k) : ζ k ≠ 0 := fun h0 => by
    have := hζ k
    rw [h0, zero_pow (Γ.degree_pos k).ne'] at this
    exact zero_ne_one this
  refine ⟨⟨⟨fun k => .mk0 _ (h0 (ρ.2.2⁻¹ k)), ρ⟩, hρ, fun k => Units.ext ?_⟩, rfl,
    funext fun k => congrArg ζ (ρ.2.2.symm_apply_apply k)⟩
  have := hζ (ρ.2.2⁻¹ k)
  rwa [← hρ.degree, show ρ.2.2 (ρ.2.2⁻¹ k) = k from ρ.2.2.apply_symm_apply k] at this

/-- **The orbits of the symmetries** are the points with isomorphic stable maps. -/
theorem IsChartMap.equiv_iff_exists_smul_eq {y y' : GraphChart Γ hd} {f f' : StableMap g 0 d}
    (h : IsChartMap y f) (h' : IsChartMap y' f') : f ≈ f' ↔ ∃ s : symmetryGroup Γ, s • y = y' := by
  rw [h.equiv_iff h']
  constructor
  · rintro ⟨ρ, hρ, ζ, hζ, hc⟩
    obtain ⟨s, rfl, rfl⟩ := exists_symmetryGroup_eq hρ hζ
    exact ⟨s, smul_eq_iff.2 hc⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, s.2.1, _, symmetryGroup_pow s, smul_eq_iff.1 hs⟩

end GromovWitten.FixedMaps
