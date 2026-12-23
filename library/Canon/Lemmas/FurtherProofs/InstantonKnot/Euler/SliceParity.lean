/-
The canonical grading of a slice as a spectral flow.
-/
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Parity

/-!
# The canonical grading of a slice

## Main result

* `FurtherProofs.InstantonKnot.FloerSlice.eventually_intCast_eq_add_one`: the canonical degree is
  the spectral flow from a connection for which a section of imaginary units is parallel.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold GaugeAnalysis InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The canonical degree** of a generator is, up to one and modulo two, the spectral flow to the
perturbed Hessian from a connection for which a section of imaginary units is parallel. -/
theorem FloerSlice.eventually_intCast_eq_add_one (N : FloerSlice)
    {ε : N.data.CriticalClass → ZMod 2} (hε : IsCanonicalParity N.orientation ε)
    (b : {b // N.datum.term.IsCritical b})
    {a : N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : N.Space → ℍ[ℝ]}
    (ha : N.datum.bundle.IsConnection a) (hs : N.datum.bundle.IsParallelUnit a s) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ m : ℤ, IsSliceFlow pairSymbol
      (N.datum.bundle.hessian ha.1 - γ • LinearMap.id) (N.datum.term.hessian b.2.1) m →
        (m : ZMod 2) = ε (N.classEquiv ⟦b⟧) + 1 := by
  let _ := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have := N.data.connectedSpace
  have ho := N.data.isOriented
  have hA (i : N.data.atlas.Index) := (N.data.isPositive i).1
  have hB := N.reference.isConnection
  have hS := N.exists_term.choose_spec.2
  set c := Official.ofCritical N.data.toWebData hA N.reference hS b
  have hθ := isConnection_add hB (Official.isOneForm_ofForm N.data.metric ho hA hB ha.1)
  have e : Official.toForm N.data.metric ho hA (N.reference.form +
      Official.ofForm N.data.metric ho hA N.reference.bundle a - N.reference.form) = a := by
    rw [add_sub_cancel_left, Official.toForm_ofForm N.data.metric ho hA _ ha.2]
  have hr := (Official.isReducible_iff (g := N.data.metric) ho hA hB hθ).2 ⟨s, by rwa [e]⟩
  obtain ⟨b₀, hb₀⟩ := Official.exists_isFraming_endOperator ho hA N.orientation.field
    (π := ([] : InstantonWeb.Perturbation N.data.atlas univ N.marked.curve)) (L := N.reference.spin)
    hθ
  obtain ⟨b', hb'⟩ := Official.exists_isFraming_endOperator ho hA N.orientation.field
    (π := N.data.perturbation) (L := c.1.spin) c.1.isConnection
  have hx : ε (N.classEquiv ⟦b⟧) = _ := eq_intCast_of_isCanonicalParity hε c hb' hr hb₀
  filter_upwards [Official.eventually_even_of_isSliceFlow ho hA N.orientation.field hB
    N.data.perturbation hS hθ c.1.isConnection (Supplements.isGoodOver N.data.isGood c.1 c.2).1
    ((Official.isFraming_endOperator_iff ho hA _ c.1.isConnection).1 hb').2
    ((Official.isFraming_endOperator_iff ho hA _ hθ).1 hb₀).2] with γ h m hm
  have hf {A A' : N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : A = A')
      (hA : N.bundle.IsConnection A) (hA' : N.bundle.IsConnection A') :
      N.datum.bundle.hessian hA.1 = N.datum.bundle.hessian hA'.1 ∧
        N.datum.term.hessian hA = N.datum.term.hessian hA' := by
    subst h
    exact ⟨rfl, rfl⟩
  rw [(hf e.symm ha (Official.isConnection_toForm _ _ _ hB (isOneForm_sub hθ hB))).1,
    (hf (Official.toForm_add_ofForm_sub N.data.toWebData hA N.reference b.2.1.2).symm b.2.1
      (Official.isConnection_toForm _ _ _ hB (isOneForm_sub c.1.isConnection hB))).2] at hm
  obtain ⟨r, hr⟩ := h m hm
  have h2 : ((m - (1 + (b'.n - b'.m) + (b₀.n - b₀.m) + 1) : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨r - (b₀.n - b₀.m) - 1, by push_cast; linarith⟩
  rw [hx]
  push_cast at h2 ⊢
  linear_combination h2

end FurtherProofs.InstantonKnot
