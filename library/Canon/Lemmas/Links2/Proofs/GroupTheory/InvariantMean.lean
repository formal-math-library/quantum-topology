import Canon.Lemmas.Links2.InvariantMean.Real
import Canon.Lemmas.SingularHomology.Bounded.GroupMean

/-!
# Groups with an invariant mean

The proofs on bounded cohomology say that a group has an invariant mean when the bounded real
functions on it have an average with the usual properties.  The official notion is that of an
amenable group, whose mean is a linear functional on the bounded complex functions.
-/

open scoped ENNReal lp ComplexOrder

namespace Published2.Links.GroupTheory

variable {G : Type*} [Group G]

/-- A bounded real function, as a bounded complex function. -/
noncomputable def complexFunction (x : G → ℝ) (hx : SingularSubdivision.IsBoundedFun x) :
    ℓ^∞(G, ℂ) :=
  boundedFunction (fun a => (x a : ℂ)) hx.choose fun a =>
    (Complex.norm_real _).trans_le (hx.choose_spec a)

/-- **The two notions agree.**  A group has an invariant mean on its bounded real functions,
`SingularSubdivision.HasInvariantMean`, exactly when it is amenable. -/
theorem hasInvariantMean_iff : SingularSubdivision.HasInvariantMean G ↔ IsAmenable G := by
  classical
  refine ⟨fun ⟨L, hb, hc, hadd, hinv⟩ => .of_real L hb hc hadd hinv, fun ⟨m, hm⟩ => ?_⟩
  -- a function with values between two bounds has its mean between them
  have hIcc (x : G → ℝ) (hx : SingularSubdivision.IsBoundedFun x) (a b : ℝ)
      (h : ∀ g, a ≤ x g ∧ x g ≤ b) : a ≤ (m (complexFunction x hx)).re ∧
        (m (complexFunction x hx)).re ≤ b := by
    have := hm.mem_Icc (f := complexFunction x hx) (a := a) (b := b) fun g =>
      ⟨Complex.real_le_real.2 (h g).1, Complex.real_le_real.2 (h g).2⟩
    exact ⟨(Complex.le_def.1 this.1).1, (Complex.le_def.1 this.2).1⟩
  obtain ⟨L, hL⟩ : ∃ L : (G → ℝ) → ℝ, ∀ x hx, L x = (m (complexFunction x hx)).re :=
    ⟨fun x => if hx : SingularSubdivision.IsBoundedFun x then (m (complexFunction x hx)).re else 0,
      fun x hx => dif_pos hx⟩
  refine ⟨L, fun x C hC => ?_, fun c => ?_, fun x y hx hy => ?_, fun g x hx => ?_⟩
  · rw [hL x ⟨C, hC⟩]
    exact abs_le.2 (hIcc x _ _ _ fun g => abs_le.1 (hC g))
  · rw [hL _ ⟨|c|, fun _ => le_rfl⟩]
    have := hIcc (fun _ => c) ⟨|c|, fun _ => le_rfl⟩ c c fun _ => ⟨le_rfl, le_rfl⟩
    exact le_antisymm this.2 this.1
  · rw [hL x hx, hL y hy, hL _ (hx.add hy), ← Complex.add_re, ← map_add]
    refine congrArg (fun f => (m f).re) ?_
    ext a
    exact Complex.ofReal_add _ _
  · rw [hL x hx, hL _ (hx.comp _)]
    exact congrArg Complex.re (hm.map_translate g _ _ fun a => rfl)

end Published2.Links.GroupTheory
