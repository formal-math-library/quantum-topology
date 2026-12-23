/-
The monodromy of the roots of the difference of two maps to three-space without zeros.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.CapClass

/-!
# Monodromy of roots of a difference of two maps

Let `G`, `G'` be maps to `ℝ × ℂ` whose classes differ by a class killed by `p`.  A primitive of
`p` times the difference of the two cocycles is a cocycle modulo `p`.  Its values on loops are
the monodromy of the `p`-th roots of a trivialisation of the `p`-th power of the line of spinors
over `G` times the dual of that over `G'`.  It is additive in the pair, natural under continuous
maps and unchanged when a map is replaced by one with a cohomologous cocycle, and where every
integral cocycle vanishes on loops it is unique.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 1.1.

## Main definitions

* `FarFloer.Cosmetic.IsRootMonodromy`: the monodromy along a loop.

## Main results

* `FarFloer.Cosmetic.IsRootMonodromy.add`, `FarFloer.Cosmetic.IsRootMonodromy.pullback`,
  `FarFloer.Cosmetic.IsRootMonodromy.eq`: the rules.
-/

open Set AlgebraicTopology SingularSimplex FurtherProofs.RationalSurgery.SpinorCocycle

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {X : Type} [TopologicalSpace X]

/-- Going once round the loop multiplies the `p`-th roots of the difference of the two maps by
`exp (2 π i k / p)`. -/
def IsRootMonodromy (p : ℕ) (G G' : C(X, ℝ × ℂ)) {x : X} (γ : Path x x) (k : ZMod p) : Prop :=
  ∃ η : singularCochain X ℤ 1,
    singularCoboundary ℤ X ℤ 1 η = (p : ℤ) • (cochain G - cochain G') ∧
      (η (ofPath γ) : ZMod p) = k

variable {p : ℕ} {G G' G'' : C(X, ℝ × ℂ)} {x : X} {γ : Path x x} {k k' : ZMod p}

/-- A map against itself has no monodromy. -/
theorem IsRootMonodromy.self (p : ℕ) (G : C(X, ℝ × ℂ)) (γ : Path x x) :
    IsRootMonodromy p G G γ 0 :=
  ⟨0, by rw [map_zero, sub_self, smul_zero], by simp⟩

/-- The monodromy of the pair taken the other way. -/
theorem IsRootMonodromy.symm (h : IsRootMonodromy p G G' γ k) :
    IsRootMonodromy p G' G γ (-k) := by
  obtain ⟨η, hη, hk⟩ := h
  exact ⟨-η, by rw [map_neg, hη, ← smul_neg, neg_sub], by rw [← hk]; simp⟩

/-- The monodromy is additive in the pair. -/
theorem IsRootMonodromy.add (h : IsRootMonodromy p G G' γ k)
    (h' : IsRootMonodromy p G' G'' γ k') : IsRootMonodromy p G G'' γ (k + k') := by
  obtain ⟨η, hη, hk⟩ := h
  obtain ⟨η', hη', hk'⟩ := h'
  refine ⟨η + η', ?_, by rw [← hk, ← hk']; simp⟩
  rw [map_add, hη, hη', ← smul_add, sub_add_sub_cancel]

/-- A map may be replaced by one with a cohomologous cocycle. -/
theorem IsRootMonodromy.congr_left (h : IsRootMonodromy p G G' γ k)
    (hc : cochain G'' - cochain G ∈ singularCoboundariesB ℤ X ℤ 2) :
    IsRootMonodromy p G'' G' γ k := by
  obtain ⟨η, hη, hk⟩ := h
  obtain ⟨θ, hθ⟩ := mem_singularCoboundaries_succ_iff.1 hc
  refine ⟨η + (p : ℤ) • θ, ?_, ?_⟩
  · rw [map_add, map_zsmul, hη, hθ, ← smul_add]
    congr 1
    abel
  · rw [← hk]
    simp

/-- The second map may be replaced in the same way. -/
theorem IsRootMonodromy.congr_right (h : IsRootMonodromy p G G' γ k)
    (hc : cochain G'' - cochain G' ∈ singularCoboundariesB ℤ X ℤ 2) :
    IsRootMonodromy p G G'' γ k := by
  simpa using (h.symm.congr_left hc).symm

/-- **Naturality**: the monodromy along the image of a loop is that of the pulled back maps. -/
theorem IsRootMonodromy.pullback {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) {y : Y}
    {γ : Path y y} (h : IsRootMonodromy p G G' (γ.map f.continuous) k) :
    IsRootMonodromy p (G.comp f) (G'.comp f) γ k := by
  obtain ⟨η, hη, hk⟩ := h
  refine ⟨singularCochainMap ℤ ℤ 1 f η, ?_, ?_⟩
  · rw [← singularCochainMap_singularCoboundary, hη, map_zsmul, map_sub,
      singularCochainMap_cochain, singularCochainMap_cochain]
  · rw [← hk, singularCochainMap_apply]
    refine congrArg (fun σ => (η σ : ZMod p)) (SingularSimplex.ext_toMap fun t => ?_)
    show f (toMap (ofPath γ) t) = toMap (ofPath (γ.map f.continuous)) t
    rw [toMap_ofPath, toMap_ofPath]
    rfl

/-- **Uniqueness** where the integral cocycles vanish on the loop. -/
theorem IsRootMonodromy.eq
    (hX : ∀ c : singularCochain X ℤ 1, singularCoboundary ℤ X ℤ 1 c = 0 → c (ofPath γ) = 0)
    (h : IsRootMonodromy p G G' γ k) (h' : IsRootMonodromy p G G' γ k') : k = k' := by
  obtain ⟨η, hη, rfl⟩ := h
  obtain ⟨η', hη', rfl⟩ := h'
  have := hX (η - η') (by rw [map_sub, hη, hη', sub_self])
  rw [Pi.sub_apply, sub_eq_zero] at this
  rw [this]

/-- **The monodromies of the loops form a homomorphism.**  One primitive gives at every point a
character of the fundamental group. -/
theorem exists_addMonoidHom_of_coboundary {η : singularCochain X ℤ 1}
    (hη : singularCoboundary ℤ X ℤ 1 η = (p : ℤ) • (cochain G - cochain G')) (x : X) :
    ∃ θ : Additive (FundamentalGroup X x) →+ ZMod p, ∀ γ : Path x x,
      θ (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        (η (ofPath γ) : ZMod p) := by
  let c : singularCochain X (ZMod p) 1 := fun σ => (η σ : ZMod p)
  have hc : singularCoboundary ℤ X (ZMod p) 1 c = 0 := funext fun σ => by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) (congrFun hη σ)
    simp only [singularCoboundary_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    push_cast at h
    simpa [c] using h
  let φ : SingularCochain.oneCocycles X (ZMod p) :=
    ⟨c, (singularCocycles_one_eq ℤ X (ZMod p)).le (mem_singularCocycles_iff.2 hc)⟩
  exact ⟨SingularCochain.loopHom x φ, fun γ => SingularCochain.loopHom_apply x φ γ⟩

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
