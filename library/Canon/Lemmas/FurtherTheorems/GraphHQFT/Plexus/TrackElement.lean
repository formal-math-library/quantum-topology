/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Conjugation

/-!
# Detours along tracks with trivial images

## Main results

* `FurtherTheory.GraphHQFT.GGraph.elem_of_trivial`: the element of a detour along two such tracks.
-/

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

private theorem trans_trans_symm_cast {p a b q : X} (hp : p = x) (ha : a = x) (hb : b = x)
    (hq : q = x) {γ : Path.Homotopic.Quotient p a} {γ' : Path.Homotopic.Quotient q b}
    (hγ : γ.cast hp.symm ha.symm = .refl x) (hγ' : γ'.cast hq.symm hb.symm = .refl x)
    (δ : Path.Homotopic.Quotient a b) :
    ((γ.trans δ).trans γ'.symm).cast hp.symm hq.symm = δ.cast ha.symm hb.symm := by
  subst hp ha hb
  obtain rfl := hq
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hγ hγ' ⊢
  rw [hγ, hγ', Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
    ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.cast_rfl_rfl]

variable {P : GGraph X x} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- If the images of two tracks are trivial, the element of the detour along the first one, a path
`δ` and the second one back is the class of the image of `δ`. -/
theorem GGraph.elem_of_trivial (g : P.mapClass.Rep) {p q : P.Point} {a b : ↥P.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 a} {γ' : Path.Homotopic.Quotient q.1 b}
    (hγ : ∃ h, (γ.map g.1.1).cast (g.1.2 _ p.2).symm h = .refl x)
    (hγ' : ∃ h, (γ'.map g.1.1).cast (g.1.2 _ q.2).symm h = .refl x) (δ : Path a b) {l : Path x x}
    (hl : ∀ t, l t = g.1.1 (δ t)) :
    elem φ (p := p) (q := q) ((γ.trans (.mk δ)).trans γ'.symm) = φ (.mk l) := by
  obtain ⟨ha, hγ⟩ := hγ
  obtain ⟨hb, hγ'⟩ := hγ'
  have key : ((γ.trans (.mk δ)).trans γ'.symm).map g.1.1 =
      ((γ.map g.1.1).trans ((Path.Homotopic.Quotient.mk δ).map g.1.1)).trans
        (γ'.map g.1.1).symm := by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ'
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_symm]
  rw [elem_eq g.2, key, trans_trans_symm_cast (g.1.2 _ p.2) ha.symm hb.symm (g.1.2 _ q.2) hγ hγ']
  exact congrArg (fun z => φ (.op (FundamentalGroup.fromPath (.mk z))))
    (Path.ext (funext fun t => (hl t).symm))

end FurtherTheory.GraphHQFT

end
