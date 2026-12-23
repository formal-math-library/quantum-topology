/-
Two parametrizations of the simple objects of the twisted doubles of a group of order p q.
-/
import Canon.Lemmas.Links.Proofs.TwistedDouble.Label

/-!
# Two parametrizations of the simple objects of a twisted double

Let `G` be a semidirect product of cyclic groups of prime orders `q` and `p`, and let `ω` be a
3-cocycle inflated from the quotient of order `p`. One parametrization gives a simple object of the
centre of `Vec_G^ω` for every residue modulo `p ^ 2` and every orbit of nonzero pairs of residues
modulo `q`. The other gives a simple module over the twisted quantum double `D^ω G` for every couple
`(g, χ)` of a representative `g` of a conjugacy class and an irreducible projective representation
`χ` of its centralizer. The two agree when an object of the centre is regarded as a module over
`D^ω G`: its couple consists of the representative `g` of the class of its degrees and of the
projective representation on its vectors of degree `g`.

* `Published.Links.TwistedDoubleLabelEquiv.centerClass`: the simple objects of the centre are the
  simple modules over `D^ω G`, up to isomorphism.
* `Published.Links.TwistedDoubleLabelEquiv.couple`: the couple `(g, χ)` of a residue or an orbit.
* `Published.Links.TwistedDoubleLabelEquiv.simpleClass_couple`: the two parametrizations agree.
* `Published.Links.TwistedDoubleLabelEquiv.couple_bijective`: every couple occurs exactly once.
-/

open CategoryTheory groupCohomology Published.Links.TwistedDoubleLabel Published.TwistedDouble
  TensorCat TensorCat.MignardSchauenburg TensorCat.VecG TwistedQuantumDouble

noncomputable section

namespace Published.Links.TwistedDoubleLabelEquiv

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

section Center

variable {ω : mulCocycles₃ G ℂˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The bijection from the isomorphism classes of simple objects of the centre to the isomorphism
classes of simple modules over the twisted quantum double. An object goes to its module. -/
def centerClass : TensorCat.SimpleClass (DrinfeldCenter (VecG ℂ ω)) ≃
    TensorCat.SimpleClass (RepObj (tripleFun ω) hω) :=
  .ofBijective
    (Quotient.map (fun X => ⟨centerRepObj hω X.1, (simple_centerRepObj_iff hω X.1).2 X.2⟩)
      fun _ _ ⟨f⟩ => ⟨(centerRep hω).mapIso f.symm.op⟩) <| by
    refine ⟨fun a b h => ?_, fun b => ?_⟩
    · obtain ⟨X, hX, rfl⟩ := a.exists_rep
      obtain ⟨Y, hY, rfl⟩ := b.exists_rep
      exact Quotient.sound (nonempty_iso_of_centerRepObj hω (Quotient.exact h))
    · obtain ⟨V, hV, rfl⟩ := b.exists_rep
      let f : centerRepObj hω ((centerRep hω).objPreimage V).unop ≅ V :=
        (centerRep hω).objObjPreimageIso V
      exact ⟨@TensorCat.SimpleClass.mk _ _ _ _
        ((simple_centerRepObj_iff hω _).1 (Simple.of_iso f)), Quotient.sound ⟨f⟩⟩

variable {hω} {r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c}}

/-- If the class `c` contains a degree of a simple object of the centre, then the centralizer of
the representative `g` of `c` acts on the vectors of degree `g` by a simple projective
representation. -/
theorem simple_stabilizerRep_centerRepObj (X : DrinfeldCenter (VecG ℂ ω)) [Simple X]
    (i : centerι X) {c : ConjClasses G} (h : ConjClasses.mk (centerDeg X i) = c) :
    Simple (stabilizerRep (centerRepObj hω X) (r.1 c)) := by
  have := (simple_centerRepObj_iff hω X).2 inferInstance
  obtain ⟨x, hx⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (h.trans (r.2 c).symm))
  refine simple_stabilizerRep _ (hx ▸ component_conj_ne_bot x ((Submodule.ne_bot_iff _).2
    ⟨Pi.single i 1, mem_component.2 (proj_single X i), fun h0 => ?_⟩))
  exact one_ne_zero (α := ℂ) ((Pi.single_eq_same i 1).symm.trans (congrFun h0 i))

/-- The module of a simple object of the centre is induced from the projective representation on the
vectors whose degree is the representative of a class, if there are such vectors. -/
theorem simpleClass_stabilizerRep (X : DrinfeldCenter (VecG ℂ ω)) [Simple X] (c : ConjClasses G)
    [h : Simple (stabilizerRep (centerRepObj hω X) (r.1 c))] :
    SimpleLabel.simpleClass (r := r) hω
        ⟨c, TensorCat.SimpleClass.mk (stabilizerRep (centerRepObj hω X) (r.1 c))⟩ =
      centerClass hω (TensorCat.SimpleClass.mk X) := by
  have := (simple_centerRepObj_iff hω X).2 inferInstance
  obtain ⟨f⟩ := nonempty_iso_inducedModule _
    (Submodule.nontrivial_iff_ne_bot.1 (simple_projective_iff.1 h).1)
  exact Quotient.sound ⟨f.symm⟩

end Center

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (F : Frame G p q) (hp2 : p ≠ 2) {s : ℕ}
  (hs : (s : ZMod p) ≠ 0) (r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c})

/-- An element of the conjugacy class of a label. In the coordinates `(z, t)` of `G`, with `z`
modulo `q` and `t` modulo `p`, it is `(0, k)` for a residue in the sector `k`, and `(x, 0)` for the
orbit of a pair `(x, y)`. -/
def degree : F.Label → G
  | .inl K => F.elem 0 (Frame.sectorOf hp2 hs K).1
  | .inr o => F.elem o.rep.1.1 0

omit [Fintype G] [DecidableEq G] in
/-- The element `degree` is the degree of a basis vector of the object of the centre. -/
theorem exists_centerDeg_eq : ∀ a : F.Label,
    ∃ i, centerDeg (F.labelObj hp2 hs a) i = degree F hp2 hs a
  | .inl _ => ⟨(⟨0, fun _ => rfl⟩ : F.PIdx _), rfl⟩
  | .inr o => ⟨(0 : ZMod p), congrArg (F.elem · 0) (by rw [F.act_zero, one_mul])⟩

/-- The couple `(g, χ)` of a label `a`: the element `g` represents the conjugacy class of `degree`,
and `χ` is the projective representation of the centralizer of `g` on the vectors of degree `g` of
the object of the centre. -/
def couple (a : F.Label) : SimpleLabel (tripleFun (inflCocycle F.proj (s ^ 2))) r :=
  have := F.simple_labelObj hp2 hs a
  have := simple_stabilizerRep_centerRepObj (r := r)
    (hω := isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2)) (F.labelObj hp2 hs a) _
    (congrArg _ (exists_centerDeg_eq F hp2 hs a).choose_spec)
  ⟨ConjClasses.mk (degree F hp2 hs a),
    TensorCat.SimpleClass.mk (stabilizerRep (centerRepObj _ (F.labelObj hp2 hs a)) _)⟩

/-- `TensorCat.MignardSchauenburg.Frame.labelEquiv` and
`Published.TwistedDouble.SimpleLabel.simpleClass` are the same parametrization of simple objects:
the object of a residue or an orbit is the simple module of its couple `(g, χ)`. -/
theorem simpleClass_couple (a : F.Label) :
    (couple F hp2 hs r a).simpleClass (isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2)) =
      centerClass _ (F.labelEquiv hp2 hs a) :=
  have := F.simple_labelObj hp2 hs a
  simpleClass_stabilizerRep (h := _) (F.labelObj hp2 hs a) _

/-- Every couple `(g, χ)` is the couple of exactly one residue or orbit. -/
theorem couple_bijective : Function.Bijective (couple F hp2 hs r) := by
  have hω := isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2)
  refine ((SimpleLabel.simpleClass_bijective hω).of_comp_iff' _).1 ?_
  rw [show SimpleLabel.simpleClass hω ∘ couple F hp2 hs r = _ from
    funext (simpleClass_couple F hp2 hs r)]
  exact (centerClass hω).bijective.comp (F.labelEquiv hp2 hs).bijective

end Published.Links.TwistedDoubleLabelEquiv
