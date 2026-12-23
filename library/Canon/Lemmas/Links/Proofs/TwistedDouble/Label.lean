/-
Two parametrizations of the simple modules over the twisted quantum doubles of a group of order p q.
-/
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.Links.TwistedDouble.SimpleLabelEquiv
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.MignardSchauenburg.OrderFiftyFive
import Canon.Lemmas.TwistedQuantumDouble.CenterEquivalence

/-!
# Two parametrizations of simple modules over a twisted quantum double

Let `G` be a semidirect product of cyclic groups of prime orders `q` and `p`, and let `ω` be a
3-cocycle inflated from the quotient of order `p`. The simple objects of the centre of `Vec_G^ω` are
labelled by the residues modulo `p ^ 2` and the orbits of nonzero pairs of residues modulo `q`. The
simple modules over the twisted quantum double `D^ω G` are labelled by the couples `(g, χ)` of a
representative `g` of a conjugacy class and an irreducible projective representation `χ` of its
centralizer. An object of the centre is a module over `D^ω G`, and this makes the two sets of labels
correspond one to one.

* `Published.Links.TwistedDoubleLabel.moduleClass`: the simple module of a residue or an orbit.
* `Published.Links.TwistedDoubleLabel.existsUnique_equiv`: the bijection of the two sets of labels.
* `Published.Links.TwistedDoubleLabel.fst_eq`: the conjugacy class of `g` consists of the degrees of
  the object of the centre.
-/

open CategoryTheory groupCohomology Opposite Published.TwistedDouble RepresentationTheory TensorCat
  TensorCat.MignardSchauenburg TensorCat.VecG TwistedQuantumDouble

namespace Published.Links.TwistedDoubleLabel

universe w v u

/-- In a locally finite category an object is simple exactly when it is simple in the opposite
category. -/
theorem simple_op_iff (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [IsLocallyFinite k M] (X : M) : Simple (op X) ↔ Simple X := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  exact ⟨fun _ => simple_unop_of_simple (op X), fun _ => simple_op_of_simple X⟩

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

section Center

variable {ω : mulCocycles₃ G ℂˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The module of an object of the centre is simple exactly when the object is. -/
theorem simple_centerRepObj_iff (X : DrinfeldCenter (VecG ℂ ω)) :
    Simple (centerRepObj hω X) ↔ Simple X :=
  have : IsFusion ℂ (DrinfeldCenter (VecG ℂ ω)) := (isModularTensorCategory_centerTwist ω).1.1
  (BraidRep.simple_map_iff (centerRep hω) (op X)).trans (simple_op_iff ℂ X)

/-- Objects of the centre with isomorphic modules are isomorphic. -/
theorem nonempty_iso_of_centerRepObj {X Y : DrinfeldCenter (VecG ℂ ω)}
    (h : Nonempty (centerRepObj hω X ≅ centerRepObj hω Y)) : Nonempty (X ≅ Y) :=
  h.map fun f => ((centerRep hω).preimageIso (X := op X) (Y := op Y) f).unop.symm

variable {hω}

/-- If the module of an object of the centre is induced from the centralizer of `g`, then the
degrees of the object are conjugate to `g`. -/
theorem isConj_centerDeg {X : DrinfeldCenter (VecG ℂ ω)} {g : G}
    {V : TwistedFDRep.Obj.{0, 0, 0} ℂ (Subgroup.centralizer {g})
      (stabilizerCocycle (tripleFun ω) g)}
    (f : inducedModule g V hω ≅ centerRepObj hω X) (i : centerι X) : IsConj g (centerDeg X i) := by
  refine isConj_of_component_ne_bot (V := V) (hω := hω) ((Submodule.ne_bot_iff _).2
    ⟨f.inv.1 (Pi.single i 1), mem_component.2 (RepObj.proj_map f.inv (proj_single X i)),
      fun h => ?_⟩)
  have h1 : f.hom.1 (f.inv.1 (Pi.single i 1)) = Pi.single i 1 :=
    LinearMap.congr_fun (congrArg Subtype.val f.inv_hom_id) _
  rw [h, map_zero] at h1
  exact one_ne_zero ((congrFun h1 i).trans (Pi.single_eq_same i 1)).symm

end Center

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (F : Frame G p q) (hp2 : p ≠ 2) {s : ℕ}
  (hs : (s : ZMod p) ≠ 0)

/-- The isomorphism class of the simple module over the twisted quantum double which belongs to a
label `a`: the module of the object of the centre with this label. -/
noncomputable def moduleClass (a : F.Label) :
    TensorCat.SimpleClass (RepObj (tripleFun (inflCocycle F.proj (s ^ 2)))
      (isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2))) :=
  have := (simple_centerRepObj_iff (isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2)) _).2
    (F.simple_labelObj hp2 hs a)
  TensorCat.SimpleClass.mk (centerRepObj _ (F.labelObj hp2 hs a))

/-- Every simple module belongs to exactly one label, up to isomorphism. -/
theorem moduleClass_bijective : Function.Bijective (moduleClass F hp2 hs) := by
  have hω := isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2)
  constructor
  · intro a b h
    exact F.eq_of_labelObj_iso hp2 hs a b (nonempty_iso_of_centerRepObj hω (Quotient.exact h))
  · intro c
    obtain ⟨V, hV, rfl⟩ := c.exists_rep
    let X := ((centerRep hω).objPreimage V).unop
    let f : centerRepObj hω X ≅ V := (centerRep hω).objObjPreimageIso V
    have hX : Simple X := (simple_centerRepObj_iff hω X).1 (Simple.of_iso f)
    obtain ⟨a, ha⟩ := (F.labelEquiv hp2 hs).surjective (TensorCat.SimpleClass.mk X)
    obtain ⟨g⟩ : Nonempty (F.labelObj hp2 hs a ≅ X) := Quotient.exact ha
    exact ⟨a, Quotient.sound ⟨((centerRep hω).mapIso g.op).symm ≪≫ f⟩⟩

/-- `TensorCat.MignardSchauenburg.Frame.Label` and `Published.TwistedDouble.SimpleLabel` are labels
for the same simple modules. Whatever representatives `r` of the conjugacy classes are chosen, there
is exactly one bijection between the two sets such that corresponding labels have the same simple
module. -/
theorem existsUnique_equiv (r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c}) :
    ∃! e : F.Label ≃ SimpleLabel (tripleFun (inflCocycle F.proj (s ^ 2))) r,
      ∀ a, (e a).simpleClass (isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2)) =
        moduleClass F hp2 hs a := by
  let E := simpleLabelEquiv (ω := tripleFun (inflCocycle F.proj (s ^ 2))) r
    (isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2))
  refine ⟨(Equiv.ofBijective _ (moduleClass_bijective F hp2 hs)).trans E.symm,
    fun a => E.apply_symm_apply _, fun e he => Equiv.ext fun a => E.injective ?_⟩
  exact (he a).trans (E.apply_symm_apply _).symm

/-- The conjugacy class of the couple `(g, χ)` that corresponds to a label `a` is the class of the
degrees of the object of the centre with the label `a`. -/
theorem fst_eq {r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c}} {a : F.Label}
    {l : SimpleLabel (tripleFun (inflCocycle F.proj (s ^ 2))) r}
    (h : l.simpleClass (isNormalizedMulCocycle₃_inflCocycle F.proj (s ^ 2)) =
      moduleClass F hp2 hs a) (i : centerι (F.labelObj hp2 hs a)) :
    l.1 = ConjClasses.mk (centerDeg (F.labelObj hp2 hs a) i) := by
  obtain ⟨c, χ⟩ := l
  obtain ⟨V, hV, rfl⟩ := χ.exists_rep
  obtain ⟨f⟩ : Nonempty (inducedModule (r.1 c) V _ ≅ centerRepObj _ (F.labelObj hp2 hs a)) :=
    Quotient.exact h
  rw [← ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_centerDeg f i), r.2]

end Published.Links.TwistedDoubleLabel
