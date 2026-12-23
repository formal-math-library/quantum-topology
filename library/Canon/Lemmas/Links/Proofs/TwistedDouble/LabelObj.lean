/-
The simple objects of the twisted doubles of a group of order p q, as induced modules.
-/
import Canon.Lemmas.Links.Proofs.TwistedDouble.FirstFamily
import Canon.Lemmas.Links.Proofs.TwistedDouble.LabelEquiv
import Canon.Lemmas.Links.Proofs.TwistedDouble.SecondFamily

/-!
# The labelled simple objects of a twisted double, as induced modules

Let `G` be a semidirect product of cyclic groups of prime orders `q` and `p`, and let `ω` be the
3-cocycle with exponent `s ^ 2` inflated from the quotient of order `p`. The simple objects of the
centre of `Vec_G^ω` are labelled by the residues modulo `p ^ 2` and the orbits of nonzero pairs of
residues modulo `q`. Regarded as modules over the twisted quantum double `D^ω G` they are induced
from explicit projective representations of centralizers.

* `Published.Links.LabelObj.source`: an element `g` of `G` and a projective representation of its
  centralizer, for every label.
* `Published.Links.LabelObj.nonempty_iso_inducedModule`: the simple object of a label is the module
  induced from them.
* `Published.Links.LabelObj.existsUnique_nonempty_iso`: every simple module over `D^ω G` is induced
  from exactly one of these projective representations.
* `Published.Links.LabelObj.couple_eq`: the couple `(g, χ)` of a label, for a choice of
  representatives of the conjugacy classes that contains `g`.
-/

open CategoryTheory groupCohomology Published.TwistedDouble RepresentationTheory TensorCat
  TensorCat.MignardSchauenburg TensorCat.VecG TwistedQuantumDouble

noncomputable section

namespace Published.Links.LabelObj

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  (F : Frame G p q)

section Pair

variable {u : ℕ} (hω : IsNormalizedMulCocycle₃ fun a b c => (inflCocycle F.proj u).1 a b c)
  (x y : ZMod q)

/-- The element `g` of `G` and the projective representation of the centralizer of `g` that belong
to a pair `(x, y)`. For `x ≠ 0` the element is `(x, 0)`, and the element `(z, 0)` of its centralizer
acts as `exp (2πi y z / q)`. For `x = 0` the element is `1`, and `G` acts by the matrices
`TensorCat.MignardSchauenburg.Frame.jRep` of `y`. -/
def pairSource : Σ g : G, TwistedFDRep.Obj.{0, 0, 0} ℂ (Subgroup.centralizer {g})
    (stabilizerCocycle (onTriples (inflCocycle F.proj u)) g) :=
  if hx : x = 0 then ⟨1, unitRep (F.jSector 0 y) hω⟩ else
    ⟨F.elem x 0, lineRep (SecondFamily.character F x y) (SecondFamily.character_mul F hx y u)⟩

/-- The module over `D^ω G` of the central object of a pair is induced from `pairSource`. -/
theorem nonempty_iso_pairSource : Nonempty (centerModule hω (F.jObj u x y) ≅
    inducedModule (pairSource F hω x y).1 (pairSource F hω x y).2 hω) := by
  by_cases hx : x = 0
  · subst hx
    rw [pairSource, dif_pos rfl]
    exact SecondFamily.nonempty_iso_inducedModule_one F y hω
  · rw [pairSource, dif_neg hx]
    exact SecondFamily.nonempty_iso_inducedModule F hx y hω

end Pair

variable (hp2 : p ≠ 2) {s : ℕ} (hs : (s : ZMod p) ≠ 0)
  (hω : IsNormalizedMulCocycle₃ fun a b c => (inflCocycle F.proj (s ^ 2)).1 a b c)

/-- The element `g` of `G` and the projective representation of the centralizer of `g` from which
the simple module of a label is induced. For a residue modulo `p ^ 2` with the sector `k` and the
exponent `m` the element is `(0, k)`, and an element of its centralizer with second coordinate `t`
acts as `exp (2πi (s ^ 2 k t / p ^ 2 + m t / p))`. For the orbit of a pair see `pairSource`. -/
def source : F.Label → Σ g : G, TwistedFDRep.Obj.{0, 0, 0} ℂ (Subgroup.centralizer {g})
    (stabilizerCocycle (onTriples (inflCocycle F.proj (s ^ 2))) g)
  | .inl K => ⟨F.elem 0 (Frame.sectorOf hp2 hs K).1,
      FirstFamily.character F (s ^ 2) (Frame.sectorOf hp2 hs K).1 (Frame.sectorOf hp2 hs K).2⟩
  | .inr o => pairSource F hω o.rep.1.1 o.rep.1.2

/-- **The simple objects of the labels.** The module over `D^ω G` of the central object
`TensorCat.MignardSchauenburg.Frame.labelObj` of a label is the module
`Published.TwistedDouble.inducedModule` induced from the projective representation `source` of the
centralizer of an element of `G`. -/
theorem nonempty_iso_inducedModule : ∀ a : F.Label,
    Nonempty (centerModule hω (F.labelObj hp2 hs a) ≅
      inducedModule (source F hp2 hs hω a).1 (source F hp2 hs hω a).2 hω)
  | .inl _ => ⟨FirstFamily.iso F (s ^ 2) hω (FirstFamily.eq_zero_or_isUnit F _) _⟩
  | .inr _ => nonempty_iso_pairSource F hω _ _

/-- Every simple module over `D^ω G` is induced from the projective representation of exactly one
label. -/
theorem existsUnique_nonempty_iso (X : RepObj (onTriples (inflCocycle F.proj (s ^ 2))) hω)
    [Simple X] : ∃! a : F.Label,
      Nonempty (X ≅ inducedModule (source F hp2 hs hω a).1 (source F hp2 hs hω a).2 hω) := by
  obtain ⟨a, ha, hu⟩ := (TwistedDoubleLabel.moduleClass_bijective F hp2 hs).existsUnique
    (TensorCat.SimpleClass.mk X)
  obtain ⟨e⟩ : Nonempty (centerModule hω (F.labelObj hp2 hs a) ≅ X) := Quotient.exact ha
  refine ⟨a, (nonempty_iso_inducedModule F hp2 hs hω a).map fun f => e.symm ≪≫ f, fun b ⟨f⟩ =>
    hu b ?_⟩
  obtain ⟨f'⟩ := nonempty_iso_inducedModule F hp2 hs hω b
  exact Quotient.sound ⟨f' ≪≫ f.symm⟩

/-- The projective representation of a label is the one on the vectors of degree `g` of the simple
object of the label. -/
theorem nonempty_stabilizerRep_iso (a : F.Label) :
    Nonempty (stabilizerRep (centerModule hω (F.labelObj hp2 hs a)) (source F hp2 hs hω a).1 ≅
      (source F hp2 hs hω a).2) :=
  (nonempty_iso_inducedModule F hp2 hs hω a).map fun f =>
    stabilizerIso f _ ≪≫ stabilizerRepInducedIso hω _ _

/-- The couple `(g, χ)` of a label is given by `source`, if `g` is the chosen representative of its
conjugacy class. -/
theorem couple_eq {r : {r : ConjClasses G → G // ∀ c, ConjClasses.mk (r c) = c}} (a : F.Label)
    (c : ConjClasses G) (V : TwistedFDRep.Obj.{0, 0, 0} ℂ (Subgroup.centralizer {r.1 c})
      (stabilizerCocycle (onTriples (inflCocycle F.proj (s ^ 2))) (r.1 c))) [Simple V]
    (h : source F hp2 hs hω a = ⟨r.1 c, V⟩) :
    TwistedDoubleLabelEquiv.couple F hp2 hs r a = ⟨c, TensorCat.SimpleClass.mk V⟩ := by
  obtain ⟨f⟩ := nonempty_iso_inducedModule F hp2 hs hω a
  rw [h] at f
  exact (SimpleLabel.simpleClass_bijective hω).1
    ((TwistedDoubleLabelEquiv.simpleClass_couple F hp2 hs r a).trans (Quotient.sound ⟨f⟩))

end Published.Links.LabelObj
