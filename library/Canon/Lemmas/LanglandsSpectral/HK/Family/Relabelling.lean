import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints

/-!
# Arrows of operations that keep the labels of the output

An arrow from an operation to a part relabels if every label of the output of the whole is one of
the output of the part and the part is of Hecke kind when the whole is; an arrow that changes only
the inputs does. Incidences move along such arrows: a point in the graphs of a tuple seen by some
part is in the graphs of the tuple seen by every relabelling one.

## Main definitions and results

* `LanglandsSpectral.IsRelabelling`, closed under composition.
* `LanglandsSpectral.IsRelabelling.exists_incidence`: incidences move along them.
-/

universe u w

open CategoryTheory AlgebraicGeometry InfinityCat LanglandsStatement ClassicalLanglands Opposite

noncomputable section

namespace LanglandsSpectral

variable {ρ ρ' ρ'' : FactorisationOperation.{w}}

/-- An arrow of operations under which the part sees every label and keeps the kind. -/
structure IsRelabelling (f : ρ ⟶ ρ') : Prop where
  /-- Every label of the whole is a label of the part. -/
  surjective : Function.Surjective (FactorisationOperation.labelMap f)
  /-- A Hecke output stays one. -/
  isHecke : (FactorisationOperation.colour ρ).isHecke = true →
    (FactorisationOperation.colour ρ').isHecke = true

namespace IsRelabelling

/-- An arrow that does not change the tuple of outputs relabels. -/
theorem of_post (f : ρ ⟶ ρ') (h : ρ'.tgt = ρ.tgt) (hf : f.post = eqToHom h) :
    IsRelabelling f := by
  obtain ⟨s, t, e, r⟩ := ρ
  obtain ⟨s', t', e', r'⟩ := ρ'
  obtain ⟨p, q, hfac, hr⟩ := f
  obtain rfl : t' = t := h
  obtain rfl : q = 𝟙 t' := hf
  obtain rfl : r' = r := Option.some_injective _ hr
  exact ⟨fun i => ⟨i, Fin.ext rfl⟩, id⟩

/-- An identification relabels. -/
theorem of_eqToHom (h : ρ = ρ') : IsRelabelling (eqToHom h) := by
  subst h
  exact of_post _ rfl rfl

/-- Relabelling arrows compose. -/
theorem comp {f : ρ ⟶ ρ'} {g : ρ' ⟶ ρ''} (hf : IsRelabelling f) (hg : IsRelabelling g) :
    IsRelabelling (f ≫ g) := by
  refine ⟨fun i => ?_, fun h => hg.isHecke (hf.isHecke h)⟩
  obtain ⟨j, rfl⟩ := hf.surjective i
  obtain ⟨l, rfl⟩ := hg.surjective j
  exact ⟨l, FactorisationOperad.Hom.comp_label g.post f.post g.map_root f.map_root l⟩

end IsRelabelling

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The point of a tuple with a further point. -/
def pairPointFunctor : (operationPairFunctor X).Elements ⥤
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements where
  obj e := ⟨e.1.2, e.2.down.2⟩
  map f := ⟨f.1.2, congrArg (fun x => x.down.2) f.2⟩

/-- An element of pairs is determined by its tuple and its point. -/
theorem pair_ext {e e' : (operationPairFunctor X).Elements}
    (h : (NatTrans.mapElements (operationPairTuple X)).obj e =
      (NatTrans.mapElements (operationPairTuple X)).obj e')
    (h' : (pairPointFunctor X).obj e = (pairPointFunctor X).obj e') : e = e' := by
  obtain ⟨p, ⟨x, z⟩⟩ := e
  obtain ⟨p', ⟨x', z'⟩⟩ := e'
  obtain rfl : p = p' := congrArg Sigma.fst h
  have hx := eq_of_heq (Sigma.mk.inj h).2
  have hz := eq_of_heq (Sigma.mk.inj h').2
  obtain rfl : x = x' := congrArg ULift.down hx
  obtain rfl : z = z' := hz
  rfl

/-- A point in the graphs of a tuple seen by one part lies in the graphs of the tuple seen by a
relabelling part over the same map of algebras. -/
theorem IsRelabelling.exists_incidence {a b b' : (operationTupleFunctor X).Elements} (g : a ⟶ b)
    (h : a ⟶ b') (hh : IsRelabelling h.1.1) (hA : b.1.2 = b'.1.2)
    (hgh : g.1.2 ≫ eqToHom hA = h.1.2) (e : (operationPairFunctor X).Elements)
    (he : operationIncidenceProperty X e)
    (hb : (NatTrans.mapElements (operationPairTuple X)).obj e = b) :
    ∃ e', operationIncidenceProperty X e' ∧
      (NatTrans.mapElements (operationPairTuple X)).obj e' = b' ∧
      (pairPointFunctor X).obj e' = (pairPointFunctor X).obj e := by
  subst hb
  obtain ⟨⟨ρ, A⟩, ⟨x, z⟩⟩ := e
  obtain ⟨⟨ρ', A'⟩, ⟨x'⟩⟩ := b'
  obtain rfl : A = A' := hA
  obtain ⟨he₁, he₂⟩ := he
  refine ⟨⟨(ρ', A), ⟨(x', z)⟩⟩, ⟨hh.isHecke (g.1.1.post.hecke_of_meets g.1.1.map_root he₁),
    fun t => ?_⟩, rfl, rfl⟩
  obtain ⟨i, hi⟩ := he₂ t
  obtain ⟨j, hj⟩ := hh.surjective (FactorisationOperation.labelMap g.1.1 i)
  refine ⟨j, hi.trans (congrArg (fun y => _ ≫ _ ≫ y) ?_)⟩
  have hx : OperationTuple.map X g.1 a.2.down = x := congrArg ULift.down g.2
  have hx' : OperationTuple.map X h.1 a.2.down = x' := congrArg ULift.down h.2
  have hgh' : g.1.2 = h.1.2 := (Category.comp_id _).symm.trans hgh
  have e₁ := congrArg (fun y => (Subtype.val y i).left) hx
  have e₂ := congrArg (fun y => (Subtype.val y j).left) hx'
  refine e₁.symm.trans (Eq.trans ?_ e₂)
  change ((algSpec (CommRingCat.of k)).map g.1.2.op ≫ a.2.down.1 _).left =
    ((algSpec (CommRingCat.of k)).map h.1.2.op ≫ a.2.down.1 _).left
  rw [hj, hgh']
  rfl

end LanglandsSpectral
