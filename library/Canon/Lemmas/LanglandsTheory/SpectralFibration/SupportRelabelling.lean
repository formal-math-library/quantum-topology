import Canon.LanglandsStatement.LocalSystemPoints

/-!
# Arrows of Hecke operations that keep what the output sees

A point of the curve counts over a tuple at the module always, at a Hecke colour when it is in the
graphs of the tuple, and otherwise never. An arrow from an operation to a part relabels if the
part sees every label and its output is at least of the kind of that of the whole. A point that
counts at some part then counts at every relabelling one; this rests on the fact that a point
counting at a part counts at the whole, a part being smaller.

## Main definitions and results

* `LanglandsTheory.SpectralFibration.SeesGraphs`: the outputs that see the graphs of their tuple.
* `LanglandsTheory.SpectralFibration.IsRelabelling`, closed under composition.
* `LanglandsTheory.SpectralFibration.IsRelabelling.exists_support`: supports move along them.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat LanglandsStatement ClassicalLanglands Opposite
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.SpectralFibration

section Slot

variable {Y Z : HeckeActionOperad.{u + 1}}

/-- The positions that see the graphs of their tuple: the colours of Hecke kind. -/
def SeesGraphs (s : Slot Y) : Prop :=
  ∃ a, s = .colour a ∧ (Y.points.colour a).isHecke = true

/-- A point counts at the module always, and at a position that sees graphs when it lies in
them. -/
theorem slotSupports_iff {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {R : CommAlgCat.{u} k} (s : Slot Y) (x : Fin s.labels → (testScheme R ⟶ X))
    (z : testScheme R ⟶ X) :
    slotSupports X s x z ↔
      s = .module ∨ SeesGraphs s ∧ LiesInGraphs (fun i => (x i).left) (𝟙 _) z.left := by
  rcases s with a | i | _
  · refine ⟨fun h => Or.inr ⟨⟨a, rfl, h.1⟩, h.2⟩, ?_⟩
    rintro (h | ⟨⟨a', h, ha⟩, hz⟩)
    · cases h
    · obtain rfl : a = a' := by simpa using h
      exact ⟨ha, hz⟩
  · refine ⟨False.elim, ?_⟩
    rintro (h | ⟨⟨a', h, -⟩, -⟩) <;> cases h
  · exact ⟨fun _ => Or.inl rfl, fun _ => trivial⟩

/-- The module only goes to the module. -/
theorem eq_module_of_slotMap_module (f : Y ⟶ Z) {t : Slot Z}
    (h : slotMap f .module = some t) : t = .module :=
  (Option.some_injective _ h).symm

/-- The image of a position that sees graphs sees them or is the module. -/
theorem eq_module_or_seesGraphs (f : Y ⟶ Z) {s : Slot Y} {t : Slot Z}
    (h : slotMap f s = some t) (hs : SeesGraphs s) : t = .module ∨ SeesGraphs t := by
  obtain ⟨a, rfl, ha⟩ := hs
  rcases t with b | l | _
  · exact Or.inr ⟨b, rfl, f.points.hecke_of_meets (index_of_slotMap f h) ha⟩
  · simp only [slotMap] at h
    split at h
    · cases h
    · rcases hc : f.points.index a with _ | c <;> rw [hc] at h <;> cases h
  · exact Or.inl rfl

end Slot

variable {ρ ρ' ρ'' : HeckeOperation.{u}}

/-- An arrow of operations under which the part sees every label and keeps what the output
sees. -/
structure IsRelabelling (f : ρ ⟶ ρ') : Prop where
  /-- Every label of the whole is a label of the part. -/
  surjective : Function.Surjective (outputSlotLabel f)
  /-- A module output stays one. -/
  module : outputSlot ρ = .module → outputSlot ρ' = .module
  /-- A Hecke output stays one. -/
  graphs : SeesGraphs (outputSlot ρ) → SeesGraphs (outputSlot ρ')

namespace IsRelabelling

/-- An arrow that does not change the tuple of outputs relabels. -/
theorem of_post (f : ρ ⟶ ρ') (h : ρ'.tgt = ρ.tgt) (hf : f.post = eqToHom h) :
    IsRelabelling f := by
  obtain ⟨s, t, e, r⟩ := ρ
  obtain ⟨s', t', e', r'⟩ := ρ'
  obtain ⟨p, q, hfac, hr⟩ := f
  obtain rfl : t' = t := h
  obtain rfl : q = 𝟙 t' := hf
  obtain rfl : r' = r := by
    rw [positionMap_id] at hr
    exact Option.some_injective _ hr
  exact ⟨fun i => ⟨i, slotLabel_id _ _ i⟩, id, id⟩

/-- An identification relabels. -/
theorem of_eqToHom (h : ρ = ρ') : IsRelabelling (eqToHom h) := by
  subst h
  exact of_post _ rfl rfl

/-- Relabelling arrows compose. -/
theorem comp {f : ρ ⟶ ρ'} {g : ρ' ⟶ ρ''} (hf : IsRelabelling f) (hg : IsRelabelling g) :
    IsRelabelling (f ≫ g) := by
  refine ⟨fun i => ?_, fun h => hg.module (hf.module h), fun h => hg.graphs (hf.graphs h)⟩
  obtain ⟨j, rfl⟩ := hf.surjective i
  obtain ⟨l, rfl⟩ := hg.surjective j
  exact ⟨l, slotLabel_comp g.post f.post (slotMap_outputSlot g) (slotMap_outputSlot f) _ l⟩

end IsRelabelling

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The point of a tuple with a further point. -/
def pairPointFunctor : (heckePairFunctor X).Elements ⥤
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements where
  obj e := ⟨e.1.2, e.2.down.2⟩
  map f := ⟨f.1.2, congrArg (fun x => x.down.2) f.2⟩

/-- An element of pairs is determined by its tuple and its point. -/
theorem pair_ext {e e' : (heckePairFunctor X).Elements}
    (h : (NatTrans.mapElements (heckePairTuple X)).obj e =
      (NatTrans.mapElements (heckePairTuple X)).obj e')
    (h' : (pairPointFunctor X).obj e = (pairPointFunctor X).obj e') : e = e' := by
  obtain ⟨p, ⟨x, z⟩⟩ := e
  obtain ⟨p', ⟨x', z'⟩⟩ := e'
  obtain rfl : p = p' := congrArg Sigma.fst h
  have hx := eq_of_heq (Sigma.mk.inj h).2
  have hz := eq_of_heq (Sigma.mk.inj h').2
  obtain rfl : x = x' := congrArg ULift.down hx
  obtain rfl : z = z' := hz
  rfl

/-- A point that counts at the tuple seen by one part counts at the tuple seen by a relabelling
part over the same map of algebras. -/
theorem IsRelabelling.exists_support {a b b' : (heckeTupleFunctor X).Elements} (g : a ⟶ b)
    (h : a ⟶ b') (hh : IsRelabelling h.1.1) (hA : b.1.2 = b'.1.2)
    (hgh : g.1.2 ≫ eqToHom hA = h.1.2) (e : (heckePairFunctor X).Elements)
    (he : heckeSupportProperty X e)
    (hb : (NatTrans.mapElements (heckePairTuple X)).obj e = b) :
    ∃ e', heckeSupportProperty X e' ∧
      (NatTrans.mapElements (heckePairTuple X)).obj e' = b' ∧
      (pairPointFunctor X).obj e' = (pairPointFunctor X).obj e := by
  subst hb
  obtain ⟨⟨ρ, A⟩, ⟨x, z⟩⟩ := e
  obtain ⟨⟨ρ', A'⟩, ⟨x'⟩⟩ := b'
  obtain rfl : A = A' := hA
  refine ⟨⟨(ρ', A), ⟨(x', z)⟩⟩, (slotSupports_iff _ _ _).2 ?_, rfl, rfl⟩
  rcases (slotSupports_iff _ _ _).1 he with hm | ⟨hg, hz⟩
  · exact Or.inl (hh.module (eq_module_of_slotMap_module g.1.1.post
      (hm ▸ slotMap_outputSlot g.1.1)))
  · rcases eq_module_or_seesGraphs g.1.1.post (slotMap_outputSlot g.1.1) hg with hm | hg'
    · exact Or.inl (hh.module hm)
    refine Or.inr ⟨hh.graphs hg', fun t => ?_⟩
    obtain ⟨i, hi⟩ := hz t
    obtain ⟨j, hj⟩ := hh.surjective (outputSlotLabel g.1.1 i)
    refine ⟨j, hi.trans (congrArg (fun y => _ ≫ _ ≫ y) ?_)⟩
    have hx : HeckeTuple.map X g.1 a.2.down = x := congrArg ULift.down g.2
    have hx' : HeckeTuple.map X h.1 a.2.down = x' := congrArg ULift.down h.2
    have hgh' : g.1.2 = h.1.2 := (Category.comp_id _).symm.trans hgh
    have e₁ := congrArg (fun y => (Subtype.val y i).left) hx
    have e₂ := congrArg (fun y => (Subtype.val y j).left) hx'
    refine e₁.symm.trans (Eq.trans ?_ e₂)
    change ((algSpec (CommRingCat.of k)).map g.1.2.op ≫ a.2.down.1 _).left =
      ((algSpec (CommRingCat.of k)).map h.1.2.op ≫ a.2.down.1 _).left
    rw [hj, hgh']
    rfl

end LanglandsTheory.SpectralFibration
