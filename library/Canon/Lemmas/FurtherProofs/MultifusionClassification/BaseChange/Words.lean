/-
Deloopings of super vector spaces over a free model of the spectrum.
-/
import Canon.Lemmas.FurtherNotions.PositiveDelooping
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Labels
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.FreeModel

/-!
# Deloopings of super vector spaces over a free model of the spectrum

The parity acts freely on a free model of the spectrum of a symmetric multifusion category, so for
every object `p` of it there are signs for the morphisms out of `p` that the parity changes.  With
such signs as labels super vector spaces are an equivariant functor on the model, and so are their
deloopings.

## Main definitions

* `FurtherProofs.MultifusionClassification.Signs P p`: the signs for the morphisms out of `p`.
* `FurtherProofs.MultifusionClassification.signedSuper P`: super vector spaces with signs.

## Main result

* `FurtherProofs.MultifusionClassification.exists_words`: **an equivariant functor on a free model
  with the delooping of `sVect` as value everywhere.**
-/

universe u

open CategoryTheory HigherFusion TensorCat ShortProofs.HigherFusion.WittVertices

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k]

/-! ### Signs for the morphisms of a free model -/

section

variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] (P : FreeModel k E)

/-- A sign for every morphism out of `p`, which is `1` for the identity and is changed by the
parity. -/
@[ext]
structure Signs (p : P.Obj) : Type u where
  /-- The sign. -/
  sign {q : P.Obj} (f : p ⟶ q) : Multiplicative (ZMod 2)
  /-- The sign of the identity. -/
  sign_id : sign (𝟙 p) = 1
  /-- The parity changes the sign. -/
  sign_comp_parity {q : P.Obj} (f : p ⟶ q) :
    sign (f ≫ P.parity.app q) = sign f * Multiplicative.ofAdd 1

namespace Signs

variable {P} {p q r : P.Obj}

/-- Signs for the morphisms out of `p` give signs for those out of `q` by a morphism `p ⟶ q`. -/
def push (f : p ⟶ q) (s : Signs P p) : Signs P q where
  sign g := s.sign (f ≫ g) / s.sign f
  sign_id := by rw [Category.comp_id, div_self']
  sign_comp_parity g := by rw [← Category.assoc, s.sign_comp_parity, mul_div_right_comm]

theorem push_id : push (𝟙 p) = id :=
  funext fun s => Signs.ext (by
    funext q f
    simp [push, s.sign_id])

theorem push_comp (f : p ⟶ q) (g : q ⟶ r) : push (f ≫ g) = fun s => push g (push f s) :=
  funext fun s => Signs.ext (by
    funext q f
    simp [push])

theorem sign_parity (s : Signs P p) : s.sign (P.parity.app p) = Multiplicative.ofAdd 1 := by
  have h := s.sign_comp_parity (𝟙 p)
  rwa [Category.id_comp, s.sign_id, one_mul] at h

theorem push_parity : push (P.parity.app p) = id :=
  funext fun s => Signs.ext (by
    funext q f
    simp [push, s.sign_parity, ← P.parity.naturality, s.sign_comp_parity])

/-- Signs exist as the parity acts freely. -/
instance : Nonempty (Signs P p) := by
  classical
  let σ : (Σ q, p ⟶ q) → Σ q, p ⟶ q := fun f => ⟨f.1, f.2 ≫ P.parity.app f.1⟩
  have h1 (f) : σ (σ f) = f := by simp [σ, P.parity.square]
  have h2 (f) : σ f ≠ f := fun h => P.comp_parity_ne f.2 (eq_of_heq (Sigma.ext_iff.1 h).2)
  let s : (Σ q, p ⟶ q) → Multiplicative (ZMod 2) := fun f =>
    if WellOrderingRel f (σ f) then 1 else Multiplicative.ofAdd 1
  have h3 (f) : s (σ f) = s f * Multiplicative.ofAdd 1 := by
    simp only [s, h1]
    rcases trichotomous_of WellOrderingRel f (σ f) with h | h | h
    · rw [if_pos h, if_neg (asymm h), one_mul]
    · exact absurd h.symm (h2 f)
    · rw [if_pos h, if_neg (asymm h)]
      decide
  exact ⟨fun {q} f => s ⟨q, f⟩ / s ⟨p, 𝟙 p⟩, div_self' _, fun {q} f => by
    rw [← mul_div_right_comm, ← h3 ⟨q, f⟩]⟩

end Signs

/-- Super vector spaces with signs for the morphisms out of an object as labels. -/
noncomputable def signedSuper : P.Obj ⥤ SVectNondegenerate k where
  obj p := labelled k (Classical.arbitrary (Signs P p))
  map f := relabelHom k (Signs.push f) (fun s => s.sign f) _ _
  map_id p := by
    rw [Signs.push_id, funext (Signs.sign_id (P := P) (p := p))]
    exact relabelHom_id k _
  map_comp f g := by
    rw [relabelHom_comp, Signs.push_comp]
    congr 1
    exact funext fun s => (mul_div_cancel _ _).symm

/-- It is equivariant. -/
theorem signedSuper_map_parity (p : P.Obj) : (signedSuper P).map (P.parity.app p) =
    SVectNondegenerate.parityAction.app ((signedSuper P).obj p) := by
  refine Eq.trans ?_ (relabelHom_parity k _)
  change relabelHom k _ _ _ _ = _
  rw [Signs.push_parity, funext (Signs.sign_parity (P := P) (p := p))]

end

/-! ### Deloopings -/

section

variable (A : SVectNondegenerate k)

/-- A delooping has one object. -/
theorem subsingleton_delooping :
    Subsingleton (((positiveDelooping k).obj A).1.toGrayCat.hom 0 0) :=
  ⟨fun _ _ => rfl⟩

/-- The endomorphisms of the unit of the delooping of a category equivalent to `sVect` are
equivalent to `sVect`. -/
theorem isEquivalence_fn_delooping [A.embedding.IsEquivalence] :
    (((positiveDelooping k).obj A).1.central.fn 0).IsEquivalence := by
  let f : SVectNondegenerate.Hom A (WittContext.endUnit ((positiveDelooping k).obj A)) :=
    toPositiveUnit A
  have : f.functor.IsEquivalence := f.equivalence.2.2
  have : (A.embedding ⋙ f.functor).IsEquivalence := Functor.isEquivalence_trans _ _
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ f.iso this

end

/-- **Deloopings over a free model.**  There is an equivariant functor on a free model of the
spectrum with the delooping of `sVect` as value everywhere. -/
theorem exists_words {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E) :
    ∃ V : P.Obj ⥤ CentralCat.{u, u} k (Fin 1) (SuperVec k).1,
      (∀ p, V.map (P.parity.app p) = (CentralCat.twist (parity k)).app (V.obj p)) ∧
      ∀ p, Subsingleton ((V.obj p).toGrayCat.hom 0 0) ∧
        ((V.obj p).central.fn 0).IsEquivalence := by
  let T : WittContext.{u, u} k 0 ⥤ CentralCat.{u, u} k (Fin 1) (SuperVec k).1 :=
    { obj := fun X => X.1
      map := fun Φ => Φ.1 }
  refine ⟨signedSuper P ⋙ positiveDelooping k ⋙ T, fun p => ?_,
    fun p => ⟨subsingleton_delooping _, ?_⟩⟩
  · exact congrArg InducedWideCategory.Hom.hom ((congrArg (positiveDelooping k).map
      (signedSuper_map_parity P p)).trans (positiveDelooping_map_parity _))
  · have : ((signedSuper P).obj p).embedding.IsEquivalence :=
      inferInstanceAs (label k _).IsEquivalence
    exact isEquivalence_fn_delooping _

end FurtherProofs.MultifusionClassification
