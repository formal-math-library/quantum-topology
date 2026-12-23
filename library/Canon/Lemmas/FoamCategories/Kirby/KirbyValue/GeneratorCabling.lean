import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorMaps

/-!
# Cabling functors from the local relations of annuli and handles

A cabling functor along a tube exists as soon as the homologies of the cables, with maps of born
and dying annuli and halved maps of handles, satisfy the interchange laws and the local relations.

## Main results

* `FoamCat.KirbyColour.exists_isCablingFunctor_of_genFamily`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)

/-- **A cabling functor from an exact family**: if the values of an exact family are the
homologies of the framed cables, the cups and caps acting by the maps of annuli born and dying in
shells and twice the dots by maps of handles, then there is a cabling functor along the tube. -/
theorem exists_isCablingFunctor_of_genFamily (A : Lasagna.Theory.{0} k 2)
    (F : GenFamily (GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) n) (hF : F.IsExact k)
    (d : (Fin n → ZMod 2) → ℤ × ℤ)
    (η : ∀ t m p, F.obj t m p ≃ₗ[k] A.space (framedCable T m) (cableDegree t m p d))
    (hcup : ∀ t m i j, j ≤ m i → ∃ hn hm hd ho S,
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i)),
      IsPairBirth T m i j S ∧ E.IsShellOver S ∧ ∀ p x, IsShellImage E (η t m p x)
        (η t (addPair m i) p ((F.gen (t := t) (t' := t) (m := m)
          (m' := addPair m i) i .cup j (m i - j) hn hm hd ho p).hom x)))
    (hcap : ∀ t m i j, j ≤ m i → ∃ hn hm hd ho S,
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T (addPair m i)) (framedCable T m),
      IsPairDeath T m i j S ∧ E.IsShellOver S ∧ ∀ p x, IsShellImage E (η t (addPair m i) p x)
        (η t m p ((F.gen (t := t) (t' := t) (m := addPair m i)
          (m' := m) i .cap j (m i - j) hn hm hd ho p).hom x)))
    (hdot : ∀ t m, ∀ a : Parallel m, ∃ hn hm hd ho S,
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
      IsHandledCylinder T m a S ∧ E.IsShellOver S ∧ ∀ p x, IsShellImage E (η t m p x)
        ((2 : k) • η (t - Pi.single a.1 2) m p ((F.gen (t := t)
          (t' := t - Pi.single a.1 2) (m := m) (m' := m) a.1 .dot a.2 (m a.1 - 1 - a.2)
            hn hm hd ho p).hom x))) :
    ∃ Φ : MultilinearFunctor k n, IsCablingFunctor A T Φ d := by
  obtain ⟨Φ, e, eu, ea, ed⟩ := hF.exists_multilinearFunctor
  let E : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] F.obj t m p := fun t m p =>
    (GradedObject.eval p).mapIso (e t m) |>.toLinearEquiv
  have key : ∀ {t t' m m'} (f : powers k t m ⟶ powers k t' m') (g : F.obj t m ⟶ F.obj t' m')
      (_ : Φ.toFunctor.map f ≫ (e t' m').hom = (e t m).hom ≫ g) p x,
      E t' m' p ((Φ.toFunctor.map f p).hom x) = (g p).hom (E t m p x) := fun f g h p x =>
    ConcreteCategory.congr_hom (congrFun h p) x
  refine ⟨Φ, ⟨fun t m p => (E t m p).trans (η t m p), fun t m i j hj => ?_,
    fun t m i j hj => ?_, fun t m a => ?_⟩⟩
  · obtain ⟨hn, hm, hd, ho, S, D, hS, hD, h⟩ := hcup t m i j hj
    refine ⟨S, D, hS, hD, fun p x => ?_⟩
    simp only [LinearEquiv.trans_apply, key _ _ (eu t m i j hj hn hm hd ho)]
    exact h p _
  · obtain ⟨hn, hm, hd, ho, S, D, hS, hD, h⟩ := hcap t m i j hj
    refine ⟨S, D, hS, hD, fun p x => ?_⟩
    simp only [LinearEquiv.trans_apply, key _ _ (ea t m i j hj hn hm hd ho)]
    exact h p _
  · obtain ⟨hn, hm, hd, ho, S, D, hS, hD, h⟩ := hdot t m a
    refine ⟨S, D, hS, hD, fun p x => ?_⟩
    simp only [LinearEquiv.trans_apply, key _ _ (ed t m a hn hm hd ho)]
    exact h p _

end FoamCat.KirbyColour

end
