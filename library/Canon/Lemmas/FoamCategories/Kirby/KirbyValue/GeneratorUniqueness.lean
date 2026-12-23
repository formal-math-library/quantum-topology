import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorMaps

/-!
# Multilinear functors are determined by their cups, caps and dots

The cups, caps and dots with identities around them span the morphisms in each variable, so a
family of isomorphisms at the tuples of powers that commutes with them is the family of the
components of a natural isomorphism.

## Main results

* `FoamCat.KirbyColour.MultilinearFunctor.linearInEach`: linearity in each place.
* `FoamCat.KirbyColour.MultilinearFunctor.exists_iso_of_generatorMaps`: isomorphisms at powers
  commuting with the generators extend to a natural isomorphism.
-/

noncomputable section

open CategoryTheory

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

namespace FoamCat.KirbyColour

open ShiftedDottedTL

variable {n : ℕ} {k : Type} [Field k]

/-- A multilinear functor is additive and linear in each place. -/
theorem MultilinearFunctor.linearInEach (Φ : MultilinearFunctor k n) :
    LinearInEach Φ.toFunctor := by
  intro i rest
  let G := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ.toFunctor
  have hadd : ∀ {A B : ShiftedDottedTL k} (f g : A ⟶ B), G.map (f + g) = G.map f + G.map g :=
    fun f g => funext fun p => by
      have h := Φ.map_smul_add i rest (1 : k) f g p
      rw [one_smul, one_smul] at h
      exact h
  have : G.Additive := ⟨fun {_ _ f g} => hadd f g⟩
  refine ⟨this, ⟨fun {_ _} f c => funext fun p => ?_⟩⟩
  have h := Φ.map_smul_add i rest c f 0 p
  rw [add_zero] at h
  rw [show (Prod.sectR rest _ ⋙ colourInsert i ⋙ Φ.toFunctor).map (0 : _ ⟶ _) = 0 from
    G.map_zero _ _] at h
  exact h.trans (add_zero _)

variable {Φ Φ' : MultilinearFunctor k n}

/-- **The generators determine a multilinear functor**: isomorphisms at the tuples of powers that
commute with cups, caps and dots are the components of a natural isomorphism. -/
theorem MultilinearFunctor.exists_iso_of_generatorMaps
    (e : ∀ t m, Φ.toFunctor.obj (powers k t m) ≅ Φ'.toFunctor.obj (powers k t m))
    (hcup : ∀ t m i j, ∀ hj : j ≤ m i,
      Φ.toFunctor.map (cupAt t m i j hj) ≫ (e t (addPair m i)).hom =
        (e t m).hom ≫ Φ'.toFunctor.map (cupAt t m i j hj))
    (hcap : ∀ t m i j, ∀ hj : j ≤ m i,
      Φ.toFunctor.map (capAt t m i j hj) ≫ (e t m).hom =
        (e t (addPair m i)).hom ≫ Φ'.toFunctor.map (capAt t m i j hj))
    (hdot : ∀ t m, ∀ a : Parallel m,
      Φ.toFunctor.map (dotAt t m a) ≫ (e (t - Pi.single a.1 2) m).hom =
        (e t m).hom ≫ Φ'.toFunctor.map (dotAt t m a)) :
    ∃ α : Φ.toFunctor ≅ Φ'.toFunctor, ∀ t m, α.hom.app (powers k t m) = (e t m).hom := by
  choose T M hTM using exists_eq_powerTuple (k := k) (r := n)
  let α (X : Fin n → ShiftedDottedTL k) : Φ.toFunctor.obj X ≅ Φ'.toFunctor.obj X :=
    Φ.toFunctor.mapIso (eqToIso (hTM X)) ≪≫ e (T X) (M X) ≪≫
      Φ'.toFunctor.mapIso (eqToIso (hTM X).symm)
  have hα : ∀ t m, α (powers k t m) = e t m := by
    intro t m
    have key : ∀ (T M) (h : powers k t m = powers k T M),
        Φ.toFunctor.mapIso (eqToIso h) ≪≫ e T M ≪≫ Φ'.toFunctor.mapIso (eqToIso h.symm) =
          e t m := by
      intro T M h
      obtain ⟨rfl, rfl⟩ := powerTuple_inj h
      simp
    exact key _ _ (hTM _)
  refine ⟨NatIso.ofComponents α fun {X Y} f => ?_, fun t m => congrArg Iso.hom (hα t m)⟩
  refine natural_of_genAt Φ.linearInEach Φ'.linearInEach (fun X => (α X).hom) ?_ f
  intro i g a b t t' m m' hn hm hd ho
  change Φ.toFunctor.map _ ≫ (α (powers k t' m')).hom = (α (powers k t m)).hom ≫ _
  rw [hα, hα]
  rcases g with ⟨⟨⟩⟩ | (_ | _)
  rotate_left
  · obtain rfl : t' = t := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp only [DottedTLGen.degree] at hd; omega
      · exact (ho l h).1.symm
    obtain rfl : m' = addPair m i := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; simp [addPair]; omega
      · simp [addPair, h, (ho l h).2]
    simp only [DottedTLGen.dom] at hn
    obtain rfl : b = m i - a := by omega
    rw [← cupAt_eq_genAt t' m i a (by omega) hn hm hd ho]
    exact hcup _ _ _ _ _
  · obtain rfl : t' = t := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp only [DottedTLGen.degree] at hd; omega
      · exact (ho l h).1.symm
    obtain rfl : m = addPair m' i := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; simp [addPair]; omega
      · simp [addPair, h, (ho l h).2]
    simp only [DottedTLGen.cod] at hm
    obtain rfl : b = m' i - a := by omega
    rw [← capAt_eq_genAt t' m' i a (by omega) hn hm hd ho]
    exact hcap _ _ _ _ _
  · obtain rfl : m' = m := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm; omega
      · exact (ho l h).2.symm
    obtain rfl : t' = t - Pi.single i 2 := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp only [DottedTLGen.degree] at hd; simp; omega
      · simp [h, (ho l h).1]
    simp only [DottedTLGen.dom] at hn
    obtain rfl : b = m' i - 1 - a := by omega
    rw [← dotAt_eq_genAt t m' ⟨i, ⟨a, by omega⟩⟩ hn hm hd ho]
    exact hdot t m' ⟨i, ⟨a, by omega⟩⟩

end FoamCat.KirbyColour

end
