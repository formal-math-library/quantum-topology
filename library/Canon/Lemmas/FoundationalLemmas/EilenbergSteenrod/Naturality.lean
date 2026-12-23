import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.Consequences

/-!
# Maps of pairs that are isomorphisms on both members

The five lemma for the long exact sequences of two pairs: this is where the naturality of the
connecting homomorphism enters.

* `map_bijective_of_absolute`: if a map of pairs induces isomorphisms in every degree on the
  spaces and on the subspaces, it induces isomorphisms on the relative groups.
* `map_bijective_of_homotopyEquiv`: in particular if it is a homotopy equivalence on each of
  the two members separately.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace FoundationalLemmas.EilenbergSteenrodValues

open TopPair

variable {R : Type u} [Ring R] (T : EilenbergSteenrodCohomology.{u} R)

/-- The map induced on relative groups by a map of pairs. -/
def relativeMap (q : ℕ) {P Q : TopPair.{u}} (f : P ⟶ Q) :
    (T.H q).obj (op Q) →ₗ[R] (T.H q).obj (op P) :=
  ((T.H q).map f.op).hom

variable {P Q : TopPair.{u}} (f : P ⟶ Q)

/-- `j^*` commutes with maps of pairs. -/
theorem jStar_relativeMap (q : ℕ) (y : (T.H q).obj (op Q)) :
    jStar T q P (relativeMap T q f y) = restrict T q (Hom.fst f) (jStar T q Q y) := by
  have h : j P ≫ f = incl.map (Hom.fst f) ≫ j Q := by
    apply MorphismProperty.Comma.Hom.ext
    · exact TopCat.isInitialPEmpty.hom_ext _ _
    · rfl
  have h' := congrArg (fun g => (T.H q).map g.op) h
  simp only [op_comp, Functor.map_comp] at h'
  exact congrArg (fun g => ModuleCat.Hom.hom g y) h'

/-- Restriction to the subspaces commutes with maps of pairs. -/
theorem restrict_map_restrict (q : ℕ) (x : absolute T q Q.fst) :
    restrict T q P.map (restrict T q (Hom.fst f) x) =
      restrict T q (Hom.snd f) (restrict T q Q.map x) := by
  rw [← restrict_comp_apply, ← restrict_comp_apply]
  exact congrArg (fun g => restrict T q g x) (Hom.w f).symm

/-- The connecting homomorphism commutes with maps of pairs. -/
theorem delta_restrict (q : ℕ) (a : absolute T q Q.snd) :
    delta T q P (restrict T q (Hom.snd f) a) = relativeMap T (q + 1) f (delta T q Q a) :=
  congrArg (fun g => ModuleCat.Hom.hom g a)
    (T.δ_naturality q P.isEmbedding_map Q.isEmbedding_map (Hom.snd f) (Hom.fst f) (Hom.w f))

/-- The five lemma: a map of pairs that induces isomorphisms on both members in every degree
induces isomorphisms on the relative groups. -/
theorem map_bijective_of_absolute
    (hX : ∀ q, Function.Bijective (restrict T q (Hom.fst f)))
    (hA : ∀ q, Function.Bijective (restrict T q (Hom.snd f))) (q : ℕ) :
    Function.Bijective (relativeMap T q f) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have hjy : jStar T q Q y = 0 := by
      apply (hX q).1
      rw [map_zero, ← jStar_relativeMap, hy, map_zero]
    cases q with
    | zero =>
      exact T.exact_zero Q.map Q.isEmbedding_map (hjy.trans (map_zero (jStar T 0 Q)).symm)
    | succ n =>
      obtain ⟨a, rfl⟩ := (exact_delta_jStar T n Q y).1 hjy
      have hd : delta T n P (restrict T n (Hom.snd f) a) = 0 := by rw [delta_restrict, hy]
      obtain ⟨x', hx'⟩ := (exact_restrict_delta T n P _).1 hd
      obtain ⟨x, rfl⟩ := (hX n).2 x'
      rw [restrict_map_restrict] at hx'
      rw [← (hA n).1 hx']
      exact (exact_restrict_delta T n Q).apply_apply_eq_zero x
  · intro y'
    obtain ⟨x, hx⟩ := (hX q).2 (jStar T q P y')
    have h0 : restrict T q Q.map x = 0 := by
      apply (hA q).1
      rw [map_zero, ← restrict_map_restrict, hx,
        (exact_jStar_restrict T q P).apply_apply_eq_zero]
    obtain ⟨y, hy⟩ := (exact_jStar_restrict T q Q x).1 h0
    have hj : jStar T q P (y' - relativeMap T q f y) = 0 := by
      rw [map_sub, jStar_relativeMap, hy, hx, sub_self]
    cases q with
    | zero =>
      exact ⟨y, (sub_eq_zero.1 (T.exact_zero P.map P.isEmbedding_map
        (hj.trans (map_zero (jStar T 0 P)).symm))).symm⟩
    | succ n =>
      obtain ⟨a', ha'⟩ := (exact_delta_jStar T n P _).1 hj
      obtain ⟨a, rfl⟩ := (hA n).2 a'
      rw [delta_restrict] at ha'
      exact ⟨y + delta T n Q a, by rw [map_add, ha', add_sub_cancel]⟩

/-- A map of pairs that is a homotopy equivalence on each member, with homotopy inverses that
need not form a map of pairs, induces isomorphisms on the relative groups. -/
theorem map_bijective_of_homotopyEquiv (g : Q.fst ⟶ P.fst) (h : Q.snd ⟶ P.snd)
    (F : TopCat.Homotopy (Hom.fst f ≫ g) (𝟙 P.fst))
    (F' : TopCat.Homotopy (g ≫ Hom.fst f) (𝟙 Q.fst))
    (G : TopCat.Homotopy (Hom.snd f ≫ h) (𝟙 P.snd))
    (G' : TopCat.Homotopy (h ≫ Hom.snd f) (𝟙 Q.snd)) (q : ℕ) :
    Function.Bijective (relativeMap T q f) :=
  map_bijective_of_absolute T f (fun p => restrict_bijective_of_homotopyEquiv T p _ g F F')
    (fun p => restrict_bijective_of_homotopyEquiv T p _ h G G') q

end FoundationalLemmas.EilenbergSteenrodValues
