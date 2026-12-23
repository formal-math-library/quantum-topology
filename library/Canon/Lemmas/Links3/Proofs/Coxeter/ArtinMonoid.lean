import Canon.Lemmas.Coxeter.Deligne.Exhaustion
import Canon.Lemmas.Links3.Coxeter.DihedralOrder
import Canon.Lemmas.Links3.Coxeter.Matsumoto
import Canon.Published3.Coxeter.ArtinMonoid

/-!
# Artin monoids: two versions that agree

The proof of the `K(π, 1)` theorem for finite Coxeter groups presents the monoid of a Coxeter matrix
by the elements of the Coxeter group (`CoxeterMatrix.GarsideMonoid`), maps it to the Artin group by
`CoxeterMatrix.garsideLift`, and lifts the elements of the Coxeter group to the Artin group by
`CoxeterMatrix.positiveLift`. The official `Published3.Coxeter.ArtinMonoid` is presented by the
simple reflections and the braid relations.

## Main definitions and results

In the namespace `Published3.Links.ArtinMonoids`:

* `garsideEquiv`: the two monoids are isomorphic; the generators go to the simple elements.
* `garsideLift_eq`: the homomorphisms to the Artin group agree.
* `positiveLift_eq`: the lifts are the images of the simple elements.
* `positiveBraidSubmonoid_eq`: the positive elements are the values of the homomorphism.
-/

namespace Published3.Links.ArtinMonoids

open CoxeterSystem Coxeter Coxeter.ArtinMonoid

variable {B : Type*} (M : CoxeterMatrix B)

/-- The product of generators along a word. -/
theorem prod_map_generator (ω : List B) : (ω.map (generator M)).prod =
    PresentedMonoid.mk (braidRel M) (FreeMonoid.ofList ω) := by
  induction ω with
  | nil => rfl
  | cons a ω ih => rw [List.map_cons, List.prod_cons, ih, FreeMonoid.ofList_cons, map_mul]; rfl

/-- The generators satisfy the braid relations. -/
theorem generator_braidWord (s t : B) : ((braidWord M s t).map (generator M)).prod =
    ((braidWord M t s).map (generator M)).prod := by
  rw [prod_map_generator, prod_map_generator]
  by_cases hst : s = t
  · rw [hst]
  by_cases h0 : M s t = 0
  · rw [braidWord, braidWord, M.symmetric t s, h0]
    rfl
  · exact PresentedMonoid.mk_eq_mk_of_rel ⟨s, t, hst, h0, rfl, rfl⟩

/-- The simple element of `w` is the product along every reduced expression of `w`. -/
theorem simpleElement_wordProd {ω : List B} (hω : M.toCoxeterSystem.IsReduced ω) :
    simpleElement M (M.toCoxeterSystem.wordProd ω) = (ω.map (generator M)).prod := by
  have h := (M.toCoxeterSystem.exists_isReduced (M.toCoxeterSystem.wordProd ω)).choose_spec
  exact prod_map_eq_of_isReduced (T := Set.univ) M.toCoxeterSystem
    (fun s _ t _ => generator_braidWord M s t) h.1 hω (fun _ _ => trivial) (fun _ _ => trivial)
    h.2.symm

/-- Simple elements multiply like the elements of the Coxeter group when the lengths add up. -/
theorem simpleElement_mul {u v : M.Group} (h : M.toCoxeterSystem.length (u * v) =
    M.toCoxeterSystem.length u + M.toCoxeterSystem.length v) :
    simpleElement M u * simpleElement M v = simpleElement M (u * v) := by
  obtain ⟨ω, hω, rfl⟩ := M.toCoxeterSystem.exists_isReduced u
  obtain ⟨ω', hω', rfl⟩ := M.toCoxeterSystem.exists_isReduced v
  have hr : M.toCoxeterSystem.IsReduced (ω ++ ω') := by
    rw [CoxeterSystem.IsReduced, wordProd_append, h, hω.eq, hω'.eq, List.length_append]
  rw [← wordProd_append, simpleElement_wordProd M hr, simpleElement_wordProd M hω,
    simpleElement_wordProd M hω', List.map_append, List.prod_append]

/-- In the monoid presented by the elements of the Coxeter group the product of the simple
reflections along a reduced word is the value of the word. -/
theorem prod_map_garsideSimple {ω : List B} (hω : M.toCoxeterSystem.IsReduced ω) :
    (ω.map fun s => M.garsideSimple (M.simple s)).prod =
      M.garsideSimple (M.toCoxeterSystem.wordProd ω) := by
  induction ω with
  | nil => simp [M.garsideSimple_one]
  | cons a ω ih =>
    have h' : M.toCoxeterSystem.IsReduced ω := by simpa using hω.drop 1
    have h1 := hω.eq
    rw [wordProd_cons, List.length_cons, ← h'.eq] at h1
    rw [List.map_cons, List.prod_cons, ih h', wordProd_cons, ← M.toCoxeterSystem_simple,
      M.garsideSimple_mul (by rw [h1, M.toCoxeterSystem.length_simple, add_comm])]

/-- The homomorphism that sends the generator of `w` to the simple element of `w`. -/
noncomputable def ofGarside : M.GarsideMonoid →* ArtinMonoid M :=
  PresentedMonoid.lift (simpleElement M) fun x y h => by
    obtain ⟨rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩ := h
    · simpa [CoxeterSystem.IsReduced] using simpleElement_wordProd M (ω := [])
    · simp [simpleElement_mul M huv]

/-- The homomorphism that sends the generator `σ_s` to the generator of the simple reflection. -/
noncomputable def toGarside : ArtinMonoid M →* M.GarsideMonoid :=
  PresentedMonoid.lift (fun s => M.garsideSimple (M.simple s)) fun x y h => by
    obtain ⟨s, t, -, -, rfl, rfl⟩ := h
    simp only [FreeMonoid.lift_ofList]
    rw [prod_map_garsideSimple M (isReduced_alternatingWord _ (Or.inr le_rfl)),
      prod_map_garsideSimple M (isReduced_alternatingWord _ (Or.inr le_rfl)),
      M.toCoxeterSystem.wordProd_braidWord_eq]

/-- **The monoid of a Coxeter matrix.** The monoid presented by the elements of the Coxeter group
is the official Artin monoid; the generator of `w` is the simple element of `w`. -/
noncomputable def garsideEquiv : M.GarsideMonoid ≃* ArtinMonoid M :=
  (ofGarside M).toMulEquiv (toGarside M)
    (PresentedMonoid.ext _ fun u => by
      obtain ⟨ω, hω, rfl⟩ := M.toCoxeterSystem.exists_isReduced u
      change toGarside M (simpleElement M _) = M.garsideSimple _
      rw [simpleElement_wordProd M hω, map_list_prod, List.map_map, ← prod_map_garsideSimple M hω]
      rfl)
    (PresentedMonoid.ext _ fun s => by
      have h := simpleElement_wordProd M (ω := [s]) (by
        rw [CoxeterSystem.IsReduced, wordProd_singleton, length_simple, List.length_singleton])
      rw [wordProd_singleton, M.toCoxeterSystem_simple] at h
      exact h.trans (mul_one _))

/-- The isomorphism sends the generator of `w` to the simple element of `w`. -/
theorem garsideEquiv_garsideSimple (w : M.Group) :
    garsideEquiv M (M.garsideSimple w) = simpleElement M w := rfl

/-- The lift of an element of the Coxeter group is the product along a reduced expression. -/
theorem exists_liftElement_eq {G : Type*} [Monoid G] (f : B → G) (w : M.Group) :
    ∃ ω, M.toCoxeterSystem.IsReduced ω ∧ M.toCoxeterSystem.wordProd ω = w ∧
      M.liftElement f w = (ω.map f).prod := by
  induction hn : M.toCoxeterSystem.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = 1
    · exact ⟨[], by simp [CoxeterSystem.IsReduced], by simp [hw], by simp [hw, M.liftElement_one]⟩
    have hs := (M.toCoxeterSystem.exists_leftDescent_of_ne_one hw).choose_spec
    have h := M.toCoxeterSystem.isLeftDescent_iff.1 hs
    obtain ⟨ω, hω, hωw, he⟩ := ih _ (hs.trans_eq hn) _ rfl
    refine ⟨_ :: ω, ?_, by rw [wordProd_cons, hωw, simple_mul_simple_cancel_left], ?_⟩
    · rw [CoxeterSystem.IsReduced, wordProd_cons, hωw, simple_mul_simple_cancel_left,
        List.length_cons, ← hω.eq, hωw, h]
    · rw [CoxeterMatrix.liftElement, dif_neg hw, he, List.map_cons, List.prod_cons]

/-- **The positive lift** of an element of the Coxeter group to the Artin group is the image of its
simple element. -/
theorem positiveLift_eq (w : M.Group) :
    M.positiveLift w = toArtinGroup M (simpleElement M w) := by
  obtain ⟨ω, hω, rfl, h⟩ := exists_liftElement_eq M M.braidGenerator w
  rw [CoxeterMatrix.positiveLift, h, simpleElement_wordProd M hω, map_list_prod, List.map_map]
  rfl

/-- **The homomorphism to the Artin group** is the official one. -/
theorem garsideLift_eq [Fintype B] [DecidableEq B] :
    M.garsideLift = (toArtinGroup M).comp (garsideEquiv M).toMonoidHom :=
  PresentedMonoid.ext _ fun w => positiveLift_eq M w

/-- **The positive elements** of the Artin group are the values of the official homomorphism. -/
theorem positiveBraidSubmonoid_eq :
    M.positiveBraidSubmonoid = MonoidHom.mrange (toArtinGroup M) := by
  have h : Submonoid.closure (Set.range (generator M)) = ⊤ :=
    PresentedMonoid.closure_range_of (braidRel M)
  rw [MonoidHom.mrange_eq_map, ← h, MonoidHom.map_mclosure, ← Set.range_comp]
  rfl

end Published3.Links.ArtinMonoids
