/-
Simplifying one side of a third move and unsimplifying to the other is a map of the move.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MoveSurfaces
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.NormalInverse
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CopyMultiples
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveOfCore

/-!
# Third moves by way of a retract

The source constructs the map of a third move by simplifying the complex of one side, an isotopy of
what is left, and unsimplifying to that of the other.

## Main results

* `ClarkMorrisonWalker.isThirdMoveMap_of_retract`: such a chain map is a map of the move;
  `ClarkMorrisonWalker.isThirdMoveMap_of_simplifies` and
  `ClarkMorrisonWalker.isThirdMoveMap_of_projects` are its two cases.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Function Sum Triangle

section Matrix

variable {C : Type*} [Category C] [Preadditive C] {M N : Mat_ C} {Ω : Type} [Fintype Ω]
  {d : M ⟶ M} {q : Fin 3 × Ω → M.ι} (t : Triples d q) {f : M ⟶ N} {kept : M.ι → Prop}
  (hk : ∀ x, kept x ↔ ∀ z, q z ≠ x)

include t hk in
/-- The entries of the projection to the states outside of triples. -/
theorem rest_apply_of_kept {x y} :
    Triples.rest q x y = if kept x then (𝟙 M : M ⟶ M) x y else 0 := by
  have e := Triples.rest_comp_apply (q := q) (𝟙 M) y
  rw [Category.comp_id] at e
  split_ifs with hx
  · exact e.1 x ((hk x).1 hx)
  · obtain ⟨z, rfl⟩ := not_forall_not.1 fun h => hx ((hk x).2 h)
    exact e.2 z t.injective

/-- A matrix that caps and births kill is not changed by the projection. -/
theorem comp_toRest_apply_eq (f : N ⟶ M) {x y} (hy : ∀ z, q z ≠ y)
    (h : ∀ o, f x (q (1, o)) ≫ t.cap o = 0 ∧ f x (q (2, o)) ≫ t.birth o = 0) :
    (f ≫ t.toRest) x y = f x y :=
  (t.comp_toRest_apply f x hy).trans (sub_eq_self.2 (Finset.sum_eq_zero fun o _ => by
    rw [reassoc_of% (h o).1, reassoc_of% (h o).2, Limits.zero_comp, Limits.zero_comp, add_zero]))

include hk in
/-- **A simplification to the states outside of triples is the retraction onto them.** -/
theorem SimplifiesThenIncludes.exists_ofRest_comp (hd : d ≫ d = 0)
    {own : ∀ u v, (M.X u ⟶ M.X v) → Prop} {slide : ∀ u w, (M.X u ⟶ N.X w) → Prop} {homotopicToId}
    (hf : SimplifiesThenIncludes f d kept own slide homotopicToId)
    (h₁ : ∀ u o x, kept u → own u (q (1, o)) x → x ≫ t.cap o = 0)
    (h₂ : ∀ u o x, kept u → own u (q (2, o)) x → x ≫ t.birth o = 0) :
    ∃ G' : M ⟶ N, (∀ u w, kept u → slide u w (G' u w)) ∧ t.ofRest ≫ f = Triples.rest q ≫ G' := by
  obtain ⟨g, p, g', ⟨-, hg⟩, hg', hf⟩ := hf
  let G : M ⟶ M := fun u v => if kept u then g u v else 0
  let P : M ⟶ M := fun v u => if kept u then p v u else 0
  let G' : M ⟶ N := fun u w => if kept u then g' u w else 0
  have hG : ∀ {u}, kept u → ∀ v, G u v = g u v := fun hu _ => if_pos hu
  have hG₀ : ∀ {u}, ¬kept u → ∀ {K : Mat_ C} (X : M ⟶ K) z, (G ≫ X) u z = 0 := fun hu _ _ _ =>
    Finset.sum_eq_zero fun _ _ => (congrArg (· ≫ _) (if_neg hu)).trans Limits.zero_comp
  have out : ∀ {u v}, kept u → kept v → g u v = (𝟙 M : M ⟶ M) u v := fun {u v} hu hv => by
    by_cases e : v = u
    · subst e
      exact (hg v hv).1.trans (Mat_.id_apply_self M v).symm
    · have := (hg u hu).2.1 v e
      rw [if_pos hv] at this
      exact this.trans (Mat_.id_apply_of_ne M u v fun h => e h.symm).symm
  have e₁ : f = P ≫ G' := by
    ext v w
    refine (hf v w).trans ((Finset.sum_filter _ _).trans (Finset.sum_congr rfl fun u _ => ?_))
    by_cases hu : kept u <;> simp [P, G', hu]
  have hq : ∀ z, ¬kept (q z) := fun z h => (hk _).1 h z rfl
  have own_apply : ∀ {u}, kept u → ∀ z, own u (q z) (G u (q z)) := fun {u} hu z => by
    have := (hg u hu).2.1 (q z) fun e => hq z (e ▸ hu)
    rw [if_neg (hq z)] at this
    rwa [hG hu]
  have e₂ : G ≫ P = Triples.rest q := by
    ext u u₁
    by_cases hu : kept u
    swap
    · exact (hG₀ hu P u₁).trans ((rest_apply_of_kept t hk).trans (if_neg hu)).symm
    refine Eq.trans ?_ ((rest_apply_of_kept t hk).trans (if_pos hu)).symm
    by_cases hu₁ : kept u₁
    · exact (Finset.sum_congr rfl fun v _ => congrArg₂ (· ≫ ·) (hG hu v) (if_pos hu₁)).trans
        (((hg u hu).2.2.1 u₁ hu₁).trans (out hu hu₁))
    · exact (Finset.sum_eq_zero fun v _ => (congrArg (_ ≫ ·) (if_neg hu₁)).trans
        Limits.comp_zero).trans (Mat_.id_apply_of_ne M u u₁ fun e => hu₁ (e ▸ hu)).symm
  have e₃ : G ≫ d = (G ≫ d ≫ Triples.rest q) ≫ G := by
    ext u z
    by_cases hu : kept u
    swap
    · exact (hG₀ hu d z).trans ((congrFun (congrFun (Category.assoc G _ G) u) z).trans
        (hG₀ hu _ z)).symm
    refine (Finset.sum_congr rfl fun v _ => congrArg (· ≫ _) (hG hu v)).trans
      (((hg u hu).2.2.2 z).trans ((Finset.sum_filter _ _).trans
        (Finset.sum_congr rfl fun u₁ _ => ?_)))
    by_cases hu₁ : kept u₁
    · refine (if_pos hu₁).trans (congrArg₂ (· ≫ ·) ?_ (hG hu₁ z).symm)
      have := (Triples.comp_rest_apply (q := q) (G ≫ d) u).1 u₁ ((hk u₁).1 hu₁)
      rw [Category.assoc] at this
      exact (this.trans (Finset.sum_congr rfl fun v _ => congrArg (· ≫ _) (hG hu v))).symm
    · exact (if_neg hu₁).trans ((congrArg (_ ≫ ·) (if_neg hu₁)).trans Limits.comp_zero).symm
  have e₄ : G ≫ Triples.rest q = Triples.rest q := by
    ext u z
    by_cases hu : kept u
    swap
    · exact (hG₀ hu _ z).trans ((rest_apply_of_kept t hk).trans (if_neg hu)).symm
    refine Eq.trans ?_ ((rest_apply_of_kept t hk).trans (if_pos hu)).symm
    obtain ⟨h₃, h₄⟩ := Triples.comp_rest_apply (q := q) G u
    by_cases hz : kept z
    · exact (h₃ z ((hk z).1 hz)).trans ((hG hu z).trans (out hu hz))
    · obtain ⟨z, rfl⟩ := not_forall_not.1 fun h => hz ((hk z).2 h)
      exact (h₄ z t.injective).trans (Mat_.id_apply_of_ne M u (q z) fun e => hz (e ▸ hu)).symm
  have e₅ : G ≫ t.contraction = 0 := by
    ext u x
    by_cases hu : kept u
    swap
    · exact hG₀ hu _ x
    obtain ⟨h₃, h₄⟩ := t.comp_contraction G u
    by_cases hx : ∀ z, q z ≠ x
    · exact h₄ x hx
    obtain ⟨⟨i, o⟩, rfl⟩ := not_forall_not.1 hx
    obtain ⟨h₅, h₆, h₇⟩ := h₃ o
    obtain rfl | rfl | rfl := Triples.three i
    exacts [h₅.trans (h₁ u o _ hu (own_apply hu _)), h₆.trans (h₂ u o _ hu (own_apply hu _)), h₇]
  have e₆ : Triples.rest q ≫ t.ofRest = t.ofRest := by
    rw [Triples.ofRest, ← Category.assoc, t.rest_comp_rest]
  have e : t.ofRest = G := by
    rw [← t.comp_rest_comp_ofRest hd e₅ e₃, ← Category.assoc, e₄, e₆]
  refine ⟨G', fun u w hu => ?_, by rw [e, e₁, ← Category.assoc, e₂]⟩
  rw [show G' u w = g' u w from if_pos hu]
  exact hg' u w hu

include hk in
/-- **A projection to the states outside of triples is the retraction onto them**, and an
unsimplification goes back. -/
theorem ProjectsThenUnsimplifies.exists_toRest_comp (hd : d ≫ d = 0) {d' : N ⟶ N}
    {own : ∀ v u, (M.X v ⟶ M.X u) → Prop} {slide : ∀ w u, (N.X w ⟶ M.X u) → Prop} {homotopicToId}
    (hf : ProjectsThenUnsimplifies f d d' kept own slide homotopicToId)
    (h₁ : ∀ u o x, kept u → own (q (0, o)) u x → t.cap o ≫ x = 0)
    (h₂ : ∀ u o x, kept u → own (q (1, o)) u x → t.birth o ≫ x = 0) :
    ∃ (I : M ⟶ N) (G' : N ⟶ M), (∀ w u, if kept u then slide w u (G' w u) else G' w u = 0) ∧
      f = t.toRest ≫ I ∧ I ≫ G' = Triples.rest q ∧ d' ≫ G' = G' ≫ d ≫ t.toRest := by
  obtain ⟨g, i, g', hg, ⟨-, hi⟩, hg', hf⟩ := hf
  let G : M ⟶ M := fun v u => if kept u then g v u else 0
  let I : M ⟶ N := fun u w => if kept u then i u w else 0
  let G' : N ⟶ M := fun w u => if kept u then g' w u else 0
  have hG : ∀ {u}, kept u → ∀ v, G v u = g v u := fun hu _ => if_pos hu
  have hq : ∀ z, ¬kept (q z) := fun z h => (hk _).1 h z rfl
  have own_apply : ∀ {u}, kept u → ∀ z, own (q z) u (G (q z) u) := fun {u} hu z => by
    have := (hg u hu).2.1 (q z) fun e => hq z (e ▸ hu)
    rw [if_neg (hq z)] at this
    rwa [hG hu]
  have out : ∀ {u v}, kept u → kept v → g v u = (𝟙 M : M ⟶ M) v u := fun {u v} hu hv => by
    by_cases e : v = u
    · subst e
      exact (hg v hv).1.trans (Mat_.id_apply_self M v).symm
    · have := (hg u hu).2.1 v e
      rw [if_pos hv] at this
      exact this.trans (Mat_.id_apply_of_ne M v u e).symm
  have off : ∀ {u}, ¬kept u → ∀ {K : Mat_ C} (X : K ⟶ M) v, (X ≫ G) v u = 0 := fun hu _ _ _ =>
    Finset.sum_eq_zero fun _ _ => (congrArg (_ ≫ ·) (if_neg hu)).trans Limits.comp_zero
  have off' : ∀ {u}, ¬kept u → ∀ {K : Mat_ C} (X : K ⟶ N) v, (X ≫ G') v u = 0 := fun hu _ _ _ =>
    Finset.sum_eq_zero fun _ _ => (congrArg (_ ≫ ·) (if_neg hu)).trans Limits.comp_zero
  have e₁ : f = G ≫ I := by
    ext v w
    refine (hf v w).trans ((Finset.sum_filter _ _).trans (Finset.sum_congr rfl fun u _ => ?_))
    by_cases hu : kept u <;> simp [G, I, hu]
  have rest₀ : ∀ {x y}, ¬kept y → Triples.rest q x y = 0 := fun {x y} hy => by
    rw [rest_apply_of_kept t hk]
    exact ite_eq_right_iff.2 fun hx => Mat_.id_apply_of_ne M x y fun e => hy (e ▸ hx)
  have rest₁ : ∀ {x y}, kept x → Triples.rest q x y = (𝟙 M : M ⟶ M) x y := fun hx =>
    (rest_apply_of_kept t hk).trans (if_pos hx)
  have e₂ : I ≫ G' = Triples.rest q := by
    ext u u₁
    by_cases hu₁ : kept u₁
    swap
    · exact (off' hu₁ I u).trans (rest₀ hu₁).symm
    by_cases hu : kept u
    · exact (Finset.sum_congr rfl fun w _ => congrArg₂ (· ≫ ·) (if_pos hu) (if_pos hu₁)).trans
        (((hi u₁ hu₁).1 u hu).trans ((out hu₁ hu).trans (rest₁ hu).symm))
    · exact (Finset.sum_eq_zero fun w _ => (congrArg (· ≫ _) (if_neg hu)).trans
        Limits.zero_comp).trans ((rest_apply_of_kept t hk).trans (if_neg hu)).symm
  have e₃ : d ≫ G = G ≫ d ≫ G := by
    ext v u
    by_cases hu : kept u
    swap
    · exact (off hu d v).trans ((congrFun (congrFun (Category.assoc G d G) v) u).symm.trans
        (off hu _ v)).symm
    refine (Finset.sum_congr rfl fun z _ => congrArg (_ ≫ ·) (hG hu z)).trans
      (((hg u hu).2.2 v).trans ((Finset.sum_filter _ _).trans
        (Finset.sum_congr rfl fun u₁ _ => ?_)))
    by_cases hu₁ : kept u₁
    · exact (if_pos hu₁).trans (congrArg₂ (· ≫ ·) (hG hu₁ v).symm
        (Finset.sum_congr rfl fun z _ => congrArg (_ ≫ ·) (hG hu z).symm))
    · exact (if_neg hu₁).trans ((congrArg (· ≫ _) (if_neg hu₁)).trans Limits.zero_comp).symm
  have e₃' : d' ≫ G' = G' ≫ d ≫ G := by
    ext v u
    by_cases hu : kept u
    swap
    · exact (off' hu d' v).trans ((congrFun (congrFun (Category.assoc G' d G) v) u).symm.trans
        (off hu _ v)).symm
    refine (Finset.sum_congr rfl fun z _ => congrArg (_ ≫ ·) (if_pos hu)).trans
      (((hi u hu).2 v).trans ((Finset.sum_filter _ _).trans
        (Finset.sum_congr rfl fun u₁ _ => ?_)))
    by_cases hu₁ : kept u₁
    · exact (if_pos hu₁).trans (congrArg₂ (· ≫ ·) (if_pos hu₁).symm
        (Finset.sum_congr rfl fun z _ => congrArg (_ ≫ ·) (hG hu z).symm))
    · exact (if_neg hu₁).trans ((congrArg (· ≫ _) (if_neg hu₁)).trans Limits.zero_comp).symm
  have e₄ : Triples.rest q ≫ G = Triples.rest q := by
    ext u z
    by_cases hz : kept z
    swap
    · exact (off hz _ u).trans (rest₀ hz).symm
    obtain ⟨h₃, h₄⟩ := Triples.rest_comp_apply (q := q) G z
    by_cases hu : kept u
    · exact (h₃ u ((hk u).1 hu)).trans ((hG hz u).trans ((out hz hu).trans (rest₁ hu).symm))
    · obtain ⟨x, rfl⟩ := not_forall_not.1 fun h => hu ((hk u).2 h)
      exact (h₄ x t.injective).trans ((rest_apply_of_kept t hk).trans (if_neg hu)).symm
  have e₅ : t.contraction ≫ G = 0 := by
    ext x u
    by_cases hu : kept u
    swap
    · exact off hu _ x
    obtain ⟨h₃, h₄⟩ := t.contraction_comp G u
    by_cases hx : ∀ z, q z ≠ x
    · exact h₄ x hx
    obtain ⟨⟨i, o⟩, rfl⟩ := not_forall_not.1 hx
    obtain ⟨h₅, h₆, h₇⟩ := h₃ o
    obtain rfl | rfl | rfl := Triples.three i
    exacts [h₅, h₆.trans (h₁ u o _ hu (own_apply hu _)), h₇.trans (h₂ u o _ hu (own_apply hu _))]
  have e₆ : t.toRest ≫ Triples.rest q = t.toRest := by
    rw [Triples.toRest, Category.assoc, t.rest_comp_rest]
  have e : t.toRest = G := by
    rw [← t.toRest_comp_rest_comp hd e₅ e₃, e₄, e₆]
  refine ⟨I, G', fun w u => ?_, by rw [e, e₁], e₂, by rw [e, e₃']⟩
  by_cases hu : kept u
  · rw [if_pos hu, show G' w u = g' w u from if_pos hu]
    exact hg' w u hu
  · exact (if_neg hu).mpr (if_neg hu)

include t in
/-- A product through the summands outside of triples with one summand. -/
theorem comp_rest_comp_apply (f : N ⟶ M) (G : M ⟶ N) {v w x} (hw : ∀ z, q z ≠ w)
    (h : ∀ y, (∀ z, q z ≠ y) → y ≠ w → G y x = 0) :
    (f ≫ Triples.rest q ≫ G) v x = f v w ≫ G w x := by
  obtain ⟨h₁, h₂⟩ := Triples.rest_comp_apply (q := q) G x
  refine (Finset.sum_eq_single (f := fun y => f v y ≫ (Triples.rest q ≫ G) y x) w
    (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h).trans (congrArg (f v w ≫ ·) (h₁ w hw))
  by_cases hq : ∀ z, q z ≠ y
  · exact (congrArg (f v y ≫ ·) ((h₁ y hq).trans (h y hq hy))).trans Limits.comp_zero
  · obtain ⟨z, rfl⟩ := not_forall_not.1 hq
    exact (congrArg (f v _ ≫ ·) (h₂ z t.injective)).trans Limits.comp_zero

/-- The map between the retracts is a right inverse of the projection that an unsimplification
undoes. -/
theorem onRest_comp_rest_comp (hd : d ≫ d = 0) {Ω' : Type} [Fintype Ω'] {d' : N ⟶ N}
    {q' : Fin 3 × Ω' → N.ι} {t' : Triples d' q'} {I : M ⟶ N} {G : N ⟶ M} (hf : f = t.toRest ≫ I)
    (hI : I ≫ G = Triples.rest q) (hG : t'.toRest ≫ Triples.rest q' ≫ G = G) :
    (t.ofRest ≫ f ≫ t'.toRest) ≫ Triples.rest q' ≫ G = Triples.rest q := by
  have e := t.ofRest_comp_toRest hd
  simp only [hf, Category.assoc, hG, reassoc_of% e, hI, t.rest_comp_rest]

end Matrix

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}

section Side

variable {i i' : Bool}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c i).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c i).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c i).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c i).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c i').1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c i').1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c i').1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c i').1 T) J'}
  {u' : Fin (moveSide h a b c i').1.numCrossings × ZMod 4}

/-- A surface with minimal seams from a state without a circle to one with a circle has a disc at
that circle, and so has one back. -/
theorem exists_hasDiscAt_of_isSpanned {s z} (hu' : IsInnerDart (moveSide h a b c i').1 u')
    (hs : IsEmpty ((moveSide h a b c i).1.smoothing (holeState _ T s)).Loop)
    (hz : Nonempty ((moveSide h a b c i').1.smoothing (holeState _ T z)).Loop) :
    (∀ y : stateObject R ω (D.composite (withActive (moveSide h a b c i).1 T) J ν hJ) s ⟶
        stateObject R ω (D.composite (withActive (moveSide h a b c i').1 T) J' ν' hJ') z,
      IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' _ _ y → ∃ Y, y = DisCob.ofSurface Y ∧
        Y.HasDiscAt (inr (FurtherTheory.holeCycle D T J' ν' hJ' z u'))) ∧
    ∀ y : stateObject R ω (D.composite (withActive (moveSide h a b c i').1 T) J' ν' hJ') z ⟶
        stateObject R ω (D.composite (withActive (moveSide h a b c i).1 T) J ν hJ) s,
      IsSpannedWithMinimalSeams D T J' ν' hJ' J ν hJ _ _ y → ∃ Y, y = DisCob.ofSurface Y ∧
        Y.HasDiscAt (inl (FurtherTheory.holeCycle D T J' ν' hJ' z u')) := by
  obtain ⟨u, hu⟩ : ∃ u, IsInnerDart (moveSide h a b c i).1 u := by
    obtain ⟨h₁, h₂⟩ := isCircleTriple_cancelledState h a b c
    cases i
    exacts [h₁.circle.2.1.imp fun _ => And.left, h₂.circle.2.1.imp fun _ => And.left]
  have hr := isSimpleRing_moveSide h a b c i' hz
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨Y, e, ⟨hl, -⟩ | ⟨-, hY⟩⟩ := FurtherTheory.exists_hasDiscAt_of_isDiscSurface hu hu'
      (isInnerCircle_moveSide h a b c i) (card_loop_moveSide_le h a b c i _)
      (isInnerCircle_moveSide h a b c i') (card_loop_moveSide_le h a b c i' _)
      (isDiscSurface_of_circle (.inr hr) hy)
    · exact hs.elim hl.some
    · exact ⟨Y, e, hY⟩
  · obtain ⟨Y, e, ⟨-, hY⟩ | ⟨hl, -⟩⟩ := FurtherTheory.exists_hasDiscAt_of_isDiscSurface hu' hu
      (isInnerCircle_moveSide h a b c i') (card_loop_moveSide_le h a b c i' _)
      (isInnerCircle_moveSide h a b c i) (card_loop_moveSide_le h a b c i _)
      (isDiscSurface_of_circle (.inl hr) hy)
    · exact ⟨Y, e, hY⟩
    · exact hs.elim hl.some

end Side

variable {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c true).1 T) J'}

/-- **Simplifying and then including is a map of a third move.** -/
theorem isThirdMoveMap_of_simplifies (hω : (ω : R) ^ 2 = -1)
    {φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')}
    (hφ : SimplifiesThenIncludes (chainEntry φ)
      (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
      (fun u => IsRetractState h (holeState (moveSide h a b c false).1 T u))
      (IsRuledMultiple D T J ν hJ J ν hJ (fun p q (k : R) => IncludesTo h p q ∧ IsUnit k))
      (IsRuledMultiple D T J ν hJ J' ν' hJ' (IsSlideCoefficient h a b c ω))
      (IsHomotopicToId _)) : IsThirdMoveMap h a b c φ := by
  let L := (moveSide h a b c false).1
  let L' := (moveSide h a b c true).1
  obtain ⟨h₁, h₂⟩ := isCircleTriple_cancelledState h a b c
  obtain ⟨u, hu, -⟩ := h₁.circle.2.1
  obtain ⟨u', hu', -⟩ := h₂.circle.2.1
  obtain ⟨t, ht⟩ := FurtherTheory.exists_triples (J := J) (ν := ν) (hJ := hJ) h₁ hu R ω
  obtain ⟨t', ht'⟩ := FurtherTheory.exists_triples (J := J') (ν := ν') (hJ := hJ') h₂ hu' R ω
  obtain ⟨l₁, l₂, -⟩ := loop_triangle h a b c
  have circle : ∀ o, holeState L T (FurtherTheory.tripleJoin (cancelledState h) (1, o)) =
      cancelledState h 1 := fun o => holeState_joinState
  have top : ∀ o, holeState L T (FurtherTheory.tripleJoin (cancelledState h) (2, o)) =
      cancelledState h 2 := fun o => holeState_joinState
  obtain ⟨G, hG, e⟩ : ∃ G : statesObject R ω (D.composite (withActive L T) J ν hJ) ⟶
      statesObject R ω (D.composite (withActive L' T) J' ν' hJ'),
      (∀ v w, IsRetractState h (holeState L T v) →
        IsRuledMultiple D T J ν hJ J' ν' hJ' (IsSlideCoefficient h a b c ω) v w (G v w)) ∧
      t.ofRest ≫ statesHom φ = Triples.rest (FurtherTheory.tripleJoin (cancelledState h)) ≫ G := by
    refine SimplifiesThenIncludes.exists_ofRest_comp t (f := statesHom φ)
      (fun x => (tripleJoin_cancelledState_ne.1 x).symm) statesDiff_comp_statesDiff hφ
      (fun v o x hv hx => ?_) fun v o x hv hx => ?_
    · rcases exists_of_isRuledMultiple hx with rfl | ⟨k, y, -, hy, rfl⟩
      · exact Limits.zero_comp
      · obtain ⟨Y, rfl, hY⟩ := (exists_hasDiscAt_of_isSpanned (i := false) (i' := false) ht.inner
          (isEmpty_loop_moveSide hv).1 ((circle o).symm ▸ l₁)).1 y hy
        exact (Linear.smul_comp ..).trans (smul_eq_zero_of_right k
          (ht.comp_cap (FurtherTheory.exists_markPotential _ (D.composite _ J ν hJ).toCode.2 v) hY))
    · rcases exists_of_isRuledMultiple hx with rfl | ⟨k, y, ⟨hk | ⟨-, hk⟩, -⟩, -, rfl⟩
      · exact Limits.zero_comp
      · exact absurd ((top o).symm.trans hk) ((isRetractState_iff h _).1 hv 2)
      · exact absurd (cancelledState_injective h (a₁ := 2) (a₂ := 1) ((top o).symm.trans hk))
          (by decide)
  have top' : ∀ o, holeState L' T (FurtherTheory.tripleJoin (cancelledState h) (2, o)) =
      cancelledState h 2 := fun o => holeState_joinState
  have circle' : ∀ o, holeState L' T (FurtherTheory.tripleJoin (cancelledState h) (1, o)) =
      cancelledState h 1 := fun o => holeState_joinState
  have slide := slideState_slideState h
  have cap : ∀ v o, IsRetractState h (holeState L T v) →
      G v (FurtherTheory.tripleJoin (cancelledState h) (1, o)) ≫ t'.cap o = 0 := fun v o hv => by
    rcases exists_of_isRuledMultiple (hG v _ hv) with e | ⟨k, y, -, hy, e⟩
    · exact (congrArg (· ≫ _) e).trans Limits.zero_comp
    · obtain ⟨Y, rfl, hY⟩ := (exists_hasDiscAt_of_isSpanned (i := false) (i' := true) ht'.inner
        (isEmpty_loop_moveSide hv).1 ((circle' o).symm ▸ l₂)).1 y hy
      exact (congrArg (· ≫ _) e).trans ((Linear.smul_comp ..).trans (smul_eq_zero_of_right k
        (ht'.comp_cap (FurtherTheory.exists_markPotential _ (D.composite _ J ν hJ).toCode.2 v) hY)))
  have birth : ∀ v o, IsRetractState h (holeState L T v) →
      G v (FurtherTheory.tripleJoin (cancelledState h) (2, o)) = 0 := fun v o hv => by
    rcases exists_of_isRuledMultiple (hG v _ hv) with e | ⟨k, y, ⟨hk | ⟨-, hk⟩, -⟩, -, -⟩
    · exact e
    · exact absurd ((top' o).symm.trans hk) ((isRetractState_iff h _).1 ((slide _).2.1.2 hv) 2)
    · exact absurd (cancelledState_injective h (a₁ := 2) (a₂ := 1) ((top' o).symm.trans hk))
        (by decide)
  have core : ∀ v w, IsRetractState h (holeState L T v) → IsRetractState h (holeState L' T w) →
      (t.ofRest ≫ statesHom φ ≫ t'.toRest) v w = G v w := fun v w hv hw => by
    have e' : t.ofRest ≫ statesHom φ ≫ t'.toRest =
        Triples.rest (FurtherTheory.tripleJoin (cancelledState h)) ≫ G ≫ t'.toRest := by
      rw [← Category.assoc, e, Category.assoc]
    have h₁ := (Triples.rest_comp_apply (q := FurtherTheory.tripleJoin (cancelledState h))
      (G ≫ t'.toRest) w).1 v ((tripleJoin_cancelledState_ne.1 v).2 hv)
    have h₂ := comp_toRest_apply_eq t' G (x := v) ((tripleJoin_cancelledState_ne.2 w).2 hw)
      fun o => ⟨cap v o hv, (congrArg (· ≫ _) (birth v o hv)).trans Limits.zero_comp⟩
    exact (congrFun (congrFun e' v) w).trans (h₁.trans h₂)
  refine isThirdMoveMap_of_core ht ht' hω (fun v w hv hw hvw => (core v w hv hw).trans ?_)
    fun v w hv ho hs => ?_
  · rcases exists_of_isRuledMultiple (hG v w hv) with e | ⟨k, y, ⟨hk | ⟨-, hk⟩, -⟩, hy, -⟩
    · exact e
    · exact absurd ⟨hy.1, hk⟩ hvw
    · exact absurd hk.symm ((isRetractState_iff h _).1 hw 1)
  · rw [core v w hv (hs ▸ (slide _).2.1.2 hv)]
    have hp := showsSamePicture_slideState a b c hv
    rw [← hs] at hp
    obtain ⟨k, y, ⟨⟨-, hk, hk'⟩, hy⟩, e⟩ | ⟨h₀, -⟩ := hG v w hv
    · exact ⟨k, hk, hk', y, FurtherTheory.isSeamSurface_iff.2 ⟨hp, hy⟩, e⟩
    · obtain ⟨y, hy⟩ := (exists_isSeamSurface (R := R) (ω := ω) (J := J) (ν := ν) (hJ := hJ)
        (J' := J') (ν' := ν') (hJ' := hJ') ho hp).1
      exact absurd ⟨⟨.inl hs, IsUnit.of_mul_eq_one_right _ (normalCoefficient_inv_mul h a b c ω),
        fun _ => rfl⟩, (FurtherTheory.isSeamSurface_iff.1 hy).2⟩ (h₀ _ y)

/-- A morphism that the cylinder back undoes, up to a unit, is a multiple of the cylinder forth. -/
theorem exists_eq_smul_of_comp_eq (hω : (ω : R) ^ 2 = -1) {s z}
    {f y : stateObject R ω (D.composite (withActive _ T) J ν hJ) s ⟶
      stateObject R ω (D.composite (withActive _ T) J' ν' hJ') z}
    {y' : stateObject R ω (D.composite (withActive _ T) J' ν' hJ') z ⟶
      stateObject R ω (D.composite (withActive _ T) J ν hJ) s}
    (hy : IsSeamSurface D T J ν hJ J' ν' hJ' s z y)
    (hy' : IsSeamSurface D T J' ν' hJ' J ν hJ z s y') (hi : IsIso y') {k : Rˣ}
    (hf : f ≫ ((k : R) • y') = 𝟙 _) : ∃ l : Rˣ, f = (l : R) • y ∧
      (holeState (moveSide h a b c false).1 T s = normalState h a b c → l = k⁻¹) := by
  have hf' : (k : R) • f ≫ y' = 𝟙 _ := (Linear.comp_smul ..).symm.trans hf
  by_cases hs : holeState (moveSide h a b c false).1 T s = normalState h a b c
  · refine ⟨k⁻¹, ?_, fun _ => rfl⟩
    rw [← cancel_mono y', Linear.smul_comp, FurtherTheory.comp_eq_id_of_normalState hs hy hy',
      ← hf', smul_smul, Units.inv_mul, one_smul]
  · obtain ⟨n, hn⟩ := FurtherTheory.exists_comp_eq_pow_smul_id hω hy' hy
    have hn' := hn.trans (congrArg (· • _) (Units.val_pow_eq_pow_val ω n).symm)
    exact ⟨_, (FurtherTheory.eq_smul_of_comp_eq hi hn').2 hf', fun e => absurd e hs⟩

/-- **Projecting and then unsimplifying is a map of a third move.** -/
theorem isThirdMoveMap_of_projects (hω : (ω : R) ^ 2 = -1)
    {φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')}
    (hφ : ProjectsThenUnsimplifies (chainEntry φ)
      (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
      (statesDiff R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ'))
      (fun u => IsRetractState h (holeState (moveSide h a b c false).1 T u))
      (IsRuledMultiple D T J ν hJ J ν hJ (flip fun p q (k : R) => IncludesTo h p q ∧ IsUnit k))
      (IsRuledMultiple D T J' ν' hJ' J ν hJ (flip (IsSlideCoefficient h a b c ω⁻¹)))
      (IsHomotopicToId _)) : IsThirdMoveMap h a b c φ := by
  let L := (moveSide h a b c false).1
  let L' := (moveSide h a b c true).1
  obtain ⟨h₁, h₂⟩ := isCircleTriple_cancelledState h a b c
  obtain ⟨u, hu, -⟩ := h₁.circle.2.1
  obtain ⟨u', hu', -⟩ := h₂.circle.2.1
  obtain ⟨t, ht⟩ := FurtherTheory.exists_triples (J := J) (ν := ν) (hJ := hJ) h₁ hu R ω
  obtain ⟨t', ht'⟩ := FurtherTheory.exists_triples (J := J') (ν := ν') (hJ := hJ') h₂ hu' R ω
  obtain ⟨l₁, l₂, -⟩ := loop_triangle h a b c
  have hole : ∀ i o, holeState L T (FurtherTheory.tripleJoin (cancelledState h) (i, o)) =
      cancelledState h i := fun i o => holeState_joinState
  have hole' : ∀ i o, holeState L' T (FurtherTheory.tripleJoin (cancelledState h) (i, o)) =
      cancelledState h i := fun i o => holeState_joinState
  have slide := slideState_slideState h
  obtain ⟨I, G, hG, e, hI, hd⟩ : ∃ (I : statesObject R ω (D.composite (withActive L T) J ν hJ) ⟶
        statesObject R ω (D.composite (withActive L' T) J' ν' hJ'))
      (G : statesObject R ω (D.composite (withActive L' T) J' ν' hJ') ⟶
        statesObject R ω (D.composite (withActive L T) J ν hJ)),
      (∀ w v, if IsRetractState h (holeState L T v) then IsRuledMultiple D T J' ν' hJ' J ν hJ
        (flip (IsSlideCoefficient h a b c ω⁻¹)) w v (G w v) else G w v = 0) ∧
      statesHom φ = t.toRest ≫ I ∧
      I ≫ G = Triples.rest (FurtherTheory.tripleJoin (cancelledState h)) ∧
      statesDiff R ω _ ≫ G = G ≫ statesDiff R ω _ ≫ t.toRest := by
    refine ProjectsThenUnsimplifies.exists_toRest_comp t (f := statesHom φ)
      (fun x => (tripleJoin_cancelledState_ne.1 x).symm) statesDiff_comp_statesDiff hφ
      (fun v o x hv hx => ?_) fun v o x hv hx => ?_
    · rcases exists_of_isRuledMultiple hx with rfl | ⟨k, y, ⟨hk | ⟨-, hk⟩, -⟩, -, rfl⟩
      · exact Limits.comp_zero
      · exact absurd ((hole 0 o).symm.trans hk) ((isRetractState_iff h _).1 hv 0)
      · exact absurd (cancelledState_injective h (a₁ := 0) (a₂ := 1) ((hole 0 o).symm.trans hk))
          (by decide)
    · rcases exists_of_isRuledMultiple hx with rfl | ⟨k, y, -, hy, rfl⟩
      · exact Limits.comp_zero
      · obtain ⟨Y, rfl, hY⟩ := (exists_hasDiscAt_of_isSpanned (i := false) (i' := false) ht.inner
          (isEmpty_loop_moveSide hv).1 ((hole 1 o).symm ▸ l₁)).2 y hy
        exact (Linear.comp_smul ..).trans (smul_eq_zero_of_right k
          (ht.birth_comp (FurtherTheory.exists_markPotential _ (D.composite _ J ν hJ).toCode.2 v)
            hY))
  have back : ∀ o v, G (FurtherTheory.tripleJoin (cancelledState h) (0, o)) v = 0 ∧
      t'.birth o ≫ G (FurtherTheory.tripleJoin (cancelledState h) (1, o)) v = 0 := fun o v => by
    by_cases hv : IsRetractState h (holeState L T v)
    swap
    · have h₀ := fun w => (if_neg hv).mp (hG w v)
      exact ⟨h₀ _, (congrArg (_ ≫ ·) (h₀ _)).trans Limits.comp_zero⟩
    have hG := fun w => (if_pos hv).mp (hG w v)
    constructor
    · rcases exists_of_isRuledMultiple (hG _) with e | ⟨k, y, ⟨hk | ⟨-, hk⟩, -⟩, -, -⟩
      · exact e
      · exact absurd ((hole' 0 o).symm.trans hk) ((isRetractState_iff h _).1 ((slide _).2.1.2 hv) 0)
      · exact absurd (cancelledState_injective h (a₁ := 0) (a₂ := 1) ((hole' 0 o).symm.trans hk))
          (by decide)
    · rcases exists_of_isRuledMultiple (hG _) with e | ⟨k, y, -, hy, e⟩
      · exact (congrArg (_ ≫ ·) e).trans Limits.comp_zero
      · obtain ⟨Y, rfl, hY⟩ := (exists_hasDiscAt_of_isSpanned (i := false) (i' := true) ht'.inner
          (isEmpty_loop_moveSide hv).1 ((hole' 1 o).symm ▸ l₂)).2 y hy
        exact (congrArg (_ ≫ ·) e).trans ((Linear.comp_smul ..).trans (smul_eq_zero_of_right k
          (ht'.birth_comp (FurtherTheory.exists_markPotential _ (D.composite _ J ν hJ).toCode.2 v)
            hY)))
  have hK : t'.contraction ≫ G = 0 := by
    ext x v
    obtain ⟨h₃, h₄⟩ := t'.contraction_comp G v
    by_cases hx : ∀ z, FurtherTheory.tripleJoin (cancelledState h) z ≠ x
    · exact h₄ x hx
    obtain ⟨⟨i, o⟩, rfl⟩ := not_forall_not.1 hx
    obtain ⟨h₅, h₆, h₇⟩ := h₃ o
    obtain rfl | rfl | rfl := Triples.three i
    exacts [h₅, h₆.trans ((congrArg (_ ≫ ·) (back o v).1).trans Limits.comp_zero),
      h₇.trans (back o v).2]
  let μ := t.ofRest ≫ statesHom φ ≫ t'.toRest
  have hμ : μ ≫ Triples.rest (FurtherTheory.tripleJoin (cancelledState h)) ≫ G =
      Triples.rest (FurtherTheory.tripleJoin (cancelledState h)) :=
    onRest_comp_rest_comp t statesDiff_comp_statesDiff e hI
      (t'.toRest_comp_rest_comp statesDiff_comp_statesDiff hK hd)
  have apart : ∀ {v w}, IsRetractState h (holeState L T v) → IsRetractState h (holeState L' T w) →
      ¬(AgreesOutside L L' T v w ∧ holeState L' T w = slideState h (holeState L T v)) →
        G w v = 0 := fun {v w} hv hw hvw => by
    rcases exists_of_isRuledMultiple ((if_pos hv).mp (hG w v)) with
      e' | ⟨k, y, ⟨hk | ⟨-, hk⟩, -⟩, hy, -⟩
    · exact e'
    · exact absurd ⟨fun y => (hy.1 y).symm, hk⟩ hvw
    · exact absurd hk.symm ((isRetractState_iff h _).1 hw 1)
  have same : ∀ {v w}, IsRetractState h (holeState L T v) → AgreesOutside L L' T v w →
      holeState L' T w = slideState h (holeState L T v) → ∃ (k : Rˣ) (y' : _),
        (holeState L T v = normalState h a b c → (k : R) = normalCoefficient h a b c ω⁻¹) ∧
          IsSeamSurface D T J' ν' hJ' J ν hJ w v y' ∧ IsIso y' ∧
            ∀ u, IsRetractState h (holeState L T u) → μ u w ≫ ((k : R) • y') =
              (𝟙 (statesObject R ω (D.composite (withActive L T) J ν hJ)) :
                statesObject R ω (D.composite (withActive L T) J ν hJ) ⟶ _) u v :=
    fun {v w} hv ho hs => by
      have hp := showsSamePicture_slideState a b c hv
      rw [← hs] at hp
      obtain ⟨y, hy⟩ := (exists_isSeamSurface (R := R) (ω := ω) (J := J) (ν := ν) (hJ := hJ)
        (J' := J') (ν' := ν') (hJ' := hJ') ho hp).2
      replace hp := hy.2.1
      obtain ⟨k, y', ⟨⟨-, hk, hk'⟩, hy'⟩, e'⟩ | ⟨h₀, -⟩ := (if_pos hv).mp (hG w v)
      · refine ⟨hk.unit, y', hk', FurtherTheory.isSeamSurface_iff.2 ⟨hp, hy'⟩,
          FurtherTheory.isIso_of_isSpannedWithMinimalSeams hp.2.1 hp.2.2 hy', fun u hu => ?_⟩
        have e₁ := comp_rest_comp_apply t' μ G (v := u) (w := w) (x := v)
          ((tripleJoin_cancelledState_ne.2 w).2 (hs ▸ (slide _).2.1.2 hv)) fun z hz hne => apart hv
            ((tripleJoin_cancelledState_ne.2 z).1 hz) fun e => hne (eq_of_agreesOutside
              (fun y => (ho y).symm.trans (e.1 y)) (e.2.trans hs.symm))
        have e₂ := rest_apply_of_kept t (x := u) (y := v) fun x =>
          (tripleJoin_cancelledState_ne.1 x).symm
        exact (congrArg (μ u w ≫ ·) e').symm.trans
          (e₁.symm.trans ((congrFun (congrFun hμ u) v).trans (e₂.trans (if_pos hu))))
      · exact absurd ⟨⟨.inl hs, IsUnit.of_mul_eq_one _ (normalCoefficient_inv_mul h a b c ω),
          fun _ => rfl⟩, (FurtherTheory.isSeamSurface_iff.1 hy).2⟩ (h₀ _ y)
  refine isThirdMoveMap_of_core ht ht' hω (fun v w hv hw hvw => ?_) fun v w hv ho hs => ?_
  · let x := joinState L T (slideState h (holeState L' T w)) (outsideState L' T w)
    have hx : holeState L T x = slideState h (holeState L' T w) := holeState_joinState
    have hxr : IsRetractState h (holeState L T x) := hx ▸ (slide _).2.1.2 hw
    have ho : AgreesOutside L L' T x w := congrFun outsideState_joinState
    have hs : holeState L' T w = slideState h (holeState L T x) := hx ▸ (slide _).1.symm
    obtain ⟨k, y', -, -, hi, e'⟩ := same hxr ho hs
    have := isIso_unit_smul k y'
    exact Limits.zero_of_comp_mono ((k : R) • y')
      ((e' v hv).trans (Mat_.id_apply_of_ne _ _ _ fun e => hvw ⟨e ▸ ho, e ▸ hs⟩))
  · obtain ⟨k, y', hk, hy', hi, e'⟩ := same hv ho hs
    have hp := showsSamePicture_slideState a b c hv
    rw [← hs] at hp
    obtain ⟨y, hy⟩ := (exists_isSeamSurface (R := R) (ω := ω) (J := J) (ν := ν) (hJ := hJ)
      (J' := J') (ν' := ν') (hJ' := hJ') ho hp).1
    obtain ⟨l, hl, hl'⟩ :=
      exists_eq_smul_of_comp_eq hω hy hy' hi ((e' v hv).trans (Mat_.id_apply_self _ _))
    refine ⟨l, l.isUnit, fun e => ?_, y, hy, hl⟩
    rw [hl' e]
    exact Units.inv_eq_of_mul_eq_one_right ((congrArg (· * _) (hk e)).trans
      (normalCoefficient_inv_mul h a b c ω))

/-- **A chain map that simplifies one side and unsimplifies to the other is a map of a third
move.** -/
theorem isThirdMoveMap_of_retract (hω : (ω : R) ^ 2 = -1)
    {φ φ₀ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')} (H : Nonempty (Homotopy φ φ₀))
    (hφ : if triangleCircle (heights h) (apex h) then
        ProjectsThenUnsimplifies (chainEntry φ₀)
          (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
          (statesDiff R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ'))
          (fun u => IsRetractState h (holeState (moveSide h a b c false).1 T u))
          (IsRuledMultiple D T J ν hJ J ν hJ (flip fun p q (k : R) => IncludesTo h p q ∧ IsUnit k))
          (IsRuledMultiple D T J' ν' hJ' J ν hJ (flip (IsSlideCoefficient h a b c ω⁻¹)))
          (IsHomotopicToId _)
      else SimplifiesThenIncludes (chainEntry φ₀)
        (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
        (fun u => IsRetractState h (holeState (moveSide h a b c false).1 T u))
        (IsRuledMultiple D T J ν hJ J ν hJ (fun p q (k : R) => IncludesTo h p q ∧ IsUnit k))
        (IsRuledMultiple D T J ν hJ J' ν' hJ' (IsSlideCoefficient h a b c ω))
        (IsHomotopicToId _)) : IsThirdMoveMap h a b c φ := by
  have : IsThirdMoveMap h a b c φ₀ := by
    split_ifs at hφ
    exacts [isThirdMoveMap_of_projects hω hφ, isThirdMoveMap_of_simplifies hω hφ]
  obtain ⟨-, ψ, K, hψ⟩ := this
  exact ⟨hω, ψ, ⟨H.some.trans K.some⟩, hψ⟩

end ClarkMorrisonWalker
