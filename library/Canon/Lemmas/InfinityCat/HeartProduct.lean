import Canon.Lemmas.InfinityCat.HeartSimple

/-!
# Simple objects of the heart of a product

Let the homotopy category of a stable ∞-category be the product of those of its parts.  Then an
object is zero, or left orthogonal to a class given on the parts, if its parts are.  So an object of
the heart of a t-structure given on the parts is simple if one part is simple and the others are
zero.

## Main results

* `InfinityCat.mem_leftOrthogonal_iff_of_pi'`: the left orthogonal of a product;
* `InfinityCat.isSimpleIn_of_pi'`: the simple objects of its heart.
-/

universe u

open CategoryTheory Limits SSet Simplicial SatakeTheory

noncomputable section

namespace InfinityCat

/-- The left orthogonal is closed under isomorphisms. -/
theorem mem_leftOrthogonal_of_iso {C : SSet.{u}} {Q : Set (C _⦋0⦌)} {x y : C _⦋0⦌}
    (e : hoObj x ≅ hoObj y) (h : x ∈ leftOrthogonal C Q) : y ∈ leftOrthogonal C Q :=
  fun a ha b hb => ⟨fun _ _ => (cancel_epi e.hom).1 ((h a ha b hb).elim _ _)⟩

variable {I : Type*} {C : SSet.{u}} {D : I → SSet.{u}} (hC : IsStableCategory C)
  (hD : ∀ i, IsStableCategory (D i)) {w : ∀ i, C ⟶ D i}
  (he : (Functor.pi' fun i => StableHomotopy.map hC (hD i) (w i)).IsEquivalence)

include he

/-- A family of maps between the parts of two objects is that of a map. -/
theorem exists_map_eq_of_pi' {x y : C _⦋0⦌}
    (f : ∀ i, stableObj (hD i) ((w i).app _ x) ⟶ stableObj (hD i) ((w i).app _ y)) :
    ∃ g : stableObj hC x ⟶ stableObj hC y,
      ∀ i, (StableHomotopy.map hC (hD i) (w i)).map g = f i :=
  have ⟨g, hg⟩ := (Functor.pi' fun i => StableHomotopy.map hC (hD i) (w i)).map_surjective
    (X := stableObj hC x) (Y := stableObj hC y) f
  ⟨g, congrFun hg⟩

/-- Maps with the same parts are equal. -/
theorem map_ext_of_pi' {x y : C _⦋0⦌} {f g : stableObj hC x ⟶ stableObj hC y}
    (h : ∀ i, (StableHomotopy.map hC (hD i) (w i)).map f =
      (StableHomotopy.map hC (hD i) (w i)).map g) : f = g :=
  (Functor.pi' fun i => StableHomotopy.map hC (hD i) (w i)).map_injective (funext h)

/-- A map is an isomorphism if its parts are. -/
theorem isIso_of_pi' {x y : C _⦋0⦌} (f : stableObj hC x ⟶ stableObj hC y)
    (h : ∀ i, IsIso ((StableHomotopy.map hC (hD i) (w i)).map f)) : IsIso f :=
  have : IsIso ((Functor.pi' fun i => StableHomotopy.map hC (hD i) (w i)).map f) :=
    (CategoryTheory.isIso_pi_iff _).2 h
  isIso_of_reflects_iso f (Functor.pi' fun i => StableHomotopy.map hC (hD i) (w i))

/-- An object of a part is the part of an object whose other parts are zero. -/
theorem exists_part_iso (i : I) (y : (D i) _⦋0⦌) : ∃ x : C _⦋0⦌,
    Nonempty (stableObj (hD i) ((w i).app _ x) ≅ stableObj (hD i) y) ∧
      ∀ j ≠ i, IsZeroVertex (D j) ((w j).app _ x) := by
  classical
  have hz j := (hD j).exists_zero
  choose z hz using hz
  let F := Functor.pi' fun i => StableHomotopy.map hC (hD i) (w i)
  let Y : ∀ j, StableHomotopy (hD j) :=
    Function.update (fun j => stableObj (hD j) (z j)) i (stableObj (hD i) y)
  obtain ⟨x, hx⟩ := exists_stableObj_eq (F.objPreimage Y)
  have e := CategoryTheory.Pi.isoApp (eqToIso (congrArg F.obj hx) ≪≫ F.objObjPreimageIso Y)
  refine ⟨x, ⟨e i ≪≫ eqToIso (Function.update_self i _ _)⟩, fun j hj => ?_⟩
  have := (hD j).quasicategory
  exact isZeroVertex_of_iso (e j ≪≫ eqToIso (Function.update_of_ne hj _ _)).symm (hz j)

/-- An object is zero if its parts are. -/
theorem isZeroVertex_iff_of_pi' {x : C _⦋0⦌} :
    IsZeroVertex C x ↔ ∀ i, IsZeroVertex (D i) ((w i).app _ x) := by
  have key {y : C _⦋0⦌} (h : ∀ i, IsZeroVertex (D i) ((w i).app _ y)) : IsZeroVertex C y :=
    (FurtherTheory.isZeroVertex_iff_isZero hC).2 ((IsZero.iff_id_eq_zero (stableObj hC y)).2
      (map_ext_of_pi' hC hD he fun i =>
        ((FurtherTheory.isZeroVertex_iff_isZero (hD i)).1 (h i)).eq_of_src _ _))
  refine ⟨fun h i => ?_, key⟩
  obtain ⟨z, hz⟩ := (hD i).exists_zero
  obtain ⟨y, ⟨e⟩, hy⟩ := exists_part_iso hC hD he i z
  have hy i' : IsZeroVertex (D i') ((w i').app _ y) := by
    have := (hD i').quasicategory
    obtain rfl | hi := eq_or_ne i' i
    exacts [isZeroVertex_of_iso e.symm hz, hy i' hi]
  have := (hD i).quasicategory
  exact isZeroVertex_of_iso ((StableHomotopy.map hC (hD i) (w i)).mapIso
    (((FurtherTheory.isZeroVertex_iff_isZero hC).1 (key hy)).iso
      ((FurtherTheory.isZeroVertex_iff_isZero hC).1 h))) (hy i)

variable {Q : Set (C _⦋0⦌)} {P : ∀ i, Set ((D i) _⦋0⦌)} (hQ : ∀ x, x ∈ Q ↔ ∀ i, (w i).app _ x ∈ P i)
  (hP : ∀ i {x y}, (stableObj (hD i) x ≅ stableObj (hD i) y) → x ∈ P i → y ∈ P i)
  (h₀ : ∀ i x, IsZeroVertex (D i) x → x ∈ P i)
  (hs : ∀ i {x y}, IsSuspension C x y → IsSuspension (D i) ((w i).app _ x) ((w i).app _ y))

include hQ hP h₀ hs

/-- The left orthogonal of a product is the product of the left orthogonals. -/
theorem mem_leftOrthogonal_iff_of_pi' {x : C _⦋0⦌} :
    x ∈ leftOrthogonal C Q ↔ ∀ i, (w i).app _ x ∈ leftOrthogonal (D i) (P i) := by
  classical
  refine ⟨fun h i b hb b' hb' => ⟨fun f g => ?_⟩, fun h b hb b' hb' => ⟨fun f g =>
    map_ext_of_pi' hC hD he fun i => (h i _ ((hQ b).1 hb i) _ (hs i hb')).elim _ _⟩⟩
  obtain ⟨c', ⟨e⟩, hc'⟩ := exists_part_iso hC hD he i b'
  obtain ⟨c, hc⟩ := exists_isSuspension hC c'
  have hcQ : c ∈ Q := (hQ c).2 fun j => by
    obtain ⟨e₁⟩ := nonempty_stableObj_iso (hD j) (hs j hc)
    by_cases hj : j = i
    · subst hj
      obtain ⟨e₂⟩ := nonempty_stableObj_iso (hD j) hb'
      exact hP j (e₂.symm ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e.symm ≪≫ e₁) hb
    · have hj := (FurtherTheory.isZeroVertex_iff_isZero (hD j)).1 (hc' j hj)
      exact h₀ j _ ((FurtherTheory.isZeroVertex_iff_isZero (hD j)).2
        (((shiftFunctor (StableHomotopy (hD j)) (1 : ℤ)).map_isZero hj).of_iso e₁.symm))
  let z j : stableObj (hD j) ((w j).app _ x) ⟶ stableObj (hD j) ((w j).app _ c') := 0
  obtain ⟨f', hf'⟩ := exists_map_eq_of_pi' hC hD he (Function.update z i (f ≫ e.inv))
  obtain ⟨g', hg'⟩ := exists_map_eq_of_pi' hC hD he (Function.update z i (g ≫ e.inv))
  have hi := (hf' i).symm.trans ((congrArg (StableHomotopy.map hC (hD i) (w i)).map
    ((h c hcQ c' hc).elim f' g')).trans (hg' i))
  rw [Function.update_self, Function.update_self] at hi
  exact (cancel_mono e.inv).1 hi

/-- **An object of the heart of a product is simple** if one part of it is simple and the others are
zero. -/
theorem isSimpleIn_of_pi' {x : C _⦋0⦌} {i : I}
    (hx : IsSimpleIn (D i) (coconnectiveHeart (D i) (P i)) ((w i).app _ x))
    (hx₀ : ∀ j ≠ i, IsZeroVertex (D j) ((w j).app _ x)) :
    IsSimpleIn C (coconnectiveHeart C Q) x := by
  classical
  let E j := StableHomotopy.map hC (hD j) (w j)
  have hzero {j} {y : (D j) _⦋0⦌} : IsZeroVertex (D j) y ↔ IsZero (stableObj (hD j) y) :=
    FurtherTheory.isZeroVertex_iff_isZero (hD j)
  have horth {x} := mem_leftOrthogonal_iff_of_pi' hC hD he hQ hP h₀ hs (x := x)
  have key {y : C _⦋0⦌} (hy : (w i).app _ y ∈ coconnectiveHeart (D i) (P i))
      (hy₀ : ∀ j ≠ i, IsZeroVertex (D j) ((w j).app _ y)) : y ∈ coconnectiveHeart C Q := by
    refine ⟨horth.2 fun j => ?_, (hQ y).2 fun j => ?_⟩ <;> obtain rfl | hj := eq_or_ne j i
    · exact hy.1
    · exact fun _ _ _ _ => ⟨(hzero.1 (hy₀ j hj)).eq_of_src⟩
    · exact hy.2
    · exact h₀ j _ (hy₀ j hj)
  refine ⟨key hx.1 hx₀, fun m hm (f : stableObj hC m ⟶ stableObj hC x) (hf : ∀ y ∈
    coconnectiveHeart C Q, Function.Injective fun g : stableObj hC y ⟶ stableObj hC m => g ≫ f) =>
      (?_ : IsIso f ↔ _)⟩
  have hm₀ j (hj : j ≠ i) : IsZero (stableObj (hD j) ((w j).app _ m)) := by
    obtain ⟨ε, hε⟩ := exists_map_eq_of_pi' hC hD he (x := m) (y := m)
      (Function.update (fun _ => 0) i (𝟙 _))
    have h : ε = 𝟙 _ := hf m hm <| map_ext_of_pi' hC hD he fun l => by
      obtain rfl | hl := eq_or_ne l i
      · simp only [Functor.map_comp, hε, Function.update_self, CategoryTheory.Functor.map_id]
        rfl
      · exact (hzero.1 (hx₀ l hl)).eq_of_tgt _ _
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have := hε j
    rw [h, Function.update_of_ne hj] at this
    exact ((E j).map_id _).symm.trans this
  have hi : (w i).app _ m ∈ coconnectiveHeart (D i) (P i) := ⟨horth.1 hm.1 i, (hQ m).1 hm.2 i⟩
  have hmono y (hy : y ∈ coconnectiveHeart (D i) (P i)) : Function.Injective
      fun g : stableObj (hD i) y ⟶ stableObj (hD i) ((w i).app _ m) => g ≫ (E i).map f := by
    intro g h hgh
    obtain ⟨a, ⟨e⟩, ha⟩ := exists_part_iso hC hD he i y
    obtain ⟨g', hg⟩ := exists_map_eq_of_pi' hC hD he (x := a) (y := m)
      (Function.update (fun _ => 0) i (e.hom ≫ g))
    obtain ⟨h', hh⟩ := exists_map_eq_of_pi' hC hD he (x := a) (y := m)
      (Function.update (fun _ => 0) i (e.hom ≫ h))
    have hgh' : g' = h' := hf a (key ⟨mem_leftOrthogonal_of_iso e.symm hy.1,
      hP i e.symm hy.2⟩ ha) <| map_ext_of_pi' hC hD he fun l => by
        obtain rfl | hl := eq_or_ne l i
        · simp only [Functor.map_comp, hg, hh, Function.update_self]
          exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hgh).trans
            (Category.assoc _ _ _).symm)
        · exact (hzero.1 (ha l hl)).eq_of_src _ _
    have hi := (hg i).symm.trans ((congrArg (E i).map hgh').trans (hh i))
    rw [Function.update_self, Function.update_self] at hi
    exact (cancel_epi e.hom).1 hi
  have hiso : IsIso f ↔ IsIso ((E i).map f) := ⟨fun _ => inferInstance, fun h =>
    isIso_of_pi' hC hD he f fun l => by
      obtain rfl | hl := eq_or_ne l i
      · exact h
      · exact (hm₀ l hl).isIso (hzero.1 (hx₀ l hl)) _⟩
  refine hiso.trans ((hx.2 _ hi ((E i).map f) hmono).trans (not_congr ⟨fun h => ?_, fun h =>
    (isZeroVertex_iff_of_pi' hC hD he).1 h i⟩))
  refine (isZeroVertex_iff_of_pi' hC hD he).2 fun j => ?_
  obtain rfl | hj := eq_or_ne j i
  exacts [h, hzero.2 (hm₀ j hj)]

end InfinityCat
