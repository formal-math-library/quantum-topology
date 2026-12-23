import Canon.HigherCat.HoCat
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.SegalAssoc
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Morphisms of the homotopy category of a Segal space

When the levels `X_{m, 0, …, 0}` of an (n+1)-uple simplicial space form a Segal space, two
composable classes of arrows have one composite, composition is associative and unital, and so
the morphisms of the homotopy category are single arrows, for `n = 0` up to their path component.
Objects joined by an edge are isomorphic there. These facts feed the construction of structure
on homotopy categories.

## Main results

* `HigherCat.hoCat.exists_homMk_eq`: every morphism is the class of an arrow.
* `HigherCat.hoCat.π₀_mk_eq_of_homMk_eq`: equal classes come from one path component.
* `HigherCat.hoCat.nonempty_iso_of_edge`: an edge between objects gives an isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

namespace SegalComposition

variable {Y : SimplicialObject SSet.{u}}

/-- The Segal square at level `2` has the faces as its sides. -/
theorem isHomotopyPullback_face (h : IsSegalSpace Y) :
    IsHomotopyPullback (Y.δ (2 : Fin 3)) (Y.δ (0 : Fin 3)) (Y.δ (0 : Fin 2)) (Y.δ (1 : Fin 2)) := by
  have e₁ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    ext i; fin_cases i <;> rfl
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    ext i; fin_cases i <;> rfl
  have e₃ : SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) = SimplexCategory.δ 0 := by
    ext i; fin_cases i; rfl
  have e₄ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext i; fin_cases i; rfl
  have h11 := h.2 1 1
  rw [e₁, e₂, e₃, e₄] at h11
  exact h11

/-- Composable classes of arrows of a Segal space have exactly one composite. -/
theorem existsUnique (h : IsSegalSpace Y) {x y z : (Y _⦋0⦌) _⦋0⦌}
    (a : SSet.π₀ (mapSpace Y x y)) (b : SSet.π₀ (mapSpace Y y z)) :
    ∃! c : SSet.π₀ (mapSpace Y x z), IsComposite Y a b c := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  exact existsUnique_exists_π₀_mk_app_eq (compSpace.first Y x y z) (compSpace.second Y x y z)
    (compSpace.composite Y x y z)
    (isWeakEquivalence_lift_hoPullback_map_δ Y (isHomotopyPullback_face h).isWeakEquivalence_lift
      _ _ _ _).bijective_mapπ₀ a b

/-- Composition of classes of arrows of a Segal space is associative. -/
theorem assoc (h : IsSegalSpace Y) {x y z t : (Y _⦋0⦌) _⦋0⦌}
    {a : SSet.π₀ (mapSpace Y x y)} {b : SSet.π₀ (mapSpace Y y z)}
    {c : SSet.π₀ (mapSpace Y z t)} {ab : SSet.π₀ (mapSpace Y x z)}
    {bc : SSet.π₀ (mapSpace Y y t)} {abc : SSet.π₀ (mapSpace Y x t)}
    (hab : IsComposite Y a b ab) (habc : IsComposite Y ab c abc) (hbc : IsComposite Y b c bc) :
    IsComposite Y a bc abc := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have := h.1 3
  obtain ⟨s, rfl, rfl, rfl⟩ := hbc
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨c₃, c₁, c₂, e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ :=
    exists_faces_of_edge_of_triangle Y x y z t (h.2 1 2) p s
  have h₃ := (existsUnique h _ _).unique (⟨c₃, e₁, e₂, rfl⟩ : IsComposite Y _ _ _) hab
  have h₁ := (existsUnique h _ _).unique
    (⟨c₁, e₃.trans h₃, e₄, rfl⟩ : IsComposite Y _ _ _) habc
  exact ⟨c₂, e₅, e₆, e₇.trans h₁⟩

/-- Identity arrows are left units. -/
theorem id_left (h : IsSegalSpace Y) {x y : (Y _⦋0⦌) _⦋0⦌} (a : SSet.π₀ (mapSpace Y x y)) :
    IsComposite Y (SSet.π₀.mk (mapSpace.idPoint Y x)) a a := by
  have := h.1 0
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨t, h₁, h₂, h₃⟩ : ∃ t : (compSpace Y x x y) _⦋0⦌,
      SSet.π₀.mk ((compSpace.first Y x x y).app (op ⦋0⦌) t) =
          SSet.π₀.mk (mapSpace.idPoint Y x) ∧
        (compSpace.second Y x x y).app (op ⦋0⦌) t = p ∧
        (compSpace.composite Y x x y).app (op ⦋0⦌) t = p :=
    exists_app_hoPullback_map_eq_of_σ_zero Y _ _ _ _ _ _ (mapSpace.idPoint_comm Y x) p
  exact ⟨t, h₁, congrArg SSet.π₀.mk h₂, congrArg SSet.π₀.mk h₃⟩

/-- Identity arrows are right units. -/
theorem id_right (h : IsSegalSpace Y) {x y : (Y _⦋0⦌) _⦋0⦌} (a : SSet.π₀ (mapSpace Y x y)) :
    IsComposite Y a (SSet.π₀.mk (mapSpace.idPoint Y y)) a := by
  have := h.1 0
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨t, h₁, h₂, h₃⟩ : ∃ t : (compSpace Y x y y) _⦋0⦌,
      (compSpace.first Y x y y).app (op ⦋0⦌) t = p ∧
        SSet.π₀.mk ((compSpace.second Y x y y).app (op ⦋0⦌) t) =
          SSet.π₀.mk (mapSpace.idPoint Y y) ∧
        (compSpace.composite Y x y y).app (op ⦋0⦌) t = p :=
    exists_app_hoPullback_map_eq_of_σ_one Y _ _ _ _ _ _ (mapSpace.idPoint_comm Y y) p
  exact ⟨t, congrArg SSet.π₀.mk h₁, h₂, congrArg SSet.π₀.mk h₃⟩

end SegalComposition

variable {n : ℕ}

/-- The slice in the first direction at the zero multi-index is the simplicial space of the levels
`X_{m, 0, …, 0}`. -/
theorem slice_first_eq_zeroSlice (X : NUpleSimplicialSpace.{u} (n + 1)) :
    X.slice 0 (zeroIndex (n + 1)) = X.zeroSlice := by
  have e : sliceFunctor 0 (zeroIndex (n + 1)) =
      Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n := by
    refine Functor.pi_ext _ _ fun i => ?_
    refine Fin.cases rfl (fun i => ?_) i
    show (if i.succ = 0 then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj ⦋0⦌) = _
    rw [if_neg (Fin.succ_ne_zero i)]
    rfl
  show (sliceFunctor 0 (zeroIndex (n + 1))).op ⋙ X = _
  rw [e]
  rfl

/-- Objects joined by an edge are equivalent. -/
theorem isEquivalentObj_of_nonempty_edge : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n)
    {x y : X.Obj}, Nonempty (SSet.Edge x y) → IsEquivalentObj X x y
  | 0, _, _, _, ⟨e⟩ => SSet.π₀.sound e
  | n + 1, X, x, y, ⟨e⟩ => by
    obtain ⟨f, g, t, t', h1, h2, h3, h4, h5, ⟨e'⟩⟩ := exists_inverse_arrows_of_edge X.zeroSlice
      (e.map (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))
    refine ⟨Quot.mk _ f, Quot.mk _ g, ⟨t, ?_, ?_, ?_⟩, ⟨t', ?_, ?_, ?_⟩⟩
    · exact congrArg (Quot.mk _) h1
    · exact congrArg (Quot.mk _) h2
    · exact congrArg (Quot.mk _) (h3.trans (X.idHom_eq_idPoint x).symm)
    · exact congrArg (Quot.mk _) h4
    · exact congrArg (Quot.mk _) h5
    · exact Quot.sound (isEquivalentObj_of_nonempty_edge (X.homSpace y y)
        ⟨(X.idHom_eq_idPoint y) ▸ e'⟩)

variable {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Objects joined by an edge are isomorphic in the homotopy category. -/
theorem hoCat.nonempty_iso_of_edge {x y : X.Obj} (e : SSet.Edge x y) :
    Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ :=
    isEquivalentObj_of_nonempty_edge X ⟨e⟩
  refine ⟨⟨hoCat.homMk (objMap (X.compFirst x y x) t),
    hoCat.homMk (objMap (X.compSecond x y x) t), ?_, ?_⟩⟩
  · rw [hoCat.homMk_comp, hoCat.homMk_congr h3, hoCat.homMk_idHom]
  · rw [hoCat.homMk_congr (h2.trans h1'.symm), hoCat.homMk_congr (h1.trans h2'.symm),
      hoCat.homMk_comp, hoCat.homMk_congr h3', hoCat.homMk_idHom]

/-- Arrows in one path component have the same class. -/
theorem hoCat.class_eq_of_π₀_mk_eq {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (h : (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) =
      SSet.π₀.mk b) :
    (Quot.mk (IsEquivalentObj (X.homSpace x y)) a) = Quot.mk _ b :=
  congrArg (SSet.π₀.lift
    (fun c : (X.homSpace x y).Obj => Quot.mk (IsEquivalentObj (X.homSpace x y)) c)
    (fun _ _ e => Quot.sound (isEquivalentObj_of_nonempty_edge (X.homSpace x y) ⟨e⟩))) h

/-- Every morphism of the homotopy category of a Segal space is the class of an arrow. -/
theorem hoCat.exists_homMk_eq (h : IsSegalSpace X.zeroSlice) {x y : X.Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) : ∃ a : (X.homSpace x y).Obj, hoCat.homMk a = f := by
  refine (hoCat.exists_eq_homMk (fun p q r u v => ?_) f).imp fun _ h => h.symm
  obtain ⟨a, rfl⟩ := Quot.exists_rep u
  obtain ⟨b, rfl⟩ := Quot.exists_rep v
  obtain ⟨w, ⟨t, h1, h2, -⟩, -⟩ := SegalComposition.existsUnique h
    (x := X.objZero p) (y := X.objZero q) (z := X.objZero r) (SSet.π₀.mk a) (SSet.π₀.mk b)
  exact ⟨t, hoCat.class_eq_of_π₀_mk_eq h1, hoCat.class_eq_of_π₀_mk_eq h2⟩

/-- In the homotopy category of a Segal space equal classes come from arrows in one path
component: the category acts by composition on the components of the spaces of arrows out of a
fixed object. -/
theorem hoCat.π₀_mk_eq_of_homMk_eq {X : NUpleSimplicialSpace.{u} 1}
    (h : IsSegalSpace X.zeroSlice) {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (hab : hoCat.homMk a = hoCat.homMk b) :
    (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) =
      SSet.π₀.mk b := by
  classical
  let comp : ∀ {p q r : X.Obj}, SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q)) →
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero q) (X.objZero r)) →
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero r)) := fun u v =>
    (SegalComposition.existsUnique h u v).choose
  have spec : ∀ {p q r : X.Obj}
      (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q)))
      (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero q) (X.objZero r))),
      IsComposite X.zeroSlice u v (comp u v) := fun u v =>
    (SegalComposition.existsUnique h u v).choose_spec.1
  have eq : ∀ {p q r : X.Obj}
      {u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q))}
      {v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero q) (X.objZero r))}
      {w : SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero r))},
      IsComposite X.zeroSlice u v w → w = comp u v := fun {_ _ _ u v _} hw =>
    (SegalComposition.existsUnique h u v).unique hw (spec u v)
  let cl : ∀ {p q : X.Obj}, Quot (IsEquivalentObj (X.homSpace p q)) →
      SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q)) :=
    Quot.lift (fun c => SSet.π₀.mk c) fun _ _ hc => hc
  let act : hoCat X ⥤ Type u :=
    hoCat.lift (fun q => SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero q)))
      (fun q r c => ↾(fun w => comp w (cl c)))
      (fun q => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        have hw := SegalComposition.id_right h w
        rw [← idHom_eq_idPoint] at hw
        exact (eq hw).symm)
      (fun p q r t => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        exact eq (SegalComposition.assoc h (spec w _) (spec _ _) ⟨t, rfl, rfl, rfl⟩))
  have key : ∀ c : (X.homSpace x y).Obj,
      act.map (hoCat.homMk c) (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))) =
        (SSet.π₀.mk c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) := fun c =>
    (types_congr_hom (hoCat.lift_map_homMk _ _ _ _ c) _).trans
      (eq (SegalComposition.id_left h (SSet.π₀.mk c))).symm
  exact (key a).symm.trans ((types_congr_hom (congrArg act.map hab) _).trans (key b))

end HigherCat
