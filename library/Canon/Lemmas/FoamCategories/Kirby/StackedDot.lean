/-
A dot on straight strands stacked with a smoothing.
-/
import Canon.Lemmas.FoamCategories.Kirby.BoundaryDot
import Canon.Lemmas.FoamCategories.Kirby.ShiftCarrier
import Canon.Lemmas.FoamCategories.Kirby.StackPentagon

/-!
# A dot on straight strands next to a smoothing

A dot at a port of a factor of a stack that leads outside is the dot at that outer point.  So a
dot on straight strands below or above a smoothing is the dot at the corresponding boundary point
of the smoothing, moved by the shift of the strands.

## Main results

* `FoamCat.stackDot_dotAt_lower`, `FoamCat.stackDot_dotAt_upper`: outer ports of a stack.
* `FoamCat.stackMap_strandDot_below`, `FoamCat.stackMap_strandDot_above`: straight strands.
-/

open CategoryTheory BarNatan
open TemperleyLiebB (Diagram)

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c : ℕ}

/-- A dot at an outer port of the lower of two stacked smoothings. -/
theorem stackDot_dotAt_lower (X : ShiftedDotted k (b + c)) (Y : ShiftedDotted k (a + b))
    {q : Fin (a + c)} {p : Fin (a + b)}
    (h : (stackArcs a b c).pair (Sum.inl q) = Sum.inr ⟨1, p⟩) :
    stackDot (DottedCobordism.id X.smoothing) (dotAt Y.smoothing (Sum.inl p)) =
      dotAt (stackObj X Y).smoothing (Sum.inl q) := by
  let O : ∀ i, Smoothing (stackSizes a b c i) := fun i => (stackSlots X Y i).smoothing
  refine Eq.trans (congrArg (stackArcs a b c).dotMap (funext fun j => ?_))
    (dotMap_dotInHole (stackArcs a b c) (isDrawable_stackArcs a b c) O (i := (1 : Fin 2))
      (p := Sum.inl p) (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Sum.inl q, rfl,
        (congrArg ((stackArcs a b c).endVertex O O) h).symm⟩))))
  match j with
  | ⟨0, _⟩ => exact (dotInHole_of_ne O (show (0 : Fin 2) ≠ 1 by decide) (Sum.inl p)).symm
  | ⟨1, _⟩ => exact (dotInHole_self O (1 : Fin 2) (Sum.inl p)).symm

/-- A dot at an outer port of the upper of two stacked smoothings. -/
theorem stackDot_dotAt_upper (X : ShiftedDotted k (b + c)) (Y : ShiftedDotted k (a + b))
    {q : Fin (a + c)} {p : Fin (b + c)}
    (h : (stackArcs a b c).pair (Sum.inl q) = Sum.inr ⟨0, p⟩) :
    stackDot (dotAt X.smoothing (Sum.inl p)) (DottedCobordism.id Y.smoothing) =
      dotAt (stackObj X Y).smoothing (Sum.inl q) := by
  let O : ∀ i, Smoothing (stackSizes a b c i) := fun i => (stackSlots X Y i).smoothing
  refine Eq.trans (congrArg (stackArcs a b c).dotMap (funext fun j => ?_))
    (dotMap_dotInHole (stackArcs a b c) (isDrawable_stackArcs a b c) O (i := (0 : Fin 2))
      (p := Sum.inl p) (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Sum.inl q, rfl,
        (congrArg ((stackArcs a b c).endVertex O O) h).symm⟩))))
  match j with
  | ⟨0, _⟩ => exact (dotInHole_self O (0 : Fin 2) (Sum.inl p)).symm
  | ⟨1, _⟩ => exact (dotInHole_of_ne O (show (1 : Fin 2) ≠ 0 by decide) (Sum.inl p)).symm

/-- Equal fillings of the holes give classes that differ by a renaming. -/
theorem homMk_dotMap_of_eq {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {n : ℕ}
    (D : ArcDiagram ι ks n) {O O' : ∀ i, Smoothing (ks i)} (h : O = O')
    {C : ∀ i, DottedCobordism (O i) (O' i)} {C₀ : ∀ i, DottedCobordism (O i) (O i)}
    (hC : ∀ i, HEq (C i) (C₀ i)) :
    Cob3Dotl.homMk k (D.dotMap C) = Cob3Dotl.homMk k (D.dotMap C₀) ≫
      eqToHom (congrArg (fun F => Cob3Dotl.of k (D.smoothing F)) h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id, show C = C₀ from funext fun i => eq_of_heq (hC i)]

/-- Stacks of renamings are renamings. -/
theorem stackMap_eqToHom {X X' : ShiftedDotted k (b + c)} {Y Y' : ShiftedDotted k (a + b)}
    (h : X = X') (h' : Y = Y') :
    stackMap (eqToHom h) (eqToHom h') = eqToHom (congrArg₂ stackObj h h') := by
  subst h h'
  exact stackMap_id X Y

/-- The slots of moved factors are renamed. -/
theorem stackSlotsShiftByIso_hom (s t : ℤ) (X : ShiftedDotted k (b + c))
    (Y : ShiftedDotted k (a + b)) :
    ∃ h, (stackSlotsShiftByIso s t X Y).hom = eqToHom h := by
  have key : ∀ {F G : ∀ i, ShiftedDotted k (stackSizes a b c i)} (h : F = G) (i : Fin 2),
      (eqToHom h : F ⟶ G) i = eqToHom (congrFun h i) := by
    rintro F _ rfl i
    rfl
  refine ⟨funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl, funext fun i => ?_⟩
  refine Eq.trans ?_ (key _ i).symm
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- A renaming before a morphism that is one up to renaming. -/
theorem forget_map_comp_renaming {n : ℕ} {X Y Z : ShiftedDotted k n} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h} {W : Cob3Dotl k n} {h'} {u : W ⟶ (ShiftedDotted.forget k n).obj Z}
    (hf : (ShiftedDotted.forget k n).map f = eqToHom h)
    (hg : (ShiftedDotted.forget k n).map g = eqToHom h' ≫ u) :
    (ShiftedDotted.forget k n).map (f ≫ g) = eqToHom (h.trans h') ≫ u := by
  rw [Functor.map_comp, hf, hg, ← Category.assoc, eqToHom_trans]

/-- An equality of shifted smoothings is a renaming. -/
theorem forget_map_eq_eqToHom {n : ℕ} {X Y : ShiftedDotted k n} {f : X ⟶ Y} (h : X = Y)
    (hf : f = eqToHom h) :
    (ShiftedDotted.forget k n).map f = eqToHom (congrArg (ShiftedDotted.forget k n).obj h) :=
  hf ▸ eqToHom_map _ h

/-- Moved factors stack to the moved stack by a renaming. -/
theorem forget_stackObjShiftByIso (s t : ℤ) (X : ShiftedDotted k (b + c))
    (Y : ShiftedDotted k (a + b)) :
    ∃ h, (ShiftedDotted.forget k (a + c)).map (stackObjShiftByIso s t X Y).hom = eqToHom h := by
  obtain ⟨h₁, e₁⟩ := stackSlotsShiftByIso_hom (k := k) s t X Y
  have comp : ∀ {A B C : ShiftedDotted k (a + c)} {f : A ⟶ B} {g : B ⟶ C},
      (∃ h, (ShiftedDotted.forget k (a + c)).map f = eqToHom h) →
      (∃ h, (ShiftedDotted.forget k (a + c)).map g = eqToHom h) →
        ∃ h, (ShiftedDotted.forget k (a + c)).map (f ≫ g) = eqToHom h := by
    rintro A B C f g ⟨h, hf⟩ ⟨h', hg⟩
    exact ⟨h.trans h', by rw [Functor.map_comp, hf, hg, eqToHom_trans]⟩
  simp only [stackObjShiftByIso, ArcDiagram.shiftedDotOpShiftIso]
  refine comp ⟨_, forget_map_eq_eqToHom _
      ((congrArg (stackOp a b c k).map e₁).trans (eqToHom_map _ h₁))⟩ (comp ?_ ?_)
  · refine ⟨_, forget_map_eq_eqToHom ?_ ?_⟩
    · exact ShiftedDotted.eq_of_obj_eq rfl (Finset.sum_add_distrib (s := Finset.univ)
        (f := fun i => (stackSlots X Y i).obj.shift) (g := fun i => ![s, t] i))
    · rfl
  · refine ⟨_, forget_map_eq_eqToHom ?_ ?_⟩
    · exact ShiftedDotted.eq_of_obj_eq rfl
        (congrArg ((stackObj X Y).obj.shift + ·) (show ∑ i, ![s, t] i = s + t by simp))
    · rfl

/-- Shifted straight strands below are the unit below, up to renaming. -/
theorem forget_summandShiftBelow (P : ShiftedDotted k (b + c)) (q : ℤ) :
    ∃ h, (ShiftedDotted.forget k (b + c)).map (summandShiftBelow P q).hom =
      eqToHom h ≫ (ShiftedDotted.forget k (b + c)).map (summandUnitBelow P).hom := by
  obtain ⟨h₂, e₂⟩ := forget_stackObjShiftByIso (k := k) 0 q P
    (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0)
  have h₃ : ∀ {F G : ShiftedDotted k (b + c) ⥤ ShiftedDotted k (b + c)} (h : F = G) (Z),
      ((eqToIso h).app Z).hom = eqToHom (congrArg (fun T => T.obj Z) h) := by
    rintro F _ rfl Z
    rfl
  have hP : (ShiftedDotted.shiftBy k (b + c) 0).obj P = P :=
    ShiftedDotted.eq_of_obj_eq rfl (add_zero P.obj.shift)
  have hI : (ShiftedDotted.shiftBy k (b + b) q).obj
      (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) =
      ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) q :=
    ShiftedDotted.eq_of_obj_eq rfl (zero_add q)
  refine ⟨_, forget_map_comp_renaming (forget_map_eq_eqToHom _
    ((show _ = stackMap (eqToHom hP.symm) (eqToHom hI.symm) from rfl).trans
      (stackMap_eqToHom _ _))) (forget_map_comp_renaming e₂
    (forget_map_comp_renaming (forget_map_eq_eqToHom _ (h₃ _ _))
      (h' := rfl) (Category.id_comp _).symm))⟩

/-- Shifted straight strands above are the unit above, up to renaming. -/
theorem forget_summandShiftAbove (Q : ShiftedDotted k (a + b)) (q : ℤ) :
    ∃ h, (ShiftedDotted.forget k (a + b)).map (summandShiftAbove Q q).hom =
      eqToHom h ≫ (ShiftedDotted.forget k (a + b)).map (summandUnitAbove Q).hom := by
  obtain ⟨h₂, e₂⟩ := forget_stackObjShiftByIso (k := k) q 0
    (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) Q
  have h₃ : ∀ {F G : ShiftedDotted k (a + b) ⥤ ShiftedDotted k (a + b)} (h : F = G) (Z),
      ((eqToIso h).app Z).hom = eqToHom (congrArg (fun T => T.obj Z) h) := by
    rintro F _ rfl Z
    rfl
  have hQ : (ShiftedDotted.shiftBy k (a + b) 0).obj Q = Q :=
    ShiftedDotted.eq_of_obj_eq rfl (add_zero Q.obj.shift)
  have hI : (ShiftedDotted.shiftBy k (b + b) q).obj
      (ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) 0) =
      ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) q :=
    ShiftedDotted.eq_of_obj_eq rfl (zero_add q)
  refine ⟨_, forget_map_comp_renaming (forget_map_eq_eqToHom _
    ((show _ = stackMap (eqToHom hI.symm) (eqToHom hQ.symm) from rfl).trans
      (stackMap_eqToHom _ _))) (forget_map_comp_renaming e₂
    (forget_map_comp_renaming (forget_map_eq_eqToHom _ (h₃ _ _))
      (h' := rfl) (Category.id_comp _).symm))⟩

/-- **A dot on straight strands below a smoothing** is the dot at the boundary point over it. -/
theorem stackMap_strandDot_below (P : ShiftedDotted k (b + c)) (p : Fin b) (q : ℤ) :
    stackMap (𝟙 P) (strandDot k b p q) ≫ (summandShiftBelow P (q + 2)).hom =
      (summandShiftBelow P q).hom ≫ (boundaryDot k (Fin.castAdd c p) q).app P := by
  obtain ⟨h, e⟩ := forget_summandShiftBelow (k := k) P (q + 2)
  obtain ⟨h', e'⟩ := forget_summandShiftBelow (k := k) P q
  let S : ℤ → ShiftedDotted k (b + b) :=
    fun m => ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) m
  have hO : (fun i => (stackSlots P (S q) i).smoothing) =
      fun i => (stackSlots P (S (q + 2)) i).smoothing := funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  let C₀ := slotsCob (X := P) (X' := P) (Y := S q) (Y' := S q) (DottedCobordism.id P.smoothing)
    (dotAt (S q).smoothing (Sum.inl (Fin.castAdd b p)))
  have hD : (stackArcs b b c).pair (Sum.inl (Fin.castAdd c p)) =
      Sum.inr ⟨1, Fin.castAdd b p⟩ :=
    dif_pos p.isLt
  have hL : (ShiftedDotted.forget k (b + c)).map (stackMap (𝟙 P) (strandDot k b p q)) =
      Cob3Dotl.homMk k (dotAt (stackObj P (S q)).smoothing (Sum.inl (Fin.castAdd c p))) ≫
        eqToHom (congrArg (fun F => Cob3Dotl.of k ((stackArcs b b c).smoothing F)) hO) :=
    ((stackMap_hom_of_eq (C := DottedCobordism.id P.smoothing)
      (Cob3Dotl.homMk_id k P.smoothing).symm rfl).trans
      (homMk_dotMap_of_eq _ hO (C₀ := C₀) fun i => match i with
        | ⟨0, _⟩ => HEq.rfl
        | ⟨1, _⟩ => HEq.rfl)).trans
      (congrArg (fun z => Cob3Dotl.homMk k z ≫ _) (stackDot_dotAt_lower P (S q) hD))
  refine (ShiftedDotted.forget k (b + c)).map_injective ?_
  refine ((ShiftedDotted.forget k (b + c)).map_comp _ _).trans
    (Eq.trans ?_ ((ShiftedDotted.forget k (b + c)).map_comp _ _).symm)
  refine ((congrArg₂ (· ≫ ·) hL e).trans ?_).trans (congrArg (· ≫ _) e').symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans_assoc _ _ _)).trans
    (homMk_dotAt_comp k (Fin.castAdd c p) _))

/-- **A dot on straight strands above a smoothing** is the dot at the boundary point under it. -/
theorem stackMap_strandDot_above (Q : ShiftedDotted k (a + b)) (p : Fin b) (q : ℤ) :
    stackMap (strandDot k b p q) (𝟙 Q) ≫ (summandShiftAbove Q (q + 2)).hom =
      (summandShiftAbove Q q).hom ≫
        (boundaryDot k (boundaryEquiv a b (Sum.inr p)) q).app Q := by
  obtain ⟨h, e⟩ := forget_summandShiftAbove (k := k) Q (q + 2)
  obtain ⟨h', e'⟩ := forget_summandShiftAbove (k := k) Q q
  let S : ℤ → ShiftedDotted k (b + b) :=
    fun m => ShiftedDotted.of k (Smoothing.ofDiagram (Diagram.id b)) m
  have hO : (fun i => (stackSlots (S q) Q i).smoothing) =
      fun i => (stackSlots (S (q + 2)) Q i).smoothing := funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  let C₀ := slotsCob (X := S q) (X' := S q) (Y := Q) (Y' := Q)
    (dotAt (S q).smoothing (Sum.inl (boundaryEquiv b b (Sum.inr p))))
    (DottedCobordism.id Q.smoothing)
  have hv : ∀ m, (boundaryEquiv m b (Sum.inr p) : ℕ) = m + (b - (p + 1)) := fun m => by
    simp [boundaryEquiv, Fin.val_rev]
  have hD : (stackArcs a b b).pair (Sum.inl (boundaryEquiv a b (Sum.inr p))) =
      Sum.inr ⟨0, boundaryEquiv b b (Sum.inr p)⟩ := by
    refine (dif_neg (by rw [hv]; omega)).trans (congrArg
      (fun z : Fin (stackSizes a b b 0) =>
        (Sum.inr ⟨0, z⟩ : ArcEnd (Fin 2) (stackSizes a b b) (a + b))) (Fin.ext ?_))
    change b + ((boundaryEquiv a b (Sum.inr p) : ℕ) - a) = _
    rw [hv, hv]
    omega
  have hp : dotAt (S q).smoothing (Sum.inl (Fin.castAdd b p)) =
      dotAt (S q).smoothing (Sum.inl (boundaryEquiv b b (Sum.inr p))) := by
    have hpair : (S q).smoothing.pair (Fin.castAdd b p) = boundaryEquiv b b (Sum.inr p) := by
      change boundaryEquiv b b ((Diagram.id b).1 ((boundaryEquiv b b).symm
        (boundaryEquiv b b (Sum.inl p)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [← hpair]
    exact addDots_congr _ ((Cobordism.id (S q).smoothing).rel_pair _) 1
  have hL : (ShiftedDotted.forget k (a + b)).map (stackMap (strandDot k b p q) (𝟙 Q)) =
      Cob3Dotl.homMk k
          (dotAt (stackObj (S q) Q).smoothing (Sum.inl (boundaryEquiv a b (Sum.inr p)))) ≫
        eqToHom (congrArg (fun F => Cob3Dotl.of k ((stackArcs a b b).smoothing F)) hO) :=
    ((stackMap_hom_of_eq (C' := DottedCobordism.id Q.smoothing) rfl
      (Cob3Dotl.homMk_id k Q.smoothing).symm).trans
      (homMk_dotMap_of_eq _ hO (C₀ := C₀) fun i => match i with
        | ⟨0, _⟩ => heq_of_eq hp
        | ⟨1, _⟩ => HEq.rfl)).trans
      (congrArg (fun z => Cob3Dotl.homMk k z ≫ _) (stackDot_dotAt_upper (S q) Q hD))
  refine (ShiftedDotted.forget k (a + b)).map_injective ?_
  refine ((ShiftedDotted.forget k (a + b)).map_comp _ _).trans
    (Eq.trans ?_ ((ShiftedDotted.forget k (a + b)).map_comp _ _).symm)
  refine ((congrArg₂ (· ≫ ·) hL e).trans ?_).trans (congrArg (· ≫ _) e').symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans_assoc _ _ _)).trans
    (homMk_dotAt_comp k _ _))

end FoamCat

end
