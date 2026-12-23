/-
Local moves depend on the class of their map of three stages only.
-/
import Canon.Lemmas.FoamCategories.Kirby.AssociatorIsotopic
import Canon.Lemmas.FoamCategories.Kirby.StageMoves
import Canon.Lemmas.FoamCategories.Kirby.TowerBlocks

/-!
# Classes of local moves

Extending a map of three stages by identities is linear on homotopy classes, the associativity of
stacking moving the brackets.  So, for one choice of brackets, maps of three stages that differ by
a scalar give local moves that differ by the same scalar.

## Main results

* `FoamCat.exists_rebracketing`: the associativity of stacking as a rebracketing.
* `FoamCat.StackRebracketing.map_extend`: scalars pass through the extension.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- The associativity of stacking is a natural rebracketing by isotopies. -/
theorem exists_rebracketing : ∃ α : StackRebracketing k, α.IsNatural ∧ α.IsPlanar :=
  ⟨fun _ _ _ _ P Q R => (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 R.2).symm,
    fun _ _ _ _ _ _ _ _ _ _ f g h => inv_square _ _ (stackComplexAssocIso_naturality f g h),
    fun _ _ _ _ P Q R i z w =>
      stackComplexAssocIso_inv_isotopic (Or.inl rfl) P.2 Q.2 R.2 i z w⟩

/-- A map in both factors, one scaled up to homotopy. -/
theorem map_stackHom_left {a b c : ℕ} {X X' : TangleKom k (b + c)} (Y : TangleKom k (a + b))
    {f f' : X.1 ⟶ X'.1} {s : k} (h : toHtpy.map f = s • toHtpy.map f') :
    toHtpy.map (stackHom (Y := Y) (Y' := Y) f (𝟙 Y.1)) =
      s • toHtpy.map (stackHom (Y := Y) (Y' := Y) f' (𝟙 Y.1)) := by
  rw [← Functor.map_smul, ← stackHom_smul_left]
  exact map_stackHom_congr (h.trans (Functor.map_smul _ _ _).symm) rfl

/-- A map in both factors, one scaled up to homotopy. -/
theorem map_stackHom_right {a b c : ℕ} (X : TangleKom k (b + c)) {Y Y' : TangleKom k (a + b)}
    {f f' : Y.1 ⟶ Y'.1} {s : k} (h : toHtpy.map f = s • toHtpy.map f') :
    toHtpy.map (stackHom (X := X) (X' := X) (𝟙 X.1) f) =
      s • toHtpy.map (stackHom (X := X) (X' := X) (𝟙 X.1) f') := by
  rw [← Functor.map_smul, ← stackHom_smul_right]
  exact map_stackHom_congr rfl (h.trans (Functor.map_smul _ _ _).symm)

/-- A composite, its middle scaled up to homotopy. -/
theorem map_comp_middle {n : ℕ} {A B C D : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ}
    (i : A ⟶ B) {f f' : B ⟶ C} (j : C ⟶ D) {s : k} (h : toHtpy.map f = s • toHtpy.map f') :
    toHtpy.map (i ≫ f ≫ j) = s • toHtpy.map (i ≫ f' ≫ j) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, h,
    Linear.smul_comp, Linear.comp_smul]

theorem map_transportHom {a b₁ b₂ c₁ c₂ : ℕ} (e : b₁ = c₁) (e' : b₂ = c₂) (q : b₂ = b₁)
    (p : c₂ = c₁) {B : TangleKom k (a + c₁)} {B' : TangleKom k (a + c₂)}
    {X : TangleKom k (a + b₁)} {X' : TangleKom k (a + b₂)} (α : B.1 ≅ (castTop e X).1)
    (α' : B'.1 ≅ (castTop e' X').1) {f f' : X.1 ⟶ (castTop q X').1} {s : k}
    (h : toHtpy.map f = s • toHtpy.map f') :
    toHtpy.map (transportHom e e' q p α α' f) =
      s • toHtpy.map (transportHom e e' q p α α' f') := by
  subst e e' q
  exact map_comp_middle α.hom α'.inv h

theorem map_stackAboveHom {a b c c' : ℕ} (Y : TangleKom k (a + b)) (e : c' = c)
    {X : TangleKom k (b + c)} {X' : TangleKom k (b + c')} {g g' : X.1 ⟶ (castTop e X').1} {s : k}
    (h : toHtpy.map g = s • toHtpy.map g') :
    toHtpy.map (stackAboveHom Y e g) = s • toHtpy.map (stackAboveHom Y e g') := by
  subst e
  exact map_stackHom_left Y h

theorem map_stackBelowHom {a b b' : ℕ} {c : ℕ → ℕ} (P : ∀ b, TangleKom k (b + c b)) (e : b' = b)
    {X : TangleKom k (a + b)} {X' : TangleKom k (a + b')} {g g' : X.1 ⟶ (castTop e X').1} {s : k}
    (h : toHtpy.map g = s • toHtpy.map g') :
    toHtpy.map (stackBelowHom P e g) = s • toHtpy.map (stackBelowHom P e g') := by
  subst e
  exact map_stackHom_right (P _) h

theorem map_castTopMap {a b b₁ b₂ : ℕ} (h₁ : b₁ = b) (h₂ : b₂ = b) (p : b₂ = b₁)
    {X : TangleKom k (a + b₁)} {X' : TangleKom k (a + b₂)} {f f' : X.1 ⟶ (castTop p X').1}
    {s : k} (h : toHtpy.map f = s • toHtpy.map f') :
    toHtpy.map (castTopMap h₁ h₂ p f) = s • toHtpy.map (castTopMap h₁ h₂ p f') := by
  subst h₁ h₂
  exact h

theorem map_whiskerBelow {s : k} : ∀ {n : ℕ} (pre : List TowerStage) {M M' : List TowerStage}
    (hM : M ≠ []) (hM' : M' ≠ [])
    (e : towerAfter (towerAfter n pre) M' = towerAfter (towerAfter n pre) M)
    (p : towerAfter n (pre ++ M') = towerAfter n (pre ++ M))
    {g g' : (towerComplex k (towerAfter n pre) M).1 ⟶
      (castTop e (towerComplex k (towerAfter n pre) M')).1},
    toHtpy.map g = s • toHtpy.map g' →
      toHtpy.map (whiskerBelow pre hM hM' e p g) = s • toHtpy.map (whiskerBelow pre hM hM' e p g')
  | _, [], _, _, _, _, _, _, _, _, h => h
  | _, [_], _, _, _, _, _, _, _, _, h => map_transportHom _ _ _ _ _ _ (map_stackAboveHom _ _ h)
  | _, _ :: t :: pre, _, _, hM, hM', _, _, _, _, h =>
    map_transportHom _ _ _ _ _ _
      (map_stackAboveHom _ _ (map_whiskerBelow (t :: pre) hM hM' _ _ h))

theorem StackRebracketing.map_whiskerThree (α : StackRebracketing k) {n : ℕ}
    {x y z x' y' z' : TowerStage} (e : towerAfter n [x', y', z'] = towerAfter n [x, y, z])
    {g g' : (towerComplex k n [x, y, z]).1 ⟶ (castTop e (towerComplex k n [x', y', z'])).1}
    {s : k} (h : toHtpy.map g = s • toHtpy.map g') :
    ∀ (post : List TowerStage)
      (p : towerAfter n (x' :: y' :: z' :: post) = towerAfter n (x :: y :: z :: post)),
      toHtpy.map (α.whiskerThree e g post p) = s • toHtpy.map (α.whiskerThree e g' post p)
  | [], _ => h
  | w :: R, _ => map_comp_middle _ _
      (map_stackBelowHom (c := fun b => towerAfter b (w :: R)) (fun b => towerComplex k b (w :: R))
        e h)

/-- **Scalars pass through the extension of a map of three stages to a tower.** -/
theorem StackRebracketing.map_extend (α : StackRebracketing k) {n b : ℕ} (pre post : List TowerStage)
    {x y z x' y' z' : TowerStage}
    (e : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z])
    (h : towerAfter (towerAfter n pre) (x' :: y' :: z' :: post) =
      towerAfter (towerAfter n pre) (x :: y :: z :: post))
    (h' : towerAfter n (pre ++ x' :: y' :: z' :: post) =
      towerAfter n (pre ++ x :: y :: z :: post))
    (hS : towerAfter n (pre ++ x :: y :: z :: post) = b)
    (hS' : towerAfter n (pre ++ x' :: y' :: z' :: post) = b)
    {g g' : (towerComplex k (towerAfter n pre) [x, y, z]).1 ⟶
      (castTop e (towerComplex k (towerAfter n pre) [x', y', z'])).1}
    {s : k} (hg : toHtpy.map g = s • toHtpy.map g') :
    (tangleClass k _).map (castTopMap hS hS' h' (whiskerBelow pre (List.cons_ne_nil _ _)
        (List.cons_ne_nil _ _) h h' (α.whiskerThree e g post h))) =
      s • (tangleClass k _).map (castTopMap hS hS' h' (whiskerBelow pre (List.cons_ne_nil _ _)
        (List.cons_ne_nil _ _) h h' (α.whiskerThree e g' post h))) :=
  map_castTopMap hS hS' h' (map_whiskerBelow pre _ _ h h' (α.map_whiskerThree e hg post h))

end FoamCat

end
