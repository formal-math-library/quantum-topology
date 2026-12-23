import Canon.Published2.TensorPowerTower.Limit

/-!
# The levels of the limit of the tensor powers

A morphism `f : X n ⟶ Y n` between the members with number `n` of two sequences gives a morphism
between the sequences in the limit category.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Published2.TensorPowerTower

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C] {A : C}

namespace Limit

variable (X Y : Limit A)

/-- The sequence of morphisms that has the member `f` with number `n` and comes from it by tensoring
with `A` from there on. -/
def spread (n : ℕ) (f : X.obj.obj n ⟶ Y.obj.obj n) : ∀ k, X.obj.obj k ⟶ Y.obj.obj k
  | 0 => if h : n = 0 then h ▸ f else 0
  | k + 1 =>
    if h : n = k + 1 then h ▸ f
    else if h' : X.obj.start ≤ k ∧ Y.obj.start ≤ k then
      (X.obj.iso k h'.1).inv ≫ A ◁ spread n f k ≫ (Y.obj.iso k h'.2).hom
    else 0

theorem spread_self : ∀ (n : ℕ) (f : X.obj.obj n ⟶ Y.obj.obj n), spread X Y n f n = f
  | 0, f => by rw [spread, dif_pos rfl]
  | n + 1, f => by rw [spread, dif_pos rfl]

theorem spread_succ {n k : ℕ} (f : X.obj.obj n ⟶ Y.obj.obj n) (hk : n ≤ k) (hX : X.obj.start ≤ k)
    (hY : Y.obj.start ≤ k) : spread X Y n f (k + 1) =
      (X.obj.iso k hX).inv ≫ A ◁ spread X Y n f k ≫ (Y.obj.iso k hY).hom := by
  rw [spread, dif_neg (by omega), dif_pos ⟨hX, hY⟩]

theorem compatibleFrom_spread (n : ℕ) (f : X.obj.obj n ⟶ Y.obj.obj n) :
    X.obj.CompatibleFrom Y.obj n (spread X Y n f) := fun k hk hX hY => by
  rw [spread_succ X Y f hk hX hY, Iso.hom_inv_id_assoc]
  rfl

/-- The morphism of the limit category that a morphism between the members with number `n` gives. -/
def ofLevel (n : ℕ) (f : X.obj.obj n ⟶ Y.obj.obj n) : X ⟶ Y :=
  ObjectProperty.homMk (StableSystem.Hom.mk (R := ℂ)
    ⟨spread X Y n f, n, compatibleFrom_spread X Y n f⟩)

variable {X Y}

/-- The class of a sequence of morphisms is that of its member with number `n` if the sequence
commutes with the isomorphisms from `n` on. -/
theorem mk_eq_ofLevel (f : StableSystem.compatibleFamilies ℂ X.obj Y.obj) {n : ℕ}
    (hf : X.obj.CompatibleFrom Y.obj n f.1) (hX : X.obj.start ≤ n) (hY : Y.obj.start ≤ n) :
    (ObjectProperty.homMk (StableSystem.Hom.mk f) : X ⟶ Y) = ofLevel X Y n (f.1 n) :=
  ObjectProperty.hom_ext _ <| StableSystem.Hom.mk_eq_mk.2 ⟨n, fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact (spread_self X Y n _).symm
    | succ k hk ih =>
      have h := hf k hk (hX.trans hk) (hY.trans hk)
      refine ((Iso.inv_comp_eq _).2 h).symm.trans ?_
      exact (congrArg (fun g => _ ≫ A ◁ g ≫ _) ih).trans
        (spread_succ X Y _ hk (hX.trans hk) (hY.trans hk)).symm⟩

/-- Every morphism of the limit category comes from all levels from some level on. -/
theorem exists_ofLevel (f : X ⟶ Y) :
    ∃ m, ∀ n, m ≤ n → ∃ g : X.obj.obj n ⟶ Y.obj.obj n, ofLevel X Y n g = f := by
  obtain ⟨⟨f⟩⟩ := f
  obtain ⟨m, hm⟩ := f.2
  exact ⟨max m (max X.obj.start Y.obj.start), fun n hn => ⟨f.1 n, (mk_eq_ofLevel f
    (fun k hk => hm k (((le_max_left _ _).trans hn).trans hk))
    (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hn)).symm⟩⟩

/-- Two morphisms of one level are equal in the limit category when the sequences that come from
them agree from some level on, and only then. -/
theorem ofLevel_eq_iff {n : ℕ} {f g : X.obj.obj n ⟶ Y.obj.obj n} :
    ofLevel X Y n f = ofLevel X Y n g ↔
      ∃ m, ∀ k, m ≤ k → spread X Y n f k = spread X Y n g k :=
  ⟨fun h => StableSystem.Hom.mk_eq_mk.1 (congrArg (unitarySystems A).ι.map h),
    fun h => ObjectProperty.hom_ext _ (StableSystem.Hom.mk_eq_mk.2 h)⟩

theorem ofLevel_succ {n : ℕ} (hX : X.obj.start ≤ n) (hY : Y.obj.start ≤ n)
    (f : X.obj.obj n ⟶ Y.obj.obj n) :
    ofLevel X Y (n + 1) ((X.obj.iso n hX).inv ≫ A ◁ f ≫ (Y.obj.iso n hY).hom) =
      ofLevel X Y n f := by
  have h := mk_eq_ofLevel (n := n + 1) ⟨spread X Y n f, n, compatibleFrom_spread X Y n f⟩
    (fun k hk => compatibleFrom_spread X Y n f k (n.le_succ.trans hk)) (hX.trans n.le_succ)
    (hY.trans n.le_succ)
  refine Eq.trans (congrArg _ ?_) h.symm
  exact (congrArg (fun g => _ ≫ A ◁ g ≫ _) (spread_self X Y n f)).symm.trans
    (spread_succ X Y f le_rfl hX hY).symm

theorem ofLevel_comp {X Y Z : Limit A} {n : ℕ} (hX : X.obj.start ≤ n) (hY : Y.obj.start ≤ n)
    (hZ : Z.obj.start ≤ n) (f : X.obj.obj n ⟶ Y.obj.obj n) (g : Y.obj.obj n ⟶ Z.obj.obj n) :
    ofLevel X Z n (f ≫ g) = ofLevel X Y n f ≫ ofLevel Y Z n g := by
  refine Eq.trans (congrArg _ ?_) (mk_eq_ofLevel (X := X) (Y := Z) (n := n)
    (StableSystem.compFamily ⟨spread X Y n f, n, compatibleFrom_spread X Y n f⟩
      ⟨spread Y Z n g, n, compatibleFrom_spread Y Z n g⟩) (fun k hk hX' hZ' => ?_) hX hZ).symm
  · exact congrArg₂ _ (spread_self X Y n f).symm (spread_self Y Z n g).symm
  · have hY' := hY.trans hk
    have h := compatibleFrom_spread X Y n f k hk hX' hY'
    have h' := compatibleFrom_spread Y Z n g k hk hY' hZ'
    simp only [StableSystem.compFamily, Functor.map_comp, Category.assoc]
    rw [h', reassoc_of% h]

theorem ofLevel_id {n : ℕ} (hX : X.obj.start ≤ n) : ofLevel X X n (𝟙 _) = 𝟙 X :=
  (mk_eq_ofLevel (X := X) (Y := X) ⟨fun k => 𝟙 (X.obj.obj k), 0, fun k _ _ _ => by simp⟩
    (fun k _ _ _ => by simp) hX hX).symm

theorem ofLevel_add {n : ℕ} (hX : X.obj.start ≤ n) (hY : Y.obj.start ≤ n)
    (f g : X.obj.obj n ⟶ Y.obj.obj n) :
    ofLevel X Y n (f + g) = ofLevel X Y n f + ofLevel X Y n g := by
  refine Eq.trans (congrArg _ ?_) (mk_eq_ofLevel (X := X) (Y := Y) (n := n)
    (⟨spread X Y n f, n, compatibleFrom_spread X Y n f⟩ +
      ⟨spread X Y n g, n, compatibleFrom_spread X Y n g⟩) (fun k hk hX' hY' => ?_) hX hY).symm
  · exact congrArg₂ _ (spread_self X Y n f).symm (spread_self X Y n g).symm
  · have h := compatibleFrom_spread X Y n f k hk hX' hY'
    have h' := compatibleFrom_spread X Y n g k hk hX' hY'
    refine Eq.trans (congrArg (· ≫ _) (tensorLeft A).map_add) ?_
    rw [Preadditive.add_comp]
    exact (congrArg₂ _ h h').trans (Preadditive.comp_add _ _ _ _ _ _).symm

theorem ofLevel_smul {n : ℕ} (hX : X.obj.start ≤ n) (hY : Y.obj.start ≤ n) (r : ℂ)
    (f : X.obj.obj n ⟶ Y.obj.obj n) : ofLevel X Y n (r • f) = r • ofLevel X Y n f := by
  refine Eq.trans (congrArg _ ?_) (mk_eq_ofLevel (X := X) (Y := Y) (n := n)
    (r • ⟨spread X Y n f, n, compatibleFrom_spread X Y n f⟩) (fun k hk hX' hY' => ?_) hX hY).symm
  · exact congrArg _ (spread_self X Y n f).symm
  · have h := compatibleFrom_spread X Y n f k hk hX' hY'
    refine Eq.trans (congrArg (· ≫ _) ((tensorLeft A).map_smul r _)) ?_
    rw [Linear.smul_comp]
    exact (congrArg _ h).trans (Linear.comp_smul _ _ _ _ _ _).symm

variable [IsFusion ℂ C] [IsUnitaryFusion C]

theorem dagger_ofLevel {n : ℕ} (hX : X.obj.start ≤ n) (hY : Y.obj.start ≤ n)
    (f : X.obj.obj n ⟶ Y.obj.obj n) : dagger (ofLevel X Y n f) = ofLevel Y X n (dagger f) :=
  (mk_eq_ofLevel (X := Y) (Y := X)
    ⟨fun k => dagger (spread X Y n f k), n, compatibleFrom_dagger (compatibleFrom_spread X Y n f)⟩
    (compatibleFrom_dagger (compatibleFrom_spread X Y n f)) hY hX).trans
      (congrArg (fun g => ofLevel Y X n (dagger g)) (spread_self X Y n f))

theorem tensorRight_map_ofLevel {n : ℕ} (hX : X.obj.start ≤ n) (hY : Y.obj.start ≤ n)
    (f : X.obj.obj n ⟶ Y.obj.obj n) (c : C) :
    (tensorRight c).map (ofLevel X Y n f) =
      ofLevel ((tensorRight c).obj X) ((tensorRight c).obj Y) n (f ▷ c) :=
  (mk_eq_ofLevel (X := X.tensor c) (Y := Y.tensor c)
    ⟨fun k => spread X Y n f k ▷ c, n,
      compatibleFrom_whiskerRight (compatibleFrom_spread X Y n f) c⟩
    (compatibleFrom_whiskerRight (compatibleFrom_spread X Y n f) c) hX hY).trans
      (congrArg (fun g => ofLevel (X.tensor c) (Y.tensor c) n (g ▷ c)) (spread_self X Y n f))

theorem ofLevel_comp_comp_dagger {X' Y' : Limit A} {n : ℕ} (hX : X.obj.start ≤ n)
    (hY : Y.obj.start ≤ n) (hX' : X'.obj.start ≤ n) (hY' : Y'.obj.start ≤ n)
    (f : X.obj.obj n ⟶ Y.obj.obj n) (g : Y.obj.obj n ⟶ Y'.obj.obj n)
    (h : X'.obj.obj n ⟶ Y'.obj.obj n) :
    ofLevel X X' n (f ≫ g ≫ dagger h) =
      ofLevel X Y n f ≫ ofLevel Y Y' n g ≫ dagger (ofLevel X' Y' n h) := by
  rw [dagger_ofLevel hX' hY', ← ofLevel_comp hY hY' hX', ← ofLevel_comp hX hY hX']

end Limit

end Published2.TensorPowerTower
