/-
Lines at equal walls.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLine
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon
import Canon.Lemmas.FurtherTheory.RTDefect.TransparentLine

/-!
# Lines at equal walls

A rotation of a loop that meets the same wall `n` times, with the same sign, acts on the object of
the line, and `n` steps of it are the twist.

* `FurtherTheory.RTDefect.unitList`: transparent walls inside a region.
* `FurtherTheory.RTDefect.twist_of_line_without_walls`: without walls the twist is trivial.
* `FurtherTheory.RTDefect.exists_root_of_equal_walls`: at `n` equal walls it has an `n`-th root.
* `FurtherTheory.RTDefect.exists_line_of_root`: every object with such a root occurs.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

universe v

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

variable (P) in
/-- Transparent walls inside a region, with signs. -/
abbrev unitList (r : ι) {n : ℕ} (s : Fin n → ℤˣ)
    (i : Fin n) : WallAmong P (insideRegions r n) × ℤˣ :=
  (transparentWall P (mem_insideRegions r n) (mem_insideRegions r n), s i)

/-- The object of a line without walls has trivial twist. -/
theorem twist_of_line_without_walls (x : LineLabel P E) (hn : x.size = 0) {r : ι} {X : C r}
    (hX : HasObject x X) : (θ r).hom.app X = 𝟙 X := by
  classical
  obtain ⟨hm, e⟩ := hX
  have hr : ∀ a, x.region a = r := fun a => by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hm
    exact (congrArg x.region (Fin.ext (by omega))).trans hb
  obtain ⟨n, hE, list, M, rfl⟩ := exists_eq_regionLine x r hr
  obtain rfl : n = 0 := hn
  obtain ⟨e⟩ : Nonempty ((regionFunctor E _ (mem_insideRegions r 0)).obj X ≅ M.obj) := e
  have hi : ∀ i, list ((finRotate 0 ^ 0) i) = list i := fun i => i.elim0
  have h0 : (regionProduct E (insideRegions r 0)).twist.hom.app M.obj = 𝟙 M.obj :=
    congrArg Iso.hom ((M.rotation_full le_rfl hi).symm.trans (M.rotation_zero le_rfl hi))
  have hX : (regionProduct E (insideRegions r 0)).twist.hom.app
      ((regionFunctor E _ (mem_insideRegions r 0)).obj X) = 𝟙 _ :=
    (cancel_mono e.hom).1 (((regionProduct E _).twist.hom.naturality e.hom).symm.trans
      ((congrArg (e.hom ≫ ·) h0).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
  exact (bijective_regionFunctor_map (E := E) (insideRegions_eq r 0) (mem_insideRegions r 0)
    _ _).1 ((twist_factorFunctor E _ _ _ X).symm.trans
      (hX.trans (CategoryTheory.Functor.map_id _ X).symm))

/-- A line at equal walls with equal signs stays in one region. -/
theorem region_eq_of_equal_walls (x : LineLabel P E) (h0 : x.size ≠ 0)
    (h : ∀ i j, (x.wall i).1 = (x.wall j).1 ∧ x.sign i = x.sign j) (a : Fin (x.size + 1)) :
    x.region a = x.region 0 := by
  obtain ⟨n, region, hl, wall, sign, hs, ht, hE, M⟩ := x
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  change ∀ i j, (wall i).1 = (wall j).1 ∧ sign i = sign j at h
  change region a = region 0
  have key : ∀ i : Fin (n + 1), region i.castSucc = region 0 ∧ region i.succ = region 1 := by
    intro i
    have h₁ := hs i
    have h₂ := ht i
    rw [(h i 0).1, (h i 0).2] at h₁ h₂
    have h₃ := hs 0
    have h₄ := ht 0
    split at h₁
    · rename_i hc
      rw [if_pos hc] at h₂ h₃ h₄
      exact ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
    · rename_i hc
      rw [if_neg hc] at h₂ h₃ h₄
      exact ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩
  refine Fin.lastCases hl (fun i => (key i).1) a

/-- At `n` equal walls the twist of the object has an `n`-th root. -/
theorem exists_root_of_equal_walls (x : LineLabel P E) (h0 : x.size ≠ 0)
    (h : ∀ i j, (x.wall i).1 = (x.wall j).1 ∧ x.sign i = x.sign j) {r : ι} {X : C r}
    (hX : HasObject x X) : ∃ g : Aut X, (g ^ x.size).hom = (θ r).hom.app X := by
  classical
  obtain ⟨hm, e⟩ := hX
  have hr : ∀ a, x.region a = r := by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hm
    exact fun a => (region_eq_of_equal_walls x h0 h a).trans
      ((region_eq_of_equal_walls x h0 h b).symm.trans hb)
  obtain ⟨n, hE, list, M, rfl⟩ := exists_eq_regionLine x r hr
  change n ≠ 0 at h0
  change ∃ g : Aut X, (g ^ n).hom = (θ r).hom.app X
  have hn : 0 < n := Nat.pos_of_ne_zero h0
  obtain ⟨a, rfl⟩ : ∃ a, list = fun _ => a := ⟨list ⟨0, hn⟩, funext fun i =>
    Prod.ext (Subtype.ext (h i ⟨0, hn⟩).1) (h i ⟨0, hn⟩).2⟩
  let F : C r ⥤ (regionProduct E (insideRegions r n)).carrier :=
    regionFunctor E _ (mem_insideRegions r n)
  obtain ⟨e⟩ : Nonempty (F.obj X ≅ M.obj) := e
  have hb := bijective_regionFunctor_map (E := E) (insideRegions_eq r n) (mem_insideRegions r n)
  have : F.Full := ⟨fun f => (hb _ _).2 f⟩
  have : F.Faithful := ⟨fun h => (hb _ _).1 h⟩
  let u := M.rotation 1 hn fun _ => rfl
  let g : Aut X := F.preimageIso (e ≪≫ u ≪≫ e.symm)
  have hg : ∀ m, F.map (g ^ m).hom = e.hom ≫ (CyclicMultimodule.isoPow u m).hom ≫ e.inv := by
    intro m
    induction m with
    | zero => exact (F.map_id X).trans (by simp [CyclicMultimodule.isoPow])
    | succ m ih =>
      rw [pow_succ']
      refine (F.map_comp _ _).trans ((congrArg (· ≫ F.map g.hom) ih).trans ?_)
      refine (congrArg ((e.hom ≫ _ ≫ e.inv) ≫ ·) (F.map_preimage _)).trans ?_
      simp [CyclicMultimodule.isoPow]
  refine ⟨g, F.map_injective ((hg n).trans ?_)⟩
  rw [← M.rotation_pow hn n le_rfl, M.rotation_full]
  have h₁ : e.hom ≫ (regionProduct E _).twist.hom.app M.obj =
      (regionProduct E _).twist.hom.app (F.obj X) ≫ e.hom :=
    (regionProduct E _).twist.hom.naturality e.hom
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.hom_inv_id).trans
      ((Category.comp_id _).trans (twist_factorFunctor E _ _ _ X)))))

/-- An object with an `n`-th root of its twist labels a line at `n` equal transparent walls. -/
theorem exists_line_of_root [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i)) (r : ι)
    (n : ℕ) (X : C r) (g : Aut X) (hg : (g ^ n).hom = (θ r).hom.app X) :
    ∃ x : LineLabel P E, x.size = n ∧ HasObject x X ∧
      ∀ i j, (x.wall i).1 = (x.wall j).1 ∧ x.sign i = x.sign j := by
  have hE : IsRibbon (regionProduct E (insideRegions r n)).twist :=
    isRibbon_regionProduct _ fun _ => h _
  let B := regionRibbon E _ hE
  let F : C r ⥤ B.Obj := regionFunctor E _ (mem_insideRegions r n)
  let f : F.obj X ≅ F.obj X := F.mapIso g
  have hf : ∀ m : ℕ, (CyclicMultimodule.isoPow (B := B) f m).hom = F.map (g ^ m).hom := by
    intro m
    induction m with
    | zero => exact (F.map_id X).symm
    | succ m ih =>
      rw [pow_succ']
      exact (congrArg (· ≫ f.hom) ih).trans (F.map_comp _ _).symm
  exact ⟨regionLine hE (unitList P r fun _ : Fin n => 1)
    (.ofUnits (B := B) (fun _ => isIso_one_transparent P E hE _ _ _) (F.obj X)
      (fun p _ _ => CyclicMultimodule.isoPow (B := B) f p) (fun _ _ => rfl)
      (fun p q _ _ _ _ _ _ => CyclicMultimodule.isoPow_add (B := B) f p q) fun _ _ =>
        Iso.ext ((hf n).trans ((congrArg F.map hg).trans (twist_factorFunctor E _ _ _ X).symm))),
    rfl, ⟨mem_insideRegions r n, ⟨Iso.refl _⟩⟩, fun _ _ => ⟨rfl, rfl⟩⟩

end FurtherTheory.RTDefect

end
