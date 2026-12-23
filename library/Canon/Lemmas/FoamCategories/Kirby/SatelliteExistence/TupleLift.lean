import Canon.Lemmas.FoamCategories.Kirby.DottedTLLift
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.GenFamily
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Functors of tuples from values on generators

Values for the generators in each place that satisfy the laws are those of a functor of tuples
that is linear in each place: recursively, the first entry goes by `DottedTLValues.lift` to the
category of functors of the other entries.

## Main results

* `FoamCat.GenFamily.IsExact.exists_functor`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [CommRing k] {C : Type*} [Category C] {r : ℕ}

/-- Maps given between the images of the tuples of shifted tensor powers, as maps between the
images of all tuples. -/
def extendFromPowers (Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ C)
    (β : ∀ t m, Φ.obj (powerTuple k t m) ⟶ Φ'.obj (powerTuple k t m))
    (X : Fin r → ShiftedDottedTL k) : Φ.obj X ⟶ Φ'.obj X :=
  Φ.map (eqToHom (exists_eq_powerTuple X).choose_spec.choose_spec) ≫ β _ _ ≫
    Φ'.map (eqToHom (exists_eq_powerTuple X).choose_spec.choose_spec.symm)

/-- The given maps are kept. -/
theorem extendFromPowers_powerTuple (Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ C)
    (β : ∀ t m, Φ.obj (powerTuple k t m) ⟶ Φ'.obj (powerTuple k t m)) (t : Fin r → ℤ)
    (m : Fin r → ℕ) : extendFromPowers Φ Φ' β (powerTuple k t m) = β t m := by
  have key : ∀ (T M) (h : powerTuple k t m = powerTuple k T M),
      Φ.map (eqToHom h) ≫ β T M ≫ Φ'.map (eqToHom h.symm) = β t m := by
    intro T M h
    obtain ⟨rfl, rfl⟩ := powerTuple_inj h
    simp
  exact key _ _ (exists_eq_powerTuple (powerTuple k t m)).choose_spec.choose_spec

/-- Functors linear in each place that get the same maps on powers, as a transformation. -/
def natTransFromPowers [Preadditive C] [Linear k C] {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ C}
    (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
    (β : ∀ t m, Φ.obj (powerTuple k t m) ⟶ Φ'.obj (powerTuple k t m))
    (h : ∀ {i : Fin r} {g : DottedTLGen} {a b : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (hn) (hm)
      (hd) (ho),
      Φ.map (genAt (k := k) (t := t) (t' := t') (m := m) (m' := m') i g a b hn hm hd ho) ≫ β _ _ =
        β _ _ ≫ Φ'.map (genAt i g a b hn hm hd ho)) : Φ ⟶ Φ' where
  app := extendFromPowers Φ Φ' β
  naturality _ _ f := natural_of_genAt hΦ hΦ' _ (fun {i g a b t t' m m'} hn hm hd ho => by
    rw [extendFromPowers_powerTuple, extendFromPowers_powerTuple]
    exact h hn hm hd ho) f

/-- The head of a tuple and the rest. -/
def headTail (D : Type) [Category.{0} D] : (Fin (r + 1) → D) ⥤ D × (Fin r → D) :=
  (Pi.eval (fun _ => D) 0).prod' (Pi.comap (fun _ => D) Fin.succ)

variable [Preadditive C] [Linear k C]

/-- A functor of the first entry into functors of the others that are linear in each place is
linear in each place. -/
theorem linearInEach_uncurry (V : DottedTLValues k ((Fin r → ShiftedDottedTL k) ⥤ C))
    (hP : ∀ z n, LinearInEach (V.obj z n)) :
    LinearInEach (headTail (ShiftedDottedTL k) ⋙ Functor.uncurry.obj V.lift) := by
  intro i rest
  let L := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i
  let T := L ⋙ Pi.comap (fun _ : Fin (r + 1) => ShiftedDottedTL k) Fin.succ
  cases i using Fin.cases with
  | zero =>
    have head : ∀ {x y : ShiftedDottedTL k} (g : x ⟶ y), L.map g 0 =
        eqToHom (colourInsert_obj_self 0 (rest, x)) ≫ g ≫
          eqToHom (colourInsert_obj_self 0 (rest, y)).symm := fun g =>
      colourInsert_map_self _ ((Prod.sectR rest (ShiftedDottedTL k)).map g)
    have tail : ∀ {x y : ShiftedDottedTL k} (g g' : x ⟶ y),
        T.map g = T.map g' := fun g g' =>
      funext fun l =>
        (colourInsert_map_other _ ((Prod.sectR rest (ShiftedDottedTL k)).map g)
          (Fin.succ_ne_zero l)).trans
        (colourInsert_map_other _ ((Prod.sectR rest (ShiftedDottedTL k)).map g')
          (Fin.succ_ne_zero l)).symm
    have key : ∀ {x y : ShiftedDottedTL k} (g g₀ : x ⟶ y),
        (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map g) =
          (V.lift.map (eqToHom (colourInsert_obj_self 0 (rest, x)) ≫ g ≫
            eqToHom (colourInsert_obj_self 0 (rest, y)).symm)).app _ ≫
          (V.lift.obj _).map (T.map g₀) := by
      intro x y g g₀
      rw [← head g, ← tail g g₀]
      rfl
    constructor
    · refine ⟨fun {x y f g} => ?_⟩
      change (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map (f + g)) =
        (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map f) +
          (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map g)
      rw [key (f + g) 0, key f 0, key g 0]
      simp only [Preadditive.add_comp, Preadditive.comp_add, Functor.map_add, NatTrans.app_add]
      rfl
    · refine ⟨fun {x y} f c => ?_⟩
      change (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map (c • f)) =
        c • (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map f)
      rw [key (c • f) 0, key f 0]
      simp only [Linear.smul_comp, Linear.comp_smul, Functor.map_smul, NatTrans.app_smul]
      rfl
  | succ i =>
    let rest' : {l : Fin r // l ≠ i} → ShiftedDottedTL k := fun l =>
      rest ⟨l.1.succ, fun e => l.2 (Fin.succ_injective _ e)⟩
    let L' := Prod.sectR rest' (ShiftedDottedTL k) ⋙ colourInsert i
    have head : ∀ {x y : ShiftedDottedTL k} (g g' : x ⟶ y), L.map g 0 = L.map g' 0 :=
      fun g g' =>
        (colourInsert_map_other _ ((Prod.sectR rest (ShiftedDottedTL k)).map g)
          (Fin.succ_ne_zero i).symm).trans
        (colourInsert_map_other _ ((Prod.sectR rest (ShiftedDottedTL k)).map g')
          (Fin.succ_ne_zero i).symm).symm
    have hobj : ∀ x, T.obj x = L'.obj x := fun x => funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · exact (colourInsert_obj_self _ (rest, x)).trans
          (colourInsert_obj_self l (rest', x)).symm
      · exact (colourInsert_obj_other _ (rest, x) fun e => h (Fin.succ_injective _ e)).trans
          (colourInsert_obj_other i (rest', x) h).symm
    have tail : ∀ {x y : ShiftedDottedTL k} (g : x ⟶ y), T.map g =
        eqToHom (hobj x) ≫ L'.map g ≫ eqToHom (hobj y).symm := fun g => funext fun l => by
      erw [Pi.comp_apply, Pi.comp_apply, eqToHom_pi_apply, eqToHom_pi_apply]
      rcases eq_or_ne l i with rfl | h
      · erw [colourInsert_map_self, colourInsert_map_self]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        rfl
      · erw [colourInsert_map_other _ _ fun e => h (Fin.succ_injective _ e),
          colourInsert_map_other _ _ h]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        rfl
    have key : ∀ {x y : ShiftedDottedTL k} (g g₀ : x ⟶ y),
        (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map g) =
          (V.lift.map (L.map g₀ 0)).app _ ≫ (V.lift.obj (L.obj y 0)).map
            (eqToHom (hobj x) ≫ L'.map g ≫ eqToHom (hobj y).symm) := by
      intro x y g g₀
      rw [← tail g, ← head g g₀]
      rfl
    constructor
    · refine ⟨fun {x y f g} => ?_⟩
      have h : (V.lift.obj (L.obj y 0)).map (L'.map (f + g)) =
          (V.lift.obj (L.obj y 0)).map (L'.map f) + (V.lift.obj (L.obj y 0)).map (L'.map g) :=
        (hP _ _ i rest').1.map_add
      change (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map (f + g)) =
        (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map f) +
          (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map g)
      rw [key (f + g) 0, key f 0, key g 0]
      simp only [Functor.map_comp, h, Preadditive.add_comp, Preadditive.comp_add]
      rfl
    · refine ⟨fun {x y} f c => ?_⟩
      have h : (V.lift.obj (L.obj y 0)).map (L'.map (c • f)) =
          c • (V.lift.obj (L.obj y 0)).map (L'.map f) :=
        (hP _ _ i rest').2.map_smul f c
      change (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map (c • f)) =
        c • (headTail _ ⋙ Functor.uncurry.obj V.lift).map (L.map f)
      rw [key (c • f) 0, key f 0]
      simp only [Functor.map_comp, h, Linear.smul_comp, Linear.comp_smul]
      rfl

namespace GenFamily

/-- The values with the first entry fixed. -/
def slice (F : GenFamily C (r + 1)) (z : ℤ) (n : ℕ) : GenFamily C r where
  obj t m := F.obj (Fin.cons z t) (Fin.cons n m)
  gen i g a b {t t' m m'} hn hm hd ho := F.gen i.succ g a b (by simpa using hn)
    (by simpa using hm) (by simpa using hd) (fun j hj => by
      cases j using Fin.cases with
      | zero => exact ⟨rfl, rfl⟩
      | succ j => simpa using ho j fun e => hj (congrArg Fin.succ e))

/-- Fixing the first entry keeps the laws. -/
theorem IsExact.slice {F : GenFamily C (r + 1)} (hF : F.IsExact k) (z : ℤ) (n : ℕ) :
    (F.slice z n).IsExact k where
  interchange i g g' a q b := by
    intros; exact hF.interchange i.succ g g' a q b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  comm hij g g' a b c d := by
    intros
    exact hF.comm (fun e => hij (Fin.succ_injective _ e)) g g' a b c d
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  zigzag i a b := by intros; exact hF.zigzag i.succ a b _ _ _ _ _ _ _ _
  zigzag' i a b := by intros; exact hF.zigzag' i.succ a b _ _ _ _ _ _ _ _
  circle i a b := by intros; exact hF.circle i.succ a b _ _ _ _ _ _ _ _
  dotCap i a b := by intros; exact hF.dotCap i.succ a b _ _ _ _ _ _ _ _ _ _ _ _
  dotCup i a b := by intros; exact hF.dotCup i.succ a b _ _ _ _ _ _ _ _ _ _ _ _
  dotSq i a b := by intros; exact hF.dotSq i.succ a b _ _ _ _ _ _ _ _
  neck i a b := by
    intros; exact hF.neck i.succ a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- A generator in the first entry, between the values with that entry fixed. -/
def headGen (F : GenFamily C (r + 1)) (g : DottedTLGen) (z z' : ℤ) (a b n n' : ℕ)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = n') (hd : z - z' = g.degree)
    (t : Fin r → ℤ) (m : Fin r → ℕ) : (F.slice z n).obj t m ⟶ (F.slice z' n').obj t m :=
  F.gen (t := Fin.cons z t) (t' := Fin.cons z' t) (m := Fin.cons n m) (m' := Fin.cons n' m)
    0 g a b hn hm hd.symm (fun j hj => by
      cases j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ j => exact ⟨rfl, rfl⟩)

/-- **Values on generators that satisfy the laws are those of a functor of tuples** linear in each
place. -/
theorem IsExact.exists_functor {F : GenFamily C r} (hF : F.IsExact k) :
    ∃ (Φ : (Fin r → ShiftedDottedTL k) ⥤ C) (_ : LinearInEach Φ)
      (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ F.obj t m),
      ∀ (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
        (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
        (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j),
        Φ.map (genAt i g a b hn hm hd ho) ≫ (e t' m').hom =
          (e t m).hom ≫ F.gen i g a b hn hm hd ho := by
  induction r with
  | zero =>
    refine ⟨(Functor.const _).obj (F.obj Fin.elim0 Fin.elim0), fun i => i.elim0,
      fun t m => eqToIso (congrArg₂ F.obj (Subsingleton.elim _ _) (Subsingleton.elim _ _)),
      fun i => i.elim0⟩
  | succ r ih =>
    choose P hP e he using fun p : ℤ × ℕ => ih (hF.slice p.1 p.2)
    -- a generator in the first place, as a transformation
    let β (g : DottedTLGen) (z z' : ℤ) (a b n n' : ℕ) (hn : a + g.dom + b = n)
        (hm : a + g.cod + b = n') (hd : z - z' = g.degree) (t : Fin r → ℤ) (m : Fin r → ℕ) :
        (P (z, n)).obj (powerTuple k t m) ⟶ (P (z', n')).obj (powerTuple k t m) :=
      (e (z, n) t m).hom ≫ F.headGen g z z' a b n n' hn hm hd t m ≫ (e (z', n') t m).inv
    let α (g : DottedTLGen) (z z' : ℤ) (a b n n' : ℕ) (hn : a + g.dom + b = n)
        (hm : a + g.cod + b = n') (hd : z - z' = g.degree) : P (z, n) ⟶ P (z', n') :=
      natTransFromPowers (hP _) (hP _) (β g z z' a b n n' hn hm hd)
        fun {i g' a' b' t t' m m'} hn' hm' hd' ho' => by
          have h₁ := he (z, n) i g' a' b' hn' hm' hd' ho'
          have h₂ := he (z', n') i g' a' b' hn' hm' hd' ho'
          rw [← cancel_mono (e (z', n') t' m').hom]
          simp only [β, Category.assoc, h₂, reassoc_of% h₁, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
            Category.comp_id]
          exact congrArg (_ ≫ ·) (hF.comm (Fin.succ_ne_zero i) g' g a' b' a b
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    have α_app : ∀ g z z' a b n n' hn hm hd t m,
        (α g z z' a b n n' hn hm hd).app (powerTuple k t m) = β g z z' a b n n' hn hm hd t m :=
      fun g z z' a b n n' hn hm hd t m =>
        extendFromPowers_powerTuple (P (z, n)) (P (z', n')) (β g z z' a b n n' hn hm hd) t m
    let V : DottedTLValues k ((Fin r → ShiftedDottedTL k) ⥤ C) :=
      { obj := fun z n => P (z, n)
        gen := α
        interchange := fun g g' p q l t s s' v n m m' w hn hm hn' hm' hm₂ hl hm₃ hl' h₁ h₂ h₃
            h₄ => by
          refine NatTrans.ext (funext fun X => ?_)
          obtain ⟨T, M, rfl⟩ := exists_eq_powerTuple X
          simp only [NatTrans.comp_app]
          repeat erw [α_app]
          simp only [β, Category.assoc, Iso.inv_hom_id_assoc]
          exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (hF.interchange 0 g g' p q l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).trans
              (Category.assoc _ _ _)))
        zigzag := fun t a b n m h₁ h₂ h₃ h₄ => by
          refine NatTrans.ext (funext fun X => ?_)
          obtain ⟨T, M, rfl⟩ := exists_eq_powerTuple X
          simp only [NatTrans.comp_app,
            NatTrans.id_app]
          repeat erw [α_app]
          simp only [β, Category.assoc, Iso.inv_hom_id_assoc]
          refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (hF.zigzag 0 a b _ _ _ _ _ _ _ _)))).trans ?_
          erw [Category.id_comp, Iso.hom_inv_id]
        zigzag' := fun t a b n m h₁ h₂ h₃ h₄ => by
          refine NatTrans.ext (funext fun X => ?_)
          obtain ⟨T, M, rfl⟩ := exists_eq_powerTuple X
          simp only [NatTrans.comp_app,
            NatTrans.id_app]
          repeat erw [α_app]
          simp only [β, Category.assoc, Iso.inv_hom_id_assoc]
          refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (hF.zigzag' 0 a b _ _ _ _ _ _ _ _)))).trans ?_
          erw [Category.id_comp, Iso.hom_inv_id]
        dotCap := fun t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ hd => by
          refine NatTrans.ext (funext fun X => ?_)
          obtain ⟨T, M, rfl⟩ := exists_eq_powerTuple X
          simp only [NatTrans.comp_app]
          repeat erw [α_app]
          simp only [β, Category.assoc, Iso.inv_hom_id_assoc]
          exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (hF.dotCap 0 a b _ _ _ _ _ _ _ _ _ _ _ _)).trans (Category.assoc _ _ _)))
        dotCup := fun t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ hd => by
          refine NatTrans.ext (funext fun X => ?_)
          obtain ⟨T, M, rfl⟩ := exists_eq_powerTuple X
          simp only [NatTrans.comp_app]
          repeat erw [α_app]
          simp only [β, Category.assoc, Iso.inv_hom_id_assoc]
          exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (hF.dotCup 0 a b _ _ _ _ _ _ _ _ _ _ _ _)).trans (Category.assoc _ _ _)))
        circle := fun t a b n m h₁ h₂ h₃ h₄ => by
          refine NatTrans.ext (funext fun X => ?_)
          obtain ⟨T, M, rfl⟩ := exists_eq_powerTuple X
          simp only [NatTrans.comp_app,
            NatTrans.app_smul, NatTrans.id_app]
          repeat erw [α_app]
          simp only [β, Category.assoc, Iso.inv_hom_id_assoc]
          refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (hF.circle 0 a b _ _ _ _ _ _ _ _)))).trans ?_
          erw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]
        dotSq := fun t s v a b n h₁ h₂ hd hd' => by
          refine NatTrans.ext (funext fun X => ?_)
          obtain ⟨T, M, rfl⟩ := exists_eq_powerTuple X
          simp only [NatTrans.comp_app,
            NatTrans.app_zero]
          repeat erw [α_app]
          simp only [β, Category.assoc, Iso.inv_hom_id_assoc]
          refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (hF.dotSq 0 a b _ _ _ _ _ _ _ _)))).trans ?_
          erw [Limits.zero_comp, Limits.comp_zero]
        neck := fun t s a b n m h₁ h₁' h₂ h₂' h₃ h₄ h₅ h₆ hd => by
          refine NatTrans.ext (funext fun X => ?_)
          obtain ⟨T, M, rfl⟩ := exists_eq_powerTuple X
          simp only [NatTrans.comp_app,
            NatTrans.app_add]
          repeat erw [α_app]
          simp only [β, Category.assoc, Iso.inv_hom_id_assoc]
          simp only [← Category.assoc, ← Preadditive.add_comp]
          refine congrArg (· ≫ _) ?_
          simp only [Category.assoc, ← Preadditive.comp_add]
          exact congrArg (_ ≫ ·) (hF.neck 0 a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) }
    refine ⟨headTail _ ⋙ Functor.uncurry.obj V.lift, fun i rest => ?_, fun t m => ?_, ?_⟩
    · exact linearInEach_uncurry V (fun z n => hP (z, n)) i rest
    · exact (eqToIso (congrArg (fun Q => Q.obj (powerTuple k (Fin.tail t) (Fin.tail m)))
          (V.lift_obj (t 0) (m 0)))) ≪≫ e (t 0, m 0) (Fin.tail t) (Fin.tail m) ≪≫
        eqToIso (congrArg₂ F.obj (Fin.cons_self_tail t) (Fin.cons_self_tail m))
    intro i g a b t t' m m' hn hm hd ho
    obtain ⟨z, T, rfl⟩ : ∃ z T, t = Fin.cons z T := ⟨_, _, (Fin.cons_self_tail t).symm⟩
    obtain ⟨z', T', rfl⟩ : ∃ z T, t' = Fin.cons z T := ⟨_, _, (Fin.cons_self_tail t').symm⟩
    obtain ⟨n, M, rfl⟩ : ∃ n M, m = Fin.cons n M := ⟨_, _, (Fin.cons_self_tail m).symm⟩
    obtain ⟨n', M', rfl⟩ : ∃ n M, m' = Fin.cons n M := ⟨_, _, (Fin.cons_self_tail m').symm⟩
    change (((V.lift.map (genAt (k := k) i g a b hn hm hd ho 0)).app (powerTuple k T M) ≫
      (V.lift.obj (ShiftedDottedTL.obj k z' n')).map
        (fun j => genAt (k := k) i g a b hn hm hd ho j.succ)) ≫ _) = _
    cases i using Fin.cases with
    | zero =>
      obtain rfl : T = T' := funext fun j => (ho j.succ (Fin.succ_ne_zero j)).1
      obtain rfl : M = M' := funext fun j => (ho j.succ (Fin.succ_ne_zero j)).2
      rw [show (fun j : Fin r => genAt (k := k) (0 : Fin (r + 1)) g a b hn hm hd ho j.succ) =
          𝟙 (powerTuple k T M) from funext fun j =>
            genAt_other _ _ _ _ _ _ _ _ (Fin.succ_ne_zero j)]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
      rw [genAt_self]
      erw [V.lift_map_gen g a b hn hm hd]
      simp only [NatTrans.comp_app, eqToHom_app]
      erw [α_app]
      simp only [β, Category.assoc]
      refine Eq.trans (b := eqToHom (congrArg (fun Q => Q.obj (powerTuple k T M))
        (V.lift_obj z n)) ≫ (e (z, n) T M).hom ≫ F.headGen g z z' a b n n' hn hm hd.symm T M ≫
          (e (z', n') T M).inv ≫ eqToHom (congrArg (fun Q => Q.obj (powerTuple k T M))
            (V.lift_obj z' n')).symm ≫ eqToHom (congrArg (fun Q => Q.obj (powerTuple k T M))
            (V.lift_obj z' n')) ≫ (e (z', n') T M).hom ≫ 𝟙 _) ?_ ?_
      · repeat erw [Category.assoc]
        rfl
      · rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc,
          Category.comp_id]
        simp only [Iso.trans_hom, Category.assoc]
        refine congrArg (eqToHom _ ≫ ·) (congrArg ((e (z, n) T M).hom ≫ ·) ?_)
        exact (Category.id_comp _).symm
    | succ i =>
      obtain rfl : z = z' := (ho 0 (Fin.succ_ne_zero i).symm).1
      obtain rfl : n = n' := (ho 0 (Fin.succ_ne_zero i).symm).2
      rw [genAt_other _ _ _ _ _ _ _ _ (Fin.succ_ne_zero i).symm,
        show (fun j : Fin r => genAt (k := k) i.succ g a b hn hm hd ho j.succ) =
          genAt (t := T) (t' := T') (m := M) (m' := M') i g a b hn hm hd
            (fun j hj => ho j.succ fun e => hj (Fin.succ_injective _ e)) from funext fun j => by
          rcases eq_or_ne j i with rfl | hj
          · exact (genAt_self _ g a b hn hm hd ho).trans
              (genAt_self (t := T) (t' := T') (m := M) (m' := M') _ g a b hn hm hd _).symm
          · exact (genAt_other i.succ g a b hn hm hd ho
              fun e => hj (Fin.succ_injective _ e)).trans
              (genAt_other (t := T) (t' := T') (m := M) (m' := M') i g a b hn hm hd _ hj).symm]
      erw [eqToHom_refl, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
        Functor.congr_hom (V.lift_obj z n)]
      refine Eq.trans (b := eqToHom (congrArg (fun Q => Q.obj (powerTuple k T M))
        (V.lift_obj z n)) ≫ (P (z, n)).map (genAt (k := k) (t := T) (t' := T') (m := M) (m' := M')
          i g a b hn hm hd fun j hj => ho j.succ fun e => hj (Fin.succ_injective _ e)) ≫
          eqToHom (congrArg (fun Q => Q.obj (powerTuple k T' M')) (V.lift_obj z n)).symm ≫
            eqToHom (congrArg (fun Q => Q.obj (powerTuple k T' M')) (V.lift_obj z n)) ≫
              (e (z, n) T' M').hom ≫ 𝟙 _) ?_ ?_
      · repeat erw [Category.assoc]
        rfl
      · rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
        refine (congrArg (eqToHom _ ≫ ·) (he (z, n) i g a b _ _ _ _)).trans ?_
        simp only [Iso.trans_hom, Category.assoc]
        refine congrArg (eqToHom _ ≫ ·) (congrArg ((e (z, n) T M).hom ≫ ·) ?_)
        exact (Category.id_comp _).symm

end GenFamily

end FoamCat
