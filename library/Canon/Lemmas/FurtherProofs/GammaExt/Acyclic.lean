import Canon.Lemmas.FurtherProofs.GammaExt.Tuples

/-!
# Extensions by an additive functor on finite pointed sets

Let `A` be an additive functor on finite pointed sets: an element of `A⟨m⟩` is determined by its
`m` images in `A⟨1⟩`.  If `A⟨1⟩` is injective, the functors of tuples have no higher extensions by
`A`, and a functor that is zero on the sets with at most `n + 1` points has no extensions by `A` in
the degrees up to `n`.

## Main results

* `HigherCat.GammaExt.subsingleton_ext_tuples`: the functors of tuples are acyclic.
* `HigherCat.GammaExt.subsingleton_ext_const`: the constant functors are acyclic.
* `HigherCat.GammaExt.subsingleton_ext_of_small`: functors that are zero on small sets.
-/

universe w

open CategoryTheory Limits Abelian

namespace HigherCat

namespace SegalGamma

/-- The map to the pointed set with one element. -/
def toZero (m : ℕ) : @Quiver.Hom SegalGamma _ m (0 : ℕ) :=
  ofFun fun _ => 0

/-- The map from the pointed set with one element. -/
def zeroTo (m : ℕ) : @Quiver.Hom SegalGamma _ (0 : ℕ) m :=
  ofFun fun i => i.elim0

theorem comp_toZero {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) : f ≫ toZero k = toZero m :=
  hom_ext fun _ => Subsingleton.elim (α := Fin 1) _ _

theorem zeroTo_comp {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) : zeroTo m ≫ f = zeroTo k :=
  hom_ext fun j => by
    rw [Subsingleton.elim (α := Fin 1) j 0]
    exact f.hom.map_point

theorem zeroTo_zero : zeroTo 0 = 𝟙 _ :=
  hom_ext fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The map of `⟨m⟩` that keeps the first `k` points and sends the others to the base point. -/
def trunc (m k : ℕ) : @Quiver.Hom SegalGamma _ m m :=
  ofFun fun j => if (j : ℕ) < k then j.succ else 0

/-- The map from `⟨m⟩` to `⟨m + 1⟩` that keeps the points before `i`, sends `i` to the new point and
the others to the base point. -/
def move {m : ℕ} (i : Fin m) : @Quiver.Hom SegalGamma _ m (m + 1 : ℕ) :=
  ofFun fun j => if j < i then j.succ.castSucc else if j = i then Fin.last (m + 1) else 0

theorem trunc_succ (m k : ℕ) (j : Fin m) :
    (trunc m k).hom.toFun j.succ = if (j : ℕ) < k then j.succ else 0 :=
  rfl

theorem trunc_self (m : ℕ) : trunc m m = 𝟙 _ :=
  hom_ext fun j => by
    refine Fin.cases rfl (fun i => ?_) j
    exact (trunc_succ m m i).trans (if_pos i.2)

theorem trunc_zero (m : ℕ) : trunc m 0 = toZero m ≫ zeroTo m :=
  hom_ext fun j => by
    refine Fin.cases rfl (fun i => ?_) j
    exact (trunc_succ m 0 i).trans (if_neg (Nat.not_lt_zero _))

/-- The map `move i`, followed by the map that sends the last point to `z`. -/
theorem move_comp_collapseLast_succ {m : ℕ} (i : Fin m) (z : Fin (m + 1)) (j : Fin m) :
    (move i ≫ collapseLast z).hom.toFun j.succ =
      if j < i then j.succ else if j = i then z else 0 := by
  change (collapseLast z).hom.toFun
    (if j < i then j.succ.castSucc else if j = i then Fin.last (m + 1) else 0) = _
  split_ifs
  · exact collapseLast_castSucc z _
  · exact collapseLast_last z
  · exact collapseLast_castSucc z 0

theorem move_comp_collapseLast {m : ℕ} (i : Fin m) :
    move i ≫ collapseLast i.succ = trunc m (i + 1) :=
  hom_ext fun j => by
    refine Fin.cases (collapseLast_castSucc i.succ 0) (fun l => ?_) j
    rw [move_comp_collapseLast_succ, trunc_succ]
    rcases lt_trichotomy l i with h | h | h
    · rw [if_pos h, if_pos (Nat.lt_succ_of_lt h)]
    · rw [if_neg h.not_lt, if_pos h, if_pos (by rw [h]; exact Nat.lt_succ_self _), h]
    · rw [if_neg h.not_gt, if_neg h.ne', if_neg (Nat.not_lt.2 h)]

theorem move_comp_collapseLast_zero {m : ℕ} (i : Fin m) :
    move i ≫ collapseLast 0 = trunc m i :=
  hom_ext fun j => by
    refine Fin.cases (collapseLast_castSucc 0 0) (fun l => ?_) j
    rw [move_comp_collapseLast_succ, trunc_succ, ite_self]
    rfl

/-- The map from `⟨1⟩` to `⟨m⟩` with value `z` at `1`. -/
def point {m : ℕ} (z : Fin (m + 1)) : @Quiver.Hom SegalGamma _ (1 : ℕ) m :=
  ofFun fun _ => z

/-- Two maps out of `⟨1⟩` are equal when they agree at `1`. -/
theorem hom_ext_one {m : ℕ} {f g : @Quiver.Hom SegalGamma _ (1 : ℕ) m}
    (h : f.hom.toFun 1 = g.hom.toFun 1) : f = g :=
  hom_ext fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact f.hom.map_point.trans g.hom.map_point.symm
    · rw [Subsingleton.elim i 0]
      exact h

theorem point_comp {m k : ℕ} (z : Fin (m + 1)) (f : @Quiver.Hom SegalGamma _ m k) :
    point z ≫ f = point (f.hom.toFun z) :=
  hom_ext_one rfl

theorem segalMorphism_succ_self {m : ℕ} (i : Fin m) : (segalMorphism m i).hom.toFun i.succ = 1 :=
  if_pos rfl

theorem segalMorphism_of_ne {m : ℕ} (i : Fin m) (j : Fin (m + 1)) (h : j ≠ i.succ) :
    (segalMorphism m i).hom.toFun j = 0 :=
  if_neg fun h' => h (Fin.ext h')

theorem collapseLast_comp_segalMorphism {m : ℕ} (i : Fin m) :
    collapseLast 0 ≫ segalMorphism m i = segalMorphism (m + 1) i.castSucc :=
  hom_ext fun j => by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · refine (congrArg (segalMorphism m i).hom.toFun (collapseLast_last 0)).trans ?_
      rw [segalMorphism_of_ne _ _ (Fin.succ_ne_zero i).symm, segalMorphism_of_ne]
      rw [← Fin.succ_last]
      exact fun h => (Fin.castSucc_lt_last i).ne (Fin.succ_injective _ h).symm
    · refine (congrArg (segalMorphism m i).hom.toFun (collapseLast_castSucc 0 l)).trans ?_
      rfl

theorem addPoint_map_comp_segalMorphism {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    addPoint.map f ≫ segalMorphism (k + 1) (Fin.last k) = segalMorphism (m + 1) (Fin.last m) :=
  hom_ext fun j => by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · refine (congrArg (segalMorphism (k + 1) (Fin.last k)).hom.toFun
        (addPointMap_last f.hom.toFun)).trans ?_
      exact (segalMorphism_succ_self (Fin.last k)).trans (segalMorphism_succ_self (Fin.last m)).symm
    · refine (congrArg (segalMorphism (k + 1) (Fin.last k)).hom.toFun
        (addPointMap_castSucc f.hom.toFun l)).trans ?_
      exact (segalMorphism_of_ne _ _ (Fin.castSucc_lt_last _).ne).trans
        (segalMorphism_of_ne (Fin.last m) _ (Fin.castSucc_lt_last l).ne).symm

end SegalGamma

namespace GammaExt

/-- An additive functor on finite pointed sets: an element of its value at `⟨m⟩` is determined by
its images under the Segal morphisms. -/
def IsSeparated (A : SegalGamma ⥤ AddCommGrpCat.{0}) : Prop :=
  ∀ (m : ℕ) (x : A.obj m),
    (∀ i : Fin m, (A.map (SegalGamma.segalMorphism m i)).hom x = 0) → x = 0

/-- The constant functor on an injective abelian group is injective. -/
theorem injective_const (D : AddCommGrpCat.{0}) (hD : Injective D) :
    Injective ((Functor.const SegalGamma).obj D) :=
  ⟨fun {G' G} g f _ => by
    have hf : Mono (f.app (0 : ℕ)) := inferInstance
    obtain ⟨e, he⟩ : ∃ e : G.obj (0 : ℕ) ⟶ D, f.app (0 : ℕ) ≫ e = g.app (0 : ℕ) :=
      hD.factors (g.app (0 : ℕ)) (f.app (0 : ℕ))
    refine ⟨{ app := fun m : ℕ => G.map (SegalGamma.toZero m) ≫ e
              naturality := fun m k h => ?_ }, ?_⟩
    · refine (Category.assoc _ _ _).symm.trans ?_
      rw [← G.map_comp, SegalGamma.comp_toZero]
      exact (Category.comp_id _).symm
    · refine NatTrans.ext (funext fun m : ℕ => ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      rw [← f.naturality, Category.assoc, he, g.naturality]
      exact Category.comp_id _⟩

/-- An additive functor is zero at the pointed set with one element. -/
theorem IsSeparated.eq_zero {A : SegalGamma ⥤ AddCommGrpCat.{0}} (hA : IsSeparated A)
    (x : A.obj (0 : ℕ)) : x = 0 :=
  hA 0 x fun i => i.elim0

/-- An additive functor sends the constant map of `⟨1⟩` to zero. -/
theorem IsSeparated.map_point_zero {A : SegalGamma ⥤ AddCommGrpCat.{0}} (hA : IsSeparated A)
    (m : ℕ) (x : A.obj (1 : ℕ)) : (A.map (SegalGamma.point (0 : Fin (m + 1)))).hom x = 0 := by
  have h : SegalGamma.point (0 : Fin (m + 1)) = SegalGamma.toZero 1 ≫ SegalGamma.zeroTo m :=
    SegalGamma.hom_ext_one rfl
  rw [h, map_comp_apply, hA.eq_zero ((A.map (SegalGamma.toZero 1)).hom x), map_zero]

/-- An element of an additive functor that dies when the last point goes to the base point comes
from the last point. -/
theorem IsSeparated.map_point_last {A : SegalGamma ⥤ AddCommGrpCat.{0}} (hA : IsSeparated A)
    {m : ℕ} (x : A.obj (m + 1 : ℕ))
    (hx : (A.map (SegalGamma.collapseLast (m := m) 0)).hom x = 0) :
    (A.map (SegalGamma.point (Fin.last (m + 1)))).hom
      ((A.map (SegalGamma.segalMorphism (m + 1) (Fin.last m))).hom x) = x := by
  refine sub_eq_zero.1 (hA (m + 1) _ fun i => ?_)
  rw [map_sub, sub_eq_zero, ← map_comp_apply A (SegalGamma.point _), SegalGamma.point_comp]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h : SegalGamma.point ((SegalGamma.segalMorphism (m + 1) (Fin.last m)).hom.toFun
        (Fin.last (m + 1))) = 𝟙 _ :=
      SegalGamma.hom_ext_one (SegalGamma.segalMorphism_succ_self (Fin.last m))
    rw [h, A.map_id]
    rfl
  · rw [SegalGamma.segalMorphism_of_ne, hA.map_point_zero,
      ← SegalGamma.collapseLast_comp_segalMorphism, map_comp_apply, hx, map_zero]
    rw [← Fin.succ_last]
    exact fun h => (Fin.castSucc_lt_last j).ne (Fin.succ_injective _ h).symm

/-- The new part of an additive functor `A` is a retract of the constant functor on `A⟨1⟩`, so it is
injective if `A⟨1⟩` is. -/
theorem injective_newPart {A : SegalGamma ⥤ AddCommGrpCat.{0}} (hA : IsSeparated A)
    (hD : Injective (A.obj (1 : ℕ))) : Injective (newPart.obj A) := by
  refine injective_of_section (B := (Functor.const SegalGamma).obj (A.obj (1 : ℕ)))
    (subFunctor.ι (hK := map_addPoint_mem_ker _) ≫
      { app := fun m : ℕ => A.map (SegalGamma.segalMorphism (m + 1) (Fin.last m))
        naturality := fun m k f => ?_ })
    (subFunctor.lift (hK := map_addPoint_mem_ker _)
      { app := fun m : ℕ => A.map (SegalGamma.point (Fin.last (m + 1)))
        naturality := fun m k f => ?_ } fun m x => ?_) ?_ (injective_const _ hD)
  · refine (A.map_comp _ _).symm.trans ((congrArg _ ?_).trans (Category.comp_id _).symm)
    exact SegalGamma.addPoint_map_comp_segalMorphism f
  · refine (Category.id_comp _).trans (Eq.trans (congrArg _ ?_) (A.map_comp _ _))
    exact SegalGamma.hom_ext_one (SegalGamma.addPointMap_last _).symm
  · refine (map_comp_apply A _ _ x).symm.trans ?_
    refine Eq.trans (congrArg (fun t => (A.map t).hom x) ?_) (hA.map_point_zero m x)
    exact SegalGamma.hom_ext_one (SegalGamma.collapseLast_last _)
  · exact NatTrans.ext (funext fun m : ℕ => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
      Subtype.ext (hA.map_point_last x.1 x.2))

/-- The constant functors are left adjoint to the value at the pointed set with one element. -/
def constAdjunction : Functor.const SegalGamma ⊣
    (evaluation SegalGamma AddCommGrpCat.{0}).obj (0 : ℕ) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M F =>
        { toFun := fun φ => φ.app (0 : ℕ)
          invFun := fun g =>
            { app := fun m : ℕ => g ≫ F.map (SegalGamma.zeroTo m)
              naturality := fun (m k : ℕ) f => by
                refine (Category.id_comp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
                exact congrArg (g ≫ ·) ((congrArg _ (SegalGamma.zeroTo_comp f).symm).trans
                  (F.map_comp _ _)) }
          left_inv := fun φ => NatTrans.ext (funext fun m : ℕ =>
            (φ.naturality (SegalGamma.zeroTo m)).symm.trans (Category.id_comp _))
          right_inv := fun g => (congrArg (g ≫ ·) ((congrArg F.map SegalGamma.zeroTo_zero).trans
            (F.map_id _))).trans (Category.comp_id g) } }

instance : newPart.PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance : tuples.PreservesMonomorphisms where
  preserves {G G'} φ _ := by
    have : ∀ m : SegalGamma, Mono ((tuples.map φ).app m) := fun m => by
      have h : Function.Injective (φ.app m) := (AddCommGrpCat.mono_iff_injective _).1 inferInstance
      refine (AddCommGrpCat.mono_iff_injective _).2 fun a b hab => funext fun i => h ?_
      exact congrFun hab i
    exact NatTrans.mono_of_mono_app _

/-- The inclusion of a pointed set into the one with one more point is a section. -/
theorem map_collapseLast_map_inclusion (H : SegalGamma ⥤ AddCommGrpCat.{0}) {m : ℕ}
    (z : Fin (m + 1)) (x : H.obj m) :
    (H.map (SegalGamma.collapseLast z)).hom ((H.map (SegalGamma.inclusion m)).hom x) = x := by
  rw [← map_comp_apply, SegalGamma.inclusion_comp_collapseLast, H.map_id]
  rfl

instance : newPart.PreservesEpimorphisms where
  preserves {H H'} φ _ := by
    have : ∀ m : ℕ, Epi ((newPart.map φ).app m) := fun m => by
      have h : Function.Surjective (φ.app (m + 1 : ℕ)).hom :=
        (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
      refine (AddCommGrpCat.epi_iff_surjective _).2 fun x => ?_
      obtain ⟨y, hy⟩ := h x.1
      refine ⟨⟨y - (H.map (SegalGamma.inclusion m)).hom
        ((H.map (SegalGamma.collapseLast 0)).hom y), ?_⟩, Subtype.ext ?_⟩
      · refine (map_sub (H.map (SegalGamma.collapseLast (m := m) 0)).hom _ _).trans ?_
        rw [map_collapseLast_map_inclusion, sub_self]
      · refine (map_sub (φ.app (m + 1 : ℕ)).hom _ _).trans ?_
        have h1 : (φ.app (m + 1 : ℕ)).hom ((H.map (SegalGamma.inclusion m)).hom
            ((H.map (SegalGamma.collapseLast 0)).hom y)) = (H'.map (SegalGamma.inclusion m)).hom
            ((H'.map (SegalGamma.collapseLast 0)).hom ((φ.app (m + 1 : ℕ)).hom y)) := by
          rw [app_map_apply, app_map_apply]
        rw [h1, hy]
        refine (congrArg (x.1 - ·) ((congrArg _ x.2).trans (map_zero _))).trans (sub_zero _)
    exact NatTrans.epi_of_epi_app _

/-- If a functor is zero at the pointed set with one element, every element is a sum of values of
elements of the new part. -/
theorem surjective_tuplesCounit (F : SegalGamma ⥤ AddCommGrpCat.{0})
    (hF : ∀ x : F.obj (0 : ℕ), x = 0) (m : ℕ) :
    Function.Surjective ((tuplesCounit F).app m).hom := by
  intro b
  let g : ℕ → F.obj m := fun k => (F.map (SegalGamma.trunc m k)).hom b
  have h0 : g 0 = 0 := by
    change (F.map (SegalGamma.trunc m 0)).hom b = 0
    rw [SegalGamma.trunc_zero, map_comp_apply, hF ((F.map (SegalGamma.toZero m)).hom b), map_zero]
  have hm : g m = b := by
    change (F.map (SegalGamma.trunc m m)).hom b = b
    rw [SegalGamma.trunc_self, F.map_id]
    rfl
  have h : ∀ i : Fin m, ∃ a : (newPart.obj F).obj m,
      newPart.eval F i.succ a = g (i + 1) - g i := fun i => by
    refine ⟨⟨(F.map (SegalGamma.move i)).hom b - (F.map (SegalGamma.inclusion m)).hom (g i), ?_⟩,
      ?_⟩
    · refine (map_sub (F.map (SegalGamma.collapseLast (m := m) 0)).hom _ _).trans ?_
      rw [map_collapseLast_map_inclusion, ← map_comp_apply,
        SegalGamma.move_comp_collapseLast_zero, sub_self]
    · refine (map_sub (F.map (SegalGamma.collapseLast (m := m) i.succ)).hom _ _).trans ?_
      rw [map_collapseLast_map_inclusion, ← map_comp_apply, SegalGamma.move_comp_collapseLast]
  choose a ha using h
  refine ⟨a, ?_⟩
  change ∑ i : Fin m, newPart.eval F i.succ (a i) = b
  rw [Finset.sum_congr rfl fun i _ => ha i,
    Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) m, Finset.sum_range_sub, h0, hm, sub_zero]

variable [HasExt.{w} (SegalGamma ⥤ AddCommGrpCat.{0})] {A : SegalGamma ⥤ AddCommGrpCat.{0}}

/-- The functors of tuples have no higher extensions by an additive functor `A` with `A⟨1⟩`
injective. -/
theorem subsingleton_ext_tuples (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ)))
    (G : SegalGamma ⥤ AddCommGrpCat.{0}) (n : ℕ) :
    Subsingleton (Ext.{w} (tuples.obj G) A (n + 1)) :=
  have := isGrothendieckAbelian_functor SegalGamma
  subsingleton_of_injective_right tuplesAdjunction G n A (injective_newPart hA hD)

/-- The constant functors have no higher extensions by an additive functor. -/
theorem subsingleton_ext_const (hA : IsSeparated A) (M : AddCommGrpCat.{0}) (n : ℕ) :
    Subsingleton (Ext.{w} ((Functor.const SegalGamma).obj M) A (n + 1)) :=
  have := isGrothendieckAbelian_functor SegalGamma
  subsingleton_of_injective_right constAdjunction M n A
    ⟨fun g _ _ => ⟨0, AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
      (hA.eq_zero (g.hom x)).symm⟩⟩

/-- The tuples with entries in the kernel of a transformation have no higher extensions by an
additive functor `A` with `A⟨1⟩` injective. -/
theorem subsingleton_ext_ker_tuples (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ)))
    {G G' : SegalGamma ⥤ AddCommGrpCat.{0}} (θ : G ⟶ G') (n : ℕ) :
    Subsingleton (Ext.{w} (kerFunctor (tuples.map θ)) A (n + 1)) := by
  refine subsingleton_of_bijective (φ := subFunctor.lift (hK := map_mem_ker (tuples.map θ))
    (tuples.map (kerFunctor.ι θ)) fun m a => funext fun i => (a i).2) (fun m => ⟨?_, ?_⟩) A (n + 1)
    (subsingleton_ext_tuples hA hD (kerFunctor θ) n)
  · intro a b h
    exact funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i)
  · intro x
    exact ⟨fun i => ⟨x.1 i, congrFun x.2 i⟩, rfl⟩

/-- A functor that is zero at `⟨1⟩` has no maps to an additive functor. -/
theorem subsingleton_ext_zero (hA : IsSeparated A) (F : SegalGamma ⥤ AddCommGrpCat.{0})
    (hF : ∀ x : F.obj (1 : ℕ), x = 0) : Subsingleton (Ext.{w} F A 0) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have h : φ = 0 := NatTrans.ext (funext fun m : ℕ => AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun x => hA m _ fun i => by
      rw [← app_map_apply, hF ((F.map (SegalGamma.segalMorphism m i)).hom x), map_zero])
  rw [h, Ext.mk₀_zero]

/-- A functor that is zero on the pointed sets with at most `n + 1` elements other than the base
point has no extensions of degree `n` by an additive functor `A` with `A⟨1⟩` injective. -/
theorem subsingleton_ext_of_small (hA : IsSeparated A) (hD : Injective (A.obj (1 : ℕ))) (n : ℕ)
    (F : SegalGamma ⥤ AddCommGrpCat.{0}) (hF : ∀ m : ℕ, m ≤ n + 1 → ∀ x : F.obj m, x = 0) :
    Subsingleton (Ext.{w} F A n) := by
  induction n generalizing F with
  | zero => exact subsingleton_ext_zero hA F (hF 1 le_rfl)
  | succ n ih =>
    refine subsingleton_of_surjective (J := SegalGamma)
      (surjective_tuplesCounit F (hF 0 (Nat.zero_le _))) A n (ih _ fun m hm x => ?_)
      (subsingleton_ext_tuples hA hD (newPart.obj F) n)
    exact Subtype.ext (funext fun i => Subtype.ext (hF (m + 1) (Nat.succ_le_succ hm) (x.1 i).1))

end GammaExt

end HigherCat
