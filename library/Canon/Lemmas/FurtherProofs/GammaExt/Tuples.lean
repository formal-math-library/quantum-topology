import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.FurtherProofs.GammaExt.ExtVanishing

/-!
# Tuples with values in a functor on finite pointed sets

For a functor `G` from finite pointed sets to abelian groups, the `m`-tuples of elements of
`G⟨m⟩` form again such a functor.  It has a right adjoint, which sends `H` to the elements of
`H⟨m + 1⟩` that die when the last point goes to the base point.

## Main definitions

* `HigherCat.GammaExt.tuples`: the functor of tuples.
* `HigherCat.GammaExt.newPart`: its right adjoint.
* `HigherCat.GammaExt.tuplesAdjunction`: the adjunction.
-/

open CategoryTheory

namespace HigherCat

namespace SegalGamma

/-- The extension of a map of the pointed sets `{0, …, m}` and `{0, …, k}` by one more point,
which goes to the new point. -/
def addPointMap {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) : Fin (m + 1 + 1) → Fin (k + 1 + 1) :=
  Fin.lastCases (Fin.last (k + 1)) fun j => (f j).castSucc

theorem addPointMap_castSucc {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (j : Fin (m + 1)) :
    addPointMap f j.castSucc = (f j).castSucc :=
  Fin.lastCases_castSucc _

theorem addPointMap_last {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) :
    addPointMap f (Fin.last (m + 1)) = Fin.last (k + 1) :=
  Fin.lastCases_last

/-- Adding a last point to a finite pointed set, as a functor. -/
def addPoint : SegalGamma ⥤ SegalGamma where
  obj := fun m : ℕ => (m + 1 : ℕ)
  map f := InducedCategory.homMk
    { toFun := addPointMap f.hom.toFun
      map_point := (addPointMap_castSucc _ 0).trans (congrArg Fin.castSucc f.hom.map_point) }
  map_id m := hom_ext fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact addPointMap_last _
    · exact addPointMap_castSucc _ _
  map_comp f g := hom_ext fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (addPointMap_last _).trans
        ((congrArg (addPointMap g.hom.toFun) (addPointMap_last _)).trans (addPointMap_last _)).symm
    · exact (addPointMap_castSucc _ _).trans
        ((congrArg (addPointMap g.hom.toFun) (addPointMap_castSucc _ _)).trans
          (addPointMap_castSucc _ _)).symm

/-- The inclusion of a finite pointed set into the one with one more point. -/
def inclusion (m : ℕ) : @Quiver.Hom SegalGamma _ m (m + 1 : ℕ) :=
  InducedCategory.homMk
    { toFun := Fin.castSucc
      map_point := rfl }

/-- The map that sends the last point to `z` and every other point to itself. -/
def collapseLast {m : ℕ} (z : Fin (m + 1)) : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) m :=
  InducedCategory.homMk
    { toFun := Fin.lastCases z fun j => j
      map_point := Fin.lastCases_castSucc (motive := fun _ => Fin (m + 1)) 0 }

theorem collapseLast_castSucc {m : ℕ} (z : Fin (m + 1)) (j : Fin (m + 1)) :
    (collapseLast z).hom.toFun j.castSucc = j :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (m + 1)) _

theorem collapseLast_last {m : ℕ} (z : Fin (m + 1)) :
    (collapseLast z).hom.toFun (Fin.last (m + 1)) = z :=
  Fin.lastCases_last (motive := fun _ => Fin (m + 1))

theorem inclusion_comp_collapseLast {m : ℕ} (z : Fin (m + 1)) :
    inclusion m ≫ collapseLast z = 𝟙 _ :=
  hom_ext fun j => collapseLast_castSucc z j

theorem inclusion_comp_addPoint_map {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    inclusion m ≫ addPoint.map f = f ≫ inclusion k :=
  hom_ext fun j => addPointMap_castSucc _ j

theorem addPoint_map_comp_collapseLast {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (z : Fin (m + 1)) :
    addPoint.map f ≫ collapseLast (f.hom.toFun z) = collapseLast z ≫ f :=
  hom_ext fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (congrArg _ (addPointMap_last _)).trans
        ((collapseLast_last _).trans (congrArg f.hom.toFun (collapseLast_last z)).symm)
    · exact (congrArg _ (addPointMap_castSucc _ _)).trans
        ((collapseLast_castSucc _ _).trans (congrArg f.hom.toFun (collapseLast_castSucc z i)).symm)

theorem addPoint_map_inclusion_comp_collapseLast (m : ℕ) :
    addPoint.map (inclusion m) ≫ collapseLast (Fin.last (m + 1)) = 𝟙 _ :=
  hom_ext fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (congrArg _ (addPointMap_last _)).trans (collapseLast_last _)
    · exact (congrArg _ (addPointMap_castSucc _ _)).trans (collapseLast_castSucc _ _)

end SegalGamma

namespace GammaExt

/-- The push-forward of a tuple with values in a functor `G` on finite pointed sets: the entries
are moved by `G` and then summed over the fibres. -/
def tuplePush (G : SegalGamma ⥤ AddCommGrpCat.{0}) {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    (Fin m → G.obj m) →+ (Fin k → G.obj k) where
  toFun a := gammaPush f.hom.toFun ((G.map f).hom ∘ a)
  map_zero' := by
    funext j
    simp [gammaPush]
  map_add' a b := by
    funext j
    simp only [gammaPush, Function.comp_apply, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

/-- The functor of tuples: for a functor `G` on finite pointed sets, the `m`-tuples of elements of
`G⟨m⟩`. -/
def tuples : (SegalGamma ⥤ AddCommGrpCat.{0}) ⥤ SegalGamma ⥤ AddCommGrpCat.{0} where
  obj G :=
    { obj := fun m => AddCommGrpCat.of (Fin m → G.obj m)
      map := fun f => AddCommGrpCat.ofHom (tuplePush G f)
      map_id := fun m => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => by
        have h : (G.map (𝟙 m)).hom ∘ a = a := by
          rw [G.map_id]
          rfl
        exact (congrArg (gammaPush _) h).trans (gammaPush_id a)
      map_comp := fun {m k l} f g => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => by
        have h : (G.map (f ≫ g)).hom ∘ a = (G.map g).hom ∘ (G.map f).hom ∘ a := by
          rw [G.map_comp]
          rfl
        refine (congrArg (gammaPush _) h).trans ?_
        refine (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point _).symm.trans ?_
        exact congrArg (gammaPush g.hom.toFun) (gammaPush_map (G.map g).hom f.hom.toFun _).symm }
  map φ :=
    { app := fun m => AddCommGrpCat.ofHom
        { toFun := fun a i => (φ.app m).hom (a i)
          map_zero' := funext fun _ => map_zero _
          map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
      naturality := fun {m k} f => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => by
        refine (gammaPush_map (φ.app k).hom f.hom.toFun _).trans ?_
        refine congrArg (gammaPush f.hom.toFun) (funext fun i => ?_)
        exact congrArg (fun t => t.hom (a i)) (φ.naturality f) }
  map_id G := rfl
  map_comp φ ψ := rfl

/-- The push-forward of a tuple with one non-zero entry. -/
theorem tuplePush_single (G : SegalGamma ⥤ AddCommGrpCat.{0}) {m k : ℕ}
    (f : @Quiver.Hom SegalGamma _ m k) (i : Fin m) (x : G.obj m) (j : Fin k) :
    tuplePush G f (Pi.single i x) j =
      if f.hom.toFun i.succ = j.succ then (G.map f).hom x else 0 := by
  change gammaPush f.hom.toFun _ j = _
  rw [gammaPush, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The maps of the points that stay commute with the map that sends the last point to the base
point. -/
theorem map_collapseLast_map_addPoint (H : SegalGamma ⥤ AddCommGrpCat.{0}) {m k : ℕ}
    (f : @Quiver.Hom SegalGamma _ m k) (z : Fin (m + 1)) (x : H.obj (m + 1 : ℕ)) :
    (H.map (SegalGamma.collapseLast (f.hom.toFun z))).hom
        ((H.map (SegalGamma.addPoint.map f)).hom x) =
      (H.map f).hom ((H.map (SegalGamma.collapseLast z)).hom x) := by
  have h := congrArg (fun t => (H.map t).hom x) (SegalGamma.addPoint_map_comp_collapseLast f z)
  exact (map_comp_apply H _ _ x).symm.trans (h.trans (map_comp_apply H _ _ x))

/-- The elements that die when the last point goes to the base point are stable under the maps of
the other points. -/
theorem map_addPoint_mem_ker (H : SegalGamma ⥤ AddCommGrpCat.{0}) {m k : SegalGamma} (f : m ⟶ k)
    (x : (SegalGamma.addPoint ⋙ H).obj m)
    (hx : x ∈ (H.map (SegalGamma.collapseLast (m := m) 0)).hom.ker) :
    ((SegalGamma.addPoint ⋙ H).map f).hom x ∈
      (H.map (SegalGamma.collapseLast (m := k) 0)).hom.ker := by
  have h := map_collapseLast_map_addPoint H f 0 x
  rw [f.hom.map_point] at h
  refine h.trans ?_
  rw [(hx : (H.map (SegalGamma.collapseLast (m := m) 0)).hom x = 0), map_zero]

/-- The new part of a functor `H` on finite pointed sets: the elements of `H⟨m + 1⟩` that die when
the last point goes to the base point. -/
def newPart : (SegalGamma ⥤ AddCommGrpCat.{0}) ⥤ SegalGamma ⥤ AddCommGrpCat.{0} where
  obj H := subFunctor (SegalGamma.addPoint ⋙ H)
    (fun m => (H.map (SegalGamma.collapseLast (m := m) 0)).hom.ker) (map_addPoint_mem_ker H)
  map {H H'} φ := subFunctor.lift (subFunctor.ι ≫ Functor.whiskerLeft SegalGamma.addPoint φ)
    fun m x => by
      have h := congrArg (fun t => t.hom x.1) (φ.naturality (SegalGamma.collapseLast (m := m) 0))
      refine h.symm.trans ((congrArg (φ.app m).hom x.2).trans (map_zero _))
  map_id H := rfl
  map_comp φ ψ := rfl

/-- A sum over the elements of a pointed set other than the base point that sees one element
only. -/
theorem sum_ite_succ {M : Type*} [AddCommMonoid M] {k : ℕ} (F : Fin (k + 1) → M) (hF : F 0 = 0)
    (z : Fin (k + 1)) : ∑ j : Fin k, (if z = j.succ then F j.succ else 0) = F z := by
  rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨i, rfl⟩
  · rw [hF]
    exact Finset.sum_eq_zero fun j _ => if_neg (Fin.succ_ne_zero j).symm
  · rw [Finset.sum_eq_single i]
    · exact if_pos rfl
    · intro j _ hj
      exact if_neg fun h => hj (Fin.succ_injective _ h).symm
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- The value on the new part of a functor of the map that sends the last point to `z`. -/
def newPart.eval (H : SegalGamma ⥤ AddCommGrpCat.{0}) {m : ℕ} (z : Fin (m + 1)) :
    (newPart.obj H).obj m →+ H.obj m :=
  (H.map (SegalGamma.collapseLast z)).hom.comp (AddSubgroup.subtype _)

theorem newPart.eval_zero (H : SegalGamma ⥤ AddCommGrpCat.{0}) {m : ℕ}
    (x : (newPart.obj H).obj m) : newPart.eval H 0 x = 0 :=
  x.2

theorem newPart.eval_map (H : SegalGamma ⥤ AddCommGrpCat.{0}) {m k : ℕ}
    (f : @Quiver.Hom SegalGamma _ m k) (z : Fin (m + 1)) (x : (newPart.obj H).obj m) :
    newPart.eval H (f.hom.toFun z) (((newPart.obj H).map f).hom x) =
      (H.map f).hom (newPart.eval H z x) :=
  map_collapseLast_map_addPoint H f z x.1

/-- The sum of the values of a tuple of elements of the new part, each at its own point. -/
def tuplesCounit (H : SegalGamma ⥤ AddCommGrpCat.{0}) : tuples.obj (newPart.obj H) ⟶ H where
  app m := AddCommGrpCat.ofHom
    { toFun := fun a => ∑ i : Fin m, newPart.eval H i.succ (a i)
      map_zero' := Finset.sum_eq_zero fun i _ => map_zero _
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => map_add _ _ _ }
  naturality {m k} f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => by
    change ∑ j : Fin k, newPart.eval H j.succ (tuplePush (newPart.obj H) f a j) =
      (H.map f).hom (∑ i : Fin m, newPart.eval H i.succ (a i))
    have h : ∀ j : Fin k, newPart.eval H j.succ (tuplePush (newPart.obj H) f a j) =
        ∑ i : Fin m, if f.hom.toFun i.succ = j.succ then
          newPart.eval H j.succ (((newPart.obj H).map f).hom (a i)) else 0 := fun j => by
      refine (map_sum (newPart.eval H j.succ) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
      split_ifs
      · rfl
      · exact map_zero _
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (sum_ite_succ (fun z => newPart.eval H z (((newPart.obj H).map f).hom (a i)))
      (newPart.eval_zero H _) _).trans (newPart.eval_map H f i.succ (a i))

/-- The element of the new part of the tuples whose only entry, at the new point, is a given
element. -/
def tuplesUnit (G : SegalGamma ⥤ AddCommGrpCat.{0}) : G ⟶ newPart.obj (tuples.obj G) :=
  subFunctor.lift (hK := map_addPoint_mem_ker _)
    { app := fun m : ℕ => AddCommGrpCat.ofHom ((AddMonoidHom.single
          (fun _ : Fin (m + 1) => G.obj (m + 1 : ℕ)) (Fin.last m)).comp
        (G.map (SegalGamma.inclusion m)).hom)
      naturality := fun {m k : ℕ} f => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
        funext fun j : Fin (k + 1) => by
          refine Eq.trans ?_ (tuplePush_single G (SegalGamma.addPoint.map f) (Fin.last m)
            ((G.map (SegalGamma.inclusion m)).hom x) j).symm
          have h : (G.map (SegalGamma.addPoint.map f)).hom
              ((G.map (SegalGamma.inclusion m)).hom x) =
              (G.map (SegalGamma.inclusion k)).hom ((G.map f).hom x) := by
            have h := congrArg (fun t => (G.map t).hom x)
              (SegalGamma.inclusion_comp_addPoint_map f)
            exact (map_comp_apply G _ _ x).symm.trans (h.trans (map_comp_apply G _ _ x))
          have h1 : (SegalGamma.addPoint.map f).hom.toFun (Fin.last m).succ =
              (Fin.last k).succ := SegalGamma.addPointMap_last _
          exact (Pi.single_apply _ _ _).trans (if_congr
            ⟨fun hj => h1.trans (congrArg Fin.succ hj.symm),
              fun hj => Fin.succ_injective _ (hj.symm.trans h1)⟩ h.symm rfl) }
    fun m x => funext fun j => by
      refine (tuplePush_single G _ (Fin.last m) _ j).trans (if_neg fun hj => ?_)
      exact Fin.succ_ne_zero j (hj.symm.trans (SegalGamma.collapseLast_last _))

theorem tuplesUnit_naturality {G G' : SegalGamma ⥤ AddCommGrpCat.{0}} (φ : G ⟶ G') :
    φ ≫ tuplesUnit G' = tuplesUnit G ≫ newPart.map (tuples.map φ) := by
  refine NatTrans.ext (funext fun m : ℕ => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Subtype.ext <| funext fun j : Fin (m + 1) => ?_)
  have h : (φ.app (m + 1 : ℕ)).hom ((G.map (SegalGamma.inclusion m)).hom x) =
      (G'.map (SegalGamma.inclusion m)).hom ((φ.app m).hom x) :=
    congrArg (fun t => t.hom x) (φ.naturality (SegalGamma.inclusion m))
  change (Pi.single (Fin.last m) _ : Fin (m + 1) → G'.obj (m + 1 : ℕ)) j =
    (φ.app (m + 1 : ℕ)).hom ((Pi.single (Fin.last m) _ : Fin (m + 1) → G.obj (m + 1 : ℕ)) j)
  rw [Pi.single_apply, Pi.single_apply, apply_ite (φ.app (m + 1 : ℕ)).hom, map_zero, h]
  rfl

theorem tuplesCounit_naturality {H H' : SegalGamma ⥤ AddCommGrpCat.{0}} (φ : H ⟶ H') :
    tuples.map (newPart.map φ) ≫ tuplesCounit H' = tuplesCounit H ≫ φ := by
  refine NatTrans.ext (funext fun m : ℕ => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => ?_)
  change ∑ i : Fin m, newPart.eval H' i.succ (((newPart.map φ).app m).hom (a i)) =
    (φ.app m).hom (∑ i : Fin m, newPart.eval H i.succ (a i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun t => t.hom (a i).1) (φ.naturality (SegalGamma.collapseLast i.succ)).symm

/-- The functor of tuples is left adjoint to the new part. -/
def tuplesAdjunction : tuples ⊣ newPart :=
  Adjunction.mkOfUnitCounit
    { unit := { app := tuplesUnit, naturality := fun _ _ φ => tuplesUnit_naturality φ }
      counit := { app := tuplesCounit, naturality := fun _ _ φ => tuplesCounit_naturality φ }
      left_triangle := by
        refine NatTrans.ext (funext fun G => NatTrans.ext (funext fun m : ℕ =>
          AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a => funext fun j : Fin m => ?_))
        change (∑ i : Fin m, tuplePush G (SegalGamma.collapseLast i.succ) (Pi.single (Fin.last m)
          ((G.map (SegalGamma.inclusion m)).hom (a i)))) j = a j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · refine (tuplePush_single G _ _ _ _).trans ((if_pos ?_).trans ?_)
          · exact SegalGamma.collapseLast_last _
          · refine (map_comp_apply G _ _ (a j)).symm.trans ?_
            rw [SegalGamma.inclusion_comp_collapseLast, G.map_id]
            rfl
        · intro i _ hi
          refine (tuplePush_single G _ _ _ _).trans (if_neg fun h => hi ?_)
          exact Fin.succ_injective _ ((SegalGamma.collapseLast_last _).symm.trans h)
        · intro h
          exact absurd (Finset.mem_univ j) h
      right_triangle := by
        refine NatTrans.ext (funext fun H => NatTrans.ext (funext fun m : ℕ =>
          AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => Subtype.ext ?_))
        change ∑ i : Fin (m + 1), newPart.eval H i.succ ((Pi.single (Fin.last m)
          (((newPart.obj H).map (SegalGamma.inclusion m)).hom x) :
            Fin (m + 1) → (newPart.obj H).obj (m + 1 : ℕ)) i) = x.1
        rw [Finset.sum_eq_single (Fin.last m)]
        · rw [Pi.single_eq_same]
          refine (map_comp_apply H _ _ x.1).symm.trans ?_
          exact (congrArg (fun t => (H.map t).hom x.1)
            (SegalGamma.addPoint_map_inclusion_comp_collapseLast m)).trans
              (congrArg (fun t => t.hom x.1) (H.map_id _))
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi, map_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h }

end GammaExt

end HigherCat
