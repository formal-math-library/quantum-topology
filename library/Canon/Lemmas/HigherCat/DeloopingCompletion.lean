/-
The connected delooping and its completion.
-/
import Canon.CobordismGeneral.Algebras.Proofs.Completion
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints
import Canon.CobordismLurie.Completion.Proofs.Functors
import Canon.HigherCat.DualizableThreeCategory
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherCat.FullyDualizableCategory
import Canon.HigherCat.HasAdjointsFor
import Canon.HigherCat.KDualizable
import Canon.Lemmas.AdditionalLemmas.AdjointsOfCells
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.LevelwiseAdjoints
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.Proofs.FullyDualizable

/-!
# The delooping and its completion

The connected delooping `B A` of a symmetric monoidal `(∞, n)`-category `A` is the completion of the
bar construction `HigherCat.delooping A`, which need not be complete itself.  The completion exists,
has one object up to equivalence and has the loops `A`, and every statement about duals in `A` that
is read in the bar construction can be read in the completion.

## Main results

* `HigherCat.exists_completion_delooping`: the completion exists.
* `HigherCat.completion_delooping_singleObject_loops`: it has one object and the loops `A`.
* `HigherCat.isWeakEquivalence_funPrecomp_completion_delooping`: it has the same functors to
  complete targets.
* `HigherCat.dualizable_iff_completion_delooping`: dualizability can be read in it.
* `HigherCat.isFullyDualizable_iff_completion_delooping`: so can full dualizability of objects.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace Bridge

variable {n : ℕ}

/-- **The delooping has a completion.**  The bar construction of a symmetric monoidal complete
n-fold Segal space maps to a symmetric monoidal complete (n+1)-fold Segal space by a map that is a
completion at every `⟨m⟩`. -/
theorem exists_completion_delooping {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidalComplete A) :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (c : delooping A ⟶ C),
      IsSymmetricMonoidalComplete C ∧ ∀ m, IsCompletion (c.app m) :=
  CobordismGeneral.Algebras.exists_isSymmetricMonoidalComplete_completion
    (hA.1.delooping fun m K => (hA.2 m).2.1 K.unop)

/-- The spaces of arrows of the delooping of a symmetric monoidal complete n-fold Segal space are
complete. -/
theorem isCompleteNFoldSegal_homSpace_delooping {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidalComplete A) (m : SegalGamma) (x y : ((delooping A).obj m).Obj) :
    IsCompleteNFoldSegal (((delooping A).obj m).homSpace x y) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA.2 m).2.1 K.unop
  have kD := kanComplex_delooping_obj_obj kA m
  let f : ((delooping A).obj m).homSpace x y ⟶ (SegalGamma.smashRight.flip.obj (1 : ℕ) ⋙ A).obj m :=
    (hoPullbackFunctor.fst _ _ :
      ((delooping A).obj m).homSpace x y ⟶ ((delooping A).obj m).curry.obj (op ⦋1⦌)) ≫
      (deloopingArrowsIso A).hom.app m
  refine (isCompleteNFoldSegal_iff_of_levelwise f (fun K => kanComplex_homSpace_obj kD x y K)
    (fun K => kA _ K) fun K => ?_).2 (hA.2 _)
  have h : IsWeakEquivalence (((deloopingArrowsIso A).hom.app m).app K) :=
    isWeakEquivalence_of_isIso _
  exact (isWeakEquivalence_homSpace_fst kD x y K.unop
    (hA.1.isWeakEquivalence_toUnit_delooping_obj_obj m _ rfl)).comp h

/-- A map of functors out of `Γ` that is an equivalence on spaces of arrows is one on loopings. -/
theorem isWeakEquivalence_loopGammaMap_one_app {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (c : X ⟶ Y) (e : (X.obj (0 : ℕ)).Obj) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (h : ∀ x y : (X.obj m).Obj, IsWeakEquivalence ((homSpaceMap (c.app m) x y).app K)) :
    IsWeakEquivalence (((loopGammaMap 1 c (e := e) rfl).app m).app K) := by
  have key : ∀ {x : (X.obj m).Obj} {y : (Y.obj m).Obj} (hx : objMap (c.app m) x = y),
      IsWeakEquivalence ((homSpaceMapOfEq (c.app m) hx hx).app K) := by
    rintro x _ rfl
    exact h x x
  exact key (objMap_app_gammaBase_of_eq c (e := e) rfl m)

section Completion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {c : delooping A ⟶ C}

/-- A completion of the delooping does not change the spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMap_completion_delooping (hA : IsSymmetricMonoidalComplete A)
    (hc : ∀ m, IsCompletion (c.app m)) (m : SegalGamma) (x y : ((delooping A).obj m).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap (c.app m) x y).app K) :=
  ((hc m).2.2.2 x y).isWeakEquivalence_app_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace_delooping hA m x y)
    (isCompleteNFoldSegal_homSpace (hc m).2.1 _ _) K

/-- **The completion of the delooping has a single object and the loops `A`.**  Let `C` be a
completion of the delooping of a symmetric monoidal complete n-fold Segal space `A`.  Every value
of `C` has an object, and all its objects are equivalent.  And at the image of any object the
looping of `C` is that of the delooping, which is `A`: both comparison maps are equivalences. -/
theorem completion_delooping_singleObject_loops (hA : IsSymmetricMonoidalComplete A)
    (hc : ∀ m, IsCompletion (c.app m)) :
    (∀ m, Nonempty (C.obj m).Obj ∧ ∀ x y : (C.obj m).Obj, IsEquivalentObj (C.obj m) x y) ∧
    ∀ e : ((delooping A).obj (0 : ℕ)).Obj,
      (∀ m K, IsWeakEquivalence (((loopGammaMap 1 c (e := e) rfl).app m).app K)) ∧
      ∃ f : loopGamma 1 (delooping A) e ⟶ A, ∀ m K, IsWeakEquivalence ((f.app m).app K) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA.2 m).2.1 K.unop
  refine ⟨fun m => ?_, fun e => ⟨fun m K => ?_, loopDeloopingHom A e,
    hA.1.isWeakEquivalence_loopDeloopingHom_app_app kA e⟩⟩
  · have h := (hA.1.isWeakEquivalence_toUnit_delooping_obj_obj m (zeroIndex (n + 1))
      rfl).bijective_mapπ₀
    refine ⟨?_, fun x y => ?_⟩
    · obtain ⟨z, -⟩ := h.2 (SSet.π₀.mk (SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{u}))))
      obtain ⟨z, rfl⟩ := z.mk_surjective
      exact ⟨objMap (c.app m) z⟩
    · obtain ⟨a, ha⟩ := CobordismGeneral.Algebras.exists_π₀_mk_objMap_eq (hc m) x
      obtain ⟨b, hb⟩ := CobordismGeneral.Algebras.exists_π₀_mk_objMap_eq (hc m) y
      have e : SSet.π₀.mk a = SSet.π₀.mk b := h.1 (by
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
        rfl)
      refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hc m).2.1 x y).2 (ha.symm.trans
        (Eq.trans ?_ hb))
      exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ ((c.app m).app _)) e).trans
        (SSet.mapπ₀_mk _ _))
  · exact isWeakEquivalence_loopGammaMap_one_app c e m K fun x y =>
      isWeakEquivalence_homSpaceMap_completion_delooping hA hc m x y K

/-- **Functors do not see the completion.**  Restriction along the completion of the delooping is an
equivalence from the symmetric monoidal functors out of the completion to those out of the
delooping, for every symmetric monoidal complete target. -/
theorem isWeakEquivalence_funPrecomp_completion_delooping (hc : ∀ m, IsCompletion (c.app m))
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hT : IsSymmetricMonoidalComplete T)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((CobordismLurie.funPrecomp c T).app K) :=
  CobordismLurie.Completion.isWeakEquivalence_funPrecomp_app
    ⟨_, 𝟙 _, c, Category.id_comp _, fun _ _ => isWeakEquivalence_id _, hc⟩ hT K

end Completion

/-- A map of bisimplicial spaces carries adjoint pairs to adjoint pairs. -/
theorem isAdjointPair_mapPoint {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')
    {l r : levelPoint Y 1} (h : AdmitsAdjoints.IsAdjointPair Y l r) :
    AdmitsAdjoints.IsAdjointPair Y' (mapPoint φ l) (mapPoint φ r) := by
  obtain ⟨ω, hω, ⟨e, he, rfl, ht⟩, ⟨e', he', rfl, ht'⟩⟩ := h
  exact ⟨_, UnitCounitCell.map φ hω,
    ⟨e.map (φ.app (op ⦋1⦌)), he.map _, rfl,
      (congrArg (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ht).trans (edgeOf_map φ ω 1 2).symm⟩,
    ⟨e'.map (φ.app (op ⦋1⦌)), he'.map _, rfl,
      (congrArg (((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ht').trans
        (edgeOf_map φ ω 2 3).symm⟩⟩

section Adjoints

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {c : delooping A ⟶ C}

/-- A 1-morphism of the delooping, that is, an object of `A`, has a left adjoint exactly when its
image in the completion has one, and likewise for right adjoints. -/
theorem exists_isAdjointPair_delooping_iff_completion (hA : IsSymmetricMonoidalComplete A)
    (hc : ∀ m, IsCompletion (c.app m)) (m : SegalGamma)
    (g : levelPoint (((delooping A).obj m).cells 1) 1) :
    ((∃ l, AdmitsAdjoints.IsAdjointPair (((delooping A).obj m).cells 1) l g) ↔
      ∃ l, AdmitsAdjoints.IsAdjointPair ((C.obj m).cells 1) l (mapPoint (cellsMap 1 (c.app m)) g)) ∧
    ((∃ r, AdmitsAdjoints.IsAdjointPair (((delooping A).obj m).cells 1) g r) ↔
      ∃ r, AdmitsAdjoints.IsAdjointPair ((C.obj m).cells 1)
        (mapPoint (cellsMap 1 (c.app m)) g) r) := by
  have hh := isWeakEquivalence_homSpaceMap_completion_delooping hA hc m
  refine ⟨⟨fun ⟨l, h⟩ => ⟨_, isAdjointPair_mapPoint _ h⟩, fun ⟨l, h⟩ => ?_⟩,
    ⟨fun ⟨r, h⟩ => ⟨_, isAdjointPair_mapPoint _ h⟩, fun ⟨r, h⟩ => ?_⟩⟩
  · obtain ⟨l₀, h₀, -⟩ := CobordismGeneral.Algebras.exists_isAdjointPair_left_of_map (c.app m)
      (hc m).1 (hc m).2.1 hh g h
    exact ⟨l₀, h₀⟩
  · obtain ⟨r₀, h₀, -⟩ := CobordismGeneral.Algebras.exists_isAdjointPair_right_of_map (c.app m)
      (hc m).1 (hc m).2.1 hh g h
    exact ⟨r₀, h₀⟩

/-- **Duals do not see the completion.**  The delooping of a symmetric monoidal complete
`(n + 1)`-fold Segal space admits adjoints for 1-morphisms exactly when its completion does. -/
theorem admitsAdjoints_delooping_iff_completion (hA : IsSymmetricMonoidalComplete A)
    (hc : ∀ m, IsCompletion (c.app m)) (m : SegalGamma) :
    AdmitsAdjoints 1 ((delooping A).obj m) ↔ AdmitsAdjoints 1 (C.obj m) := by
  have H := exists_isAdjointPair_delooping_iff_completion hA hc m
  refine ⟨fun h f => ?_, fun h g => ⟨(H g).1.2 (h _).1, (H g).2.2 (h _).2⟩⟩
  obtain ⟨g, hg⟩ := AdditionalLemmas.exists_π₀_mk_eq_of_isCompletion (hc m)
    ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌)) (fun a => by
      simp only [cellIndexFunctor, Functor.pi'_obj]
      split_ifs <;> simp) f
  obtain ⟨l, hl⟩ := (H g).1.1 (h g).1
  obtain ⟨r, hr⟩ := (H g).2.1 (h g).2
  have kC : ∀ K, SSet.KanComplex ((C.obj m).obj (op K)) := (hc m).2.1.2.1
  exact ⟨⟨l, isAdjointPair_of_π₀_eq (fun _ => kC _) rfl hg hl⟩,
    ⟨r, isAdjointPair_of_π₀_eq (fun _ => kC _) hg rfl hr⟩⟩

/-- The bar construction of `A` is the value of its delooping at `⟨1⟩`. -/
theorem admitsAdjoints_deloopingSpace_iff_delooping (hA : IsSymmetricMonoidalComplete A) :
    AdmitsAdjoints 1 (deloopingSpace A) ↔ AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ)) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA.2 m).2.1 K.unop
  let i : (delooping A).obj (1 : ℕ) ≅ deloopingSpace A := (deloopingSpaceFunctor _).mapIso
    (Functor.isoWhiskerRight SegalGamma.smashRightOneIso A ≪≫ A.leftUnitor)
  exact (admitsAdjoints_iff_of_levelwise 1 i.hom (fun _ => kA _ _) (fun _ => kA _ _) fun K =>
    @isWeakEquivalence_of_isIso _ _ _ (NatIso.isIso_app_of_isIso i.hom K)).symm

/-- **Dualizability does not depend on the completion.**  In each of the notions of dualizability
of a symmetric monoidal `(∞, n + 1)`-category `A`, the delooping of `A` can be replaced by its
completion `C`. -/
theorem dualizable_iff_completion_delooping (hA : IsSymmetricMonoidalComplete A)
    (hc : ∀ m, IsCompletion (c.app m)) :
    (HasDuals A ↔ AdmitsAdjoints 1 (C.obj (1 : ℕ)) ∧ HasAdjoints (A.obj (1 : ℕ))) ∧
    (IsFullyDualizableCategory A ↔
      AdmitsAdjoints 1 (C.obj (1 : ℕ)) ∧ HasAdjoints (A.obj (1 : ℕ))) ∧
    (∀ k, IsKDualizable k A ↔ AdmitsAdjoints 1 (C.obj (1 : ℕ)) ∧
      ∀ j, 0 < j → j < k → AdmitsAdjoints j (A.obj (1 : ℕ))) ∧
    (HasAdjointsFor 0 A ↔ AdmitsAdjoints 1 (C.obj (1 : ℕ))) := by
  have h := admitsAdjoints_delooping_iff_completion hA hc (1 : ℕ)
  have h' := (admitsAdjoints_deloopingSpace_iff_delooping hA).trans h
  exact ⟨and_congr_left' h',
    ⟨fun H => ⟨h.1 (H.2.1 n.succ_pos), H.2.2⟩, fun H => ⟨hA, fun _ => h.2 H.1, H.2⟩⟩,
    fun _ => and_congr_left' h',
    ⟨fun H => h.1 (H.2.1 rfl), fun H => ⟨hA, fun _ => h.2 H, fun h₀ => absurd h₀ (lt_irrefl 0)⟩⟩⟩

/-- Fully dualizable objects, too, can be found with completed deloopings: an object of `A` is fully
dualizable exactly when it is equivalent to the image of an object of a symmetric monoidal
`(∞, n + 1)`-category `D` which has adjoints, as has the completion of its delooping for
1-morphisms. -/
theorem isFullyDualizable_iff_completion_delooping (hA : IsSymmetricMonoidalComplete A)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsFullyDualizable A x ↔
      ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (F : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj)
        (E : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)) (e : delooping D ⟶ E),
        IsSymmetricMonoidalComplete D ∧ IsSymmetricMonoidalComplete E ∧
        (∀ m, IsCompletion (e.app m)) ∧ AdmitsAdjoints 1 (E.obj (1 : ℕ)) ∧
        HasAdjoints (D.obj (1 : ℕ)) ∧
        IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) d) x := by
  constructor
  · intro hx
    obtain ⟨D, F, hD, hd, -, h⟩ := exists_universal_isFullyDualizable_iff hA
    obtain ⟨d, hdx⟩ := (h x).1 hx
    obtain ⟨E, e, hE, he⟩ := exists_completion_delooping hD
    obtain ⟨h₁, h₂⟩ := (dualizable_iff_completion_delooping hD he).1.1 hd
    exact ⟨D, F, d, E, e, hD, hE, he, h₁, h₂, hdx⟩
  · rintro ⟨D, F, d, E, e, hD, -, he, h₁, h₂, hdx⟩
    exact ⟨D, F, d, hD.1, (dualizable_iff_completion_delooping hD he).1.2 ⟨h₁, h₂⟩, hdx⟩

end Adjoints

/-- The same for the 2-dualizable and the 3-dualizable symmetric monoidal 3-categories. -/
theorem twoDualizable_threeDualizable_iff_completion_delooping
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
    {c : delooping A ⟶ C} (hA : IsSymmetricMonoidalComplete A) (hc : ∀ m, IsCompletion (c.app m)) :
    (IsTwoDualizableCategory A ↔
      AdmitsAdjoints 1 (C.obj (1 : ℕ)) ∧ AdmitsAdjoints 1 (A.obj (1 : ℕ))) ∧
    (IsThreeDualizableCategory A ↔ (AdmitsAdjoints 1 (C.obj (1 : ℕ)) ∧
      AdmitsAdjoints 1 (A.obj (1 : ℕ))) ∧ AdmitsAdjoints 2 (A.obj (1 : ℕ))) :=
  have h : IsTwoDualizableCategory A ↔ _ :=
    and_congr_left' (admitsAdjoints_delooping_iff_completion (n := 2) hA hc (1 : ℕ))
  ⟨h, and_congr_left' h⟩

end HigherCat
