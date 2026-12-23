import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.FurtherTheorems.MonoidalTower.Proofs.DeloopedCompletions
import Canon.FurtherTheorems.MonoidalTower.Layers

/-!
# Hybrid completions are unique

A `(d + k)`-uple simplicial space is a diagram of `d`-uple ones, indexed by its first `k` indices.
So its completions in the last `d` directions, at all values of these indices, are completions of a
diagram value by value, and any two of them are weakly equivalent.

## Main definitions

* `FurtherTheorems.MonoidalTower.layers k d`, `FurtherTheorems.MonoidalTower.joinLayers k d`: from
  `(d + k)`-uple simplicial spaces to diagrams and back.

## Main results

* `FurtherTheorems.MonoidalTower.areWeaklyEquivalent_of_isCompletion`
-/

open CategoryTheory Opposite HigherCat CobordismProgram

universe u v w

namespace FurtherTheorems.MonoidalTower

variable {d k : ℕ}

/-- Two functors into multi-indices of length `d + k` that agree in the first `k` and in the last
`d` entries are isomorphic. -/
theorem nonempty_iso_of_entries {C : Type w} [Category.{v} C]
    {T T' : C ⥤ (Fin (d + k) → SimplexCategory)}
    (h : ∀ i : Fin (d + k), (i : ℕ) < k → Nonempty
      (T ⋙ Pi.eval (fun _ : Fin (d + k) => SimplexCategory) i ≅ T' ⋙ Pi.eval _ i))
    (h' : ∀ j : Fin d, Nonempty
      (T ⋙ Pi.eval (fun _ : Fin (d + k) => SimplexCategory) (j.addNat k) ≅
        T' ⋙ Pi.eval _ (j.addNat k))) : Nonempty (T ≅ T') :=
  ⟨NatIso.pi' fun i => if hi : (i : ℕ) < k then (h i hi).some else
    eqToIso (by rw [Fin.addNat_subNat (not_lt.1 hi)]) ≪≫ (h' (i.subNat k (not_lt.1 hi))).some ≪≫
      eqToIso (by rw [Fin.addNat_subNat (not_lt.1 hi)])⟩

/-- The functor joining `k` new indices and `d` old ones. -/
def joinIndex (k d : ℕ) :
    (Fin k → SimplexCategory) × (Fin d → SimplexCategory) ⥤ (Fin (d + k) → SimplexCategory) :=
  Functor.pi' fun i =>
    if h : (i : ℕ) < k then
      CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin k => SimplexCategory) ⟨i, h⟩
    else CategoryTheory.Prod.snd _ _ ⋙
      Pi.eval (fun _ : Fin d => SimplexCategory) (i.subNat k (not_lt.1 h))

/-- The new entries of joined indices. -/
theorem joinIndex_comp_eval {i : Fin (d + k)} (hi : (i : ℕ) < k) :
    joinIndex k d ⋙ Pi.eval (fun _ : Fin (d + k) => SimplexCategory) i =
      CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ : Fin k => SimplexCategory) ⟨i, hi⟩ := by
  rw [joinIndex, Functor.pi'_eval, dif_pos hi]

/-- The old entries of joined indices. -/
theorem joinIndex_comp_eval_addNat (j : Fin d) :
    joinIndex k d ⋙ Pi.eval (fun _ : Fin (d + k) => SimplexCategory) (j.addNat k) =
      CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin d => SimplexCategory) j := by
  rw [joinIndex, Functor.pi'_eval, dif_neg (by simp)]
  congr 2
  exact Fin.ext (by simp)

/-- The entries put in front of a multi-index. -/
theorem prependFunctor_comp_eval (l : Fin k → SimplexCategory) {i : Fin (d + k)}
    (hi : (i : ℕ) < k) :
    prependFunctor (d := d) l ⋙ Pi.eval (fun _ : Fin (d + k) => SimplexCategory) i =
      (Functor.const _).obj (l ⟨i, hi⟩) := by
  rw [prependFunctor, Functor.pi'_eval, dif_pos hi]

/-- The other entries of a multi-index are kept. -/
theorem prependFunctor_comp_eval_addNat (l : Fin k → SimplexCategory) (j : Fin d) :
    prependFunctor l ⋙ Pi.eval (fun _ : Fin (d + k) => SimplexCategory) (j.addNat k) =
      Pi.eval (fun _ : Fin d => SimplexCategory) j := by
  rw [prependFunctor, Functor.pi'_eval, dif_neg (by simp)]
  congr 1
  exact Fin.ext (by simp)

/-- The functor that separates the `k` new indices from the `d` old ones. -/
def splitIndex (k d : ℕ) :
    (Fin (d + k) → SimplexCategory) ⥤ (Fin k → SimplexCategory) × (Fin d → SimplexCategory) :=
  Functor.prod'
    (Functor.pi' fun i => Pi.eval (fun _ : Fin (d + k) => SimplexCategory) (i.castLE (by omega)))
    (Functor.pi' fun j => Pi.eval (fun _ : Fin (d + k) => SimplexCategory) (j.addNat k))

/-- Joining the separated indices again changes nothing. -/
theorem nonempty_splitIndex_comp_joinIndex (k d : ℕ) :
    Nonempty (splitIndex k d ⋙ joinIndex k d ≅ 𝟭 _) :=
  nonempty_iso_of_entries
    (fun _ hi => ⟨Functor.isoWhiskerLeft (splitIndex k d) (eqToIso (joinIndex_comp_eval hi))⟩)
    fun j => ⟨Functor.isoWhiskerLeft (splitIndex k d) (eqToIso (joinIndex_comp_eval_addNat j))⟩

/-- Joining fixed new indices to old ones. -/
theorem nonempty_sectR_comp_joinIndex (l : Fin k → SimplexCategory) :
    Nonempty (prependFunctor l ≅
      CategoryTheory.Prod.sectR l (Fin d → SimplexCategory) ⋙ joinIndex k d) :=
  nonempty_iso_of_entries
    (fun _ hi => ⟨eqToIso (prependFunctor_comp_eval l hi) ≪≫ Functor.isoWhiskerLeft
      (CategoryTheory.Prod.sectR l (Fin d → SimplexCategory))
        (eqToIso (joinIndex_comp_eval hi)).symm⟩)
    fun j => ⟨eqToIso (prependFunctor_comp_eval_addNat l j) ≪≫ Functor.isoWhiskerLeft
      (CategoryTheory.Prod.sectR l (Fin d → SimplexCategory))
        (eqToIso (joinIndex_comp_eval_addNat j)).symm⟩

/-- The diagram, indexed by the first `k` indices, of the `d`-uple simplicial spaces in the last
`d` indices. -/
def layers (k d : ℕ) : NUpleSimplicialSpace.{u} (d + k) ⥤
    ((Fin k → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} d) :=
  (Functor.whiskeringLeft _ _ _).obj ((prodOpEquiv _).inverse ⋙ (joinIndex k d).op) ⋙
    Functor.curry

/-- The `(d + k)`-uple simplicial space of a diagram of `d`-uple ones. -/
def joinLayers (k d : ℕ) : ((Fin k → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} d) ⥤
    NUpleSimplicialSpace.{u} (d + k) :=
  Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj ((splitIndex k d).op ⋙ (prodOpEquiv _).functor)

/-- The layers of a `(d + k)`-uple simplicial space, joined again. -/
theorem nonempty_joinLayers_layers (X : NUpleSimplicialSpace.{u} (d + k)) :
    Nonempty ((joinLayers k d).obj ((layers k d).obj X) ≅ X) := by
  obtain ⟨e⟩ := nonempty_splitIndex_comp_joinIndex k d
  exact ⟨Functor.isoWhiskerLeft ((splitIndex k d).op ⋙ (prodOpEquiv _).functor)
    (Functor.currying.counitIso.app ((prodOpEquiv _).inverse ⋙ (joinIndex k d).op ⋙ X)) ≪≫
      Functor.isoWhiskerRight (NatIso.op e).symm X⟩

/-- The layers of a map that is a completion at all values of the first indices. -/
theorem isCompletion_layers_map {X Y : NUpleSimplicialSpace.{u} (d + k)} {c : X ⟶ Y}
    (hc : ∀ l : Fin k → SimplexCategory, IsCompletion (Functor.whiskerLeft (prependFunctor l).op c))
    (l : (Fin k → SimplexCategory)ᵒᵖ) : IsCompletion (((layers k d).map c).app l) := by
  obtain ⟨e⟩ := nonempty_sectR_comp_joinIndex (d := d) l.unop
  exact isCompletion_of_iso (c := Functor.whiskerLeft (prependFunctor l.unop).op c)
    (Functor.isoWhiskerRight (NatIso.op e).symm X) (Functor.isoWhiskerRight (NatIso.op e).symm Y)
    (NatTrans.ext (funext fun K => (c.naturality (e.inv.app K.unop).op).symm)) (hc l.unop)

/-- **Hybrid completions are unique.** Two completions, in the last `d` directions, of replacements
of one `(d + k)`-uple simplicial space are weakly equivalent. -/
theorem areWeaklyEquivalent_of_isCompletion {X P Y P' Y' : NUpleSimplicialSpace.{u} (d + k)}
    {j : X ⟶ P} {c : P ⟶ Y} {j' : X ⟶ P'} {c' : P' ⟶ Y'} (hj : ∀ K, IsWeakEquivalence (j.app K))
    (hc : ∀ l : Fin k → SimplexCategory, IsCompletion (Functor.whiskerLeft (prependFunctor l).op c))
    (hj' : ∀ K, IsWeakEquivalence (j'.app K)) (hc' : ∀ l : Fin k → SimplexCategory,
      IsCompletion (Functor.whiskerLeft (prependFunctor l).op c')) : AreWeaklyEquivalent Y Y' := by
  obtain ⟨e⟩ := nonempty_joinLayers_layers (k := k) (d := d) Y
  obtain ⟨e'⟩ := nonempty_joinLayers_layers (k := k) (d := d) Y'
  refine .trans _ _ _ ((Bridge.iff_of_isCompletion
    (H := fun B => AreWeaklyEquivalent Y ((joinLayers k d).obj B)) (fun {B B'} f _ _ hf => ?_)
    ((layers k d).map j) ((layers k d).map c) ((layers k d).map j') ((layers k d).map c')
    (fun m K => hj _) (isCompletion_layers_map hc) (fun m K => hj' _)
    (isCompletion_layers_map hc')).1 (.rel _ _ ⟨e.inv, fun K => isWeakEquivalence_of_isIso _⟩))
      (.rel _ _ ⟨e'.hom, fun K => isWeakEquivalence_of_isIso _⟩)
  have h : AreWeaklyEquivalent ((joinLayers k d).obj B) ((joinLayers k d).obj B') :=
    .rel _ _ ⟨(joinLayers k d).map f, fun K => hf _ _⟩
  exact ⟨fun h' => h'.trans _ _ _ h, fun h' => h'.trans _ _ _ (h.symm _ _)⟩

end FurtherTheorems.MonoidalTower
