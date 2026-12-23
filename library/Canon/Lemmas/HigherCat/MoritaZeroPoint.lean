import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.HoPullbackEnds
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Morita categories with one object and no multiplication

With no multiplication a Morita category of a presented symmetric monoidal `(∞, 1)`-category
is a completion of its rows, which are levelwise weakly equivalent to it.  So if all objects
of the Morita category coincide, then any two objects of the presented category are joined by
an arrow.  For a category with discrete levels this is an edge.

## Main results

* `HigherCat.exists_edge_of_isEvenHigherMoritaGamma_zero`: the edges forced by a Morita
  category with one object.
* `HigherCat.not_isEvenHigherMoritaGamma_zero_of_ne`: so the Morita category of a category
  given by partial orders with two different elements has more than one object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

open InfinityCat NUpleSimplicialSpace

variable {X B T : NUpleSimplicialSpace.{u} (0 + 1)} {N : SSet.{u}}

/-- If a map to a space with one object is fully faithful, any two objects are, up to
connected components, the two ends of an arrow. -/
theorem exists_π₀_mk_eq_of_isDwyerKanEquivalence [Subsingleton T.Obj] {f : X ⟶ T}
    (hf : IsDwyerKanEquivalence f) (x y : X.Obj) :
    ∃ w : (X.obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌,
      ∀ j : Fin 2, SSet.π₀.mk (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
          (op (zeroIndex 0))).app _ w) =
        SSet.π₀.mk (X := (X.curry _⦋0⦌).obj (op (zeroIndex 0)))
          ((X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app _ (![x, y] j)) := by
  have hxy : objMap f y = objMap f x := Subsingleton.elim _ _
  have hne : Nonempty ((T.homSpace (objMap f x) (objMap f y)).Obj) := by
    rw [hxy]
    exact ⟨T.idHom _⟩
  obtain ⟨t⟩ := hne
  obtain ⟨d, -⟩ := (hf.2 x y).bijective_mapπ₀.2 (SSet.π₀.mk t)
  induction d using SSet.π₀.rec with | _ v =>
  refine ⟨(hoPullback.fst _ _).app _ v, fun j => ?_⟩
  have h := π₀_mk_app_fst_eq _ _ v
  fin_cases j
  · have h' := congrArg (SSet.mapπ₀ (fst _ _)) h
    exact h'.trans (congrArg SSet.π₀.mk (const_app_vertex (K := Δ[0]) _ ((hoPullback.snd _ _).app _ v)))
  · have h' := congrArg (SSet.mapπ₀ (snd _ _)) h
    exact h'.trans (congrArg SSet.π₀.mk (const_app_vertex (K := Δ[0]) _ ((hoPullback.snd _ _).app _ v)))

/-- The arrow between two objects, carried along levelwise weak equivalences to a space with
discrete levels, is an edge. -/
theorem exists_edge_of_isDwyerKanEquivalence [Subsingleton T.Obj] {f : X ⟶ T}
    (hf : IsDwyerKanEquivalence f) (i : discreteSpace.obj N ⟶ B) (j : X ⟶ B)
    (hw : ∀ K, IsWeakEquivalence (i.app K) ∧ IsWeakEquivalence (j.app K)) (c c' : N _⦋0⦌) :
    ∃ a : N _⦋1⦌, N.δ 1 a = c ∧ N.δ 0 a = c' := by
  have hobj : ∀ c₀ : N _⦋0⦌, ∃ x : X.Obj, SSet.mapπ₀ (j.app _) (SSet.π₀.mk x) =
      SSet.mapπ₀ (i.app (op (zeroIndex (0 + 1)))) (SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) c₀) := fun c₀ => by
    obtain ⟨d, hd⟩ := (hw (op (zeroIndex (0 + 1)))).2.bijective_mapπ₀.2
      (SSet.mapπ₀ (i.app (op (zeroIndex (0 + 1)))) (SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) c₀))
    induction d using SSet.π₀.rec with | _ x => exact ⟨x, hd⟩
  obtain ⟨x, hx⟩ := hobj c
  obtain ⟨y, hy⟩ := hobj c'
  obtain ⟨w, hwv⟩ := exists_π₀_mk_eq_of_isDwyerKanEquivalence hf x y
  obtain ⟨d, hd⟩ := (hw (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).1.bijective_mapπ₀.2
    (SSet.mapπ₀ (j.app _) (SSet.π₀.mk w))
  induction d using SSet.π₀.rec with | _ a =>
  let φ : Fin 2 → ((consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶
      (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) := fun s =>
    (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ s, 𝟙 (zeroIndex 0)) :
      ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex 0))
  have key : ∀ (s : Fin 2) {x₀ : X.Obj} {c₀ : N _⦋0⦌},
      SSet.π₀.mk ((X.map (φ s).op).app _ w) =
        SSet.π₀.mk ((X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app _ x₀) →
      SSet.mapπ₀ (j.app _) (SSet.π₀.mk x₀) =
        SSet.mapπ₀ (i.app (op (zeroIndex (0 + 1)))) (SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) c₀) →
      N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ s).op a = c₀ := by
    intro s x₀ c₀ hs h₀
    have h := (hw (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).1.bijective_mapπ₀.1
      (a₁ := SSet.mapπ₀ ((discreteSpace.obj N).map (φ s).op) (SSet.π₀.mk a))
      (a₂ := SSet.mapπ₀ ((discreteSpace.obj N).map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)
          (SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) c₀)) (by
        rw [← SSet.mapπ₀_comp_apply, i.naturality, SSet.mapπ₀_comp_apply, hd,
          ← SSet.mapπ₀_comp_apply, ← j.naturality, SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk, hs,
          ← SSet.mapπ₀_mk, ← SSet.mapπ₀_comp_apply, j.naturality, SSet.mapπ₀_comp_apply, h₀]
        let d₀ : SSet.π₀ ((discreteSpace.obj N).obj (op (zeroIndex (0 + 1)))) :=
          SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) c₀
        exact (SSet.mapπ₀_comp_apply _ _ d₀).symm.trans
          ((congrArg (fun g => SSet.mapπ₀ g d₀) (i.naturality _).symm).trans
            (SSet.mapπ₀_comp_apply _ _ d₀)))
    refine (congrArg (π₀DiscreteEquiv _) h).trans ?_
    have h1 : (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) (Fin.last 0) = 𝟙 ⦋0⦌ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => N.map g.op c₀) h1).trans (by simp)
  refine ⟨a, ?_, ?_⟩
  · rw [← key 0 (hwv 0) hx]
    exact congrArg (fun g => N.map (Quiver.Hom.op g) a) SimplexCategory.δ_one_eq_const
  · rw [← key 1 (hwv 1) hy]
    exact congrArg (fun g => N.map (Quiver.Hom.op g) a) SimplexCategory.δ_zero_eq_const

/-- If a symmetric monoidal `(∞, 1)`-category with discrete levels `N` has a Morita category
with no multiplication whose objects at `⟨k⟩` coincide, then any two objects of `N⟨k⟩` are
joined by an edge, whatever rows present it. -/
theorem exists_edge_of_isEvenHigherMoritaGamma_zero {N : SegalGamma ⥤ SSet.{u}}
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + 0)}
    (h : IsEvenHigherMoritaGamma (m := 0) (N ⋙ discreteSpace) 0 T) (k : SegalGamma)
    [Subsingleton (T.obj k).Obj] (c c' : (N.obj k) _⦋0⦌) :
    ∃ a : (N.obj k) _⦋1⦌, (N.obj k).δ 1 a = c ∧ (N.obj k).δ 0 a = c' := by
  obtain ⟨𝒱, π, ⟨-, Y, B, i, j, hY, hw⟩, -, Y', f, hY', hf⟩ := h
  obtain ⟨e⟩ := isAlgRows_nonempty_iso hY hY'
  exact exists_edge_of_isDwyerKanEquivalence (hf k).2.2 (i.app k) (e.inv.app k ≫ j.app k)
    (fun K => ⟨(hw k K).1,
      (isWeakEquivalence_of_isIso ((e.inv.app k).app K)).comp (hw k K).2⟩) c c'

/-- The constant `Γ`-object at the point is no Morita category, with no multiplication, of a
category with discrete levels whose value at some `⟨k⟩` is a partial order with two different
elements, whatever rows present it. -/
theorem not_isEvenHigherMoritaGamma_zero_of_ne {N : SegalGamma ⥤ SSet.{u}} (k : SegalGamma)
    {P : Type u} [PartialOrder P] (e : N.obj k ≅ nerve P) {c c' : (N.obj k) _⦋0⦌}
    (hc : c ≠ c') :
    ¬ IsEvenHigherMoritaGamma (m := 0) (N ⋙ discreteSpace) 0
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (0 + 1 + 0) (Δ[0] : SSet.{u}))) := fun h => by
  have : Subsingleton (((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (0 + 1 + 0) (Δ[0] : SSet.{u}))).obj k).Obj :=
    SSet.stdSimplex.obj₀Equiv.injective.subsingleton (β := Fin 1)
  have hle : ∀ a b : (N.obj k) _⦋0⦌,
      (nerveEquiv (e.hom.app _ a) : P) ≤ nerveEquiv (e.hom.app _ b) := fun a b => by
    obtain ⟨w, h₁, h₀⟩ := exists_edge_of_isEvenHigherMoritaGamma_zero h k a b
    exact leOfHom (nerve.homEquiv ((SSet.Edge.mk w h₁ h₀).map e.hom))
  refine hc ?_
  have h' := congrArg (e.inv.app (op ⦋0⦌))
    (nerveEquiv.injective ((hle c c').antisymm (hle c' c)))
  rwa [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply] at h'

end HigherCat
