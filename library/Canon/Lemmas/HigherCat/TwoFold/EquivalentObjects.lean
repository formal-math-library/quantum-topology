import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.TwoFold.Lines

/-!
# Equivalent objects of a complete 2-fold Segal space

If the arrows of equivalent objects of the spaces of arrows of `X` lie in one path component of
`X_{1, 0, …, 0}` and the levels `X_{m, 0, …, 0}` form a complete Segal space, then equivalent
objects of `X` lie in one path component: an inverse up to equivalence makes an arrow invertible,
and invertible arrows have ends in one component. In a complete 2-fold Segal space the hypothesis
holds by the same argument one dimension down, along the vertical line at `1`.

## Main results

* `HigherCat.π₀_mk_eq_of_isEquivalentObj_of_edges`: the step.
* `HigherCat.TwoFold.isEquivalentObj_iff_π₀_mk_eq`: the criterion.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Equivalent objects lie in one path component if the levels `X_{m, 0, …, 0}` form a complete
Segal space and equivalent arrows lie over one path component of `X_{1, 0, …, 0}`. -/
theorem π₀_mk_eq_of_isEquivalentObj_of_edges (hZ : IsCompleteSegalSpace X.zeroSlice)
    (hcl : ∀ (a b : X.Obj) (f g : (X.homSpace a b).Obj), IsEquivalentObj (X.homSpace a b) f g →
      SSet.π₀.mk (objMap (hoPullbackFunctor.fst _ _) f : (X.curry.obj (op ⦋1⦌)).Obj) =
        SSet.π₀.mk (objMap (hoPullbackFunctor.fst _ _) g : (X.curry.obj (op ⦋1⦌)).Obj))
    {x y : X.Obj} (h : IsEquivalentObj X x y) : SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  let e : ∀ {a b : X.Obj}, (X.homSpace a b).Obj → (X.zeroSlice _⦋1⦌) _⦋0⦌ := fun f =>
    (hoPullback.fst _ _).app (op ⦋0⦌) f
  have he : ∀ {a b : X.Obj} {f g : (X.homSpace a b).Obj},
      Quot.mk (IsEquivalentObj (X.homSpace a b)) f = Quot.mk _ g →
        SSet.π₀.mk (e f) = SSet.π₀.mk (e g) := fun {a b _ _} h =>
    congrArg (Quot.lift (fun f => (SSet.π₀.mk (e f) : SSet.π₀ (X.zeroSlice _⦋1⦌)))
      fun f g h => hcl a b f g h) h
  have hid : ∀ a : X.Obj, SSet.π₀.mk (e (X.idHom a)) =
      SSet.π₀.mk ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero a)) := fun a => by
    rw [idHom_eq_idPoint]
    exact mapSpace.mapπ₀_fst_point _ (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)
  let T : ∀ {a b c : X.Obj}, (X.compSpace a b c).Obj → (X.zeroSlice _⦋2⦌) _⦋0⦌ := fun s =>
    (hoPullback.fst _ _).app (op ⦋0⦌) s
  have hT : ∀ {a b c : X.Obj} (s : (X.compSpace a b c).Obj),
      e (objMap (X.compFirst a b c) s) = (X.zeroSlice.δ 2).app (op ⦋0⦌) (T s) ∧
      e (objMap (X.compSecond a b c) s) = (X.zeroSlice.δ 0).app (op ⦋0⦌) (T s) ∧
      e (objMap (X.compComposite a b c) s) = (X.zeroSlice.δ 1).app (op ⦋0⦌) (T s) :=
    fun {a b c} s => by
    have c₁ : compSpace.first X.zeroSlice (X.objZero a) (X.objZero b) (X.objZero c) ≫
        hoPullback.fst _ _ = hoPullback.fst _ _ ≫ X.zeroSlice.δ 2 := hoPullback.map_fst _ _ _ _ _
    have c₂ : compSpace.second X.zeroSlice (X.objZero a) (X.objZero b) (X.objZero c) ≫
        hoPullback.fst _ _ = hoPullback.fst _ _ ≫ X.zeroSlice.δ 0 := hoPullback.map_fst _ _ _ _ _
    have c₃ : compSpace.composite X.zeroSlice (X.objZero a) (X.objZero b) (X.objZero c) ≫
        hoPullback.fst _ _ = hoPullback.fst _ _ ≫ X.zeroSlice.δ 1 := hoPullback.map_fst _ _ _ _ _
    exact ⟨congrArg (fun φ => φ.app (op ⦋0⦌) s) c₁, congrArg (fun φ => φ.app (op ⦋0⦌) s) c₂,
      congrArg (fun φ => φ.app (op ⦋0⦌) s) c₃⟩
  have hinv : ∀ {a b : X.Obj} (s : (X.compSpace a b a).Obj),
      SSet.π₀.mk (e (objMap (X.compComposite a b a) s)) = SSet.π₀.mk (e (X.idHom a)) →
        IsInvertible X.zeroSlice ((X.zeroSlice.δ 1).app (op ⦋0⦌) (T s)) := fun {a b} s hs => by
    refine (isInvertible_congr_of_π₀_mk_eq hZ.1.1 ?_).2 (isInvertible_degenerate _ (X.objZero a))
    rw [← (hT s).2.2]
    exact hs.trans (hid a)
  have hmid : SSet.π₀.mk ((X.zeroSlice.δ 2).app (op ⦋0⦌) (T t)) =
      SSet.π₀.mk ((X.zeroSlice.δ 0).app (op ⦋0⦌) (T t')) := by
    rw [← (hT t).1, ← (hT t').2.1]
    exact he (h1.trans h2'.symm)
  have hi := isInvertible_of_triangles hZ.1 (T t) (T t') (hinv t (he h3)) (hinv t' (he h3')) hmid
  rw [← (hT t).1] at hi
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, hφ⟩ := mapSpace.exists_eq_pathPoint X.zeroSlice
    (SSet.yonedaEquiv.symm (objMap (X.compFirst x y x) t) :
      Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y))
  have ha : e (objMap (X.compFirst x y x) t) = a := by
    have hf := (SSet.yonedaEquiv.symm_apply_eq).1 hφ
    rw [hf]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  rw [ha] at hi
  have hs : ∀ {w : (X.zeroSlice _⦋0⦌) _⦋0⦌} {r : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
      {w' : (X.zeroSlice _⦋0⦌) _⦋0⦌}, intervalVertex 0 ≫ r = SSet.const w →
      intervalVertex 1 ≫ r = SSet.const w' → SSet.π₀.mk w = SSet.π₀.mk w' := fun h h' =>
    (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _)).symm.trans
      ((SSet.π₀.sound (edgeOfEndpoints _ h h')).trans
        (congrArg SSet.π₀.mk (SSet.yonedaEquiv_const _)))
  have hz := (hs hp₀ hp₁).symm.trans
    ((π₀_mk_edgeSource_eq_edgeTarget hZ hi).trans (hs hq₀ hq₁))
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  have hg : X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫ X.map g.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, X.map_id]
  have hr : ∀ z : X.Obj, SSet.mapπ₀ (X.map g.op) (SSet.π₀.mk (X.objZero z)) = SSet.π₀.mk z :=
    fun z => congrArg SSet.π₀.mk (congrArg (fun φ => φ.app (op ⦋0⦌) z) hg)
  exact (hr x).symm.trans ((congrArg (SSet.mapπ₀ (X.map g.op)) hz).trans (hr y))

namespace TwoFold

variable {X : NUpleSimplicialSpace.{u} (1 + 1)}

/-- In a complete 2-fold Segal space two objects are equivalent exactly when they lie in one path
component. -/
theorem isEquivalentObj_iff_π₀_mk_eq (hX : IsCompleteNFoldSegal X) (x y : X.Obj) :
    IsEquivalentObj X x y ↔ SSet.π₀.mk x = SSet.π₀.mk y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hZ : IsCompleteSegalSpace X.zeroSlice := by
      have e : Prod.sectL SimplexCategory (zeroIndex 1) ⋙ consFunctor 1 = horLine 0 :=
        Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
      have := isCompleteSegalSpace_horLine_zero hX
      rw [← e] at this
      exact this
    have hV : IsCompleteSegalSpace
        (NUpleSimplicialSpace.zeroSlice (n := 0) (X.curry.obj (op ⦋1⦌))) := by
      have e : Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0 ⋙
          Prod.sectR ⦋1⦌ (Fin 1 → SimplexCategory) ⋙ consFunctor 1 = vertLine 1 :=
        Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
      have := isCompleteSegalSpace_vertLine hX 1
      rw [← e] at this
      exact this
    refine π₀_mk_eq_of_isEquivalentObj_of_edges hZ (fun a b f g hfg => ?_) h
    exact π₀_mk_eq_of_isEquivalentObj_of_edges (n := 0) hV
      (fun _ _ _ _ h' => congrArg (SSet.mapπ₀ ((hoPullbackFunctor.fst _ _).app _)) h')
      (isEquivalentObj_objMap (hoPullbackFunctor.fst _ _) hfg)
  · have := hX.2.1 (zeroIndex (1 + 1))
    exact isEquivalentObj_of_nonempty_edge X (nonempty_edge_of_π₀_mk_eq _ h)

end TwoFold

end HigherCat
