import Canon.Lemmas.InfinityCat.CatLimits.ConeData
import Canon.Lemmas.InfinityCat.CoherentHorn

/-!
# The values of a cone depend only on the vertices that a chain of stages meets

## Main results

* `InfinityCat.ConeData.leg_congr`: equal simplices and equal chains have equal values.
* `InfinityCat.ConeData.leg_eq_of_map_eq`: two simplices with the same image under an operator
  that fixes the support of a chain have the same value on it.
* `InfinityCat.CatObj.act_congr`, `InfinityCat.simplexValue_sigma_push`: the same for the values
  of the diagram.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

namespace CatObj

variable {d : SimplexCategoryᵒᵖ}

/-- A simplex of an infinity-category, read in an equal one. -/
def castPt {X Y : CatObj.{u}} (h : X = Y) (x : X.carrier.obj d) : Y.carrier.obj d :=
  h ▸ x

/-- A simplex read in an equal infinity-category is the same simplex. -/
theorem mk_castPt {X Y : CatObj.{u}} (h : X = Y) (x : X.carrier.obj d) :
    (⟨Y, castPt h x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d) = ⟨X, x⟩ := by
  subst h
  rfl

/-- Equal simplices of mapping spaces have equal values at equal simplices. -/
theorem act_congr {X Y X' Y' : CatObj.{u}} {w : (sHom X Y).obj d} {w' : (sHom X' Y').obj d}
    {x : X.carrier.obj d} {x' : X'.carrier.obj d}
    (hw : (⟨X, Y, w⟩ : Σ A B : CatObj.{u}, (sHom A B).obj d) = ⟨X', Y', w'⟩)
    (hx : (⟨X, x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d) = ⟨X', x'⟩) :
    (⟨Y, act w x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d) = ⟨Y', act w' x'⟩ := by
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 hw
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₁)
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hx).2
  rfl

/-- Two simplices that are the same with their infinity-categories are equal. -/
theorem eq_of_sigma_eq {X : CatObj.{u}} {x y : X.carrier.obj d}
    (h : (⟨X, x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d) = ⟨X, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- The simplicial operators respect equality with the infinity-category. -/
theorem map_congr {X Y : CatObj.{u}} {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {x : X.carrier.obj d} {y : Y.carrier.obj d}
    (h : (⟨X, x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d) = ⟨Y, y⟩) :
    (⟨X, X.carrier.map θ x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d') =
      ⟨Y, Y.carrier.map θ y⟩ := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  rfl

/-- Membership in the core respects equality with the infinity-category. -/
theorem mem_core_congr {X Y : CatObj.{u}} {x : X.carrier.obj d} {y : Y.carrier.obj d}
    (h : (⟨X, x⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d) = ⟨Y, y⟩)
    (hx : x ∈ (core X.carrier).obj d) : y ∈ (core Y.carrier).obj d := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  exact hx

end CatObj

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {D : SSet.{u}}
  {e e' d : SimplexCategoryᵒᵖ}

/-- The value of a diagram at a face of a simplex is its value at the simplex on the image
chains. -/
theorem simplexValue_sigma_push (φ : e ⟶ e') (σ : K.obj e) {i j : Idx.{u} e'}
    (w : (Chains i j).obj d) :
    chainValue (simplexValue p (K.map φ σ)) d ⟨i, j, w⟩ =
      chainValue (simplexValue p σ) d
        ⟨idxMap φ i, idxMap φ j, Chains.push (idxMap φ) w⟩ := by
  rw [simplexValue_map]
  rfl

namespace ConeData

variable (L : ConeData p D)

/-- Equal simplices and equal chains of stages have equal values. -/
theorem leg_congr {σ σ' : K.obj e} (hσ : σ = σ') {j j' : Idx.{u} e}
    {v : (BotStages e j).obj d} {v' : (BotStages e j').obj d}
    (hv : (⟨j, v⟩ : Σ k : Idx.{u} e, (BotStages e k).obj d) = ⟨j', v'⟩) (t : D.obj d) :
    (⟨_, L.leg σ j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) = ⟨_, L.leg σ' j' v' t⟩ := by
  subst hσ
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hv
  obtain rfl := eq_of_heq h
  rfl

/-- An operator that fixes the support of a chain of stages does not change the value. -/
theorem leg_map_eq (φ : e ⟶ e) (σ : K.obj e) {j : Idx.{u} e} (v : (BotStages e j).obj d)
    (hv : ∀ x ∈ BotStages.support v, idxMap φ x = x) (t : D.obj d) :
    (⟨_, L.leg (K.map φ σ) j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, L.leg σ j v t⟩ :=
  (L.leg_push φ σ j v t).trans (L.leg_congr rfl (BotStages.sigma_push_eq φ v hv) t)

/-- Two simplices with the same image under an operator that fixes the support of a chain of
stages have the same value on it. -/
theorem leg_eq_of_map_eq (φ : e ⟶ e) {σ σ' : K.obj e} (h : K.map φ σ = K.map φ σ')
    {j : Idx.{u} e} (v : (BotStages e j).obj d)
    (hv : ∀ x ∈ BotStages.support v, idxMap φ x = x) (t : D.obj d) :
    (⟨_, L.leg σ j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d) = ⟨_, L.leg σ' j v t⟩ :=
  ((L.leg_map_eq φ σ v hv t).symm.trans (L.leg_congr h rfl t)).trans (L.leg_map_eq φ σ' v hv t)

end ConeData

end InfinityCat
