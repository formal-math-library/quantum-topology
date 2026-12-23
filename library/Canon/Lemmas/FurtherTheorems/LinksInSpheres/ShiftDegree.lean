/-
Bigraded modules with the bidegree moved.
-/
import Canon.FoamCategories.Ball.Bigraded

/-!
# Moving the bidegree

A bigraded module can have its bidegree moved by a fixed amount; the maps stay the same.

## Main definitions

* `FurtherTheorems.LinksInSpheres.moveDegree M d`: the bigraded module with the bidegree moved.
* `FurtherTheorems.LinksInSpheres.moveSum M d`: the sum of its parts is that of the parts of `M`.
* `FurtherTheorems.LinksInSpheres.moveHom f d e`: a map between bigraded modules moved separately.
-/

open CategoryTheory DirectSum FoamCat

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {k : Type} [CommRing k] {M N P : BigradedModule k}

/-- The bigraded module whose part of bidegree `p` is that of `M` of bidegree `p + d`. -/
def moveDegree (M : BigradedModule k) (d : ℤ × ℤ) : BigradedModule k :=
  ⟨fun p => M.part (p + d)⟩

/-- The sum of its parts is that of the parts of `M`. -/
def moveSum (M : BigradedModule k) (d : ℤ × ℤ) :
    (⨁ p, (moveDegree M d).part p) ≃ₗ[k] ⨁ p, M.part p :=
  (DirectSum.lequivCongrLeft k (M := fun p => M.part p) (Equiv.addRight d).symm).symm

/-- A part goes to the part with the moved bidegree. -/
theorem moveSum_lof (M : BigradedModule k) (d p : ℤ × ℤ) (x : (moveDegree M d).part p) :
    moveSum M d (lof k _ (fun p => (moveDegree M d).part p) p x) =
      lof k _ (fun p => M.part p) (p + d) x :=
  DirectSum.lequivCongrLeft_symm_lof k (h := (Equiv.addRight d).symm)

/-- A map between bigraded modules whose bidegrees are moved. -/
def moveHom (f : M ⟶ N) (d e : ℤ × ℤ) : moveDegree M d ⟶ moveDegree N e where
  toLinearMap := (moveSum N e).symm.toLinearMap.comp (f.toLinearMap.comp (moveSum M d).toLinearMap)
  exists_degree' := by
    obtain ⟨c, hc⟩ := f.exists_degree'
    refine ⟨d + c - e, fun p x => ?_⟩
    obtain ⟨y, hy⟩ := hc (p + d) x
    have h : ∀ q (y : N.part q), q = p + (d + c - e) + e →
        ∃ z : (moveDegree N e).part (p + (d + c - e)),
          (moveSum N e).symm (lof k _ (fun p => N.part p) q y) =
            lof k _ (fun p => (moveDegree N e).part p) (p + (d + c - e)) z := by
      rintro _ y rfl
      exact ⟨y, (LinearEquiv.symm_apply_eq _).2 (moveSum_lof N e _ y).symm⟩
    obtain ⟨z, hz⟩ := h _ y (by abel)
    refine ⟨z, Eq.trans ?_ hz⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      moveSum_lof, hy]

section Sum

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (e : (⨁ p, M.part p) ≃ₗ[k] V) (e' : (⨁ p, N.part p) ≃ₗ[k] W) (d d' : ℤ × ℤ)

/-- A module that is the sum of the parts of `M` is the sum of the moved parts. -/
def movedSum : (⨁ p, (moveDegree M d).part p) ≃ₗ[k] V :=
  (moveSum M d).trans e

/-- A moved part goes where the part went. -/
theorem movedSum_lof (p : ℤ × ℤ) (x : (moveDegree M d).part p) :
    movedSum e d (lof k _ (fun p => (moveDegree M d).part p) p x) =
      e (lof k _ (fun p => M.part p) (p + d) x) :=
  congrArg e (moveSum_lof M d p x)

/-- A moved map is the same map. -/
theorem movedSum_moveHom (f : M ⟶ N) (x : ⨁ p, (moveDegree M d).part p) :
    movedSum e' d' ((moveHom f d d').toLinearMap x) =
      e' (f.toLinearMap (e.symm (movedSum e d x))) :=
  congrArg e' (((moveSum N d').apply_symm_apply _).trans
    (congrArg f.toLinearMap (e.symm_apply_apply _).symm))

end Sum

/-- The identity is moved to the identity. -/
theorem moveHom_id (M : BigradedModule k) (d : ℤ × ℤ) : moveHom (𝟙 M) d d = 𝟙 (moveDegree M d) :=
  BigradedModule.Hom.ext (LinearMap.ext fun x => (moveSum M d).symm_apply_apply x)

/-- Composites are moved to composites. -/
theorem moveHom_comp (f : M ⟶ N) (g : N ⟶ P) (d e c : ℤ × ℤ) :
    moveHom (f ≫ g) d c = moveHom f d e ≫ moveHom g e c :=
  BigradedModule.Hom.ext (LinearMap.ext fun _ => congrArg (fun z => (moveSum P c).symm
    (g.toLinearMap z)) ((moveSum N e).apply_symm_apply _).symm)

end FurtherTheorems.LinksInSpheres

end
