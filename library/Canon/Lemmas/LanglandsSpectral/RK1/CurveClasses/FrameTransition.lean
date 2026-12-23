import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.FrameTorsor

/-!
# The transition between two frames

Two frames at one point of a prestack with a point `G` differ by a unique automorphism of `G`,
read as a value of the functor of automorphisms, and this transition is natural.

## Main definitions and results

* `LanglandsSpectral.FrameTorsor.frameTransition`, with `frameTransition_map`;
* `frameTransition_eq`: the transition is the automorphism moving the first frame to the second;
* `frameOfMap`, with `frames_map_frameOfMap` and `frameTransition_frameOfMap`.
-/

universe u

open CategoryTheory
open DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsSpectral.FrameTorsor

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    A.obj ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))

/-- The value of `A` moving the first frame at a point to the second. -/
def frameTransition (y : X.obj) (φ ψ : Frame G X.toFinal y) : A.obj (X.p.obj y) :=
  (actionIso G e he).inv.app ⟨⟨y, ⟨φ⟩⟩, φ⟩ ψ

/-- The transition is natural. -/
theorem frameTransition_map {y y' : X.obj} (m : y ⟶ y') (φ ψ : Frame G X.toFinal y) :
    A.map (X.p.map m) (frameTransition G e he y φ ψ) =
      frameTransition G e he y' ((frames G X.toFinal).map m φ) ((frames G X.toFinal).map m ψ) := by
  let x : (bundle G).obj := ⟨⟨y, ⟨φ⟩⟩, φ⟩
  let x' : (bundle G).obj := ⟨⟨y', ⟨(frames G X.toFinal).map m φ⟩⟩, (frames G X.toFinal).map m φ⟩
  let t : x ⟶ x' := CategoryOfElements.homMk _ _ ((framedProperty G X.toFinal).homMk m) rfl
  exact (NatTrans.naturality_apply (actionIso G e he).inv t ψ).symm

/-- **The transition is the automorphism moving the first frame to the second.** -/
theorem frameTransition_eq (y : X.obj) (φ ψ : Frame G X.toFinal y)
    (g : {g : G.obj (X.toFinal.obj y) ⟶ G.obj (X.toFinal.obj y) // X.p.map g = 𝟙 _})
    (h : g.1 ≫ φ.1 = ψ.1) :
    frameTransition G e he y φ ψ = e (X.toFinal.obj y) g := by
  let x : (bundle G).obj := ⟨⟨y, ⟨φ⟩⟩, φ⟩
  have h' : (actionIso G e he).hom.app x (e (X.toFinal.obj y) g) = ψ := Subtype.ext (by
    refine (actionIso_hom_val G e he x _).trans (Eq.trans ?_ h)
    refine congrArg (fun t : {g : G.obj (X.toFinal.obj y) ⟶ G.obj (X.toFinal.obj y) //
      X.p.map g = 𝟙 _} => t.1 ≫ φ.1) (((e _).symm_apply_eq).2 ?_)
    exact ConcreteCategory.congr_hom (A.map_id _) _)
  rw [← h']
  exact ConcreteCategory.congr_hom ((actionIso G e he).hom_inv_id_app x) _

/-- A frame from a map from the point over an identification of the algebras. -/
def frameOfMap {R : (ClassicalPrestack.base k).obj} {y : X.obj} (h : X.toFinal.obj y = R)
    (α : G.obj R ⟶ y) (hα : X.p.map α = eqToHom ((G.w_obj R).trans h.symm)) :
    Frame G X.toFinal y :=
  ⟨G.map (eqToHom h) ≫ α, by
    subst h
    exact (congrArg (fun t => X.p.map t) ((congrArg (· ≫ α) (G.map_id _)).trans
      (Category.id_comp α))).trans hα⟩

/-- Frames from restricted maps are the restricted frames. -/
theorem frames_map_frameOfMap {R S : (ClassicalPrestack.base k).obj} {y z : X.obj}
    (h : X.toFinal.obj y = R) (h' : X.toFinal.obj z = S) (α : G.obj R ⟶ y)
    (hα : X.p.map α = eqToHom ((G.w_obj R).trans h.symm)) (β : G.obj S ⟶ z)
    (hβ : X.p.map β = eqToHom ((G.w_obj S).trans h'.symm)) (m : y ⟶ z) (r : R ⟶ S)
    (hm : X.toFinal.map m = eqToHom h ≫ r ≫ eqToHom h'.symm) (e' : G.map r ≫ β = α ≫ m) :
    (frames G X.toFinal).map m (frameOfMap G h α hα) = frameOfMap G h' β hβ := by
  subst h h'
  refine frames_map_eq G X.toFinal m _ _ ?_
  rw [hm]
  simp [frameOfMap, e']

/-- The transition between frames from two maps is their comparison. -/
theorem frameTransition_frameOfMap {R : (ClassicalPrestack.base k).obj} {y : X.obj}
    (h : X.toFinal.obj y = R) (α β : G.obj R ⟶ y)
    (hα : X.p.map α = eqToHom ((G.w_obj R).trans h.symm))
    (hβ : X.p.map β = eqToHom ((G.w_obj R).trans h.symm))
    (v : {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _}) (hv : v.1 ≫ α = β) :
    A.map (eqToHom h) (frameTransition G e he y (frameOfMap G h α hα) (frameOfMap G h β hβ)) =
      e R v := by
  subst h
  rw [frameTransition_eq G e he y _ _ v (by simp [frameOfMap, hv])]
  exact ConcreteCategory.congr_hom (A.map_id _) _

end LanglandsSpectral.FrameTorsor

end
