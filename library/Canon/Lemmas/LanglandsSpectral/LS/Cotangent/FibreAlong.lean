import Canon.Lemmas.InfinityCat.FibreTransports

/-!
# Maps of left fibrations over a map of the bases

A map `φ` of total spaces over a map `h` of bases gives maps of fibres, which take transports
along a class of edges to transports along its image.  Where it is injective on components it
also reflects them.

## Main definitions and results

* `LanglandsSpectral.fibreMapAlong`.
* `LanglandsSpectral.transports_fibreMapAlong`, `LanglandsSpectral.transports_of_fibreMapAlong`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {A B : SSet.{u}} {X : Over A} {Y : Over B} {h : A ⟶ B} (φ : X.left ⟶ Y.left)
  (w : φ ≫ Y.hom = X.hom ≫ h)

/-- The map of fibres over a vertex and its image. -/
def fibreMapAlong (a : A _⦋0⦌) :
    pullback X.hom (SSet.const (X := Δ[0]) a) ⟶
      pullback Y.hom (SSet.const (X := Δ[0]) (h.app _ a)) :=
  pullback.map _ _ _ _ φ (𝟙 _) h w.symm
    ((SSet.const_comp a h).trans (Category.id_comp _).symm)

/-- The map of fibres is the map on total spaces. -/
@[reassoc]
theorem fibreMapAlong_fst (a : A _⦋0⦌) :
    fibreMapAlong φ w a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ :=
  pullback.lift_fst _ _ _

/-- The image of a point. -/
theorem fst_app_fibreMapAlong {a : A _⦋0⦌} (x : (pullback X.hom (SSet.const (X := Δ[0]) a)) _⦋0⦌) :
    (pullback.fst _ _ : _ ⟶ Y.left).app _ ((fibreMapAlong φ w a).app _ x) =
      φ.app _ ((pullback.fst _ _ : _ ⟶ X.left).app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fibreMapAlong_fst φ w a) (op ⦋0⦌)) x

variable {u' v : A _⦋0⦌} {c : hoObj u' ⟶ hoObj v}
  {x : (pullback X.hom (SSet.const (X := Δ[0]) u')) _⦋0⦌}
  {y : (pullback X.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}

/-- **Transports go to transports along the image of the class.** -/
theorem transports_fibreMapAlong (hxy : Transports c x y) :
    Transports (imageClass h c) ((fibreMapAlong φ w u').app _ x)
      ((fibreMapAlong φ w v).app _ y) := by
  obtain ⟨ε, e, he, rfl⟩ := hxy
  refine ⟨(ε.map φ).ofEq (fst_app_fibreMapAlong φ w x).symm (fst_app_fibreMapAlong φ w y).symm,
    e.map h, ?_, rfl⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋1⦌)) ε.edge).trans ?_
  exact congrArg (h.app _) he

/-- **A map injective on components over the end reflects transports.** -/
theorem transports_of_fibreMapAlong [Quasicategory A] [Quasicategory B]
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hinj : Function.Injective (mapπ₀ (fibreMapAlong φ w v)))
    (hxy : Transports (imageClass h c) ((fibreMapAlong φ w u').app _ x)
      ((fibreMapAlong φ w v).app _ y)) : Transports c x y := by
  obtain ⟨y', hy'⟩ := Transports.exists_right hX c x
  have e := (transports_id_iff hY).1 (Transports.div' hY (transports_fibreMapAlong φ w hy') hxy
    (Category.comp_id _))
  rw [← mapπ₀_mk, ← mapπ₀_mk] at e
  exact Category.comp_id c ▸ hy'.trans hX ((transports_id_iff hX).2 (hinj e))

end LanglandsSpectral

end
