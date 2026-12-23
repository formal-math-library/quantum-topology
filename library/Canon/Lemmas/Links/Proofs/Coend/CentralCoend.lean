/-
The canonical half-braiding of the coend of a braided category in its two constructions.
-/
import Canon.Lemmas.Links.Coend.CentralCoend
import Canon.Lemmas.TensorCat.Shimizu.CentrePairing
import Canon.Published3.Category.CentralDualCoend

/-!
# The coend of a braided category as an object of the centre

Let `C` be a braided monoidal category with left duals and `F` the coend of the objects `L ⊗ ᘁL`,
with the morphisms `i_L` and its multiplication `m`. `Published3.IsCentralDualCoend Y i u m`
describes the object of the centre that `F` carries, and its unit `u`, by the values on the
components `i_L`.
`IsDualCoend.centre`, `IsDualCoend.centreBraiding` and `IsDualCoend.centreUnit` are constructed from
the universal property of the coactions. The two agree: there is exactly one half-braiding on `F`
with the values on the components, it is the constructed one, and the units are the same.

* `Published.Links.CentralCoend.isCentralDualCoend_centre`: the constructed object has the values.
* `Published.Links.CentralCoend.isCentralDualCoend_iff`: it is the only one.
* `Published.Links.CentralCoend.isCentralDualCoend_iff_braiding`: the same for the half-braiding as
  a family of morphisms.
* `Published.Links.CentralCoend.coendUnit_eq_centreUnit`: the two units.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat Published3 Published.Links.Coend

namespace Published.Links.CentralCoend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [BraidedCategory C]

/-- The coaction belongs to the family of which the constructed object is universal. -/
theorem dualCoaction_eq {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (h : IsDualCoend (𝟭 C) F i)
    (L : C) : dualCoaction i L = (λ_ (ᘁL : C)).inv ≫ h.conjCoend.u (ᘁL : C) :=
  (Iso.eq_inv_comp _).2 (coendConjFamily_leftDual h.1 L).symm

/-- The unit of the coend is the one made from its coactions. -/
theorem coendUnit_eq_centreUnit {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
    (h : IsDualCoend (𝟭 C) F i) : coendUnit (𝟭 C) i = h.centreUnit :=
  coendUnit_eq_inclusion h.conjCoend (dualCoaction_eq h)

variable {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} (h : IsDualCoend (𝟭 C) F i) {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) h m)
include hm

/-- The coend with the half-braiding and the unit made from its coactions is the coend with its
canonical half-braiding and its unit. -/
theorem isCentralDualCoend_centre : IsCentralDualCoend h.centre i h.centreUnit m := by
  refine ⟨h, (coendUnit_eq_centreUnit h).symm, hm, fun U L => ?_⟩
  rw [Iso.comp_inv_eq]
  refine (slide_comp (fun Z => (λ_ Z).inv ≫ h.conjCoend.u Z) (fun f => ?_)
    (dualCoaction_eq h) _ (fun Z => u_tensor h.conjCoend Z U) L).symm
  rw [leftUnitor_inv_naturality_assoc, h.conjCoend.u_natural, Category.assoc]

/-- **The canonical half-braiding as a family of morphisms.** On the coend `F` a half-braiding `σ`
is the canonical one of `Published3.IsCentralDualCoend` exactly when it is the one made from the
coactions, `TensorCat.IsDualCoend.centreBraiding`. -/
theorem isCentralDualCoend_iff_braiding (σ : HalfBraiding F) :
    IsCentralDualCoend (DrinfeldCenter.mk F σ) i h.centreUnit m ↔
      ∀ U : C, (σ.β U).hom = h.centreBraiding U := by
  have h₀ := isCentralDualCoend_centre h hm
  refine ⟨fun hσ U => ?_, fun hσ => ⟨h, h₀.unit_eq, hm, fun U L => ?_⟩⟩
  · have e : (σ.β U).symm = (h.conjCoend.halfBraiding.β U).symm :=
      Iso.ext (DualCoend.whiskerLeft_hom_ext h U fun L =>
        (hσ.comp_halfBraiding_inv U L).trans (h₀.comp_halfBraiding_inv U L).symm)
    exact congrArg Iso.hom (Iso.symm_eq_iff.1 e)
  · have e : σ.β U = h.conjCoend.halfBraiding.β U := Iso.ext (hσ U)
    exact (congrArg (fun b => U ◁ i L ≫ b.inv) e).trans (h₀.comp_halfBraiding_inv U L)

/-- **The coend as an object of the centre.** An object of the centre over the coend `F` is the
coend with its canonical half-braiding (`Published3.IsCentralDualCoend`) exactly when it is the
object `TensorCat.IsDualCoend.centre` made from the coactions. -/
theorem isCentralDualCoend_iff (σ : HalfBraiding F) :
    IsCentralDualCoend (DrinfeldCenter.mk F σ) i h.centreUnit m ↔
      DrinfeldCenter.mk F σ = h.centre := by
  rw [isCentralDualCoend_iff_braiding h hm]
  refine ⟨fun hσ => ?_, fun hσ U => ?_⟩
  · have e : σ.β = h.conjCoend.halfBraiding.β := funext fun U => Iso.ext (hσ U)
    refine congrArg (DrinfeldCenter.mk F) ?_
    obtain ⟨β, _, _⟩ := σ
    obtain rfl : β = h.conjCoend.halfBraiding.β := e
    rfl
  · obtain rfl : σ = h.conjCoend.halfBraiding := eq_of_heq (Sigma.mk.inj hσ).2
    rfl

end Published.Links.CentralCoend
