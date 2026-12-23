/-
Theories of surgeries from their maps over one surface of each genus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ModelTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries

/-!
# Theories of surgeries from their models

The maps of surgeries on pairs of handlebodies need to be given only over one surface of each genus,
as the objects and the other maps of a theory of bends.

## Main definitions

* `FurtherProofs.FloerNaturality.ModelTheory.NaturalHoms`: natural maps over the models.
* `FurtherProofs.FloerNaturality.SurgeryModel`: the maps of surgeries over the models.
* `FurtherProofs.FloerNaturality.SurgeryModel.toSurgeryTheory`: the theory of surgeries.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {T : PairTheory} {C : Type u} [Category.{v} C]

namespace ModelTheory

/-- Maps between the objects of related pairs over the models, natural for diffeomorphisms. -/
structure NaturalHoms (M : ModelTheory T C)
    (R : ∀ ⦃F : BasedSurface⦄, T.Pair F → T.Pair F → Prop) where
  move {F F' : BasedSurface} (g : Diffeo F F') {P Q : T.Pair F} (h : R P Q) :
    R (T.move g P) (T.move g Q)
  /-- The map of two related pairs. -/
  hom {g : ℕ} {P Q : T.Pair (M.surface g)} (h : R P Q) : M.obj P ⟶ M.obj Q
  hom_map {g : ℕ} (f : Diffeo (M.surface g) (M.surface g)) {P Q P' Q' : T.Pair (M.surface g)}
    (h : R P Q) (h' : R P' Q') (hP : T.move f P = P') (hQ : T.move f Q = Q') :
    hom h ≫ (M.map f hQ).hom = (M.map f hP).hom ≫ hom h'

namespace NaturalHoms

variable {M : ModelTheory T C} {R : ∀ ⦃F : BasedSurface⦄, T.Pair F → T.Pair F → Prop}
  (φ : M.NaturalHoms R) {F F' : BasedSurface}

/-- The maps are natural between models. -/
theorem hom_mapModels {g g' : ℕ} (f : Diffeo (M.surface g) (M.surface g'))
    {P Q : T.Pair (M.surface g)} {P' Q' : T.Pair (M.surface g')} (h : R P Q) (h' : R P' Q')
    (hP : T.move f P = P') (hQ : T.move f Q = Q') :
    φ.hom h ≫ (M.mapModels f hQ).hom = (M.mapModels f hP).hom ≫ φ.hom h' := by
  obtain rfl := M.eq_of_diffeo f
  exact φ.hom_map f h h' hP hQ

/-- The map of two related pairs on any surface. -/
def all {P Q : T.Pair F} (h : R P Q) : M.objAll P ⟶ M.objAll Q :=
  φ.hom (φ.move (M.chart F) h)

/-- The map in a reading. -/
theorem all_read {g : ℕ} (f : Diffeo F (M.surface g)) {P Q : T.Pair F}
    {P' Q' : T.Pair (M.surface g)} (h : R P Q) (h' : R P' Q') (hP : T.move f P = P')
    (hQ : T.move f Q = Q') :
    φ.all h ≫ (M.read f hQ).hom = (M.read f hP).hom ≫ φ.hom h' :=
  φ.hom_mapModels _ _ _ _ _

/-- The maps are natural on all surfaces. -/
theorem all_map (g : Diffeo F F') {P Q : T.Pair F} {P' Q' : T.Pair F'} (h : R P Q) (h' : R P' Q')
    (hP : T.move g P = P') (hQ : T.move g Q = Q') :
    φ.all h ≫ (M.mapAll g hQ).hom = (M.mapAll g hP).hom ≫ φ.all h' :=
  φ.all_read _ _ _ _ _

/-- Maps that commute with the bends of the models commute with all bends. -/
theorem bendIsoAll_all {hR : ∀ {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base},
      R P Q → R (T.bend K e P) (T.bend K e Q)}
    (hφ : ∀ {g : ℕ} {P Q : T.Pair (M.surface g)} (h : R P Q), (M.bendIso P).hom ≫
      φ.hom (hR (M.cut g) (M.dual g) (φ.move (M.base g) h)) = φ.hom h ≫ (M.bendIso Q).hom)
    (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : R P Q) :
    (M.bendIsoAll K e P).hom ≫ φ.all (hR K e h) = φ.all h ≫ (M.bendIsoAll K e Q).hom := by
  obtain ⟨g, f, h', hc⟩ := M.exists_isChart K e
  refine (cancel_mono (M.read f (hc.move_bend (P := Q) rfl)).hom).1 ?_
  rw [Category.assoc, φ.all_read f _ (hR (M.cut g) (M.dual g) (φ.move (M.base g) (φ.move h' h)))
    (hc.move_bend rfl) (hc.move_bend rfl), ← Category.assoc, ← Iso.trans_hom, hc.bendIso_read rfl,
    Iso.trans_hom, Category.assoc, hφ (φ.move h' h), ← Category.assoc, ← φ.all_read h' h,
    Category.assoc, Category.assoc, ← Iso.trans_hom, ← Iso.trans_hom, hc.bendIso_read rfl]

end NaturalHoms

end ModelTheory

/-- Surgeries on either side of pairs of handlebodies. -/
structure PairSurgeries (T : PairTheory) where
  /-- One circle of the second handlebody is exchanged for a dual one. -/
  Upper {F : BasedSurface} : T.Pair F → T.Pair F → Prop
  upper_symm {F : BasedSurface} {P Q : T.Pair F} (h : Upper P Q) : Upper Q P
  upper_move {F F' : BasedSurface} (g : Diffeo F F') {P Q : T.Pair F} (h : Upper P Q) :
    Upper (T.move g P) (T.move g Q)
  upper_bend {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : Upper P Q) :
    Upper (T.bend K e P) (T.bend K e Q)
  upper_sum {F : BasedSurface} (K : Cut F) {P Q : T.Pair K.base} (h : Upper P Q) :
    Upper (T.sum K P) (T.sum K Q)
  upper_neck {F : BasedSurface} {K : Cut F} (e : K.Dual) {P Q : T.Pair K.base} (h : Upper P Q) :
    Upper (T.sum K Q) (T.bend K e Q)
  /-- One circle of the first handlebody is exchanged for a dual one. -/
  Lower {F : BasedSurface} : T.Pair F → T.Pair F → Prop
  lower_symm {F : BasedSurface} {P Q : T.Pair F} (h : Lower P Q) : Lower Q P
  lower_move {F F' : BasedSurface} (g : Diffeo F F') {P Q : T.Pair F} (h : Lower P Q) :
    Lower (T.move g P) (T.move g Q)
  lower_bend {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : Lower P Q) :
    Lower (T.bend K e P) (T.bend K e Q)
  lower_crossed {F : BasedSurface} {K L : Cut F} {θ : Diffeo K.base L.base} (hθ : K.IsCrossed L θ)
    {P Q : T.Pair K.base} (h : Upper P Q) : Lower (T.bend K hθ.dual Q) (T.sum L (T.move θ Q))
  /-- A surgery on the first handlebody from `P` to `Q`, followed by one on the second handlebody to
  `Q'`, against one on the second handlebody from `P` to `P'`, followed by one on the first. -/
  Square {F : BasedSurface} : T.Pair F → T.Pair F → T.Pair F → T.Pair F → Prop
  upper_of_square {F : BasedSurface} {P Q P' Q' : T.Pair F} (h : Square P Q P' Q') : Upper Q Q'
  square_move {F F' : BasedSurface} (g : Diffeo F F') {P Q P' Q' : T.Pair F}
    (h : Square P Q P' Q') : Square (T.move g P) (T.move g Q) (T.move g P') (T.move g Q')
  square_crossed {F : BasedSurface} {K L : Cut F} {θ : Diffeo K.base L.base} (hθ : K.IsCrossed L θ)
    (e : L.Dual) {P : T.Pair F} {Q : T.Pair K.base} (h : Lower P (T.bend L e (T.move θ Q)))
    (h' : Upper P (T.bend K hθ.dual Q)) (h'' : Lower (T.bend K hθ.dual Q) (T.sum L (T.move θ Q))) :
    Square P (T.bend L e (T.move θ Q)) (T.bend K hθ.dual Q) (T.sum L (T.move θ Q))
  square_handle {F : BasedSurface} {K L : Cut F} {θ : Diffeo K.base L.base} (hθ : K.IsCrossed L θ)
    {P Q : T.Pair K.base} (h : Upper P Q) : Square (T.bend K hθ.dual P) (T.sum L (T.move θ P))
      (T.bend K hθ.dual Q) (T.sum L (T.move θ Q))

/-- The maps of surgeries of pairs of handlebodies over one surface of each genus. -/
structure SurgeryModel (S : PairSurgeries T) (M : ModelTheory T C) where
  /-- The maps of surgeries on the second handlebody. -/
  upper : M.NaturalHoms @S.Upper
  /-- The maps of surgeries on the first handlebody. -/
  lower : M.NaturalHoms @S.Lower
  bendIso_upper {g : ℕ} {P Q : T.Pair (M.surface g)} (h : S.Upper P Q) : (M.bendIso P).hom ≫
      upper.hom (S.upper_bend (M.cut g) (M.dual g) (S.upper_move (M.base g) h)) =
    upper.hom h ≫ (M.bendIso Q).hom
  bendIso_lower {g : ℕ} {P Q : T.Pair (M.surface g)} (h : S.Lower P Q) : (M.bendIso P).hom ≫
      lower.hom (S.lower_bend (M.cut g) (M.dual g) (S.lower_move (M.base g) h)) =
    lower.hom h ≫ (M.bendIso Q).hom
  right_upper {g : ℕ} {P Q : T.Pair (M.cut g).base} (h : S.Upper P Q) :
    M.right (T.exchange_bend_sum (M.cut g) (M.dual g) (T.exchange_refl P)) ≫
        upper.hom (S.upper_sum (M.cut g) h) =
      upper.hom (S.upper_bend (M.cut g) (M.dual g) h) ≫
        M.right (T.exchange_bend_sum (M.cut g) (M.dual g) (T.exchange_refl Q))
  /-- Exchanges that are surgeries have the same maps. -/
  right_eq {g : ℕ} {P Q : T.Pair (M.surface g)} (h : T.Exchange P Q) (h' : S.Upper P Q) :
    M.right h = upper.hom h'
  /-- The surgeries on either side commute. -/
  lower_upper {g : ℕ} {P Q P' Q' : T.Pair (M.surface g)} (hs : S.Square P Q P' Q')
    (h₁ : S.Lower P Q) (h₂ : S.Upper Q Q') (h₃ : S.Upper P P') (h₄ : S.Lower P' Q') :
    lower.hom h₁ ≫ upper.hom h₂ = upper.hom h₃ ≫ lower.hom h₄

namespace SurgeryModel

variable {S : PairSurgeries T} {M : ModelTheory T C} (N : SurgeryModel S M) {F : BasedSurface}

/-- Bends commute with surgeries on the second handlebody. -/
theorem bendIsoAll_upper (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : S.Upper P Q) :
    (M.bendIsoAll K e P).hom ≫ N.upper.all (S.upper_bend K e h) =
      N.upper.all h ≫ (M.bendIsoAll K e Q).hom :=
  N.upper.bendIsoAll_all N.bendIso_upper K e h

/-- Bends commute with surgeries on the first handlebody. -/
theorem bendIsoAll_lower (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : S.Lower P Q) :
    (M.bendIsoAll K e P).hom ≫ N.lower.all (S.lower_bend K e h) =
      N.lower.all h ≫ (M.bendIsoAll K e Q).hom :=
  N.lower.bendIsoAll_all N.bendIso_lower K e h

/-- The exchange of a dual circle commutes with surgeries on the second handlebody. -/
theorem rightAll_upper (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : S.Upper P Q) :
    M.rightAll (T.exchange_bend_sum K e (T.exchange_refl P)) ≫ N.upper.all (S.upper_sum K h) =
      N.upper.all (S.upper_bend K e h) ≫
        M.rightAll (T.exchange_bend_sum K e (T.exchange_refl Q)) := by
  obtain ⟨g, f, h', hc⟩ := M.exists_isChart K e
  refine (cancel_mono (M.read f (hc.move_sum (P := Q) rfl)).hom).1 ?_
  have h₁ := S.upper_move (M.base g) (S.upper_move h' h)
  rw [Category.assoc, Category.assoc, N.upper.all_read f _ (S.upper_sum (M.cut g) h₁)
    (hc.move_sum rfl) (hc.move_sum rfl), M.rightAll_read f _ (T.exchange_bend_sum (M.cut g)
    (M.dual g) (T.exchange_refl _)) (hc.move_bend rfl) (hc.move_sum rfl), ← Category.assoc,
    ← Category.assoc, M.rightAll_read f _ (T.exchange_bend_sum (M.cut g) (M.dual g)
    (T.exchange_refl _)) (hc.move_bend rfl) (hc.move_sum rfl), N.upper.all_read f _
    (S.upper_bend (M.cut g) (M.dual g) h₁) (hc.move_bend rfl) (hc.move_bend rfl), Category.assoc,
    Category.assoc, N.right_upper h₁]

/-- Surgeries on either side commute. -/
theorem lowerAll_upper {P Q P' Q' : T.Pair F} (hs : S.Square P Q P' Q') (h₁ : S.Lower P Q)
    (h₂ : S.Upper Q Q') (h₃ : S.Upper P P') (h₄ : S.Lower P' Q') :
    N.lower.all h₁ ≫ N.upper.all h₂ = N.upper.all h₃ ≫ N.lower.all h₄ :=
  N.lower_upper (S.square_move (M.chart F) hs) _ _ _ _

/-- Exchanges that are surgeries have the same maps. -/
theorem rightAll_eq {P Q : T.Pair F} (h : T.Exchange P Q) (h' : S.Upper P Q) :
    M.rightAll h = N.upper.all h' :=
  N.right_eq _ _

/-- **The theory of surgeries of a model.** -/
def toSurgeryTheory : SurgeryTheory C where
  toBendTheory := M.toBendTheory
  UpperSurgery := S.Upper
  upperSurgery_symm := S.upper_symm
  upperSurgery_move := S.upper_move
  upperSurgery_bend := S.upper_bend
  upperSurgery_sum := S.upper_sum
  upperSurgery_neck := S.upper_neck
  upperHom := N.upper.all
  upperHom_map g _ _ _ _ h h' hP hQ := N.upper.all_map g h h' hP hQ
  bendIso_upperHom := N.bendIsoAll_upper
  right_upperHom := N.rightAll_upper
  LowerSurgery := S.Lower
  lowerSurgery_symm := S.lower_symm
  lowerSurgery_move := S.lower_move
  lowerSurgery_bend := S.lower_bend
  lowerHom := N.lower.all
  lowerHom_map g _ _ _ _ h h' hP hQ := N.lower.all_map g h h' hP hQ
  bendIso_lowerHom := N.bendIsoAll_lower
  lowerSurgery_crossed := S.lower_crossed
  lowerHom_right hθ e _ _ h h' h'' := by
    have hs := S.square_crossed hθ e h h' h''
    exact (congrArg _ (N.rightAll_eq (T.exchange_bend_sum _ e (T.exchange_refl _))
      (S.upper_of_square hs))).trans (N.lowerAll_upper hs h _ h' h'')
  lowerHom_upperHom hθ _ _ h h' h'' := N.lowerAll_upper (S.square_handle hθ h) h' _ _ h''

end SurgeryModel

end FurtherProofs.FloerNaturality

end
