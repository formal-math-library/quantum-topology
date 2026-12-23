/-
Theories of bends from their objects and maps over one surface of each genus.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedGroupoid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ModelTheory

/-!
# Theories of bends from their models

A theory of bends over one surface of each genus, with one circle and one dual circle on each of
them, extends to all surfaces and circles: every surface is diffeomorphic to a model, every circle
with a dual circle to the one of the model, and the choice does not matter.

## Main definitions

* `FurtherProofs.FloerNaturality.ModelTheory.read`: the object of a pair, read on a model;
* `FurtherProofs.FloerNaturality.ModelTheory.IsChart`: circles read on a model;
* `FurtherProofs.FloerNaturality.ModelTheory.toBendTheory`: the theory of bends.

## Main results

* `FurtherProofs.FloerNaturality.ModelTheory.exists_isChart`: all circles can be read;
* `FurtherProofs.FloerNaturality.ModelTheory.IsChart.bendIso_read`: the isomorphism of a bend in
  any reading.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

section

variable {F F' : BasedSurface} {K : Cut F} {K' : Cut F'}

/-- Twists are carried to twists. -/
theorem Cut.IsTwist.conj {g : Diffeo F F} (hg : K.IsTwist g) {f : Diffeo F F'}
    {h : Diffeo K.base K'.base} (hf : K.Induces K' f h) :
    K'.IsTwist (f.symm.trans (g.trans f)) := by
  obtain ⟨b, n, k, hb, hbK, hbF, hg, hK, hk⟩ := hg
  have hfb := Surface.isAnnularBand_comp f.toDiffeomorph hb
  refine ⟨f ∘ b, n, h.symm.trans (k.trans h), hfb, ?_, fun ⟨q, hq⟩ =>
    hbF ⟨q, f.toDiffeomorph.injective (hq.trans f.map_point.symm)⟩, fun x => ?_,
    hf.symm.trans (hK.trans hf), hk.conj h⟩
  · rw [← hf.image_curve, ← hbK, ← range_comp]
    rfl
  · refine (congrArg f (hg _)).trans
      ((Band.comp_twist f.toDiffeomorph.bijective hb hfb n _).trans (congrArg _ ?_))
    exact f.toDiffeomorph.apply_symm_apply x

end

namespace PairTheory

variable (T : PairTheory) {F F' : BasedSurface}

/-- The identity moves no pair. -/
theorem move_refl (P : T.Pair F) : T.move (.refl F) P = P :=
  T.move_of_isTrivial _ (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl) P

/-- Pairs move back along the inverse. -/
theorem move_symm_eq {g : Diffeo F F'} {P : T.Pair F} {Q : T.Pair F'} (h : T.move g P = Q) :
    T.move g.symm Q = P := by
  rw [← h, ← T.move_trans, Diffeo.self_trans_symm, T.move_refl]

end PairTheory

namespace ModelTheory

variable {T : PairTheory} {C : Type u} [Category.{v} C] (M : ModelTheory T C)

/-- Diffeomorphic models have the same genus. -/
theorem eq_of_diffeo {g g' : ℕ} (f : Diffeo (M.surface g) (M.surface g')) : g = g' :=
  ((M.isOfType g).isSurfaceOfType_other.of_homeomorph f.toDiffeomorph.toHomeomorph |>.unique
    (M.isOfType g').isSurfaceOfType_other).1

/-- Every surface is diffeomorphic to a model. -/
theorem exists_diffeo (F : BasedSurface) : ∃ g, Nonempty (Diffeo F (M.surface g)) := by
  obtain ⟨g, e, he⟩ := StandardSurface.exists_diffeomorph_standardSurface F.surface
  exact ⟨g, nonempty_diffeo ((StandardSurface.isSurfaceOfType g).of_homeomorph
    e.toHomeomorph.symm) (M.isOfType g).isSurfaceOfType_other⟩

/-- The isomorphism of a diffeomorphism between two models. -/
def mapModels {g g' : ℕ} (f : Diffeo (M.surface g) (M.surface g')) {P : T.Pair (M.surface g)}
    {P' : T.Pair (M.surface g')} (h : T.move f P = P') : M.obj P ≅ M.obj P' := by
  obtain rfl := M.eq_of_diffeo f
  exact M.map f h

/-- Composites of diffeomorphisms between models. -/
theorem mapModels_trans {g g' g'' : ℕ} (f : Diffeo (M.surface g) (M.surface g'))
    (f' : Diffeo (M.surface g') (M.surface g'')) {P : T.Pair (M.surface g)}
    {P' : T.Pair (M.surface g')} {P'' : T.Pair (M.surface g'')} (h : T.move f P = P')
    (h' : T.move f' P' = P'') (h'' : T.move (f.trans f') P = P'') :
    M.mapModels f h ≪≫ M.mapModels f' h' = M.mapModels (f.trans f') h'' := by
  obtain rfl := M.eq_of_diffeo f
  obtain rfl := M.eq_of_diffeo f'
  exact M.map_trans f f' h h' h''

/-- Diffeomorphisms of a model that are isotopic to the identity. -/
theorem mapModels_of_isTrivial {g : ℕ} (f : Diffeo (M.surface g) (M.surface g)) (hf : f.IsTrivial)
    {P : T.Pair (M.surface g)} (h : T.move f P = P) : M.mapModels f h = Iso.refl (M.obj P) :=
  M.map_of_isTrivial f hf h

/-- Products with top classes are natural between models. -/
theorem right_mapModels {g g' : ℕ} (f : Diffeo (M.surface g) (M.surface g'))
    {P Q : T.Pair (M.surface g)} {P' Q' : T.Pair (M.surface g')} (h : T.Exchange P Q)
    (h' : T.Exchange P' Q') (hP : T.move f P = P') (hQ : T.move f Q = Q') :
    M.right h ≫ (M.mapModels f hQ).hom = (M.mapModels f hP).hom ≫ M.right h' := by
  obtain rfl := M.eq_of_diffeo f
  exact M.right_map f h h' hP hQ

variable {F F' F'' : BasedSurface}

/-- The genus of a surface. -/
def genus (F : BasedSurface) : ℕ := (M.exists_diffeo F).choose

/-- A diffeomorphism to a model. -/
def chart (F : BasedSurface) : Diffeo F (M.surface (M.genus F)) :=
  (M.exists_diffeo F).choose_spec.some

/-- The object of a pair. -/
def objAll (P : T.Pair F) : C := M.obj (T.move (M.chart F) P)

/-- The object of a pair read by a diffeomorphism to a model. -/
def read {g : ℕ} (f : Diffeo F (M.surface g)) {P : T.Pair F} {Q : T.Pair (M.surface g)}
    (h : T.move f P = Q) : M.objAll P ≅ M.obj Q :=
  M.mapModels ((M.chart F).symm.trans f) (by rw [T.move_trans, T.move_symm_eq rfl, h])

/-- Readings that differ by a diffeomorphism between models. -/
theorem read_mapModels {g g' : ℕ} (f : Diffeo F (M.surface g))
    (f' : Diffeo (M.surface g) (M.surface g')) {P : T.Pair F} {Q : T.Pair (M.surface g)}
    {Q' : T.Pair (M.surface g')} (h : T.move f P = Q) (h' : T.move f' Q = Q')
    (h'' : T.move (f.trans f') P = Q') :
    M.read f h ≪≫ M.mapModels f' h' = M.read (f.trans f') h'' :=
  M.mapModels_trans _ f' _ h' _

/-- The isomorphism of a diffeomorphism. -/
def mapAll (g : Diffeo F F') {P : T.Pair F} {P' : T.Pair F'} (h : T.move g P = P') :
    M.objAll P ≅ M.objAll P' :=
  M.read (g.trans (M.chart F')) (by rw [T.move_trans, h])

/-- The isomorphism of a diffeomorphism in a reading. -/
theorem mapAll_read (f : Diffeo F F') {g : ℕ} (f' : Diffeo F' (M.surface g)) {P : T.Pair F}
    {P' : T.Pair F'} {Q : T.Pair (M.surface g)} (h : T.move f P = P') (h' : T.move f' P' = Q)
    (h'' : T.move (f.trans f') P = Q) :
    M.mapAll f h ≪≫ M.read f' h' = M.read (f.trans f') h'' := by
  have h1 : (f.trans (M.chart F')).trans ((M.chart F').symm.trans f') = f.trans f' :=
    Diffeo.ext fun x => congrArg f' ((M.chart F').toDiffeomorph.symm_apply_apply (f x))
  refine (M.read_mapModels _ _ _ _ (h1 ▸ h'')).trans ?_
  simp only [h1]

/-- Diffeomorphisms that are isotopic to the identity. -/
theorem mapAll_of_isTrivial (g : Diffeo F F) (hg : g.IsTrivial) {P : T.Pair F}
    (h : T.move g P = P) : M.mapAll g h = Iso.refl (M.objAll P) :=
  M.mapModels_of_isTrivial (P := T.move (M.chart F) P) _ (hg.conj (M.chart F)) _

/-- A circle with a dual circle read by diffeomorphisms to the models. -/
structure IsChart (K : Cut F) (e : K.Dual) {g : ℕ} (f : Diffeo F (M.surface (g + 1)))
    (h : Diffeo K.base (M.surface g)) : Prop where
  induces : K.Induces (M.cut g) f (h.trans (M.base g))
  image_dual : f '' e.curve.range = (M.dual g).curve.range

/-- Every circle with a dual circle is diffeomorphic to the model. -/
theorem exists_isChart (K : Cut F) (e : K.Dual) :
    ∃ (g : ℕ) (f : Diffeo F (M.surface (g + 1))) (h : Diffeo K.base (M.surface g)),
      M.IsChart K e f h := by
  obtain ⟨g, ⟨h₀⟩⟩ := M.exists_diffeo K.base
  obtain ⟨f, k, hf, he⟩ := Cut.exists_induces_dual e (M.dual g) (h₀.trans (M.base g))
  have hk : (k.trans (M.base g).symm).trans (M.base g) = k :=
    Diffeo.ext fun x => (M.base g).toDiffeomorph.apply_symm_apply (k x)
  exact ⟨g, f, k.trans (M.base g).symm, hk.symm ▸ hf, he⟩

variable {M} in
/-- The pair `(V + c, X + e)` in a reading. -/
theorem IsChart.move_bend {K : Cut F} {e : K.Dual} {g : ℕ} {f : Diffeo F (M.surface (g + 1))}
    {h : Diffeo K.base (M.surface g)} (hc : M.IsChart K e f h) {P : T.Pair K.base}
    {Q : T.Pair (M.surface g)} (hQ : T.move h P = Q) :
    T.move f (T.bend K e P) = T.bend (M.cut g) (M.dual g) (T.move (M.base g) Q) := by
  rw [T.move_bend hc.induces hc.image_dual, T.move_trans, hQ]

variable {M} in
/-- The pair `(V + c, X + c)` in a reading. -/
theorem IsChart.move_sum {K : Cut F} {e : K.Dual} {g : ℕ} {f : Diffeo F (M.surface (g + 1))}
    {h : Diffeo K.base (M.surface g)} (hc : M.IsChart K e f h) {P : T.Pair K.base}
    {Q : T.Pair (M.surface g)} (hQ : T.move h P = Q) :
    T.move f (T.sum K P) = T.sum (M.cut g) (T.move (M.base g) Q) := by
  rw [T.move_sum hc.induces, T.move_trans, hQ]

/-- The isomorphism of a bend. -/
def bendIsoAll (K : Cut F) (e : K.Dual) (P : T.Pair K.base) :
    M.objAll P ≅ M.objAll (T.bend K e P) :=
  M.read (M.exists_isChart K e).choose_spec.choose_spec.choose rfl ≪≫ M.bendIso _ ≪≫
    (M.read (M.exists_isChart K e).choose_spec.choose
      ((M.exists_isChart K e).choose_spec.choose_spec.choose_spec.move_bend rfl)).symm

/-- The isomorphism of a bend does not depend on the reading. -/
theorem read_bendIso {K : Cut F} {e : K.Dual} {g g' : ℕ} {f : Diffeo F (M.surface (g + 1))}
    {h : Diffeo K.base (M.surface g)} (hc : M.IsChart K e f h)
    {f' : Diffeo F (M.surface (g' + 1))} {h' : Diffeo K.base (M.surface g')}
    (hc' : M.IsChart K e f' h') {P : T.Pair K.base} {Q : T.Pair (M.surface g)}
    {Q' : T.Pair (M.surface g')} (hQ : T.move h P = Q) (hQ' : T.move h' P = Q') :
    M.read h hQ ≪≫ M.bendIso Q ≪≫ (M.read f (hc.move_bend hQ)).symm =
      M.read h' hQ' ≪≫ M.bendIso Q' ≪≫ (M.read f' (hc'.move_bend hQ')).symm := by
  obtain rfl := M.eq_of_diffeo (h.symm.trans h')
  have h1 : ∀ {F F' : BasedSurface} (f : Diffeo F F') {F'' : BasedSurface} (f' : Diffeo F F''),
      f.trans (f.symm.trans f') = f' := fun f _ f' =>
    Diffeo.ext fun x => congrArg f' (f.toDiffeomorph.symm_apply_apply x)
  have hH : T.move (h.symm.trans h') Q = Q' := by rw [T.move_trans, T.move_symm_eq hQ, hQ']
  have hF : T.move (f.symm.trans f') (T.bend (M.cut g) (M.dual g) (T.move (M.base g) Q)) =
      T.bend (M.cut g) (M.dual g) (T.move (M.base g) Q') := by
    rw [T.move_trans, T.move_symm_eq (hc.move_bend hQ), hc'.move_bend hQ']
  have h2 := M.bendIso_map (f := f.symm.trans f') (h := h.symm.trans h')
    (hc.induces.symm.trans hc'.induces) (by
      conv_lhs => rw [← hc.image_dual, image_image]
      exact (image_congr fun x _ => congrArg f' (f.toDiffeomorph.symm_apply_apply x)).trans
        hc'.image_dual) hH hF
  have h3 : M.read h hQ ≪≫ M.map (h.symm.trans h') hH = M.read h' hQ' := by
    refine (M.read_mapModels h _ hQ hH (by rw [h1, hQ'])).trans ?_
    simp only [h1]
  have h4 : M.read f (hc.move_bend hQ) ≪≫ M.map (f.symm.trans f') hF =
      M.read f' (hc'.move_bend hQ') := by
    refine (M.read_mapModels f _ (hc.move_bend hQ) hF (by rw [h1, hc'.move_bend hQ'])).trans ?_
    simp only [h1]
  rw [← h3, ← h4, Iso.trans_symm, Iso.trans_assoc, ← Iso.trans_assoc (M.map _ hH), ← h2]
  simp

variable {M} in
/-- The isomorphism of a bend in any reading. -/
theorem IsChart.bendIso_read {K : Cut F} {e : K.Dual} {g : ℕ} {f : Diffeo F (M.surface (g + 1))}
    {h : Diffeo K.base (M.surface g)} (hc : M.IsChart K e f h) {P : T.Pair K.base}
    {Q : T.Pair (M.surface g)} (hQ : T.move h P = Q) :
    M.bendIsoAll K e P ≪≫ M.read f (hc.move_bend hQ) = M.read h hQ ≪≫ M.bendIso Q := by
  rw [bendIsoAll, M.read_bendIso (M.exists_isChart K e).choose_spec.choose_spec.choose_spec hc rfl
    hQ]
  simp

/-- The isomorphisms of bends are natural. -/
theorem bendIsoAll_map {K : Cut F} {K' : Cut F'} {g : Diffeo F F'} {h : Diffeo K.base K'.base}
    (hK : K.Induces K' g h) {e : K.Dual} {e' : K'.Dual}
    (he : g '' e.curve.range = e'.curve.range) {P : T.Pair K.base} {P' : T.Pair K'.base}
    (hP : T.move h P = P') (hP' : T.move g (T.bend K e P) = T.bend K' e' P') :
    M.bendIsoAll K e P ≪≫ M.mapAll g hP' = M.mapAll h hP ≪≫ M.bendIsoAll K' e' P' := by
  obtain ⟨n, f', h', hc'⟩ := M.exists_isChart K' e'
  have hc : M.IsChart K e (g.trans f') (h.trans h') := ⟨hK.trans hc'.induces, by
    rw [← hc'.image_dual, ← he, image_image]
    rfl⟩
  have hQ : T.move (h.trans h') P = T.move h' P' := by rw [T.move_trans, hP]
  have h1 := hc.bendIso_read hQ
  have h2 := hc'.bendIso_read (P := P') rfl
  have h3 := M.mapAll_read g f' hP' (hc'.move_bend rfl) (hc.move_bend hQ)
  have h4 := M.mapAll_read h h' hP rfl hQ
  have h5 : (M.bendIsoAll K e P ≪≫ M.mapAll g hP') ≪≫ M.read f' (hc'.move_bend rfl) =
      (M.mapAll h hP ≪≫ M.bendIsoAll K' e' P') ≪≫ M.read f' (hc'.move_bend rfl) := by
    rw [Iso.trans_assoc, h3, h1, ← h4, Iso.trans_assoc, Iso.trans_assoc, h2]
  have h6 := congrArg (fun i => i ≪≫ (M.read f' (hc'.move_bend rfl)).symm) h5
  simpa using h6

/-- The product with the top class of the two second handlebodies. -/
def rightAll {P Q : T.Pair F} (h : T.Exchange P Q) : M.objAll P ⟶ M.objAll Q :=
  M.right (T.exchange_move (M.chart F) h)

/-- The product with the top class in a reading. -/
theorem rightAll_read {g : ℕ} (f : Diffeo F (M.surface g)) {P Q : T.Pair F}
    {P' Q' : T.Pair (M.surface g)} (h : T.Exchange P Q) (h' : T.Exchange P' Q')
    (hP : T.move f P = P') (hQ : T.move f Q = Q') :
    M.rightAll h ≫ (M.read f hQ).hom = (M.read f hP).hom ≫ M.right h' :=
  M.right_mapModels _ _ _ _ _

/-- The products with top classes are natural. -/
theorem rightAll_map (g : Diffeo F F') {P Q : T.Pair F} {P' Q' : T.Pair F'} (h : T.Exchange P Q)
    (h' : T.Exchange P' Q') (hP : T.move g P = P') (hQ : T.move g Q = Q') :
    M.rightAll h ≫ (M.mapAll g hQ).hom = (M.mapAll g hP).hom ≫ M.rightAll h' :=
  M.rightAll_read _ _ _ _ _

/-- The birth of a pair of circles. -/
def birthAll (K : Cut F) (e : K.Dual) (P : T.Pair K.base) : M.objAll P ⟶ M.objAll (T.sum K P) :=
  (M.bendIsoAll K e P).hom ≫ M.rightAll (T.exchange_bend_sum K e (T.exchange_refl P))

variable {M} in
/-- The birth of a pair of circles in any reading. -/
theorem IsChart.birth_read {K : Cut F} {e : K.Dual} {g : ℕ} {f : Diffeo F (M.surface (g + 1))}
    {h : Diffeo K.base (M.surface g)} (hc : M.IsChart K e f h) {P : T.Pair K.base}
    {Q : T.Pair (M.surface g)} (hQ : T.move h P = Q) :
    M.birthAll K e P ≫ (M.read f (hc.move_sum hQ)).hom =
      (M.read h hQ).hom ≫ (M.bendIso Q).hom ≫ M.right (T.exchange_bend_sum (M.cut g) (M.dual g)
        (T.exchange_refl (T.move (M.base g) Q))) := by
  rw [birthAll, Category.assoc, M.rightAll_read f _ (T.exchange_bend_sum (M.cut g) (M.dual g)
    (T.exchange_refl (T.move (M.base g) Q))) (hc.move_bend hQ) (hc.move_sum hQ), ← Category.assoc,
    ← Iso.trans_hom, hc.bendIso_read hQ, Iso.trans_hom, Category.assoc]

/-- Twists about the circle do not change its birth. -/
theorem birthAll_twist {K : Cut F} {e e' : K.Dual} {g : Diffeo F F} (hg : K.IsTwist g)
    (he : g '' e.curve.range = e'.curve.range) (P : T.Pair K.base) :
    M.birthAll K e P = M.birthAll K e' P := by
  obtain ⟨-, -, k, -, -, -, -, hK, hk⟩ := id hg
  have hP := T.move_of_isTrivial k hk P
  have h1 : T.move g (T.sum K P) = T.sum K P := by rw [T.move_sum hK, hP]
  have h2 : M.birthAll K e P ≫ (M.mapAll g h1).hom = M.birthAll K e' P := by
    have h3 : T.move g (T.bend K e P) = T.bend K e' P := by rw [T.move_bend hK he, hP]
    have h4 := M.bendIsoAll_map hK he hP h3
    rw [M.mapAll_of_isTrivial k hk, Iso.refl_trans] at h4
    rw [birthAll, birthAll, Category.assoc, M.rightAll_map g _
      (T.exchange_bend_sum K e' (T.exchange_refl P)) h3 h1, ← Category.assoc, ← h4]
    rfl
  obtain ⟨n, f, h, hc⟩ := M.exists_isChart K e
  have h5 : T.move (f.symm.trans (g.trans f)) (T.sum (M.cut n) (T.move (M.base n) (T.move h P))) =
      T.sum (M.cut n) (T.move (M.base n) (T.move h P)) := by
    rw [T.move_trans, T.move_symm_eq (hc.move_sum rfl), T.move_trans, h1, hc.move_sum rfl]
  have h6 : M.mapAll g h1 ≪≫ M.read f (hc.move_sum rfl) =
      M.read f (hc.move_sum rfl) ≪≫ M.mapModels (f.symm.trans (g.trans f)) h5 := by
    have h7 : f.trans (f.symm.trans (g.trans f)) = g.trans f :=
      Diffeo.ext fun x => congrArg (g.trans f) (f.toDiffeomorph.symm_apply_apply x)
    have h8 : T.move (g.trans f) (T.sum K P) =
        T.sum (M.cut n) (T.move (M.base n) (T.move h P)) := by
      rw [T.move_trans, h1, hc.move_sum rfl]
    rw [M.mapAll_read g f h1 (hc.move_sum rfl) h8,
      M.read_mapModels f _ (hc.move_sum rfl) h5 (by rw [h7, h8])]
    simp only [h7]
  rw [← h2, ← cancel_mono (M.read f (hc.move_sum (P := P) rfl)).hom, Category.assoc,
    ← Iso.trans_hom, h6, Iso.trans_hom, ← Category.assoc, hc.birth_read rfl, Category.assoc]
  exact congrArg ((M.read h rfl).hom ≫ ·)
    (M.birth_twist (hg.conj hc.induces) (T.move h P) h5).symm

/-- **The theory of bends of a model.** -/
def toBendTheory : BendTheory C where
  toPairTheory := T
  obj := M.objAll
  map := M.mapAll
  map_trans g g' P P' P'' h h' h'' := M.mapAll_read _ _ _ _ _
  map_of_isTrivial g hg P h := M.mapAll_of_isTrivial g hg h
  bendIso := M.bendIsoAll
  bendIso_map hK _ _ he _ _ hP hP' := M.bendIsoAll_map hK he hP hP'
  right := M.rightAll
  right_refl P := M.right_refl _
  right_map g P Q P' Q' h h' hP hQ := M.rightAll_read _ _ _ _ _
  bendIso_right K e P Q h := by
    obtain ⟨g, f, h', hc⟩ := M.exists_isChart K e
    refine (cancel_mono (M.read f (hc.move_bend (P := Q) rfl)).hom).1 ?_
    rw [Category.assoc, M.rightAll_read f _ (T.exchange_bend (M.cut g) (M.dual g)
      (T.exchange_move (M.base g) (T.exchange_move h' h))) (hc.move_bend rfl) (hc.move_bend rfl),
      ← Category.assoc, ← Iso.trans_hom, hc.bendIso_read rfl, Iso.trans_hom, Category.assoc,
      M.bendIso_right (T.exchange_move h' h), ← Category.assoc, ← M.rightAll_read h' h,
      Category.assoc, Category.assoc, ← Iso.trans_hom, ← Iso.trans_hom, hc.bendIso_read rfl]
  right_bend_sum K e P Q h := by
    obtain ⟨g, f, h', hc⟩ := M.exists_isChart K e
    refine (cancel_mono (M.read f (hc.move_sum (P := Q) rfl)).hom).1 ?_
    have h1 := T.exchange_move (M.base g) (T.exchange_move h' h)
    rw [M.rightAll_read f _ (T.exchange_bend_sum (M.cut g) (M.dual g) h1) (hc.move_bend rfl),
      M.right_bend_sum h1, Category.assoc, M.rightAll_read f _ (T.exchange_bend_sum (M.cut g)
      (M.dual g) (T.exchange_refl _)) (hc.move_bend rfl), ← Category.assoc, ← Category.assoc,
      M.rightAll_read f _ (T.exchange_bend (M.cut g) (M.dual g) h1) (hc.move_bend rfl)]
  right_bend_sum' K e P Q h := by
    obtain ⟨g, f, h', hc⟩ := M.exists_isChart K e
    refine (cancel_mono (M.read f (hc.move_sum (P := Q) rfl)).hom).1 ?_
    have h1 := T.exchange_move (M.base g) (T.exchange_move h' h)
    rw [M.rightAll_read f _ (T.exchange_bend_sum (M.cut g) (M.dual g) h1) (hc.move_bend rfl),
      M.right_bend_sum' h1, Category.assoc, M.rightAll_read f _ (T.exchange_sum (M.cut g) h1)
      (hc.move_sum rfl), ← Category.assoc, ← Category.assoc, M.rightAll_read f _
      (T.exchange_bend_sum (M.cut g) (M.dual g) (T.exchange_refl _)) (hc.move_bend rfl)]
  mono_birth K e P := by
    obtain ⟨g, f, h', hc⟩ := M.exists_isChart K e
    have h1 := M.mono_birth (T.move h' P)
    have h2 : Mono (M.birthAll K e P ≫ (M.read f (hc.move_sum rfl)).hom) := by
      rw [hc.birth_read rfl]
      infer_instance
    exact mono_of_mono (M.birthAll K e P) (M.read f (hc.move_sum rfl)).hom
  birth_twist hg he P := M.birthAll_twist hg he P

end ModelTheory

end FurtherProofs.FloerNaturality

end
