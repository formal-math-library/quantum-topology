/-
Endomorphisms of the identities of a unit object lift uniquely along the span of the monoidal
product.
-/
import Canon.TensorCat.TC.Presentation
import Canon.Lemmas.CobordismLow.DimensionOne.DualizableSub
import Canon.Lemmas.HigherCat.ClosedCellsSource
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation

/-!
# Lifting endomorphisms along the monoidal product at the unit

Let `A` be a symmetric monoidal complete 3-fold Segal space, `x` an object equivalent to the unit,
`f` a 1-morphism equivalent to the identity of `x` and `g` a 2-morphism isomorphic to the identity
of `f`. Every endomorphism of the image of `g` under the fold of the inclusion of the second
element comes from exactly one endomorphism over `⟨2⟩` whose second factor is the identity. At
the unit itself the lift is the inclusion of the first element; elsewhere it is carried along paths.

* `HigherFusion.UnitTransport.hasLifts_unit_cell`: the statement.
-/

universe u

open CategoryTheory MonoidalClosed MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.UnitTransport

section Categories

universe v₁ v₂

variable {C D E F : Type u} [Category.{v₁} C] [Category.{v₁} D] [Category.{v₁} E] [Category.{v₁} F]

/-- Every endomorphism of `Q (S g)` has exactly one lift to `S g` that `R` sends to the
identity. -/
def HasLifts (S : C ⥤ D) (R : D ⥤ E) (Q : D ⥤ F) (g : C) : Prop :=
  ∀ θ : End (Q.obj (S.obj g)), ∃! t : End (S.obj g), R.map t = 𝟙 _ ∧ Q.map t = θ

variable {S : C ⥤ D} {R : D ⥤ E} {Q : D ⥤ F}

/-- Having lifts passes along isomorphisms. -/
theorem HasLifts.of_iso {g g' : C} (h : HasLifts S R Q g) (i : g ≅ g') : HasLifts S R Q g' := by
  intro θ
  let θ₀ : Q.obj (S.obj g') ⟶ Q.obj (S.obj g') := θ
  obtain ⟨t, ⟨hr, hq⟩, hu⟩ := h (Q.map (S.map i.hom) ≫ θ₀ ≫ Q.map (S.map i.inv))
  refine ⟨S.map i.inv ≫ t ≫ S.map i.hom, ⟨?_, ?_⟩, fun t' ⟨hr', hq'⟩ => ?_⟩
  · show R.map (S.map i.inv ≫ (t : S.obj g ⟶ S.obj g) ≫ S.map i.hom) = 𝟙 _
    rw [Functor.map_comp, Functor.map_comp, hr, Category.id_comp, ← Functor.map_comp,
      ← S.map_comp]
    simp
  · show Q.map (S.map i.inv ≫ (t : S.obj g ⟶ S.obj g) ≫ S.map i.hom) = θ₀
    rw [Functor.map_comp, Functor.map_comp, hq]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]
  · rw [← hu (S.map i.hom ≫ (t' : S.obj g' ⟶ S.obj g') ≫ S.map i.inv)
      ⟨by rw [R.map_comp, R.map_comp, hr']; simp [← Functor.map_comp],
        by rw [Q.map_comp, Q.map_comp, hq']⟩]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]

variable {C' D' E' F' : Type u} [Category.{v₁} C'] [Category.{v₁} D'] [Category.{v₁} E']
  [Category.{v₁} F'] {S' : C' ⥤ D'} {R' : D' ⥤ E'} {Q' : D' ⥤ F'} {A : C' ⥤ C} {B : D' ⥤ D}
  {K : E' ⥤ E} {L : F' ⥤ F}

/-- Having lifts passes to the image under a map of spans that is full in the middle, faithful at
both ends and full at the end of `Q`. -/
theorem HasLifts.map (hS : S' ⋙ B = A ⋙ S) (hR : R' ⋙ K = B ⋙ R) (hQ : Q' ⋙ L = B ⋙ Q) [B.Full]
    [K.Faithful] [L.Full] [L.Faithful]
    {g : C'} (h : HasLifts S' R' Q' g) : HasLifts S R Q (A.obj g) := by
  intro θ
  have eS : B.obj (S'.obj g) = S.obj (A.obj g) := Functor.congr_obj hS g
  have eQ : L.obj (Q'.obj (S'.obj g)) = Q.obj (B.obj (S'.obj g)) :=
    Functor.congr_obj hQ (S'.obj g)
  obtain ⟨θ', hθ'⟩ := L.map_surjective
    (eqToHom (eQ.trans (congrArg Q.obj eS)) ≫ θ ≫ eqToHom (eQ.trans (congrArg Q.obj eS)).symm)
  obtain ⟨t, ⟨hr, hq⟩, hu⟩ := h θ'
  refine ⟨eqToHom eS.symm ≫ B.map t ≫ eqToHom eS, ⟨?_, ?_⟩, fun t' ⟨hr', hq'⟩ => ?_⟩
  · have e := Functor.congr_hom hR.symm t
    dsimp only [Functor.comp_map] at e
    simp [e, hr, eqToHom_map]
  · have e := Functor.congr_hom hQ.symm t
    dsimp only [Functor.comp_map] at e
    simp [e, hq, hθ', eqToHom_map]
  · obtain ⟨s, hs⟩ := B.map_surjective (eqToHom eS ≫ t' ≫ eqToHom eS.symm)
    rw [← hu s ⟨K.map_injective ?_, L.map_injective ?_⟩, hs]
    · simp
    · have e := Functor.congr_hom hR s
      dsimp only [Functor.comp_map] at e
      rw [e, hs]
      simp [hr', eqToHom_map]
    · have e := Functor.congr_hom hQ s
      dsimp only [Functor.comp_map] at e
      rw [e, hs]
      simp [hq', hθ', eqToHom_map]

/-- Having lifts passes back along a map of spans that is full and faithful in the middle and
faithful at both ends. -/
theorem HasLifts.comap (hS : S' ⋙ B = A ⋙ S) (hR : R' ⋙ K = B ⋙ R) (hQ : Q' ⋙ L = B ⋙ Q)
    [B.Full] [B.Faithful] [K.Faithful] [L.Faithful] {g : C'} (h : HasLifts S R Q (A.obj g)) :
    HasLifts S' R' Q' g := by
  intro θ
  have eS : B.obj (S'.obj g) = S.obj (A.obj g) := Functor.congr_obj hS g
  have eQ : L.obj (Q'.obj (S'.obj g)) = Q.obj (B.obj (S'.obj g)) :=
    Functor.congr_obj hQ (S'.obj g)
  obtain ⟨t, ⟨hr, hq⟩, hu⟩ := h
    (eqToHom (eQ.trans (congrArg Q.obj eS)).symm ≫ L.map θ ≫ eqToHom (eQ.trans (congrArg Q.obj eS)))
  obtain ⟨t', ht'⟩ := B.map_surjective (eqToHom eS ≫ t ≫ eqToHom eS.symm)
  refine ⟨t', ⟨K.map_injective ?_, L.map_injective ?_⟩, fun t'' ⟨hr', hq'⟩ => ?_⟩
  · have e := Functor.congr_hom hR t'
    dsimp only [Functor.comp_map] at e
    rw [e, ht']
    simp [hr, eqToHom_map]
  · have e := Functor.congr_hom hQ t'
    dsimp only [Functor.comp_map] at e
    rw [e, ht']
    simp [hq, eqToHom_map]
  · have er := Functor.congr_hom hR.symm t''
    have eq' := Functor.congr_hom hQ.symm t''
    dsimp only [Functor.comp_map] at er eq'
    have h' := hu (eqToHom eS.symm ≫ B.map t'' ≫ eqToHom eS)
      ⟨by simp [er, hr', eqToHom_map], by simp [eq', hq', eqToHom_map]⟩
    exact B.map_injective (by rw [ht', ← h']; simp)

end Categories

section Spaces

variable {n : ℕ}

/-- A map of loopings induced by a commuting square of maps. -/
theorem iteratedLoopingMap_square (k : ℕ) {X Y Y' Z : NUpleSimplicialSpace.{u} (n + k)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') {x : X.Obj}
    {y : Y.Obj} {y' : Y'.Obj} {z : Z.Obj} (hf : objMap f x = y) (hg : objMap g y = z)
    (hf' : objMap f' x = y') (hg' : objMap g' y' = z) :
    iteratedLoopingMap k f hf ≫ iteratedLoopingMap k g hg =
      iteratedLoopingMap k f' hf' ≫ iteratedLoopingMap k g' hg' := by
  subst hf hg hf'
  have e : objMap (f ≫ g) x = objMap g (objMap f x) := rfl
  exact (iteratedLoopingMap_comp k f g rfl rfl e).symm.trans
    ((iteratedLoopingMap_congr k h e (by rw [← h]; exact e)).trans
      (iteratedLoopingMap_comp k f' g' rfl hg' _))

/-- A commuting square of maps gives a commuting square of functors of homotopy categories. -/
theorem hoCatMap_square {X Y Y' Z : NUpleSimplicialSpace.{u} 1} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') :
    hoCat.map f ⋙ hoCat.map g = hoCat.map f' ⋙ hoCat.map g' :=
  (hoCat.map_comp f g).symm.trans ((congrArg hoCat.map h).trans (hoCat.map_comp f' g'))

variable {k : ℕ} {X Y Z W : NUpleSimplicialSpace.{u} (1 + k)}

/-- Lifts at the iterated identity of an object, along three maps. -/
def LoopLifts (k : ℕ) {X Y Z W : NUpleSimplicialSpace.{u} (1 + k)} (s : X ⟶ Y) (r : Y ⟶ Z)
    (q : Y ⟶ W) (a : X.Obj) : Prop :=
  HasLifts (hoCat.map (iteratedLoopingMap k s (x := a) rfl))
    (hoCat.map (iteratedLoopingMap k r (x := objMap s a) rfl))
    (hoCat.map (iteratedLoopingMap k q (x := objMap s a) rfl))
    (hoCat.mk (iteratedLooping.base k X a))

/-- The chosen names of the images do not matter. -/
theorem loopLifts_iff (s : X ⟶ Y) (r : Y ⟶ Z) (q : Y ⟶ W) {a : X.Obj} {b : Y.Obj} {c : Z.Obj}
    {d : W.Obj} (hs : objMap s a = b) (hr : objMap r b = c) (hq : objMap q b = d) :
    LoopLifts k s r q a ↔ HasLifts (hoCat.map (iteratedLoopingMap k s hs))
      (hoCat.map (iteratedLoopingMap k r hr)) (hoCat.map (iteratedLoopingMap k q hq))
      (hoCat.mk (iteratedLooping.base k X a)) := by
  subst hs hr hq
  rfl

/-- The loopings of a levelwise weak equivalence are full and faithful on homotopy categories. -/
theorem full_and_faithful_loopMap {P : NUpleSimplicialSpace.{u} (1 + k)} (ε : P ⟶ X) {a : P.Obj}
    {b : X.Obj} (h : objMap ε a = b) (kP : ∀ M, SSet.KanComplex (P.obj M))
    (kX : ∀ M, SSet.KanComplex (X.obj M))
    (sP : ∀ a, IsSegalSpace (iteratedLooping k P a).zeroSlice)
    (sX : ∀ b, IsSegalSpace (iteratedLooping k X b).zeroSlice)
    (hw : ∀ M, IsWeakEquivalence (ε.app M)) :
    (hoCat.map (iteratedLoopingMap k ε h)).Full ∧
      (hoCat.map (iteratedLoopingMap k ε h)).Faithful :=
  CobordismLow.DualLink.full_and_faithful_hoCatMap _ (sP a) (sX b) fun p q =>
    homSpaceMapOfEq_rfl (iteratedLoopingMap k ε h) p q ▸
      isWeakEquivalence_homSpaceMapOfEq_app (iteratedLoopingMap k ε h) (x := p) (x' := q) rfl rfl
        (fun M => kanComplex_iteratedLooping_obj k kP a M)
        (fun M => kanComplex_iteratedLooping_obj k kX b M)
        (isWeakEquivalence_iteratedLoopingMap_app k ε h kP kX hw) _

/-- Lifts at an object pass to every object in its path component. -/
theorem LoopLifts.of_π₀_mk_eq {s : X ⟶ Y} {r : Y ⟶ Z} {q : Y ⟶ W} {a b : X.Obj}
    (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) (hW : IsNFoldSegal W)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (kZ : ∀ M, SSet.KanComplex (Z.obj M)) (kW : ∀ M, SSet.KanComplex (W.obj M))
    (hab : SSet.π₀.mk a = SSet.π₀.mk b) (h : LoopLifts k s r q a) : LoopLifts k s r q b := by
  let P : NUpleSimplicialSpace.{u} (1 + k) → NUpleSimplicialSpace.{u} (1 + k) := fun T =>
    T ⋙ ihom Δ[1]
  let ε : ∀ (T : NUpleSimplicialSpace.{u} (1 + k)) (i : Fin 2), P T ⟶ T := fun T i =>
    { app := fun M => pathSpace.ev (T.obj M) i
      naturality := fun _ _ φ => pathSpace.map_ev (T.map φ) i }
  have nat : ∀ {T T' : NUpleSimplicialSpace.{u} (1 + k)} (f : T ⟶ T') (i : Fin 2),
      Functor.whiskerRight f (ihom Δ[1]) ≫ ε T' i = ε T i ≫ f := fun f i => by
    ext M : 2
    exact pathSpace.map_ev (f.app M) i
  have kP : ∀ T : NUpleSimplicialSpace.{u} (1 + k), (∀ M, SSet.KanComplex (T.obj M)) →
      ∀ M, SSet.KanComplex ((P T).obj M) := fun T kT M => by
    have := kT M
    exact kanComplex_pathSpace _
  have wε : ∀ (T : NUpleSimplicialSpace.{u} (1 + k)) (i : Fin 2) M,
      IsWeakEquivalence ((ε T i).app M) := fun T i M => isWeakEquivalence_pathSpace_ev _ i
  have sT : ∀ {T : NUpleSimplicialSpace.{u} (1 + k)}, IsNFoldSegal T → ∀ c,
      IsSegalSpace (iteratedLooping k T c).zeroSlice := fun hT c =>
    CellSeparation.isSegalSpace_zeroSlice (hT.iteratedLooping k c)
  have sP : ∀ {T : NUpleSimplicialSpace.{u} (1 + k)}, IsNFoldSegal T →
      (∀ M, SSet.KanComplex (T.obj M)) → ∀ c,
      IsSegalSpace (iteratedLooping k (P T) c).zeroSlice := fun {T} hT kT c =>
    CellSeparation.isSegalSpace_zeroSlice
      ((CellSeparation.isNFoldSegal_of_levelwise (ε T 0) (kP T kT) (wε T 0) hT).iteratedLooping k c)
  have ff : ∀ {T : NUpleSimplicialSpace.{u} (1 + k)}, IsNFoldSegal T →
      ∀ (kT : ∀ M, SSet.KanComplex (T.obj M)) (i : Fin 2) (c : (P T).Obj) (d : T.Obj)
        (e : objMap (ε T i) c = d),
      (hoCat.map (iteratedLoopingMap k (ε T i) e)).Full ∧
        (hoCat.map (iteratedLoopingMap k (ε T i) e)).Faithful := fun {T} hT kT i c d e =>
    full_and_faithful_loopMap (ε T i) e (kP T kT) kT (sP hT kT) (sT hT) (wε T i)
  have := kX (op (zeroIndex (1 + k)))
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge a b).2 (nonempty_edge_of_π₀_mk_eq _ hab)
  have hc : ∀ z : X.Obj,
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) =
        z := fun z => by
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    change (X.obj (op (zeroIndex (1 + k)))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [hid]
    simp
  let p : (P X).Obj := c.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have e₀ : objMap (ε X 0) p = a := (congrArg (fun φ : Δ[0] ⟶ X.obj (op (zeroIndex (1 + k))) =>
    φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₀).trans (hc a)
  have e₁ : objMap (ε X 1) p = b := (congrArg (fun φ : Δ[0] ⟶ X.obj (op (zeroIndex (1 + k))) =>
    φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h₁).trans (hc b)
  let s' := Functor.whiskerRight s (ihom Δ[1])
  let r' := Functor.whiskerRight r (ihom Δ[1])
  let q' := Functor.whiskerRight q (ihom Δ[1])
  have es : ∀ (i : Fin 2) (a : X.Obj), objMap (ε X i) p = a →
      objMap (ε Y i) (objMap s' p) = objMap s a := fun i a e =>
    (congrArg (fun t => objMap t p) (nat s i)).trans (congrArg (objMap s) e)
  have er : ∀ {V : NUpleSimplicialSpace.{u} (1 + k)} (m : Y ⟶ V) (i : Fin 2) (a : X.Obj),
      objMap (ε X i) p = a →
        objMap (ε V i) (objMap (Functor.whiskerRight m (ihom Δ[1])) (objMap s' p)) =
          objMap m (objMap s a) := fun m i a e =>
    (congrArg (fun t => objMap t (objMap s' p)) (nat m i)).trans (congrArg (objMap m) (es i a e))
  have sq : ∀ (i : Fin 2) (a : X.Obj) (e : objMap (ε X i) p = a),
      hoCat.map (iteratedLoopingMap k s' (x := p) rfl) ⋙
          hoCat.map (iteratedLoopingMap k (ε Y i) (es i a e)) =
        hoCat.map (iteratedLoopingMap k (ε X i) e) ⋙ hoCat.map (iteratedLoopingMap k s rfl) :=
    fun i a e => hoCatMap_square (iteratedLoopingMap_square k (nat s i) _ _ _ _)
  have sqm : ∀ {V : NUpleSimplicialSpace.{u} (1 + k)} (m : Y ⟶ V) (i : Fin 2) (a : X.Obj)
      (e : objMap (ε X i) p = a),
      hoCat.map (iteratedLoopingMap k (Functor.whiskerRight m (ihom Δ[1]))
            (x := objMap s' p) rfl) ⋙
          hoCat.map (iteratedLoopingMap k (ε V i) (er m i a e)) =
        hoCat.map (iteratedLoopingMap k (ε Y i) (es i a e)) ⋙
          hoCat.map (iteratedLoopingMap k m rfl) :=
    fun m i a e => hoCatMap_square (iteratedLoopingMap_square k (nat m i) _ _ _ _)
  have hp : LoopLifts k s' r' q' p := by
    obtain ⟨_, _⟩ := ff hY kY 0 _ _ (es 0 a e₀)
    have := (ff hZ kZ 0 _ _ (er r 0 a e₀)).2
    have := (ff hW kW 0 _ _ (er q 0 a e₀)).2
    refine HasLifts.comap (sq 0 a e₀) (sqm r 0 a e₀) (sqm q 0 a e₀) ?_
    rw [hoCat.map_obj_mk, objMap_iteratedLoopingMap_base]
    exact h
  have := (ff hY kY 1 _ _ (es 1 b e₁)).1
  have := (ff hZ kZ 1 _ _ (er r 1 b e₁)).2
  obtain ⟨_, _⟩ := ff hW kW 1 _ _ (er q 1 b e₁)
  have hb := HasLifts.map (sq 1 b e₁) (sqm r 1 b e₁) (sqm q 1 b e₁) hp
  rw [hoCat.map_obj_mk, objMap_iteratedLoopingMap_base] at hb
  exact hb

/-- The iterated loopings of a weakly contractible diagram with Kan levels are weakly
contractible. -/
theorem isWeakEquivalence_toUnit_loops :
    ∀ (k : ℕ) {X : NUpleSimplicialSpace.{u} (1 + k)}, (∀ M, SSet.KanComplex (X.obj M)) →
      (∀ M, IsWeakEquivalence (toUnit (X.obj M))) → ∀ (x : X.Obj) K,
        IsWeakEquivalence (toUnit ((iteratedLooping k X x).obj K))
  | 0, _, _, hc, _, K => hc K
  | k + 1, X, kX, hc, x, K =>
      isWeakEquivalence_toUnit_loops k (fun M => kanComplex_homSpace_obj kX x x M)
        (fun M => isWeakEquivalence_toUnit_homSpace_obj kX x x M.unop (hc _) (hc _))
        (X.idHom x) K

/-- A map `ι` back along `q` whose composite with `r` passes through a weakly contractible diagram
gives lifts, which are unique when a map `p` that `ι` is a section of and `r` separate
morphisms. -/
theorem loopLifts_of_section {U : NUpleSimplicialSpace.{u} (1 + k)} {s : X ⟶ Y} {r : Y ⟶ Z}
    {q : Y ⟶ W} {a : X.Obj} (ι : W ⟶ Y) (hι : objMap ι (objMap q (objMap s a)) = objMap s a)
    (hq : ι ≫ q = 𝟙 W) (z : W ⟶ U) (v : U ⟶ Z) (hr : ι ≫ r = z ≫ v) (hU : IsNFoldSegal U)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (p : Y ⟶ W) (hp : ι ≫ p = 𝟙 W)
    (hsep : ∀ {b : W.Obj} (h : objMap p (objMap s a) = b)
      {c d : hoCat (iteratedLooping k Y (objMap s a))} (t t' : c ⟶ d),
      (hoCat.map (iteratedLoopingMap k r (x := objMap s a) rfl)).map t =
          (hoCat.map (iteratedLoopingMap k r (x := objMap s a) rfl)).map t' →
        (hoCat.map (iteratedLoopingMap k p h)).map t =
          (hoCat.map (iteratedLoopingMap k p h)).map t' → t = t') :
    LoopLifts k s r q a := by
  have hb : ∀ {T V : NUpleSimplicialSpace.{u} (1 + k)} (m : T ⟶ V) {c : T.Obj} {d : V.Obj}
      (h : objMap m c = d),
      (hoCat.map (iteratedLoopingMap k m h)).obj (hoCat.mk (iteratedLooping.base k T c)) =
        hoCat.mk (iteratedLooping.base k V d) := fun m _ _ h => by
    rw [hoCat.map_obj_mk, objMap_iteratedLoopingMap_base]
  let F := hoCat.map (iteratedLoopingMap k ι hι)
  have eF : F.obj ((hoCat.map (iteratedLoopingMap k q (x := objMap s a) rfl)).obj
      ((hoCat.map (iteratedLoopingMap k s (x := a) rfl)).obj
        (hoCat.mk (iteratedLooping.base k X a)))) =
      (hoCat.map (iteratedLoopingMap k s (x := a) rfl)).obj
        (hoCat.mk (iteratedLooping.base k X a)) := by
    rw [hb s rfl, hb q rfl]
    exact hb ι hι
  have hsection : ∀ (m : Y ⟶ W), ι ≫ m = 𝟙 W → ∀ h : objMap m (objMap s a) = objMap q (objMap s a),
      F ⋙ hoCat.map (iteratedLoopingMap k m h) = 𝟭 _ := fun m hm h => by
    have h₃ : objMap (ι ≫ m) (objMap q (objMap s a)) = objMap q (objMap s a) :=
      (congrArg (objMap m) hι).trans h
    exact (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      ((iteratedLoopingMap_comp k ι m hι h h₃).symm.trans
        ((iteratedLoopingMap_congr k hm h₃ rfl).trans (iteratedLoopingMap_id k W _ rfl)))).trans
          (hoCat.map_id _))
  have hR : ∀ θ, (hoCat.map (iteratedLoopingMap k r (x := objMap s a) rfl)).map
      (eqToHom eF.symm ≫ F.map θ ≫ eqToHom eF) = 𝟙 _ := fun θ => by
    have hv : objMap v (objMap z (objMap q (objMap s a))) = objMap r (objMap s a) :=
      ((congrArg (fun t => objMap t (objMap q (objMap s a))) hr).symm).trans
        (congrArg (objMap r) hι)
    have hfun := hoCatMap_square (iteratedLoopingMap_square k hr hι rfl rfl hv)
    have hs := CellSeparation.subsingleton_hom_of_contractible
      (hU.iteratedLooping k (objMap z (objMap q (objMap s a))))
      (fun M => isWeakEquivalence_toUnit_loops k kU cU _ M)
    have e := Functor.congr_hom hfun θ
    simp only [Functor.comp_map] at e
    rw [@Subsingleton.elim _ (hs _ _)
      ((hoCat.map (iteratedLoopingMap k z rfl)).map θ) (𝟙 _)] at e
    simp [F, e, eqToHom_map]
  have hQ : ∀ θ, (hoCat.map (iteratedLoopingMap k q (x := objMap s a) rfl)).map
      (eqToHom eF.symm ≫ F.map θ ≫ eqToHom eF) = θ := fun θ => by
    have e := Functor.congr_hom (hsection q hq rfl) θ
    simp only [Functor.comp_map, Functor.id_map] at e
    simp [F, e, eqToHom_map]
  intro θ
  refine ⟨_, ⟨hR θ, hQ θ⟩, fun t ⟨hr', hq'⟩ => ?_⟩
  have hpa : objMap p (objMap s a) = objMap q (objMap s a) :=
    (congrArg (objMap p) hι).symm.trans (congrArg (fun m => objMap m (objMap q (objMap s a))) hp)
  let G := hoCat.map (iteratedLoopingMap k p hpa)
  have eG : G.obj ((hoCat.map (iteratedLoopingMap k s (x := a) rfl)).obj
      (hoCat.mk (iteratedLooping.base k X a))) =
      (hoCat.map (iteratedLoopingMap k q (x := objMap s a) rfl)).obj
        ((hoCat.map (iteratedLoopingMap k s (x := a) rfl)).obj
          (hoCat.mk (iteratedLooping.base k X a))) := by
    rw [hb s rfl, hb q rfl]
    exact hb p hpa
  have e : t = eqToHom eF.symm ≫ F.map (eqToHom eG.symm ≫ G.map t ≫ eqToHom eG) ≫ eqToHom eF :=
    hsep hpa _ _ (hr'.trans (hR _).symm) (by
      have e' := Functor.congr_hom (hsection p hp hpa) (eqToHom eG.symm ≫ G.map t ≫ eqToHom eG)
      simp only [Functor.comp_map, Functor.id_map] at e'
      show G.map t = G.map (_ ≫ F.map _ ≫ eqToHom eF)
      rw [G.map_comp, G.map_comp]
      erw [e']
      simp [eqToHom_map])
  have e₂ : eqToHom eG.symm ≫ G.map t ≫ eqToHom eG = θ :=
    (hQ _).symm.trans ((congrArg _ e.symm).trans hq')
  rw [e, e₂]

end Spaces

/-- The morphism `⟨1⟩ ⟶ ⟨2⟩` of `Γ` onto the first element. -/
theorem exists_first :
    ∃ ι₁ : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ),
      ι₁ ≫ SegalGamma.segalMorphism 2 1 =
          SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ) ∧
        ι₁ ≫ TensorCat.foldMorphism = 𝟙 _ ∧ ι₁ ≫ SegalGamma.segalMorphism 2 0 = 𝟙 _ :=
  ⟨SegalGamma.ofFun ![1], SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
    SegalGamma.hom_ext (by decide)⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}

/-- At the image of an object of the unit part, the inclusion of the first element gives lifts. -/
theorem loopLifts_unit (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj) :
    LoopLifts (X := A.obj (1 : ℕ)) (Y := A.obj (2 : ℕ)) 2
      (A.map (SegalGamma.ofFun (m := 1) (m' := 2) ![2]))
      (A.map (SegalGamma.segalMorphism 2 1)) (A.map TensorCat.foldMorphism)
      (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e) := by
  obtain ⟨ι₁, hr, hq, hp⟩ := exists_first
  have hΓ : ∀ {m : SegalGamma} (g g' : @Quiver.Hom SegalGamma _ (1 : ℕ) m),
      objMap (A.map g) (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e) =
        objMap (A.map g') (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e) := fun g g' =>
    congrArg (fun t => objMap t e) ((A.map_comp _ g).symm.trans
      ((congrArg A.map (SegalGamma.hom_zero_ext _ _)).trans (A.map_comp _ g')))
  let i₂ := SegalGamma.ofFun (m := 1) (m' := 2) ![2]
  have h₁ := (congrArg (fun t => objMap t (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e))
    ((A.map_comp (i₂ ≫ TensorCat.foldMorphism) ι₁).trans
      (congrArg (· ≫ A.map ι₁) (A.map_comp _ _)))).symm
  refine loopLifts_of_section (A.map ι₁) (h₁.trans (hΓ _ _))
    ((A.map_comp _ _).symm.trans ((congrArg A.map hq).trans (A.map_id _))) _ _
    ((A.map_comp _ _).symm.trans ((congrArg A.map hr).trans (A.map_comp _ _)))
    (hA.1 (0 : ℕ)) (fun M => (hA.1 (0 : ℕ)).1.kanComplex_obj 0 M.unop)
    hA.isWeakEquivalence_toUnit_obj_zero (A.map (SegalGamma.segalMorphism 2 0))
    ((A.map_comp _ _).symm.trans ((congrArg A.map hp).trans (A.map_id _))) ?_
  intro b h c d t t' h₁ h₀
  refine CellSeparation.eq_of_forall_map_eq
    (fun β : Fin 2 => iteratedLoopingMap 2 (A.map (SegalGamma.segalMorphism 2 β)) (x := _) rfl)
    ((hA.1 (2 : ℕ)).iteratedLooping 2 _) (fun _ => (hA.1 (1 : ℕ)).iteratedLooping 2 _)
    (isWeakEquivalence_pi_lift_iteratedLoopingMap_app 2
      (fun β : Fin 2 => A.map (SegalGamma.segalMorphism 2 β)) (fun _ => rfl)
      (fun M => (hA.1 (2 : ℕ)).1.kanComplex_obj 0 M.unop)
      (fun _ M => (hA.1 (1 : ℕ)).1.kanComplex_obj 0 M.unop) (hA.2 2)) ?_
  rw [Fin.forall_fin_two]
  subst h
  exact ⟨h₀, h₁⟩

/-- Lifts at the identity of an object, read off the two-fold loopings, are lifts of the identity
in the spaces of arrows. -/
theorem loopLifts_homSpace {X Y Z W : NUpleSimplicialSpace.{u} 3} (s : X ⟶ Y) (r : Y ⟶ Z)
    (q : Y ⟶ W) (x : X.Obj) :
    LoopLifts (X := X) 2 s r q x ↔ LoopLifts (X := X.homSpace x x) 1 (homSpaceMap s x x)
      (homSpaceMap r (objMap s x) (objMap s x))
      (homSpaceMap q (objMap s x) (objMap s x)) (X.idHom x) := by
  refine Iff.trans ?_ (loopLifts_iff (k := 1) (X := X.homSpace x x)
    (b := (Y.idHom (objMap s x))) (c := Z.idHom (objMap r (objMap s x)))
    (d := W.idHom (objMap q (objMap s x))) (homSpaceMap s x x)
    (homSpaceMap r (objMap s x) (objMap s x)) (homSpaceMap q (objMap s x) (objMap s x))
    (by rw [← homSpaceMapOfEq_rfl]; exact objMap_homSpaceMapOfEq_idHom s rfl)
    (by rw [← homSpaceMapOfEq_rfl]; exact objMap_homSpaceMapOfEq_idHom r rfl)
    (by rw [← homSpaceMapOfEq_rfl]; exact objMap_homSpaceMapOfEq_idHom q rfl)).symm
  simp only [LoopLifts, ← homSpaceMapOfEq_rfl]
  exact Iff.rfl

/-- At an object in the component of the unit, a 1-morphism in the component of its identity and
a 2-morphism isomorphic to the identity of that, every endomorphism lifts uniquely. -/
theorem hasLifts_unit_cell (hA : IsSymmetricMonoidal A) {e : (A.obj (0 : ℕ)).Obj}
    {x : (A.obj (1 : ℕ)).Obj}
    (hx : SSet.π₀.mk (objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e) = SSet.π₀.mk x)
    {f : ((A.obj (1 : ℕ)).homSpace x x).Obj}
    (hf : SSet.π₀.mk ((A.obj (1 : ℕ)).idHom x) = SSet.π₀.mk f)
    {g : (((A.obj (1 : ℕ)).homSpace x x).homSpace f f).Obj}
    (i : hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom f) ≅ hoCat.mk g) :
    let S := A.map (SegalGamma.ofFun (m := 1) (m' := 2) ![2])
    let S' := homSpaceMap S x x
    HasLifts (hoCat.map (homSpaceMap S' f f))
      (hoCat.map (homSpaceMap (homSpaceMap (A.map (SegalGamma.segalMorphism 2 1)) (objMap S x)
        (objMap S x)) (objMap S' f) (objMap S' f)))
      (hoCat.map (homSpaceMap (homSpaceMap (A.map TensorCat.foldMorphism) (objMap S x)
        (objMap S x)) (objMap S' f) (objMap S' f))) (hoCat.mk g) := by
  intro S S'
  have k3 : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) := fun m M =>
    (hA.1 m).1.kanComplex_obj 0 (Opposite.unop M)
  have k2 := fun (m : SegalGamma) (a b : (A.obj m).Obj) M => kanComplex_homSpace_obj (k3 m) a b M
  have hx₁ := (loopLifts_unit hA e).of_π₀_mk_eq (hA.1 _) (hA.1 _) (hA.1 _) (k3 _) (k3 _) (k3 _)
    (k3 _) hx
  have hf₁ := ((loopLifts_homSpace _ _ _ x).1 hx₁).of_π₀_mk_eq ((hA.1 _).homSpace _ _)
    ((hA.1 _).homSpace _ _) ((hA.1 _).homSpace _ _) (k2 _ _ _) (k2 _ _ _) (k2 _ _ _) (k2 _ _ _) hf
  refine HasLifts.of_iso ?_ i
  simp only [← homSpaceMapOfEq_rfl]
  exact hf₁

end HigherFusion.UnitTransport
