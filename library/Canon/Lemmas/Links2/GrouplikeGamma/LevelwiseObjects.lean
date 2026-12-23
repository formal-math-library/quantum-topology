import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopTransport

/-!
# Levelwise equivalences reflect equivalence of objects

A levelwise weak homotopy equivalence between n-uple simplicial spaces whose levels are Kan
complexes reflects equivalence of objects. No Segal condition is used: two objects of the target
in the path components of two images are compared with the images through the space of paths,
which maps to the target by a levelwise weak homotopy equivalence at either end.

## Main results

* `Published2.NUpleSegal.isEquivalentObj_iff_of_levelwise`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace Published2.NUpleSegal

open HigherCat HigherCat.NUpleSimplicialSpace

/-- A levelwise weak homotopy equivalence of (n+1)-uple simplicial spaces with Kan levels induces
levelwise weak homotopy equivalences of the spaces of composition witnesses. -/
theorem isWeakEquivalence_compSpaceMap_app {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (f : X ⟶ Y) (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (h : ∀ M, IsWeakEquivalence (f.app M)) (x y z : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((compSpaceMap f x y z).app K) := by
  have kan {Z : NUpleSimplicialSpace.{u} (n + 1)} (kZ : ∀ M, SSet.KanComplex (Z.obj M)) :
      SSet.KanComplex ((Z.curry _⦋2⦌).obj K) ∧ SSet.KanComplex ((Z.curry _⦋0⦌).obj K) ∧
        SSet.KanComplex ((Z.curry _⦋0⦌ ⊗ Z.curry _⦋0⦌).obj K) ∧
          SSet.KanComplex ((Z.curry _⦋0⦌ ⊗ (Z.curry _⦋0⦌ ⊗ Z.curry _⦋0⦌)).obj K) := by
    have h₀ : SSet.KanComplex ((Z.curry _⦋0⦌).obj K) := kZ _
    have h₁ : SSet.KanComplex ((Z.curry _⦋0⦌ ⊗ Z.curry _⦋0⦌).obj K) :=
      kanComplex_tensor ((Z.curry _⦋0⦌).obj K) ((Z.curry _⦋0⦌).obj K)
    exact ⟨kZ _, h₀, h₁,
      kanComplex_tensor ((Z.curry _⦋0⦌).obj K) ((Z.curry _⦋0⦌ ⊗ Z.curry _⦋0⦌).obj K)⟩
  obtain ⟨_, _, _, _⟩ := kan kX
  obtain ⟨_, _, _, _⟩ := kan kY
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  have h₂ : IsWeakEquivalence (((curryMap f).app (op ⦋2⦌)).app K) :=
    h (op ((consFunctor n).obj (⦋2⦌, K.unop)))
  have h₀ : IsWeakEquivalence (((curryMap f).app (op ⦋0⦌)).app K) :=
    h (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  have h₀₀ : IsWeakEquivalence
      (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app K) :=
    isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀
  have h₀₀₀ : IsWeakEquivalence (((curryMap f).app (op ⦋0⦌) ⊗ₘ
      ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌))).app K) :=
    isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀₀
  have h₁ : IsWeakEquivalence (NatTrans.app
      (𝟙 ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) K) :=
    isWeakEquivalence_id _
  dsimp only [compSpaceMap, hoPullbackFunctor.map]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h₂ h₁ h₀₀₀ _ _

/-- Objects in one path component of the space of objects, a Kan complex, are equivalent. -/
theorem isEquivalentObj_of_π₀_mk_eq {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x y : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    IsEquivalentObj X x y :=
  have := kX (op (zeroIndex n))
  isEquivalentObj_of_nonempty_edge X (nonempty_edge_of_π₀_mk_eq _ h)

/-- If levelwise weak equivalences reflect equivalence of objects, then they are injective on the
classes of objects for the equivalence relation that it generates. -/
private theorem quot_mk_eq_of_levelwise {n : ℕ}
    (hR : ∀ {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y), (∀ M, SSet.KanComplex (X.obj M)) →
      (∀ M, SSet.KanComplex (Y.obj M)) → (∀ M, IsWeakEquivalence (f.app M)) →
      ∀ {x x' : X.Obj}, IsEquivalentObj Y (objMap f x) (objMap f x') → IsEquivalentObj X x x')
    {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (h : ∀ M, IsWeakEquivalence (f.app M)) {x x' : X.Obj}
    (e : Quot.mk (IsEquivalentObj Y) (objMap f x) = Quot.mk _ (objMap f x')) :
    Quot.mk (IsEquivalentObj X) x = Quot.mk _ x' := by
  have key : ∀ {y y' : Y.Obj}, Relation.EqvGen (IsEquivalentObj Y) y y' → ∀ {x x' : X.Obj},
      SSet.π₀.mk (objMap f x) = SSet.π₀.mk y → SSet.π₀.mk (objMap f x') = SSet.π₀.mk y' →
      Quot.mk (IsEquivalentObj X) x = Quot.mk _ x' := by
    intro y y' hy
    induction hy with
    | rel y y' hy =>
      intro x x' e e'
      obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_of_π₀_mk_eq kY e
      obtain ⟨γ', h₀', h₁'⟩ := exists_pathUple_of_π₀_mk_eq kY e'
      rw [← h₁, ← h₁'] at hy
      have r := isEquivalentObj_objMap (pathUple.ev Y 0) (hR (pathUple.ev Y 1)
        (kanComplex_pathUple kY) kY (fun M => isWeakEquivalence_pathSpace_ev (Y.obj M) 1) hy)
      rw [h₀, h₀'] at r
      exact Quot.sound (hR f kX kY h r)
    | refl y =>
      exact fun e e' => Quot.sound (isEquivalentObj_of_π₀_mk_eq kX
        ((h (op (zeroIndex n))).bijective_mapπ₀.1 (e.trans e'.symm)))
    | symm y y' _ ih => exact fun e e' => (ih e' e).symm
    | trans y y₁ y' _ _ ih ih' =>
      intro x x' e e'
      obtain ⟨c, hc⟩ := (h (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk y₁)
      obtain ⟨x₁, rfl⟩ := SSet.π₀.mk_surjective c
      exact (ih e hc).trans (ih' hc e')
  exact key (Quot.eqvGen_exact e) rfl rfl

/-- A levelwise weak homotopy equivalence between n-uple simplicial spaces with Kan levels
reflects equivalence of objects. -/
theorem isEquivalentObj_of_levelwise : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y),
    (∀ M, SSet.KanComplex (X.obj M)) → (∀ M, SSet.KanComplex (Y.obj M)) →
    (∀ M, IsWeakEquivalence (f.app M)) →
    ∀ {x x' : X.Obj}, IsEquivalentObj Y (objMap f x) (objMap f x') → IsEquivalentObj X x x'
  | 0, _, _, _, _, _, h, _, _, e => (h (op (zeroIndex 0))).bijective_mapπ₀.1 e
  | n + 1, X, Y, f, kX, kY, h, x, x', ⟨u, v, ⟨t, h₁, h₂, h₃⟩, ⟨t', h₁', h₂', h₃'⟩⟩ => by
    have kH : ∀ {Z : NUpleSimplicialSpace.{u} (n + 1)}, (∀ M, SSet.KanComplex (Z.obj M)) →
        ∀ (a b : Z.Obj) {p q : (Z.homSpace a b).Obj}, SSet.π₀.mk p = SSet.π₀.mk q →
          Quot.mk (IsEquivalentObj (Z.homSpace a b)) p = Quot.mk _ q := fun kZ a b _ _ e =>
      Quot.sound (isEquivalentObj_of_π₀_mk_eq (kanComplex_homSpace_obj kZ a b) e)
    have inj : ∀ {a b : X.Obj} {p q : (X.homSpace a b).Obj},
        Quot.mk (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f b)))
          (objMap (homSpaceMap f a b) p) = Quot.mk _ (objMap (homSpaceMap f a b) q) →
        Quot.mk (IsEquivalentObj (X.homSpace a b)) p = Quot.mk _ q := fun {a b _ _} e =>
      quot_mk_eq_of_levelwise (fun g => isEquivalentObj_of_levelwise g) (homSpaceMap f a b)
        (kanComplex_homSpace_obj kX a b) (kanComplex_homSpace_obj kY _ _)
        (fun K => isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl kX kY h K) e
    have lift : ∀ (a b : X.Obj) (w : Quot (IsEquivalentObj (Y.homSpace (objMap f a) (objMap f b)))),
        ∃ p : (X.homSpace a b).Obj, Quot.mk _ (objMap (homSpaceMap f a b) p) = w := by
      intro a b w
      obtain ⟨q, rfl⟩ := Quot.exists_rep w
      obtain ⟨c, hc⟩ := (isWeakEquivalence_homSpaceMapOfEq_app f (x := a) (x' := b) rfl rfl kX kY h
        (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk q)
      obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
      exact ⟨p, kH kY _ _ hc⟩
    have key : ∀ (a b : X.Obj) (p : (X.homSpace a b).Obj) (q : (X.homSpace b a).Obj)
        (s : (Y.compSpace (objMap f a) (objMap f b) (objMap f a)).Obj),
        Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compFirst _ _ _) s) =
          Quot.mk _ (objMap (homSpaceMap f a b) p) →
        Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compSecond _ _ _) s) =
          Quot.mk _ (objMap (homSpaceMap f b a) q) →
        Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compComposite _ _ _) s) =
          Quot.mk _ (Y.idHom (objMap f a)) →
        ∃ t : (X.compSpace a b a).Obj,
          Quot.mk (IsEquivalentObj (X.homSpace a b)) (objMap (X.compFirst a b a) t) =
            Quot.mk _ p ∧
          Quot.mk (IsEquivalentObj (X.homSpace b a)) (objMap (X.compSecond a b a) t) =
            Quot.mk _ q ∧
          Quot.mk (IsEquivalentObj (X.homSpace a a)) (objMap (X.compComposite a b a) t) =
            Quot.mk _ (X.idHom a) := by
      intro a b p q s e₁ e₂ e₃
      obtain ⟨c, hc⟩ := (isWeakEquivalence_compSpaceMap_app f kX kY h a b a
        (op (zeroIndex n))).bijective_mapπ₀.2 (SSet.π₀.mk s)
      obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
      refine ⟨t, inj (Eq.trans ?_ e₁), inj (Eq.trans ?_ e₂), inj (Eq.trans (Eq.trans ?_ e₃) ?_)⟩
      · exact (congrArg (Quot.mk _) (congrArg (fun g => objMap g t)
          (compSpaceMap_comp_compFirst f a b a)).symm).trans
            (kH kY _ _ (congrArg (SSet.mapπ₀ ((Y.compFirst _ _ _).app (op (zeroIndex n)))) hc))
      · exact (congrArg (Quot.mk _) (congrArg (fun g => objMap g t)
          (compSpaceMap_comp_compSecond f a b a)).symm).trans
            (kH kY _ _ (congrArg (SSet.mapπ₀ ((Y.compSecond _ _ _).app (op (zeroIndex n)))) hc))
      · exact (congrArg (Quot.mk _) (congrArg (fun g => objMap g t)
          (compSpaceMap_comp_compComposite f a b a)).symm).trans
            (kH kY _ _ (congrArg (SSet.mapπ₀ ((Y.compComposite _ _ _).app (op (zeroIndex n)))) hc))
      · exact congrArg (Quot.mk _) (objMap_homSpaceMap_idHom f a).symm
    obtain ⟨p, rfl⟩ := lift x x' u
    obtain ⟨q, rfl⟩ := lift x' x v
    exact ⟨Quot.mk _ p, Quot.mk _ q, key x x' p q t h₁ h₂ h₃, key x' x q p t' h₁' h₂' h₃'⟩

/-- In an n-uple simplicial space with Kan levels, equivalence of two objects depends only on their
path components. -/
theorem isEquivalentObj_congr {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) {x y x' y' : X.Obj} (e : SSet.π₀.mk x = SSet.π₀.mk y)
    (e' : SSet.π₀.mk x' = SSet.π₀.mk y') (h : IsEquivalentObj X x x') : IsEquivalentObj X y y' := by
  obtain ⟨γ, rfl, rfl⟩ := exists_pathUple_of_π₀_mk_eq kX e
  obtain ⟨γ', rfl, rfl⟩ := exists_pathUple_of_π₀_mk_eq kX e'
  exact isEquivalentObj_objMap (pathUple.ev X 1) (isEquivalentObj_of_levelwise (pathUple.ev X 0)
    (kanComplex_pathUple kX) kX (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 0) h)

/-- A levelwise weak homotopy equivalence between n-uple simplicial spaces with Kan levels
preserves and reflects equivalence of objects. -/
theorem isEquivalentObj_iff_of_levelwise {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kY : ∀ M, SSet.KanComplex (Y.obj M))
    (h : ∀ M, IsWeakEquivalence (f.app M)) (x x' : X.Obj) :
    IsEquivalentObj Y (objMap f x) (objMap f x') ↔ IsEquivalentObj X x x' :=
  ⟨isEquivalentObj_of_levelwise f kX kY h, isEquivalentObj_objMap f⟩

end Published2.NUpleSegal
