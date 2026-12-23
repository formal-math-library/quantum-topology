/-
The law of the shift of two rings is the pentagon of official balanced functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingLayers
import Canon.TensorCat.Balanced

/-!
# The law of the shift of two rings

On an overlap, the proofs of the theorems on factorization homology shift a ring from the second
argument of a functor of two variables to the first, and ask that two rings shifted in turn are
shifted as their product.  When the rings form a monoidal category that acts on both arguments by
gluing, a shift is the inverse of a balancing, and the law is the pentagon of official balanced
functors.

## Main definitions

* `Published2.Links.FactorizationHomology.GluingAction`: a monoidal category of rings acts by
  gluing.
* `GluingAction.balancedEquiv`: official balanced functors are shifts that satisfy the law.

## Main results

* `GluingAction.lawAt_iff`: the law at two rings is the pentagon there.
-/

open CategoryTheory MonoidalCategory FactorizationHomology.Bridge
  FactorizationHomology.Bridge.DiskFunctor TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Published2.Links.FactorizationHomology

universe w v vC uC v₁ v₂ v₃ u₁ u₂ u₃

section Bifunctor

variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y] {T : Type u₃}
  [Category.{v₃} T] (B : X ⥤ Y ⥤ T)

/-- Naturality in two variables at once. -/
theorem app_app_naturality {B B' : X ⥤ Y ⥤ T} (η : B ⟶ B') {x x' : X} {y y' : Y} (f : x ⟶ x')
    (g : y ⟶ y') : ((B.map f).app y ≫ (B.obj x').map g) ≫ (η.app x').app y' =
      (η.app x).app y ≫ (B'.map f).app y ≫ (B'.obj x').map g := by
  rw [Category.assoc, (η.app x').naturality, ← Category.assoc, ← NatTrans.comp_app, η.naturality,
    NatTrans.comp_app, Category.assoc]

/-- A balancing, through other comparisons, is a shift. -/
@[simps]
def balancingEquivShift {P p q : X} {M n l : Y} (i : n ≅ l) (o : p ≅ q) :
    ((B.obj q).obj M ≅ (B.obj P).obj l) ≃ ((B.obj P).obj n ≅ (B.obj p).obj M) where
  toFun b := (B.obj P).mapIso i ≪≫ b.symm ≪≫ ((B.mapIso o).app M).symm
  invFun θ := ((B.mapIso o).app M).symm ≪≫ θ.symm ≪≫ (B.obj P).mapIso i
  left_inv b := by
    ext
    simp
  right_inv θ := by
    ext
    simp

/-- Two forms of a naturality, one through other comparisons. -/
theorem balancing_naturality_iff {P P' p p' q q' : X} {M M' n n' l l' : Y} {i : n ≅ l}
    {i' : n' ≅ l'} {o : p ≅ q} {o' : p' ≅ q'} {b : (B.obj q).obj M ≅ (B.obj P).obj l}
    {b' : (B.obj q').obj M' ≅ (B.obj P').obj l'} {f : P ⟶ P'} {h : M ⟶ M'} {x : n ⟶ n'}
    {x' : l ⟶ l'} {y : p ⟶ p'} {y' : q ⟶ q'} (hi : x ≫ i'.hom = i.hom ≫ x')
    (ho : y ≫ o'.hom = o.hom ≫ y') :
    (B.map y').app M ≫ (B.obj q').map h ≫ b'.hom =
        b.hom ≫ (B.map f).app l ≫ (B.obj P').map x' ↔
      ((B.map f).app n ≫ (B.obj P').map x) ≫
          (B.obj P').map i'.hom ≫ b'.inv ≫ (B.map o'.inv).app M' =
        ((B.obj P).map i.hom ≫ b.inv ≫ (B.map o.inv).app M) ≫
          (B.map y).app M ≫ (B.obj p').map h := by
  obtain rfl : x = i.hom ≫ x' ≫ i'.inv := by simp [← reassoc_of% hi]
  obtain rfl : y = o.hom ≫ y' ≫ o'.inv := by simp [← reassoc_of% ho]
  rw [eq_comm, ← cancel_mono (b'.inv ≫ (B.map o'.inv).app M'),
    ← cancel_epi ((B.obj P).map i.hom ≫ b.inv)]
  simp

/-- Two forms of a triangle, one through other comparisons. -/
theorem balancing_triangle_iff {P p q : X} {M n l : Y} {i : n ≅ l} {o : p ≅ q} {u : q ⟶ P}
    {u' : l ⟶ M} {b : (B.obj q).obj M ≅ (B.obj P).obj l} :
    ((B.obj P).map i.hom ≫ b.inv ≫ (B.map o.inv).app M) ≫ (B.map (o.hom ≫ u)).app M =
        (B.obj P).map (i.hom ≫ u') ↔
      b.hom ≫ (B.obj P).map u' = (B.map u).app M := by
  rw [eq_comm (b := (B.map u).app M), ← Iso.inv_comp_eq, ← cancel_epi ((B.obj P).map i.hom)]
  simp

/-- Two forms of a pentagon, one through other comparisons. -/
theorem balancing_pentagon_iff {P p₁ q₁ p₂ r r' pm s s' : X} {M n₂ y₂ n₁ l l' nm j j' : Y}
    {o₁ : p₁ ≅ q₁} {o₂ : p₂ ≅ r} {w : r ≅ r'} {om : pm ≅ s} {v : s ≅ s'} {α : s' ≅ r'}
    {t : p₂ ≅ pm} {i₂ : n₂ ≅ y₂} {i₁ : n₁ ≅ l} {w' : l ≅ l'} {im : nm ≅ j} {v' : j ≅ j'}
    {α' : j' ≅ l'} {t' : n₁ ≅ nm} {b₁ : (B.obj q₁).obj n₂ ≅ (B.obj P).obj l}
    {b₁' : (B.obj q₁).obj y₂ ≅ (B.obj P).obj l'} {b₂ : (B.obj r).obj M ≅ (B.obj p₁).obj y₂}
    {b₂' : (B.obj r').obj M ≅ (B.obj q₁).obj y₂} {bm : (B.obj s).obj M ≅ (B.obj P).obj j}
    {bm' : (B.obj s').obj M ≅ (B.obj P).obj j'}
    (ht : t.hom ≫ om.hom ≫ v.hom ≫ α.hom = o₂.hom ≫ w.hom)
    (ht' : t'.hom ≫ im.hom ≫ v'.hom ≫ α'.hom = i₁.hom ≫ w'.hom)
    (h₁ : (B.obj q₁).map i₂.hom ≫ b₁'.hom = b₁.hom ≫ (B.obj P).map w'.hom)
    (h₂ : (B.map w.hom).app M ≫ b₂'.hom = b₂.hom ≫ (B.map o₁.hom).app y₂)
    (hm : (B.map v.hom).app M ≫ bm'.hom = bm.hom ≫ (B.obj P).map v'.hom) :
    ((B.obj P).map i₁.hom ≫ b₁.inv ≫ (B.map o₁.inv).app n₂) ≫
          ((B.obj p₁).map i₂.hom ≫ b₂.inv ≫ (B.map o₂.inv).app M) ≫ (B.map t.hom).app M =
        (B.obj P).map t'.hom ≫ (B.obj P).map im.hom ≫ bm.inv ≫ (B.map om.inv).app M ↔
      (B.map α.hom).app M ≫ b₂'.hom ≫ b₁'.hom = bm'.hom ≫ (B.obj P).map α'.hom := by
  obtain rfl : t = o₂ ≪≫ w ≪≫ α.symm ≪≫ v.symm ≪≫ om.symm := by
    ext
    simp [← reassoc_of% ht]
  obtain rfl : t' = i₁ ≪≫ w' ≪≫ α'.symm ≪≫ v'.symm ≪≫ im.symm := by
    ext
    simp [← reassoc_of% ht']
  obtain rfl : b₁ = (B.obj q₁).mapIso i₂ ≪≫ b₁' ≪≫ ((B.obj P).mapIso w').symm := by
    ext
    simp [reassoc_of% h₁]
  obtain rfl : b₂ = (B.mapIso w).app M ≪≫ b₂' ≪≫ ((B.mapIso o₁).app y₂).symm := by
    ext
    simp [reassoc_of% h₂, ← NatTrans.comp_app, ← Functor.map_comp]
  obtain rfl : bm = (B.mapIso v).app M ≪≫ bm' ≪≫ ((B.obj P).mapIso v').symm := by
    ext
    simp [reassoc_of% hm]
  have h := Iso.inv_eq_inv ((B.mapIso α).app M ≪≫ b₂' ≪≫ b₁') (bm' ≪≫ (B.obj P).mapIso α')
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_inv,
    Functor.mapIso_hom, Category.assoc] at h
  rw [← h, ← cancel_mono ((B.map v.inv).app M ≫ (B.map om.inv).app M),
    ← cancel_epi ((B.obj P).map i₁.hom ≫ (B.obj P).map w'.hom)]
  simp

end Bifunctor

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, v + 1} hC P}
  {G : RingOverlap F}

/-- A shift of a ring from natural isomorphisms at objects. -/
def shiftOfComponents {T : Type u₃} [Category.{v₃} T] {B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ T}
    (θ : ∀ P₀ z m, (B.obj P₀).obj ((G.actIn.obj m).obj z) ≅
      (B.obj ((G.actOut.obj P₀).obj z)).obj m)
    (hθ : ∀ {P₀ P₀' z z' m m'} (f : P₀ ⟶ P₀') (g : z ⟶ z') (h : m ⟶ m'),
      ((B.map f).app _ ≫ (B.obj P₀').map ((G.actIn.map h).app z ≫ (G.actIn.obj m').map g)) ≫
          (θ P₀' z' m').hom =
        (θ P₀ z m).hom ≫ (B.map ((G.actOut.map f).app z ≫ (G.actOut.obj P₀').map g)).app m ≫
          (B.obj _).map h) :
    G.intoRing B ≅ G.outRing B :=
  NatIso.ofComponents (fun p => NatIso.ofComponents (fun z => θ p.1 z p.2) fun g => by
    have h := hθ (𝟙 p.1) g (𝟙 p.2)
    simp at h
    exact h) fun {p p'} f => by
    ext z
    have h := hθ f.1 (𝟙 z) f.2
    simp at h
    exact (Category.assoc _ _ _).trans
      (h.trans (congrArg (_ ≫ ·) ((B.map _).naturality f.2).symm))

variable (L : RingLayers G)
  [MonoidalCategory (F.obj G.ring)] [MonoidalRightAction (F.obj G.ring) (F.obj G.left₀)]
  [MonoidalLeftAction (F.obj G.ring) (F.obj G.right₀)]

/-- The tensor product of a monoidal category of rings and its actions on the values at the base
and at the marked object are gluing rings. -/
structure GluingAction where
  /-- The tensor product is gluing two rings. -/
  mul : L.mul ≅ curriedTensor (F.obj G.ring)
  /-- The right action is gluing a ring to the base. -/
  out : G.actOut ≅ (MonoidalRightAction.curriedAction (F.obj G.ring) (F.obj G.left₀)).flip
  /-- The left action is gluing a ring to the marked object. -/
  into : G.actIn ≅ (MonoidalLeftAction.curriedAction (F.obj G.ring) (F.obj G.right₀)).flip
  out_assoc (P₀ : F.obj G.left₀) (z₁ z₂ : F.obj G.ring) (m : F.obj G.right₀) :
    (L.outTurn P₀ z₁ z₂ m).hom ≫ (out.hom.app P₀).app _ ≫
        P₀ ⊴ᵣ (mul.hom.app z₁).app z₂ ≫ (αᵣ P₀ z₁ z₂).hom =
      (out.hom.app _).app z₂ ≫ (out.hom.app P₀).app z₁ ⊵ᵣ z₂
  into_assoc (P₀ : F.obj G.left₀) (z₁ z₂ : F.obj G.ring) (m : F.obj G.right₀) :
    (L.inTurn P₀ z₁ z₂ m).hom ≫ (into.hom.app m).app _ ≫
        (mul.hom.app z₁).app z₂ ⊵ₗ m ≫ (αₗ z₁ z₂ m).hom =
      (into.hom.app _).app z₁ ≫ z₁ ⊴ₗ (into.hom.app m).app z₂

namespace GluingAction

section Shift

variable {L} (H : GluingAction L) {T : Type u₃} [Category.{v} T]
  (B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ T)

/-- The balancings at three objects are the shifts there. -/
def shiftEquiv (P₀ : F.obj G.left₀) (z : F.obj G.ring) (m : F.obj G.right₀) :
    ((B.obj (P₀ ⊙ᵣ z)).obj m ≅ (B.obj P₀).obj (z ⊙ₗ m)) ≃
      ((B.obj P₀).obj ((G.actIn.obj m).obj z) ≅ (B.obj ((G.actOut.obj P₀).obj z)).obj m) :=
  balancingEquivShift B ((H.into.app m).app z) ((H.out.app P₀).app z)

/-- The naturality of a balancing is that of its shift. -/
theorem naturality_iff {P₀ P₀' : F.obj G.left₀} {z z' : F.obj G.ring} {m m' : F.obj G.right₀}
    {b : (B.obj (P₀ ⊙ᵣ z)).obj m ≅ (B.obj P₀).obj (z ⊙ₗ m)}
    {b' : (B.obj (P₀' ⊙ᵣ z')).obj m' ≅ (B.obj P₀').obj (z' ⊙ₗ m')}
    (f : P₀ ⟶ P₀') (g : z ⟶ z') (h : m ⟶ m') :
    (B.map (f ⊙ᵣₘ g)).app m ≫ (B.obj (P₀' ⊙ᵣ z')).map h ≫ b'.hom =
        b.hom ≫ (B.map f).app (z ⊙ₗ m) ≫ (B.obj P₀').map (g ⊙ₗₘ h) ↔
      ((B.map f).app _ ≫ (B.obj P₀').map ((G.actIn.map h).app z ≫ (G.actIn.obj m').map g)) ≫
          (H.shiftEquiv B P₀' z' m' b').hom =
        (H.shiftEquiv B P₀ z m b).hom ≫
          (B.map ((G.actOut.map f).app z ≫ (G.actOut.obj P₀').map g)).app m ≫ (B.obj _).map h :=
  balancing_naturality_iff B
    ((app_app_naturality H.into.hom h g).trans
      (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHom_def' g h).symm))
    ((app_app_naturality H.out.hom f g).trans
      (congrArg (_ ≫ ·) (MonoidalRightAction.actionHom_def f g).symm))

variable {B} in
/-- **The law of the shift at two rings is the pentagon of the balancing.** -/
theorem lawAt_iff {b : ∀ P₀ z m, (B.obj (P₀ ⊙ᵣ z)).obj m ≅ (B.obj P₀).obj (z ⊙ₗ m)}
    (hb : ∀ {P₀ P₀' z z' m m'} (f : P₀ ⟶ P₀') (g : z ⟶ z') (h : m ⟶ m'),
      (B.map (f ⊙ᵣₘ g)).app m ≫ (B.obj (P₀' ⊙ᵣ z')).map h ≫ (b P₀' z' m').hom =
        (b P₀ z m).hom ≫ (B.map f).app (z ⊙ₗ m) ≫ (B.obj P₀').map (g ⊙ₗₘ h))
    {Θ : G.intoRing B ≅ G.outRing B}
    (hΘ : ∀ P₀ z m, (Θ.app (P₀, m)).hom.app z = (H.shiftEquiv B P₀ z m (b P₀ z m)).hom)
    (P₀ : F.obj G.left₀) (z₁ z₂ : F.obj G.ring) (m : F.obj G.right₀) :
    L.LawAt P₀ z₁ z₂ m B Θ ↔
      (B.map (αᵣ P₀ z₁ z₂).hom).app m ≫ (b (P₀ ⊙ᵣ z₁) z₂ m).hom ≫ (b P₀ z₁ (z₂ ⊙ₗ m)).hom =
        (b P₀ (z₁ ⊗ z₂) m).hom ≫ (B.obj P₀).map (αₗ z₁ z₂ m).hom := by
  rw [RingLayers.LawAt, hΘ, hΘ, hΘ]
  let i : (G.actIn.obj m).obj z₂ ⟶ z₂ ⊙ₗ m := (H.into.hom.app m).app z₂
  let o : (G.actOut.obj P₀).obj z₁ ⟶ P₀ ⊙ᵣ z₁ := (H.out.hom.app P₀).app z₁
  let μ : (L.mul.obj z₁).obj z₂ ⟶ z₁ ⊗ z₂ := (H.mul.hom.app z₁).app z₂
  have h₁ := hb (𝟙 P₀) (𝟙 z₁) i
  have h₂ := hb o (𝟙 z₂) (𝟙 m)
  have h₃ := hb (𝟙 P₀) μ (𝟙 m)
  simp at h₁ h₂ h₃
  exact balancing_pentagon_iff B (o₁ := (H.out.app P₀).app z₁)
    (w := ((MonoidalRightAction.curriedAction (F.obj G.ring) (F.obj G.left₀)).obj z₂).mapIso
      ((H.out.app P₀).app z₁))
    (v := ((MonoidalRightAction.curriedAction (F.obj G.ring) (F.obj G.left₀)).flip.obj P₀).mapIso
      ((H.mul.app z₁).app z₂))
    (w' := ((MonoidalLeftAction.curriedAction (F.obj G.ring) (F.obj G.right₀)).obj z₁).mapIso
      ((H.into.app m).app z₂))
    (v' := ((MonoidalLeftAction.curriedAction (F.obj G.ring) (F.obj G.right₀)).flip.obj m).mapIso
      ((H.mul.app z₁).app z₂))
    (H.out_assoc P₀ z₁ z₂ m) (H.into_assoc P₀ z₁ z₂ m) h₁ h₂ h₃

end Shift

variable {L} (H : GluingAction L) {k : Type w} [Field k] [Preadditive (F.obj G.left₀)]
  [Linear k (F.obj G.left₀)] [Preadditive (F.obj G.right₀)] [Linear k (F.obj G.right₀)]
  {T : Type (v + 1)} [Category.{v} T] [Preadditive T] [Linear k T]

/-- The official balanced functors are the right exact bilinear functors with a shift of the rings
that satisfies the law at any two rings, and is trivial at the unit. -/
def balancedEquiv :
    BalancedFunctor k (F.obj G.ring) (F.obj G.left₀) (F.obj G.right₀) T ≃
      {p : Σ B : F.obj G.left₀ ⥤ F.obj G.right₀ ⥤ T, (G.intoRing B ≅ G.outRing B) //
        IsRightExactBilinear k p.1 ∧ (∀ P₀ z₁ z₂ m, L.LawAt P₀ z₁ z₂ m p.1 p.2) ∧
          ∀ P₀ m, (p.2.app (P₀, m)).hom.app (𝟙_ _) ≫
              (p.1.map ((H.out.hom.app P₀).app (𝟙_ _) ≫ (ρᵣ P₀).hom)).app m =
            (p.1.obj P₀).map ((H.into.hom.app m).app (𝟙_ _) ≫ (λₗ m).hom)} where
  toFun E := ⟨⟨E.functor, shiftOfComponents
      (fun P₀ z m => H.shiftEquiv E.functor P₀ z m (E.balancing P₀ z m))
      fun f g h => (H.naturality_iff E.functor f g h).1 (E.balancing_naturality f g h)⟩,
    E.isRightExactBilinear,
    fun P₀ z₁ z₂ m => (H.lawAt_iff E.balancing_naturality (fun _ _ _ => rfl) P₀ z₁ z₂ m).2
      (E.pentagon P₀ z₁ z₂ m),
    fun P₀ m => (balancing_triangle_iff E.functor).2 (E.triangle P₀ m)⟩
  invFun p :=
    let b P₀ z m := (H.shiftEquiv p.1.1 P₀ z m).symm ((p.1.2.app (P₀, m)).app z)
    have hb P₀ z m : (p.1.2.app (P₀, m)).hom.app z = (H.shiftEquiv p.1.1 P₀ z m (b P₀ z m)).hom :=
      congrArg Iso.hom ((H.shiftEquiv p.1.1 P₀ z m).apply_symm_apply
        ((p.1.2.app (P₀, m)).app z)).symm
    have hn {P₀ P₀' z z' m m'} (f : P₀ ⟶ P₀') (g : z ⟶ z') (h : m ⟶ m') :
        (p.1.1.map (f ⊙ᵣₘ g)).app m ≫ (p.1.1.obj (P₀' ⊙ᵣ z')).map h ≫ (b P₀' z' m').hom =
          (b P₀ z m).hom ≫ (p.1.1.map f).app (z ⊙ₗ m) ≫ (p.1.1.obj P₀').map (g ⊙ₗₘ h) :=
      (H.naturality_iff p.1.1 f g h).2 (by
        rw [← hb, ← hb]
        exact RingOverlap.shiftAt_natural.middle G p.1.1 p.1.2 f g h)
    { functor := p.1.1
      isRightExactBilinear := p.2.1
      balancing := b
      balancing_naturality := hn
      pentagon P₀ z₁ z₂ m := (H.lawAt_iff hn hb P₀ z₁ z₂ m).1 (p.2.2.1 P₀ z₁ z₂ m)
      triangle P₀ m := (balancing_triangle_iff p.1.1).1
        ((congrArg (· ≫ _) (hb P₀ (𝟙_ _) m).symm).trans (p.2.2.2 P₀ m)) }
  left_inv E := by
    obtain ⟨B, _, b, _, _, _⟩ := E
    exact (BalancedFunctor.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext fun P₀ => funext fun z =>
      funext fun m => (H.shiftEquiv B P₀ z m).symm_apply_apply (b P₀ z m))⟩
  right_inv p := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Iso.ext (NatTrans.ext (funext fun q =>
      NatTrans.ext (funext fun z => ?_))))))
    exact congrArg Iso.hom ((H.shiftEquiv p.1.1 q.1 z q.2).apply_symm_apply
      ((p.1.2.app q).app z))

end GluingAction

end Published2.Links.FactorizationHomology

end
