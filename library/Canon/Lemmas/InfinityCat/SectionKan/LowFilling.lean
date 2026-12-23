import Canon.Lemmas.InfinityCat.KanExtension.ConeFamily
import Canon.Lemmas.InfinityCat.KanExtension.GlueFamily
import Canon.Lemmas.InfinityCat.NerveSubcomplex
import Canon.Lemmas.InfinityCat.SectionKan.LowCospan

/-!
# Filling boundaries on the low part of a pointed stage

A boundary of maps on the low part over a given map to the base, with a filling of its
restriction to the object at time `0`, fills when its first vertex gives a colimit cone on the
cospan and the vertices over the zero object are final over the base: first at the zero object,
then on the cospan by the colimit, then on the leading chains, then everywhere, null arrows
splitting through the zero object (compare Lurie, *Higher algebra*, Section 3.1.3).

## Main definitions and results

* `InfinityCat.SectionKan.endsDesc`: a map out of the two ends.
* `InfinityCat.SectionKan.IsPointedPair.exists_filling`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.SectionKan

variable {X S T : SSet.{u}}

/-- The vertex of an end. -/
abbrev endVertex (e : LowEnd.{u}) : (nerve LowEnd.{u}) _⦋0⦌ := nerveEquiv.symm e

/-- A chain of ends is constant. -/
theorem chain_eq_const {m : ℕ} (y : ComposableArrows LowEnd.{u} m) :
    y = (Functor.const (Fin (m + 1))).obj (y.obj 0) :=
  CategoryTheory.Functor.ext (fun i ↦ (y.map (homOfLE (Fin.zero_le i))).down.symm)
    fun _ _ _ ↦ PLift.down_injective (Subsingleton.elim _ _)

/-- The map out of the two ends given by a map at each. -/
def endsDesc (F : LowEnd.{u} → (T ⟶ X)) : nerve LowEnd.{u} ⊗ T ⟶ X where
  app d := ↾fun y ↦ (F ((y.1 : ComposableArrows LowEnd.{u} _).obj 0)).app d y.2
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    let x : ComposableArrows LowEnd.{u} _ := y.1
    have e : x.obj (φ.unop.toOrderHom 0) = x.obj 0 :=
      (x.map (homOfLE (Fin.zero_le _))).down.symm
    change (F (x.obj (φ.unop.toOrderHom 0))).app d' (T.map φ y.2) =
      X.map φ ((F (x.obj 0)).app d y.2)
    rw [e]
    exact NatTrans.naturality_apply (F (x.obj 0)) φ y.2

/-- Its value at an end. -/
theorem lift_endsDesc (F : LowEnd.{u} → (T ⟶ X)) (e : LowEnd.{u}) :
    lift (const (endVertex e)) (𝟙 T) ≫ endsDesc F = F e := by
  ext d y
  rfl

/-- Maps out of the two ends are equal when they are at each. -/
theorem ends_hom_ext {f g : nerve LowEnd.{u} ⊗ T ⟶ X}
    (h : ∀ e, lift (const (endVertex e)) (𝟙 T) ≫ f = lift (const (endVertex e)) (𝟙 T) ≫ g) :
    f = g := by
  ext ⟨⟨m⟩⟩ ⟨y, t⟩
  rw [show y = ((Functor.const (Fin (m + 1))).obj ((y : ComposableArrows _ m).obj 0) :
    ComposableArrows LowEnd.{u} m) from chain_eq_const y]
  exact congrArg (fun φ : T ⟶ X ↦ φ.app (op ⦋m⦌) t) (h _)

variable {B : Type u} [Category.{0} B] {W : MorphismProperty B} [W.IsMultiplicative] {o z : B}

namespace IsPointedPair

variable (hP : IsPointedPair W o z)

/-- The part at time `0` has one object. -/
abbrev bottomObj (_hP : IsPointedPair W o z) :
    Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W)) :=
  ⟨⟨toSub W o, 0, fun _ ↦ rfl⟩, rfl⟩

/-- Every object at time `0` is that one. -/
theorem eq_bottomObj
    (a : Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W))) :
    a = hP.bottomObj :=
  ObjectProperty.FullSubcategory.ext
    (Stage.ext (sub_ext W (a.obj.mem a.property)) a.property)

/-- The arrows at time `0` are trivial. -/
instance subsingleton_bottomHom
    (a b : Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W))) :
    Subsingleton (a ⟶ b) := ⟨fun f g ↦ by
  obtain ⟨e, hf⟩ := f.hom.2.2 b.property
  obtain ⟨e', hg⟩ := g.hom.2.2 b.property
  exact ObjectProperty.hom_ext _ (Stage.hom_ext (hf.trans hg.symm))⟩

/-- A chain at time `0` is constant. -/
theorem bottom_chain {m : ℕ}
    (y : ComposableArrows
      (Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W))) m) :
    y = (Functor.const (Fin (m + 1))).obj hP.bottomObj :=
  CategoryTheory.Functor.ext (fun _ ↦ hP.eq_bottomObj _) fun _ _ _ ↦ Subsingleton.elim _ _

include hP

/-- The object at time `0` comes from the cospan. -/
theorem const_lowBottom (m : ℕ) :
    (((Functor.const (Fin (m + 1))).obj hP.bottomObj) ⋙ lowBottom W o z :
      ComposableArrows (Low W o z) m) =
      ((Functor.const (Fin (m + 1))).obj LowEnd.atZero.{u} ⋙
        Join.inclLeft LowEnd.{u} (Fin 1)) ⋙ hP.cospan :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (((lowBottom W o z).map_id hP.bottomObj).trans ((hP.cospan.map_id _).symm.trans
      (congrArg hP.cospan.map ((Join.inclLeft LowEnd.{u} (Fin 1)).map_id LowEnd.atZero).symm)))

variable {p : X ⟶ S} (v : nerve (Low W o z) ⟶ S)

/-- **Boundaries on the low part fill**: it is enough that the first vertex is a colimit cone on
the cospan and that the vertices over the zero object are final over the base. -/
theorem exists_filling [InnerFibration p]
    (hfin : ∀ (a : Low W o z), IsLowZero W a →
      ∀ x : X _⦋0⦌, p.app _ x = v.app (op ⦋0⦌) (nerveEquiv.symm a) → IsFinalOver p x)
    {k : ℕ} (P : nerve (Low W o z) ⊗ (∂Δ[k + 1] : SSet.{u}) ⟶ X)
    (Q : nerve (Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W))) ⊗
      Δ[k + 1] ⟶ X)
    (hPv : P ≫ p = fst _ _ ≫ v) (hQv : Q ≫ p = fst _ _ ≫ nerveMap (lowBottom W o z) ≫ v)
    (hcompat : nerveMap (lowBottom W o z) ▷ _ ≫ P = _ ◁ ∂Δ[k + 1].ι ≫ Q)
    (hcolim : ∀ h, NerveCone.IsColimitOver (pullback.snd p (nerveMap hP.cospan ≫ v))
      (pullback.lift (nerveMap hP.cospan ≫ lift (𝟙 _) (const (boundaryVertex k 0)) ≫ P)
        (𝟙 _) h)) :
    ∃ G : nerve (Low W o z) ⊗ Δ[k + 1] ⟶ X, _ ◁ ∂Δ[k + 1].ι ≫ G = P ∧
      nerveMap (lowBottom W o z) ▷ Δ[k + 1] ≫ G = Q ∧ G ≫ p = fst _ _ ≫ v := by
  let Low₀ : SSet.{u} := nerve (Low W o z)
  let zero : Low₀ _⦋0⦌ := nerveEquiv.symm (hP.cospan.obj (.left .unit))
  let b₀ := (nerveEquiv.symm hP.bottomObj :
    (nerve (Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W)))) _⦋0⦌)
  let L : nerve LowEnd.{u} ⟶ nerve (Join LowEnd.{u} (Fin 1)) := nerveMap (Join.inclLeft _ _)
  let c : nerve (Join LowEnd.{u} (Fin 1)) ⟶ Low₀ := nerveMap hP.cospan
  -- the filling at the zero object
  obtain ⟨Fz, hFz, hFzp⟩ := hfin _ ((hP.isLowZero_iff (.left .unit)).2 rfl)
    (P.app _ (zero, boundaryVertex k (Fin.last (k + 1))))
    (congrArg (fun φ ↦ φ.app _ (zero, boundaryVertex k (Fin.last (k + 1)))) hPv)
    k (lift (const zero) (𝟙 _) ≫ P) (const (v.app _ zero))
    (by rw [Category.assoc, hPv, lift_fst_assoc, const_comp, comp_const]) (by
      exact congrArg (fun y ↦ P.app _ (y, boundaryVertex k (Fin.last (k + 1))))
        (const_app_vertex zero (boundaryVertex k (Fin.last (k + 1)))))
  -- the two ends
  let F : LowEnd.{u} → ((Δ[k + 1] : SSet.{u}) ⟶ X) := fun e ↦
    match e with
    | .atZero => lift (const b₀) (𝟙 _) ≫ Q
    | .unit => Fz
  let E := endsDesc F
  have hEp : E ≫ p = fst _ _ ≫ L ≫ c ≫ v := ends_hom_ext fun e ↦ by
    rw [reassoc_of% lift_endsDesc F e, lift_fst_assoc, const_comp]
    cases e
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hQv).trans ?_)
      rw [lift_fst_assoc]
      exact (const_comp _ _).trans
        (congrArg SSet.const (congrArg (v.app _) (ComposableArrows.ext₀ rfl)))
    · exact hFzp.trans rfl
  have hEP : (L ≫ c) ▷ _ ≫ P = _ ◁ ∂Δ[k + 1].ι ≫ E := ends_hom_ext fun e ↦ by
    cases e
    · ext d s
      exact congrArg (fun φ ↦ φ.app d
        ((const b₀ : (∂Δ[k + 1] : SSet.{u}) ⟶ _).app d s, s)) hcompat
    · ext d s
      exact (congrArg (fun φ : (∂Δ[k + 1] : SSet.{u}) ⟶ X ↦ φ.app d s) hFz).symm
  -- the cospan
  have := hP.splits
  have : InnerFibration (pullback.snd p (c ≫ v)) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (c ≫ v)) (mem_innerFibrations p)⟩
  obtain ⟨G₁', hG₁P, hG₁E, hG₁v⟩ := NerveCone.exists_family_extension
    (q := pullback.snd p (c ≫ v)) (𝟙 _)
    (pullback.lift (c ▷ _ ≫ P) (fst _ _)
      (by rw [Category.assoc, hPv, whiskerRight_fst_assoc]))
    (pullback.lift E (fst _ _ ≫ L) (by rw [hEp]; simp only [Category.assoc]))
    (by rw [pullback.lift_snd, Category.comp_id])
    (by rw [pullback.lift_snd, Category.comp_id])
    (by
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, pullback.lift_fst]
        rw [← hEP, comp_whiskerRight, Category.assoc]
      · simp only [Category.assoc, pullback.lift_snd]
        rw [whiskerRight_fst, whiskerLeft_fst_assoc])
    ((congrArg (NerveCone.IsColimitOver _) (by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        rfl
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, lift_fst])).mpr
      (hcolim (by
        rw [Category.assoc, Category.assoc, hPv, lift_fst_assoc, Category.id_comp,
          Category.id_comp])))
  let G₁ := G₁' ≫ pullback.fst p (c ≫ v)
  have hG₁p : G₁ ≫ p = fst _ _ ≫ c ≫ v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hG₁v, Category.comp_id]
  -- the leading chains
  let C : (Δ[k + 1] : SSet.{u}).Subcomplex := ∂Δ[k + 1]
  let A : (Low₀ ⊗ Δ[k + 1] : SSet.{u}).Subcomplex := Subcomplex.range (Low₀ ◁ C.ι)
  have : Mono (Low₀ ◁ C.ι) :=
    have := fun d ↦ (mono_iff_injective ((Low₀ ◁ C.ι).app d)).2 fun a b h ↦
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
    NatTrans.mono_of_mono_app _
  have hcinj := fun d ↦ nerveMap_app_injective hP.cospan hP.cospan_obj_injective d
  have : Mono c :=
    have := fun d ↦ (mono_iff_injective (c.app d)).2 (hcinj d)
    NatTrans.mono_of_mono_app _
  obtain ⟨f', hf'A, hf'φ, hf'p⟩ := exists_glue_family A (fun _ : PUnit.{1} ↦ c ▷ Δ[k + 1])
    (inv (Subcomplex.toRange (Low₀ ◁ C.ι)) ≫ P) (fun _ ↦ G₁) p (fst _ _ ≫ v)
    (by
      rw [Category.assoc, hPv, IsIso.inv_comp_eq, Subcomplex.toRange_ι_assoc,
        whiskerLeft_fst_assoc])
    (fun _ ↦ by rw [hG₁p, whiskerRight_fst_assoc])
    (fun _ d x hx ↦ by
      obtain ⟨⟨y, s⟩, hys⟩ := hx
      obtain ⟨hy, hs⟩ := Prod.ext_iff.1 hys
      obtain ⟨x₁, x₂⟩ := x
      change y = c.app d x₁ at hy
      change s.1 = x₂ at hs
      subst hy hs
      refine (congrArg
        (fun φ : nerve (Join LowEnd.{u} (Fin 1)) ⊗ (C : SSet.{u}) ⟶ X ↦ φ.app d (x₁, s))
        (((reassoc_of% hG₁P) (pullback.fst p (c ≫ v))).trans (pullback.lift_fst _ _ _))).trans ?_
      have e : (Subcomplex.toRange (Low₀ ◁ C.ι)).app d (c.app d x₁, s) =
          (⟨(c.app d x₁, s.1), ⟨(c.app d x₁, s), rfl⟩⟩ : (A : SSet.{u}).obj d) := rfl
      exact ((congrArg (fun φ : _ ⟶ X ↦ φ.app d (c.app d x₁, s))
        (IsIso.hom_inv_id_assoc (Subcomplex.toRange (Low₀ ◁ C.ι)) P)).symm.trans
          (congrArg (fun r ↦ (inv (Subcomplex.toRange (Low₀ ◁ C.ι)) ≫ P).app d r) e)))
    (fun _ _ d x x' _ h ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have : x = x' := Prod.ext (hcinj d h₁) h₂
      subst this
      rfl)
  let A₀ := (NullSplit.leading (IsLowZero W (o := o) (z := z))).unionProd C
  have hA₀ : A₀ ≤ A ⊔ ⨆ _ : PUnit.{1}, Subcomplex.range (c ▷ Δ[k + 1]) := fun d y hy ↦ by
    rcases (Subcomplex.mem_unionProd_iff _ C y).1 hy with h | h
    · exact Or.inl ⟨(y.1, ⟨y.2, h⟩), rfl⟩
    · refine Or.inr (le_iSup (fun _ : PUnit.{1} ↦ Subcomplex.range (c ▷ Δ[k + 1])) ⟨⟩ d ?_)
      rw [← hP.range_cospan] at h
      obtain ⟨x, hx⟩ := h
      exact ⟨(x, y.2), Prod.ext hx rfl⟩
  obtain ⟨G, hG, hGp⟩ := NullSplit.exists_extension hP.splits C (fst _ _ ≫ v)
    (Subcomplex.homOfLE hA₀ ≫ f') (by rw [Category.assoc, hf'p]; rfl)
    fun b hb x hx ↦ hfin _ hb x (hx.trans (congrArg (v.app _) (ComposableArrows.ext₀ rfl)))
  refine ⟨G, ?_, ?_, hGp⟩
  · ext d ⟨y, s⟩
    have hy : ((y, s.1) : (Low₀ ⊗ Δ[k + 1] : SSet.{u}).obj d) ∈ A₀.obj d :=
      (Subcomplex.mem_unionProd_iff _ C _).2 (Or.inl s.2)
    refine (congrArg (fun φ ↦ φ.app d ⟨_, hy⟩) hG).trans ?_
    refine (congrArg (fun φ : (A : SSet.{u}) ⟶ X ↦ φ.app d ⟨_, (y, s), rfl⟩) hf'A).trans ?_
    exact (congrArg (fun φ : _ ⟶ X ↦ φ.app d (y, s))
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange (Low₀ ◁ C.ι)) P))
  · ext ⟨⟨m⟩⟩ ⟨y, s⟩
    obtain rfl := hP.bottom_chain y
    let e : ComposableArrows LowEnd.{u} m := (Functor.const _).obj LowEnd.atZero
    let x : ComposableArrows (Join LowEnd.{u} (Fin 1)) m := e ⋙ Join.inclLeft _ _
    have hx : ((c.app (op ⦋m⦌) x, s) : (Low₀ ⊗ Δ[k + 1] : SSet.{u}).obj (op ⦋m⦌)) ∈
        A₀.obj (op ⦋m⦌) := (Subcomplex.mem_unionProd_iff _ C _).2 (Or.inr (by
          rw [← hP.range_cospan]
          exact ⟨x, rfl⟩))
    refine (congrArg (fun t ↦ G.app (op ⦋m⦌) (t, s)) (hP.const_lowBottom m)).trans ?_
    refine (congrArg (fun φ ↦ φ.app _ ⟨_, hx⟩) hG).trans ?_
    refine (congrArg (fun φ : _ ⟶ X ↦ φ.app (op ⦋m⦌) (x, s)) (hf'φ ⟨⟩)).trans ?_
    refine (congrArg (fun φ : _ ⟶ X ↦ φ.app (op ⦋m⦌) (e, s))
      (((reassoc_of% hG₁E) (pullback.fst p _)).trans (pullback.lift_fst _ _ _))).trans ?_
    exact congrArg (fun t ↦ Q.app (op ⦋m⦌) (t, s))
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)

end IsPointedPair

end InfinityCat.SectionKan
