import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CommutativeModules.InitialFamily
import Canon.Lemmas.InfinityCat.KanExtension.ColimitRetract

/-!
# Families of modules over one algebra, and forgetting labels

If the chain of pointed sets hits every point and the algebras are constant, forgetting the
labels turns a family of modules into an admissible extension of it: an inert arrow that keeps
the labels changes the position only between null maps, where the family is the algebra.  So a
transport has colimit cones relative to the initial part among the semi-inert maps themselves.

## Main results

* `InfinityCat.LabelledSemiInert.isAdmissible_forget`
* `InfinityCat.LabelledSemiInert.isColimitOver_cone_of_isTransport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.KanExtension

namespace InfinityCat

/-- If a composite and its first map are inert, so is the second. -/
theorem FinPtd.IsInert.of_comp {a b c : FinPtd.{u}} {f : a ⟶ b} {g : b ⟶ c}
    (hf : FinPtd.IsInert f) (hfg : FinPtd.IsInert (f ≫ g)) : FinPtd.IsInert g := by
  intro p
  obtain ⟨i, hi, huniq⟩ := hfg p
  obtain ⟨j, hj, hjp⟩ := Option.bind_eq_some_iff.1 hi
  refine ⟨j, hjp, fun j' hj' ↦ ?_⟩
  obtain ⟨i', hi', -⟩ := hf j'
  obtain rfl : i' = i := huniq i' (by
    change (f i').bind g = some p
    rw [hi']
    exact hj')
  exact Option.some.inj (hi'.symm.trans hj)

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- Over a constant algebra the algebras' part is the algebra at the targets. -/
theorem SemiInertOver.algebraPart_const {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    SemiInertOver.algebraPart (σ := σ) (SSet.const A) =
      SemiInertOver.target σ ≫ algebraSection q A := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rfl

/-- The maps at the position `0` and the null ones. -/
def SemiInertOver.IsStartPart {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} (a : SemiInertOver σ) :
    Prop :=
  SemiInertOver.lev a = 0 ∨ SemiInertOver.IsNull a

namespace LabelledSemiInert

variable {σ : ComposableArrows FinPtd.{u} 1}

/-- An inert arrow that keeps the labels and raises the position ends at a null map, if the
chain hits every point. -/
theorem isNull_of_isInertHom
    (hsurj : ∀ {i j : Fin 2} (f : i ⟶ j) t, ∃ s, σ.map f s = some t)
    {a b : LabelledSemiInert σ} (g : a ⟶ b) (hg : IsInertHom g)
    (hab : SemiInertOver.lev a.base ≠ SemiInertOver.lev b.base) :
    SemiInertOver.IsNull b.base := by
  intro t
  obtain ⟨i, hi⟩ := hsurj g.toHom.hom.left t
  have hw : σ.map g.toHom.hom.left ≫ b.base.obj.hom = a.base.obj.hom ≫ g.toHom.hom.right :=
    g.toHom.hom.w
  have e := congrFun hw i
  change (σ.map g.toHom.hom.left i).bind b.base.obj.hom =
    (a.base.obj.hom i).bind g.toHom.hom.right at e
  rw [hi] at e
  change b.base.obj.hom t = _ at e
  rw [e]
  by_contra h
  obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨z, hz, hzz'⟩ := Option.bind_eq_some_iff.1 hz'
  refine hab (le_antisymm (leOfHom g.toHom.hom.left) ?_)
  rw [← a.label_eq_of_mem_image i z hz, hg.2 z z' hzz']
  exact b.lev_le_label z'

/-- **Forgetting the labels is admissible** for a family over constant algebras, if the chain
hits every point. -/
theorem isAdmissible_forget [InnerFibration q]
    (hsurj : ∀ {i j : Fin 2} (f : i ⟶ j) t, ∃ s, σ.map f s = some t)
    {G : nerve (SemiInertOver σ) ⟶ C} (hG : SemiInertOver.IsInertPreserving σ q G)
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    (hnull : ∀ m (z : (nerve (SemiInertOver σ)).obj m),
      (∀ t, SemiInertOver.IsNull ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) →
        G.app m z = (SemiInertOver.algebraPart (σ := σ) (SSet.const A)).app m z) :
    IsAdmissible q (nerveMap (forget σ) ≫ G) := by
  refine ⟨by rw [Category.assoc, hG.1]; rfl, fun a b g hg ↦ ?_⟩
  have hval : (nerveMap (forget σ) ≫ G).app _ (nerve.edgeMk g).edge =
      G.app _ (nerve.edgeMk g.toHom).edge :=
    congrArg (G.app _) (nerveMap_app_mk₁ (forget σ) g)
  rw [hval]
  by_cases hab : SemiInertOver.lev a.base = SemiInertOver.lev b.base
  · exact hG.2 a.base b.base g.toHom hab hg.1
  obtain ⟨s, hs, -⟩ := SemiInertOver.existsUnique_forgetImage a.base
    (isNull_of_isInertHom hsurj g hg hab) g.toHom
  let t : (nerve (SemiInertOver σ)) _⦋2⦌ :=
    ComposableArrows.mk₂ (SemiInertOver.toForgetImage a.base) s
  have h₂ : IsCoCartesianEdge q (C.δ 2 (G.app _ t)) := by
    rw [← SSet.δ_naturality_apply, nerve.δ₂_mk₂_eq]
    exact hG.2 _ _ _ rfl (FinPtd.isInert_toKeep _)
  have h₀ : IsCoCartesianEdge q (C.δ 0 (G.app _ t)) := by
    rw [← SSet.δ_naturality_apply, nerve.δ₀_mk₂_eq]
    refine (congrArg (IsCoCartesianEdge q) ((hnull _ _ fun l ↦ match l with
      | 0 => fun _ ↦ rfl
      | 1 => isNull_of_isInertHom hsurj g hg hab).trans (congrArg
        (fun φ : nerve (SemiInertOver σ) ⟶ C ↦ φ.app (op ⦋1⦌) (ComposableArrows.mk₁ s))
        (SemiInertOver.algebraPart_const A)))).mpr ?_
    refine ((isOperadMap_algebraSection q A).2 _ ⟨?_, isCoCartesianEdge_id _⟩).2
    refine FinPtd.IsInert.of_comp (f := (SemiInertOver.toForgetImage a.base).hom.right)
      (FinPtd.isInert_toKeep _) ?_
    exact (congrArg (fun f : a.base ⟶ b.base ↦ FinPtd.IsInert f.hom.right) hs).mpr hg.1
  have h₁ := IsCoCartesianEdge.comp_triangle (q := q) ‹InnerFibration q› (G.app _ t) h₂ h₀
  rw [← SSet.δ_naturality_apply, nerve.δ₁_mk₂_eq, hs] at h₁
  exact h₁

/-- The objects of the initial part over a labelled map, without their labels. -/
def forgetBelow (c : SemiInertOver σ) :
    Below IsInitialPart ((ofSemiInert σ).obj c) ⥤
      Below SemiInertOver.IsStartPart c where
  obj a := CostructuredArrow.mk (S := ObjectProperty.ι SemiInertOver.IsStartPart)
    (Y := (⟨a.left.obj.base, a.left.property⟩ :
      ObjectProperty.FullSubcategory SemiInertOver.IsStartPart)) a.hom.toHom
  map f := CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom.toHom)
    (congrArg Hom.toHom (CostructuredArrow.w f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The objects over a semi-inert map with the constant labels. -/
def labelBelow (c : SemiInertOver σ) :
    Below SemiInertOver.IsStartPart c ⥤
      Below IsInitialPart ((ofSemiInert σ).obj c) where
  obj a := CostructuredArrow.mk (S := ObjectProperty.ι IsInitialPart)
    (Y := (⟨(ofSemiInert σ).obj a.left.obj, a.left.property⟩ :
      ObjectProperty.FullSubcategory (IsInitialPart (σ := σ)))) ((ofSemiInert σ).map a.hom)
  map f := CostructuredArrow.homMk (ObjectProperty.homMk ((ofSemiInert σ).map f.left.hom))
    (hom_ext (congrArg (fun φ : _ ⟶ c ↦ φ) (CostructuredArrow.w f)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetting the constant labels changes nothing. -/
theorem labelBelow_comp_forgetBelow (c : SemiInertOver σ) :
    labelBelow c ⋙ forgetBelow c = 𝟭 _ :=
  rfl

/-- **A transport over constant algebras has colimit cones among the semi-inert maps.** -/
theorem isColimitOver_cone_of_isTransport [InnerFibration q]
    (hsurj : ∀ {i j : Fin 2} (f : i ⟶ j) t, ∃ s, σ.map f s = some t)
    {G : nerve (SemiInertOver σ) ⟶ C} (hG : SemiInertOver.IsInertPreserving σ q G)
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    (hnull : ∀ m (z : (nerve (SemiInertOver σ)).obj m),
      (∀ t, SemiInertOver.IsNull ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) →
        G.app m z = (SemiInertOver.algebraPart (σ := σ) (SSet.const A)).app m z)
    (ht : IsTransport q G) (c : SemiInertOver σ)
    (hc : ¬ SemiInertOver.IsStartPart c) :
    NerveCone.IsColimitOver q (nerveMap (KanExtension.cone
      SemiInertOver.IsStartPart
      (ComposableArrows.mk₀ c)) ≫ G) := by
  have h := ht _ (isAdmissible_forget hsurj hG A hnull)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl) ((ofSemiInert σ).obj c) hc
  refine NerveCone.IsColimitOver.of_section (forgetBelow c) (labelBelow c)
    (labelBelow_comp_forgetBelow c) ?_
  have e : KanExtension.cone IsInitialPart (ComposableArrows.mk₀ ((ofSemiInert σ).obj c)) ⋙
      forget σ = Join.mapPair (forgetBelow c) (𝟭 (Fin 1)) ⋙ KanExtension.cone
        SemiInertOver.IsStartPart
        (ComposableArrows.mk₀ c) := by
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
    · rcases x with a | j
      · rfl
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
        rfl
    · cases f with
      | left => rfl
      | right i j f =>
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
      | edge a j =>
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl
  have e' : nerveMap (KanExtension.cone IsInitialPart
      (ComposableArrows.mk₀ ((ofSemiInert σ).obj c))) ≫ nerveMap (forget σ) ≫ G =
      nerveMap (Join.mapPair (forgetBelow c) (𝟭 (Fin 1))) ≫ nerveMap (KanExtension.cone
        SemiInertOver.IsStartPart (ComposableArrows.mk₀ c)) ≫ G :=
    congrArg (fun Φ ↦ nerveMap Φ ≫ G) e
  exact (congrArg (NerveCone.IsColimitOver q) e').mp h

end LabelledSemiInert

end InfinityCat
