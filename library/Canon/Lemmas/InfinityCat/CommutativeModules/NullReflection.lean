import Canon.Lemmas.InfinityCat.CommutativeModules.Horn
import Canon.Lemmas.InfinityCat.CommutativeModules.Keep
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing

/-!
# The null maps are reflective among semi-inert maps

Forgetting the points in the image turns a semi-inert map into a null map, initially among the
arrows to null maps.  Hence in the part of a horn of module families the maps at the position `0`
and the null maps are reached by an inner anodyne extension: the values at arrows from them to
null maps are forced.

## Main definitions and results

* `InfinityCat.SemiInertOver.hasReflections_isNull`
* `InfinityCat.SemiInertOver.innerAnodyneExtensions_hornInitialPart`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace SemiInertOver

variable {n k : ℕ} {σ : ComposableArrows FinPtd.{u} n}

/-- The null map obtained by forgetting the image. -/
noncomputable def forgetImage (a : SemiInertOver σ) : SemiInertOver σ :=
  ⟨{ left := a.obj.left, right := FinPtd.keepObj (fun z ↦ ∀ i, a.obj.hom i ≠ some z), hom := fun _ ↦ none },
    FinPtd.IsNull.isSemiInert fun _ ↦ rfl⟩

/-- The image is forgotten. -/
theorem comp_toKeep (a : SemiInertOver σ) :
    a.obj.hom ≫ FinPtd.toKeep (fun z ↦ ∀ i, a.obj.hom i ≠ some z) = fun _ ↦ none := by
  funext i
  change (a.obj.hom i).bind _ = none
  cases h : a.obj.hom i with
  | none => rfl
  | some z => exact FinPtd.toKeep_of_not (fun z ↦ ∀ j, a.obj.hom j ≠ some z) fun hz ↦ hz i h

/-- The arrow to it. -/
noncomputable def toForgetImage (a : SemiInertOver σ) : a ⟶ forgetImage a :=
  ObjectProperty.homMk
    { left := 𝟙 _
      right := FinPtd.toKeep _
      w := ((congrArg (· ≫ _) (σ.map_id _)).trans (Category.id_comp _)).trans
        (comp_toKeep a).symm }

/-- Forgetting the image is a reflection among the null maps. -/
theorem existsUnique_forgetImage (a : SemiInertOver σ) {c : SemiInertOver σ} (hc : IsNull c)
    (g : a ⟶ c) : ∃! s : forgetImage a ⟶ c, toForgetImage a ≫ s = g := by
  have hw : σ.map g.hom.left ≫ c.obj.hom = a.obj.hom ≫ g.hom.right := g.hom.w
  have hnull : σ.map g.hom.left ≫ c.obj.hom = fun _ ↦ none := by
    funext i
    change ((σ.map g.hom.left) i).bind c.obj.hom = none
    cases (σ.map g.hom.left) i with
    | none => rfl
    | some y => exact hc y
  obtain ⟨t, ht, huniq⟩ := FinPtd.existsUnique_toKeep (fun z ↦ ∀ i, a.obj.hom i ≠ some z)
    g.hom.right fun z hz ↦ by
      obtain ⟨i, hi⟩ := not_forall_not.1 hz
      have h := congrFun (hw.symm.trans hnull) i
      change (a.obj.hom i).bind g.hom.right = none at h
      rwa [hi] at h
  refine ⟨ObjectProperty.homMk
    { left := g.hom.left
      right := t
      w := by
        refine hnull.trans ?_
        funext i
        rfl },
    ObjectProperty.hom_ext _ (CommaMorphism.ext (Category.id_comp _) ht), fun s hs ↦ ?_⟩
  refine ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) ?_)
  exact huniq _ (congrArg (fun f : a ⟶ c ↦ f.hom.right) hs)

/-- Null maps with times are reflective among semi-inert maps with times. -/
theorem hasReflections_isNull :
    Reflective.HasReflections (fun a : SemiInertOver σ × Fin (k + 1) ↦ IsNull a.1) := by
  intro a _
  refine ⟨(forgetImage a.1, a.2), Prod.mkHom (toForgetImage a.1) (𝟙 _), fun _ ↦ rfl, ?_⟩
  intro c hc g
  obtain ⟨s, hs, huniq⟩ := existsUnique_forgetImage a.1 hc g.1
  exact ⟨Prod.mkHom s g.2, Prod.ext hs (Subsingleton.elim _ _),
    fun t ht ↦ Prod.ext (huniq _ (congrArg Prod.fst ht)) (Subsingleton.elim _ _)⟩

/-- A reflection among null maps keeps the position and the time. -/
theorem eq_of_isReflection {a z : SemiInertOver σ × Fin (k + 1)} {f : a ⟶ z}
    (hf : Reflective.IsReflection (fun a : SemiInertOver σ × Fin (k + 1) ↦ IsNull a.1) f) :
    lev z.1 = lev a.1 ∧ z.2 = a.2 := by
  obtain ⟨s, -⟩ := hf.existsUnique (z' := (forgetImage a.1, a.2)) (fun _ ↦ rfl)
    (Prod.mkHom (toForgetImage a.1) (𝟙 _))
  exact ⟨le_antisymm (leOfHom s.1.hom.left) (leOfHom f.1.hom.left),
    le_antisymm (leOfHom s.2) (leOfHom f.2)⟩

variable {σ : ComposableArrows FinPtd.{u} 1}

/-- In the part of a horn, the maps at the position `0` and the null ones are reached by an inner
anodyne extension. -/
theorem innerAnodyneExtensions_hornInitialPart :
    innerAnodyneExtensions
      (Subcomplex.homOfLE (le_sup_left : hornPart σ k ≤ hornInitialPart σ k)) := by
  let Z : SemiInertOver σ × Fin (k + 1) → Prop := fun a ↦ IsNull a.1
  let hZ : Reflective.HasReflections Z := hasReflections_isNull
  have hcases : ∀ {m : ℕ} (y : ComposableArrows (SemiInertOver σ × Fin (k + 1)) (m + 1))
      (b : Fin (m + 1)), Reflective.IsReflected hZ y b → ∀ i, ∃ j,
      (lev (y.obj i).1 = lev (y.obj (b.succ.succAbove j)).1 ∧
        (y.obj i).2 = (y.obj (b.succ.succAbove j)).2) ∧
          (IsNull (y.obj (b.succ.succAbove j)).1 → IsNull (y.obj i).1) := by
    intro m y b ⟨hb, h⟩ i
    by_cases hi : i = b.succ
    · subst hi
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := b.castSucc) (y := b.succ)
        Fin.castSucc_lt_succ.ne
      refine ⟨j, ?_, fun hj' ↦ absurd ?_ hb.1⟩
      · have e : y.obj b.succ = _ := congrArg Comma.right h
        rw [hj, e]
        exact eq_of_isReflection (hZ.isReflection _ hb.1)
      · rwa [hj] at hj'
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, ⟨rfl, rfl⟩, id⟩
  have hhorn : ∀ {m : ℕ} (y : ComposableArrows (SemiInertOver σ × Fin (k + 1)) (m + 1))
      (b : Fin (m + 1)), Reflective.IsReflected hZ y b →
      (nerve _).δ b.succ y ∈ (hornPart σ k).obj (op ⦋m⦌) →
        (y : (nerve (SemiInertOver σ × Fin (k + 1))) _⦋m + 1⦌) ∈
          (hornPart σ k).obj (op ⦋m + 1⦌) := by
    intro m y b hy hf
    rcases hf with ⟨t, ht⟩ | hnull
    · refine Or.inl ⟨t, fun i hi e ↦ ?_⟩
      obtain ⟨j, ⟨h₁, h₂⟩, -⟩ := hcases y b hy i
      exact ht j (h₁.symm.trans hi) (h₂.symm.trans e)
    · refine Or.inr fun i ↦ ?_
      obtain ⟨j, -, h₃⟩ := hcases y b hy i
      exact h₃ (hnull j)
  have hR : Reflective.IsReflectClosed hZ (hornPart σ k) (hornInitialPart σ k) :=
    { le := le_sup_left
      mem_of_forall := fun x _ h ↦ Or.inr h
      mem_of_last := fun x hx hlast ↦ by
        rcases hx with h | h
        · exact h
        refine Or.inl ⟨0, fun i hi ↦ absurd ?_ hi.not_lt⟩
        have h₀ : lev (x.obj (Fin.last _)).1 = 0 := (h (Fin.last _)).resolve_right hlast
        exact ((leOfHom (x.map (homOfLE (Fin.le_last i))).1.hom.left).trans h₀.le).trans_lt
          Fin.zero_lt_one
      mem_ambient_of_face := fun y b hy hf ↦ by
        rcases hf with hf | hf
        · exact Or.inl (hhorn y b hy hf)
        refine Or.inr fun i ↦ ?_
        obtain ⟨j, ⟨h₁, -⟩, h₃⟩ := hcases y b hy i
        exact (hf j).imp h₁.trans h₃
      mem_of_face := fun y b hy hf ↦ hhorn y b hy hf }
  let D := hornInitialPart σ k
  let e : ((Reflective.base (hornPart σ k) D : (D : SSet.{u}).Subcomplex) : SSet.{u}) ≅
      (hornPart σ k : SSet.{u}) :=
    { hom := { app := fun d ↦ ↾fun y ↦ ⟨y.1.1, y.2⟩ }
      inv := { app := fun d ↦ ↾fun x ↦ ⟨⟨x.1, Or.inl x.2⟩, x.2⟩ } }
  refine (innerAnodyneExtensions.arrow_mk_iso_iff ?_).1 (Reflective.innerAnodyneExtensions_base hR)
  exact Arrow.isoMk e (Iso.refl _) rfl

end SemiInertOver

end InfinityCat
