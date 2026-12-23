import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.KanExtension.Family

/-!
# Transports of module families fill horns over their edge

Over the degenerate simplex on one step of a chain of pointed finite sets, a semi-inert map is
one over the step with a time, the time being `0` at the start of the step.  A family given on
the chains that leave out some time at the end of the step, and on null maps, extends to all of
them if its first edge is a transport.  This is the lifting property that makes transports
coCartesian (compare Lurie, *Higher algebra*, Theorem 3.4.4.3).

## Main definitions and results

* `InfinityCat.SemiInertOver.hornPart`, `InfinityCat.SemiInertOver.hornInitialPart`
* `InfinityCat.SemiInertOver.exists_extension_hornPart`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MorphismProperty

namespace InfinityCat.SemiInertOver

variable (σ : ComposableArrows FinPtd.{u} 1) (k : ℕ)

/-- The chains with times that leave out a time at the position `1`, and those of null maps. -/
def hornPart : (nerve (SemiInertOver σ × Fin (k + 1))).Subcomplex where
  obj _ := {x | (∃ t, ∀ i, lev ((x : ComposableArrows (SemiInertOver σ × Fin (k + 1)) _).obj i).1
      = 1 → ((x : ComposableArrows (SemiInertOver σ × Fin (k + 1)) _).obj i).2 ≠ t) ∨
    ∀ i, IsNull ((x : ComposableArrows (SemiInertOver σ × Fin (k + 1)) _).obj i).1}
  map _ _ hx := hx.imp (fun ⟨t, ht⟩ ↦ ⟨t, fun _ ↦ ht _⟩) fun h _ ↦ h _

/-- The same together with the chains in the initial part: at position `0` or null. -/
def hornInitialPart : (nerve (SemiInertOver σ × Fin (k + 1))).Subcomplex :=
  hornPart σ k ⊔ KanExtension.within (fun a : SemiInertOver σ ↦ lev a = 0 ∨ IsNull a) k

variable {σ k}

/-- With more than one time, a slice is in the part of a horn. -/
theorem slice_mem_hornPart (hk : 0 < k) (t : Fin (k + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (nerve (SemiInertOver σ)).obj d) :
    (KanExtension.slice _ t).app d x ∈ (hornPart σ k).obj d :=
  have ⟨l, hl⟩ := KanExtension.slice_mem_missing hk t d x
  Or.inl ⟨l, fun i _ ↦ hl i⟩

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

open LabelledSemiInert in
/-- **Horn filling for transports.**  The hypotheses say that admissible maps exist and are right
Kan extensions from the pure part, also within the initial part, and that the initial part is
reached by an inner anodyne extension. -/
theorem exists_extension_hornPart [InnerFibration q] (hk : 0 < k)
    (hkan : ∀ F : nerve (LabelledSemiInert σ) ⟶ C, LabelledSemiInert.IsAdmissible q F →
      KanExtension.IsRightKanExtension q IsPure F ∧
        KanExtension.IsRightKanExtension q
          (fun a : ObjectProperty.FullSubcategory (IsInitialPart (σ := σ)) ↦ IsPure a.obj)
          (nerveMap (ObjectProperty.ι _) ≫ F))
    (hext : ∀ G : nerve (SemiInertOver σ) ⟶ C, IsInertPreserving σ q G →
      ∃ F, LabelledSemiInert.IsAdmissible q F ∧ nerveMap (ofSemiInert σ) ≫ F = G)
    (hinit : innerAnodyneExtensions
      (Subcomplex.homOfLE (le_sup_left : hornPart σ k ≤ hornInitialPart σ k)))
    (h : (hornPart σ k : SSet.{u}) ⟶ C)
    (hhv : h ≫ q = (hornPart σ k).ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ target σ)
    (hinert : ∀ t, IsInertPreserving σ q
      (Subcomplex.lift (KanExtension.slice _ t)
        (by rintro d _ ⟨x, rfl⟩; exact slice_mem_hornPart hk t d x) ≫ h))
    (htr : LabelledSemiInert.IsTransport q
      (Subcomplex.lift (KanExtension.slice _ 0)
        (by rintro d _ ⟨x, rfl⟩; exact slice_mem_hornPart hk 0 d x) ≫ h)) :
    ∃ G : nerve (SemiInertOver σ × Fin (k + 1)) ⟶ C, (hornPart σ k).ι ≫ G = h ∧
      G ≫ q = nerveMap (CategoryTheory.Prod.fst _ _) ≫ target σ := by
  classical
  let D := hornInitialPart σ k
  have sq : CommSq h (Subcomplex.homOfLE (le_sup_left : hornPart σ k ≤ D)) q
      (D.ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ target σ) := ⟨hhv⟩
  have := hinit q (mem_innerFibrations q)
  let h' : (D : SSet.{u}) ⟶ C := sq.lift
  let ψ : nerve (LabelledSemiInert σ × Fin (k + 1)) ⟶ nerve (SemiInertOver σ × Fin (k + 1)) :=
    nerveMap ((forget σ).prod (𝟭 _))
  let P : LabelledSemiInert σ → Prop := IsPure
  let E := KanExtension.within P k ⊓ D.preimage ψ
  choose F hFa hFp using fun t ↦ hext _ (hinert t)
  obtain ⟨G, hG, hGv⟩ := KanExtension.exists_extension_within (q := q) (Y := IsInitialPart) hk E
    inf_le_left
    (fun d x hx ↦ ⟨hx.2, Or.inl (Or.inl ⟨hx.1.choose, fun i _ ↦ hx.1.choose_spec i⟩)⟩)
    (fun d x hx ↦ ⟨hx.1, Or.inr hx.2⟩)
    (fun {m} y a b hst hfl hy ↦ by
      have hb : ∃ j, a.succ.castSucc.succAbove j = b :=
        Fin.exists_succAbove_eq (hst.succ_lt hfl).ne'
      obtain ⟨j, hj⟩ := hb
      have hne : ∀ i, i ≠ a.succ.castSucc → ∃ l, a.succ.castSucc.succAbove l = i :=
        fun i hi ↦ Fin.exists_succAbove_eq hi
      have hflat : (y.obj a.succ.castSucc).1 = (y.obj a.castSucc.castSucc).1 :=
        congrArg Comma.right hfl
      have hlev : lev (y.obj b).1.base = 1 :=
        Fin.eq_one_of_ne_zero _ fun h ↦ hst.1.1 (Or.inl h)
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i = a.succ.castSucc
        · rw [hi, hflat]
          obtain ⟨l, hl⟩ := hne a.castSucc.castSucc (by simp [Fin.ext_iff])
          have : P (y.obj (a.succ.castSucc.succAbove l)).1 := hy.1 l
          rwa [hl] at this
        · obtain ⟨l, rfl⟩ := hne i hi
          exact hy.1 l
      rcases hy.2 with (⟨t, ht⟩ | hnull) | hini
      · refine Or.inl (Or.inl ⟨t, fun i hi e ↦ ?_⟩)
        by_cases hia : i = a.succ.castSucc
        · refine ht j ?_ ?_
          · change lev (y.obj (a.succ.castSucc.succAbove j)).1.base = 1
            rwa [hj]
          · change (y.obj (a.succ.castSucc.succAbove j)).2 = t
            rw [hj, ← hst.2.2]
            exact (congrArg (fun l ↦ (y.obj l).2) hia.symm).trans e
        · obtain ⟨l, rfl⟩ := hne i hia
          exact ht l hi e
      · refine absurd (Or.inr ?_) hst.1.1
        have : IsNull (y.obj (a.succ.castSucc.succAbove j)).1.base := hnull j
        rwa [hj] at this
      · refine absurd ?_ hst.1.1
        have : IsInitialPart (y.obj (a.succ.castSucc.succAbove j)).1 := hini j
        rwa [hj] at this)
    (fun r π hπ hπE ↦ by
      rcases hπE.2 with (⟨t, ht⟩ | hnull) | hini
      · refine ⟨t, fun i ↦ ht i ?_⟩
        refine Fin.eq_one_of_ne_zero _ fun h0 ↦ hπ.1 (Or.inl ?_)
        exact le_antisymm ((leOfHom (π.map (homOfLE (Fin.zero_le i))).1.toHom.hom.left).trans h0.le)
          (Fin.zero_le _)
      · exact absurd (Or.inr (hnull 0)) hπ.1
      · exact absurd (hini 0) hπ.1)
    (Subcomplex.lift (E.ι ≫ ψ) (by rintro d _ ⟨x, rfl⟩; exact x.2.2) ≫ h')
    (nerveMap (CategoryTheory.Prod.fst _ _) ≫ LabelledSemiInert.target σ)
    (by
      rw [Category.assoc, show h' ≫ q = _ from sq.fac_right]; rfl)
    F (fun t ↦ (hFa t).1) (fun t ↦ (hkan _ (hFa t)).1) ((hkan _ (hFa (Fin.rev 0))).2)
    (fun b hb ↦ htr (F 0) (hFa 0) (hFp 0) b hb)
    (fun t d x hx ↦ by
      let c : ComposableArrows (LabelledSemiInert σ) d.unop.len := x
      have hc : (c ⋙ forget σ) ⋙ ofSemiInert σ = c :=
        comp_forget_ofSemiInert c fun i ↦ hx.1 i
      refine Eq.trans ?_ (congrArg ((F t).app d) hc)
      refine Eq.trans ?_ (congrArg (fun φ ↦ φ.app d (c ⋙ forget σ)) (hFp t)).symm
      exact congrArg (fun φ ↦ φ.app d ⟨_, slice_mem_hornPart hk t d (c ⋙ forget σ)⟩) sq.fac_left)
  refine ⟨Subcomplex.lift (nerveMap ((ofSemiInert σ).prod (𝟭 _))) ?_ ≫ G, ?_, ?_⟩
  · rintro d _ ⟨x, rfl⟩ i z
    rfl
  · ext d x
    exact (congrArg (fun φ ↦ φ.app d (⟨(nerveMap ((ofSemiInert σ).prod (𝟭 _))).app d x.1,
      fun _ _ ↦ rfl, Or.inl x.2⟩ : (E : SSet.{u}).obj d)) hG).trans
        (congrArg (fun φ ↦ φ.app d x) sq.fac_left)
  · rw [Category.assoc, hGv]
    rfl

end InfinityCat.SemiInertOver
