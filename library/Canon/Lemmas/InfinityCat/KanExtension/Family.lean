import Canon.Lemmas.InfinityCat.KanExtension.Slices

/-!
# Families of left Kan extensions through a right Kan extended part

Let `Y` and `P` be classes of objects of `Q`, and suppose a map is given on a part of the chains
of `Q × [k]` in `P`, with those missing a time and those also in `Y`.  If its slices are extended
to `Q` by right Kan extensions over `q`, and the first one is a left Kan extension from `Y`, then
it extends to all chains in `P`: first to the chains missing a time, then to those in `Y` by
right Kan extension, then to all of `Q × [k]` by left Kan extension.  For `Q` the labelled
semi-inert maps this fills horns on transports of modules (compare Lurie, *Higher algebra*,
Theorem 3.4.4.3).

## Main results

* `InfinityCat.KanExtension.exists_extension_within`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.Stair

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {P Y : Q → Prop} {k : ℕ}

/-- With more than one time, a slice misses a time. -/
theorem slice_mem_missing (hk : 0 < k) (t : Fin (k + 1)) (d : SimplexCategoryᵒᵖ)
    (x : (nerve Q).obj d) : (slice Q t).app d x ∈ (missing Q k).obj d := by
  have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨l, hl⟩ := exists_ne t
  exact ⟨l, fun _ e ↦ hl e.symm⟩

/-- Arrows of a full subcategory with the same underlying arrow are equal. -/
theorem fullSubcategory_arrow_ext {A B A' B' : ObjectProperty.FullSubcategory Y} {α : A ⟶ B}
    {β : A' ⟶ B'} (h : Arrow.mk α.hom = Arrow.mk β.hom) : Arrow.mk α = Arrow.mk β := by
  obtain rfl : A = A' := ObjectProperty.FullSubcategory.ext (congrArg Comma.left h)
  obtain rfl : B = B' := ObjectProperty.FullSubcategory.ext (congrArg Comma.right h)
  exact congrArg Arrow.mk (ObjectProperty.hom_ext _ (Arrow.mk_injective _ _ h))

variable {X S : SSet.{max u v}} {q : X ⟶ S}

/-- **Extension to all chains in `P`.** -/
theorem exists_extension_within [InnerFibration q] (hk : 0 < k)
    (E : (nerve (Q × Fin (k + 1))).Subcomplex) (hEP : E ≤ within P k)
    (hmissing : missing Q k ⊓ within P k ≤ E) (hPY : within P k ⊓ within Y k ≤ E)
    (hstair : ∀ {n : ℕ} (y : ComposableArrows (Q × Fin (k + 1)) (n + 2)) (a : Fin (n + 1))
      (b : Fin (n + 3)), IsStair Y y a.castSucc b → IsFlat y a.castSucc →
      ((nerve (Q × Fin (k + 1))).δ a.succ.castSucc y) ∈ E.obj (op ⦋n + 1⦌) →
        (y : (nerve (Q × Fin (k + 1))) _⦋n + 2⦌) ∈ E.obj (op ⦋n + 2⦌))
    (hstart : ∀ (r : ℕ) (π : ComposableArrows (Q × Fin (k + 1)) r), IsStart Y π →
      (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ E.obj (op ⦋r⦌) →
        (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ (missing Q k).obj (op ⦋r⦌))
    (h : (E : SSet.{max u v}) ⟶ X) (v : nerve (Q × Fin (k + 1)) ⟶ S) (hhv : h ≫ q = E.ι ≫ v)
    (F : Fin (k + 1) → (nerve Q ⟶ X)) (hFv : ∀ t, F t ≫ q = slice Q t ≫ v)
    (hF : ∀ t, IsRightKanExtension q P (F t))
    (hFY : IsRightKanExtension q (fun a : ObjectProperty.FullSubcategory Y ↦ P a.obj)
      (nerveMap (ObjectProperty.ι Y) ≫ F (Fin.rev 0)))
    (hcolim : ∀ b, ¬ Y b →
      NerveCone.IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ F 0))
    (hFh : ∀ t d (x : (nerve Q).obj d) (hx : (slice Q t).app d x ∈ E.obj d),
      h.app d ⟨_, hx⟩ = (F t).app d x) :
    ∃ G : (within P k : SSet.{max u v}) ⟶ X,
      Subcomplex.homOfLE hEP ≫ G = h ∧ G ≫ q = (within P k).ι ≫ v := by
  classical
  -- the chains missing a time
  obtain ⟨g, hgf, hgv, hgF⟩ := exists_extension_missing (q := q) (P := P)
    (Subcomplex.homOfLE hmissing ≫ h) v (by rw [Category.assoc, hhv]; rfl) F hFv hF
    fun t d x hx ↦ hFh t d x (hmissing d hx)
  obtain ⟨gE, hgEg, hgEh, hgEv⟩ := exists_glue_pair (missing Q k) E g h q v hgv hhv
    fun d x hA hB ↦ ((congrArg (fun ψ ↦ ψ.app d ⟨x, ⟨hA, hEP d hB⟩⟩) hgf).trans rfl).symm
  -- the chains in `Y`
  let YQ := ObjectProperty.FullSubcategory Y
  let Y' : YQᵒᵖ → Prop := fun a ↦ P a.unop.obj
  let ψ : nerve (YQ × Fin (k + 1)) ⟶ nerve (Q × Fin (k + 1)) :=
    nerveMap ((ObjectProperty.ι Y).prod (𝟭 _))
  let R := (missing Q k ⊔ E).preimage ψ
  have hRrev : reverseSubcomplex (reverseTime YQ k) R =
      missing YQᵒᵖ k ⊔ within Y' k ⊔ ⊥ := by
    rw [sup_bot_eq]
    ext d x
    let c : ComposableArrows (YQᵒᵖ × Fin (k + 1)) d.unop.len := x
    constructor
    · rintro (⟨l, hl⟩ | hP)
      · refine Or.inl ⟨l.rev, fun i e ↦ hl i.rev ?_⟩
        change ((c.obj i.rev.rev).2).rev = l
        rw [Fin.rev_rev, e, Fin.rev_rev]
      · refine Or.inr fun i ↦ ?_
        have h : P (c.obj i.rev.rev).1.unop.obj := hEP _ hP i.rev
        rwa [Fin.rev_rev] at h
    · rintro (⟨l, hl⟩ | hP)
      · exact Or.inl ⟨l.rev, fun i e ↦ hl i.rev (Fin.rev_injective e)⟩
      · exact Or.inr (hPY _ ⟨fun i ↦ hP i.rev, fun i ↦ (c.obj i.rev).1.unop.property⟩)
  obtain ⟨GY, hGY, hGYv, -⟩ := exists_extension_dual (q := q) (Y := Y') (R := R)
    (hRrev ▸ isStairClosed_sup ⊥ fun y a b _ _ h ↦ h.elim)
    (hRrev ▸ isConeClosed_sup ⊥ fun r π _ h ↦ h.elim)
    (Subcomplex.lift (R.ι ≫ ψ) (by rintro d _ ⟨y, rfl⟩; exact y.2) ≫ gE) (ψ ≫ v)
    (by rw [Category.assoc, hgEv]; rfl)
    (fun π hπ ↦ by
      refine ⟨nerveMap (cone Y' (ComposableArrows.mk₀ (π.obj 0).1)) ≫
        dual (𝟭 YQᵒᵖ) (nerveMap (ObjectProperty.ι Y) ≫ F (Fin.rev 0)), ?_, hFY _ hπ.1,
        fun d x hx ↦ ?_⟩
      · ext d x
        refine congrArg opObjEquiv.symm ((congrArg (fun φ ↦ φ.app _
          ((nerveMap (ObjectProperty.ι Y)).app _ (opObjEquiv ((nerveReverseAlong (𝟭 YQᵒᵖ)).app d
            ((nerveMap (cone Y' (ComposableArrows.mk₀ (π.obj 0).1))).app d x)))))
          (hFv (Fin.rev 0))).trans ?_)
        exact congrArg (fun c ↦ v.app _ (ψ.app _ c))
          (reversed_coneFunctor (P := fun a : YQ ↦ P a.obj) π hπ.2 d x).symm
      · refine congrArg opObjEquiv.symm ?_
        let c := (nerveMap (ObjectProperty.ι Y)).app _ (opObjEquiv
          ((nerveReverseAlong (𝟭 YQᵒᵖ)).app d ((nerveMap (cone Y'
            (ComposableArrows.mk₀ (π.obj 0).1))).app d x)))
        have e : ψ.app _ (opObjEquiv ((nerveReverseAlong (reverseTime YQ k)).app d
            ((nerveMap (coneFunctor Y' π)).app d x))) = (slice Q (Fin.rev 0)).app _ c :=
          congrArg (ψ.app _) (reversed_coneFunctor (P := fun a : YQ ↦ P a.obj) π hπ.2 d x)
        have hc := slice_mem_missing hk (Fin.rev 0) _ c
        refine Eq.trans ?_ (congrArg (gE.app _)
          (Subtype.ext e.symm : (⟨_, Or.inl hc⟩ : ((missing Q k ⊔ E :
            (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}).obj _) = _))
        exact ((congrArg (fun φ ↦ φ.app _ ⟨_, hc⟩) hgEg).trans (hgF _ _ c hc)).symm)
  -- the given part of the extension to everything
  obtain ⟨gR, hgRA, hgRY, hgRv⟩ := exists_glue_family (missing Q k ⊔ E) (fun _ : Unit ↦ ψ) gE
    (fun _ ↦ GY) q v hgEv (fun _ ↦ hGYv)
    (fun _ d x hx ↦ congrArg (fun φ ↦ φ.app d ⟨x, hx⟩) hGY)
    (fun _ _ d x x' _ e ↦ by
      let c : ComposableArrows (YQ × Fin (k + 1)) d.unop.len := x
      let c' : ComposableArrows (YQ × Fin (k + 1)) d.unop.len := x'
      obtain rfl : x = x' := by
        have hobj : ∀ i, c.obj i = c'.obj i := fun i ↦ Prod.ext (ObjectProperty.FullSubcategory.ext
          (congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) d.unop.len ↦ (z.obj i).1) e))
          (congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) d.unop.len ↦ (z.obj i).2) e)
        refine chain_ext (fun i ↦ congrArg Prod.snd (hobj i)) fun i j g ↦ ?_
        have h := congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) d.unop.len ↦
          Arrow.mk (z.map g).1) e
        exact fullSubcategory_arrow_ext h
      rfl)
  have hle : missing Q k ⊔ within Y k ⊔ E ≤
      (missing Q k ⊔ E) ⊔ ⨆ _ : Unit, Subcomplex.range ψ := by
    refine sup_le (sup_le (le_sup_left.trans le_sup_left) fun d x hx ↦ ?_)
      (le_sup_right.trans le_sup_left)
    let c : ComposableArrows (Q × Fin (k + 1)) d.unop.len := x
    refine Or.inr ((le_iSup (fun _ : Unit ↦ Subcomplex.range ψ) ()) d ⟨Functor.prod'
      (ObjectProperty.lift Y (c ⋙ CategoryTheory.Prod.fst _ _) hx)
      (c ⋙ CategoryTheory.Prod.snd _ _), ?_⟩)
    exact chain_ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl
  obtain ⟨G, hG, hGv, -⟩ := exists_extension (q := q) (Y := Y)
    (isStairClosed_sup E hstair) (isConeClosed_sup E hstart) (Subcomplex.homOfLE hle ≫ gR) v
    (by rw [Category.assoc, hgRv]; rfl)
    (fun π hπ ↦ by
      refine ⟨nerveMap (cone Y (ComposableArrows.mk₀ (π.obj 0).1)) ≫ F 0, ?_, hcolim _ hπ.1,
        fun d x hx ↦ ?_⟩
      · rw [coneFunctor_zero π hπ.2, Category.assoc, hFv]; rfl
      · let c := (nerveMap (cone Y (ComposableArrows.mk₀ (π.obj 0).1))).app d x
        have e : (nerveMap (coneFunctor Y π)).app d x = (slice Q 0).app d c := by
          rw [coneFunctor_zero π hπ.2]; rfl
        have hc := slice_mem_missing hk 0 d c
        refine Eq.trans ?_ (congrArg ((Subcomplex.homOfLE hle ≫ gR).app d)
          (Subtype.ext e.symm : (⟨_, Or.inl (Or.inl hc)⟩ : ((missing Q k ⊔ within Y k ⊔ E :
            (nerve (Q × Fin (k + 1))).Subcomplex) : SSet.{max u v}).obj d) = _))
        exact (((congrArg (fun φ ↦ φ.app d ⟨_, Or.inl hc⟩) hgRA).trans
          (congrArg (fun φ ↦ φ.app d ⟨_, hc⟩) hgEg)).trans (hgF _ _ c hc)).symm)
  refine ⟨(within P k).ι ≫ G, ?_, by rw [Category.assoc, hGv]⟩
  ext d x
  exact (congrArg (fun φ ↦ φ.app d ⟨x.1, Or.inr x.2⟩) hG).trans
    ((congrArg (fun φ ↦ φ.app d ⟨x.1, Or.inr x.2⟩) hgRA).trans
      (congrArg (fun φ ↦ φ.app d x) hgEh))

end InfinityCat.KanExtension
