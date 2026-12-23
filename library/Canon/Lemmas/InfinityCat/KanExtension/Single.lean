import Canon.Lemmas.InfinityCat.KanExtension.Extension

/-!
# Extension of relative left Kan extensions at one time

The extension theorem on the nerve of `Q × [0]`, read on the nerve of `Q`: a map given on the
chains in a class `Y` and on a part closed under cones extends to the whole nerve as soon as it
has colimit cones at the objects outside `Y` (Lurie, *Higher topos theory*, Lemma 4.3.2.13).

## Main definitions and results

* `InfinityCat.KanExtension.cone`: the cone spanned by a chain in `Q`.
* `InfinityCat.KanExtension.exists_extension_single`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {Y : Q → Prop} {r : ℕ}

variable (Y) in
/-- The cone spanned by a chain: the objects of `Y` over its first object, then the chain. -/
def cone (x : ComposableArrows Q r) : Join (Below Y (x.obj 0)) (Fin (r + 1)) ⥤ Q :=
  coneFunctor Y (x ⋙ Prod.sectL Q (0 : Fin (0 + 1))) ⋙ CategoryTheory.Prod.fst _ _

variable (Q) in
/-- Every chain at the single time is given by its component. -/
theorem comp_fst_comp_sectL (π : ComposableArrows (Q × Fin (0 + 1)) r) :
    (π ⋙ CategoryTheory.Prod.fst _ _) ⋙ Prod.sectL Q (0 : Fin (0 + 1)) = π :=
  CategoryTheory.Functor.ext (fun _ ↦ Prod.ext rfl (Subsingleton.elim (α := Fin 1) _ _))
    fun _ _ h ↦ ((Arrow.mk_eq_mk_iff _ _).1 (Stair.arrow_ext
      (f := ((π ⋙ CategoryTheory.Prod.fst _ _) ⋙ Prod.sectL Q (0 : Fin (0 + 1))).map h)
      (g := π.map h) rfl (Subsingleton.elim (α := Fin 1) _ _)
      (Subsingleton.elim (α := Fin 1) _ _))).2.2

variable {X S : SSet.{max u v}} {q : X ⟶ S}

/-- **Existence of relative left Kan extensions.** -/
theorem exists_extension_single [InnerFibration q] (R : (nerve Q).Subcomplex)
    (hY : ∀ {d : ℕ} (x : ComposableArrows Q d), (∀ i, Y (x.obj i)) →
      (x : (nerve Q) _⦋d⦌) ∈ R.obj (op ⦋d⦌))
    (hclosed : ∀ (r : ℕ) (x : ComposableArrows Q r), ¬ Y (x.obj 0) →
      (x : (nerve Q) _⦋r⦌) ∈ R.obj (op ⦋r⦌) → Subcomplex.range (nerveMap (cone Y x)) ≤ R)
    (f : (R : SSet.{max u v}) ⟶ X) (v : nerve Q ⟶ S) (hfv : f ≫ q = R.ι ≫ v)
    (hcone : ∀ b : Q, ¬ Y b → ∃ F : nerve (Join (Below Y b) (Fin 1)) ⟶ X,
      F ≫ q = nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ v ∧ NerveCone.IsColimitOver q F ∧
        ∀ d x (hx : (nerveMap (cone Y (ComposableArrows.mk₀ b))).app d x ∈ R.obj d),
          F.app d x = f.app d ⟨_, hx⟩) :
    ∃ G : nerve Q ⟶ X, R.ι ≫ G = f ∧ G ≫ q = v ∧
      ∀ b : Q, ¬ Y b →
        NerveCone.IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ G) := by
  let φ : nerve (Q × Fin (0 + 1)) ⟶ nerve Q := nerveMap (CategoryTheory.Prod.fst _ _)
  have hsect : ∀ (d : SimplexCategoryᵒᵖ) (x : (nerve (Q × Fin (0 + 1))).obj d),
      (nerveMap (Prod.sectL Q (0 : Fin (0 + 1)))).app d (φ.app d x) = x :=
    fun d x ↦ comp_fst_comp_sectL Q x
  let R' := R.preimage φ
  let f' : (R' : SSet.{max u v}) ⟶ X :=
    Subcomplex.lift (R'.ι ≫ φ) (by rintro d _ ⟨x, rfl⟩; exact x.2) ≫ f
  have hconeEq : ∀ {r : ℕ} (π : ComposableArrows (Q × Fin (0 + 1)) r),
      (coneFunctor Y π ⋙ CategoryTheory.Prod.fst _ _) =
        (cone Y (π ⋙ CategoryTheory.Prod.fst _ _) : Join (Below Y (π.obj 0).1) _ ⥤ Q) := fun π ↦ by
    refine CategoryTheory.Functor.hext (fun a ↦ ?_) fun a b h ↦ ?_
    · rcases a with a | a <;> rfl
    · cases h <;> rfl
  obtain ⟨G, hG, hGv, hGc⟩ := exists_extension (R := R') (q := q)
    ⟨fun x hx ↦ hY (x ⋙ CategoryTheory.Prod.fst _ _) hx,
      fun x l hl ↦ absurd (Subsingleton.elim (α := Fin 1) _ _) (hl 0),
      fun y a b h ↦ absurd h.2.1 (by
        rw [Subsingleton.elim (α := Fin 1) (y.obj b).2 (y.obj a.castSucc.castSucc).2]
        exact lt_irrefl _)⟩
    (fun r π hπ hπR ↦ by
      rintro d _ ⟨x, rfl⟩
      change (nerveMap (coneFunctor Y π ⋙ CategoryTheory.Prod.fst _ _)).app d x ∈ R.obj d
      rw [hconeEq]
      exact hclosed r (π ⋙ CategoryTheory.Prod.fst _ _) hπ.1 hπR d ⟨x, rfl⟩)
    f' (φ ≫ v) (by rw [Category.assoc, hfv]; rfl)
    (fun π hπ ↦ by
      obtain ⟨F, hFv, hF, hFf⟩ := hcone (π.obj 0).1 hπ.1
      have e : coneFunctor Y π ⋙ CategoryTheory.Prod.fst _ _ =
          (cone Y (ComposableArrows.mk₀ (π.obj 0).1) : Join (Below Y (π.obj 0).1) _ ⥤ Q) :=
        CategoryTheory.Functor.hext (fun a ↦ by
          rcases a with a | a
          · rfl
          · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
            rfl) fun a b h ↦ by
          cases h with
          | left a b g => rfl
          | right a b g =>
            obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
            obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
            exact heq_of_eq (congrArg (fun h : π.obj 0 ⟶ π.obj 0 ↦ h.1)
              ((congrArg π.map (Subsingleton.elim g (𝟙 0))).trans (π.map_id 0)))
          | edge c d =>
            obtain rfl : d = 0 := Subsingleton.elim (α := Fin 1) _ _
            exact heq_of_eq (congrArg (c.hom ≫ ·) (congrArg (fun h : π.obj 0 ⟶ π.obj 0 ↦ h.1)
              (π.map_id 0)))
      refine ⟨F, ?_, hF, fun d x hx ↦ ?_⟩
      · rw [hFv, ← e]; rfl
      · have hx' : (nerveMap (cone Y (ComposableArrows.mk₀ (π.obj 0).1))).app d x ∈ R.obj d := by
          rw [← e]; exact hx
        exact (hFf d x hx').trans (congrArg (f.app d) (Subtype.ext
          (congrArg (fun E : Join (Below Y (π.obj 0).1) (Fin 1) ⥤ Q ↦
            (nerveMap E).app d x) e.symm))))
  refine ⟨nerveMap (Prod.sectL Q (0 : Fin (0 + 1))) ≫ G, ?_, ?_, fun b hb ↦ ?_⟩
  · ext d x
    exact congrArg (fun ψ ↦ ψ.app d (⟨(nerveMap (Prod.sectL Q (0 : Fin (0 + 1)))).app d x.1,
      x.2⟩ : (R' : SSet.{max u v}).obj d)) hG
  · rw [Category.assoc, hGv]; rfl
  · have e : nerveMap (coneFunctor Y (ComposableArrows.mk₀ b ⋙ Prod.sectL Q (0 : Fin (0 + 1)))) ≫
        G = nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫
          nerveMap (Prod.sectL Q (0 : Fin (0 + 1))) ≫ G := by
      ext d x
      exact congrArg (G.app d) (hsect d _).symm
    exact Eq.mp (congrArg (NerveCone.IsColimitOver q) e)
      (hGc (ComposableArrows.mk₀ b ⋙ Prod.sectL Q (0 : Fin (0 + 1))) ⟨hb, rfl⟩)

end InfinityCat.KanExtension
