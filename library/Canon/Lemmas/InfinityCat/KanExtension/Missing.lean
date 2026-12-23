import Canon.Lemmas.InfinityCat.KanExtension.Extension

/-!
# The chains missing a time, with further given chains

In the nerve of `Q × [k]` the chains missing a time, those in a class `Y`, and further chains
closed under removing the upper end of a flat stair form a part that is closed under stairs and
cones.  It is the part on which the extension theorem for relative Kan extensions is used.

## Main definitions and results

* `InfinityCat.KanExtension.missing`, `InfinityCat.KanExtension.within`
* `InfinityCat.KanExtension.isStairClosed_sup`, `InfinityCat.KanExtension.isConeClosed_sup`
* `InfinityCat.exists_glue_pair`: maps that agree on an intersection glue.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.Stair

namespace InfinityCat

/-- Maps on two simplicial subsets that agree on their intersection glue. -/
theorem exists_glue_pair {N X S : SSet.{u}} (A B : N.Subcomplex) (f : (A : SSet.{u}) ⟶ X)
    (g : (B : SSet.{u}) ⟶ X) (p : X ⟶ S) (v : N ⟶ S) (hf : f ≫ p = A.ι ≫ v)
    (hg : g ≫ p = B.ι ≫ v)
    (h : ∀ d x (hA : x ∈ A.obj d) (hB : x ∈ B.obj d), g.app d ⟨x, hB⟩ = f.app d ⟨x, hA⟩) :
    ∃ F : ((A ⊔ B : N.Subcomplex) : SSet.{u}) ⟶ X, Subcomplex.homOfLE le_sup_left ≫ F = f ∧
      Subcomplex.homOfLE le_sup_right ≫ F = g ∧ F ≫ p = (A ⊔ B).ι ≫ v := by
  obtain ⟨F, hFf, hFg, hFv⟩ := exists_glue_family A (fun _ : Unit ↦ B.ι) f (fun _ ↦ g) p v hf
    (fun _ ↦ hg) (fun _ d x hx ↦ h d x.1 hx x.2)
    (fun i i' d x x' _ e ↦ by obtain rfl : x = x' := Subtype.ext e; rfl)
  have hle : A ⊔ B ≤ A ⊔ ⨆ _ : Unit, Subcomplex.range B.ι :=
    sup_le_sup le_rfl fun d x hx ↦ (le_iSup (fun _ : Unit ↦ Subcomplex.range B.ι) ()) d
      ⟨⟨x, hx⟩, rfl⟩
  refine ⟨Subcomplex.homOfLE hle ≫ F, ?_, ?_, ?_⟩
  · rw [← hFf]; rfl
  · rw [← hFg ()]; rfl
  · rw [Category.assoc, hFv]; rfl

namespace KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {Y : Q → Prop} {k : ℕ}

variable (Q k) in
/-- The chains missing a time. -/
def missing : (nerve (Q × Fin (k + 1))).Subcomplex where
  obj _ := {x | ∃ l, ∀ i, ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 ≠ l}
  map _ _ hx := ⟨hx.choose, fun _ ↦ hx.choose_spec _⟩

variable (k Y) in
/-- The chains in a class of objects. -/
def within : (nerve (Q × Fin (k + 1))).Subcomplex where
  obj _ := {x | ∀ i, Y ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).1}
  map _ _ hx _ := hx _

variable (E : (nerve (Q × Fin (k + 1))).Subcomplex)

/-- The chains missing a time, those in `Y` and further ones closed under stairs are closed under
stairs. -/
theorem isStairClosed_sup
    (hE : ∀ {n : ℕ} (y : ComposableArrows (Q × Fin (k + 1)) (n + 2)) (a : Fin (n + 1))
      (b : Fin (n + 3)), IsStair Y y a.castSucc b → IsFlat y a.castSucc →
      ((nerve (Q × Fin (k + 1))).δ a.succ.castSucc y) ∈ E.obj (op ⦋n + 1⦌) →
        (y : (nerve (Q × Fin (k + 1))) _⦋n + 2⦌) ∈ E.obj (op ⦋n + 2⦌)) :
    IsStairClosed Y (missing Q k ⊔ within Y k ⊔ E) where
  mem_of_forall x hx := Or.inl (Or.inr hx)
  mem_of_missing x l hl := Or.inl (Or.inl ⟨l, hl⟩)
  mem_of_face y a b h hf hy := by
    rcases hy with (⟨l, hl⟩ | hY) | hy
    · refine Or.inl (Or.inl ⟨l, fun i e ↦ ?_⟩)
      by_cases hi : i = a.succ.castSucc
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := b) (y := a.succ.castSucc)
          (h.succ_lt hf).ne'
        refine hl j ?_
        change (y.obj (a.succ.castSucc.succAbove j)).2 = l
        rw [hj, ← e, hi, ← h.2.2]
        rfl
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
        refine hl j ?_
        change (y.obj (a.succ.castSucc.succAbove j)).2 = l
        rw [hj, e]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := b) (y := a.succ.castSucc)
        (h.succ_lt hf).ne'
      refine absurd ?_ h.1.1
      have : Y (y.obj (a.succ.castSucc.succAbove j)).1 := hY j
      rwa [hj] at this
    · exact Or.inr (hE y a b h hf hy)

/-- The chains missing a time, those in `Y` and further ones are closed under cones, if those
further ones that start at an outside object of time `0` miss a time. -/
theorem isConeClosed_sup
    (hE : ∀ (r : ℕ) (π : ComposableArrows (Q × Fin (k + 1)) r), IsStart Y π →
      (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ E.obj (op ⦋r⦌) →
        (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ (missing Q k).obj (op ⦋r⦌)) :
    IsConeClosed Y (missing Q k ⊔ within Y k ⊔ E) := by
  intro r π hπ hπR
  obtain ⟨l, hl⟩ : (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ (missing Q k).obj (op ⦋r⦌) := by
    rcases hπR with (h | h) | h
    exacts [h, absurd (h 0) hπ.1, hE r π hπ h]
  rintro d _ ⟨x, rfl⟩
  refine Or.inl (Or.inl ⟨l, fun i ↦ ?_⟩)
  change ((coneFunctor Y π).obj ((x : ComposableArrows _ _).obj i)).2 ≠ l
  rcases (x : ComposableArrows _ _).obj i with a | a
  · exact fun e ↦ hl 0 (hπ.2.trans e)
  · exact hl a

end KanExtension

end InfinityCat
