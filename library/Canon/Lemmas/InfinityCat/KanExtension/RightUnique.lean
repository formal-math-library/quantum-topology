import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.IntervalHomotopy
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.KanExtension.Slices

/-!
# Right Kan extensions over a map are unique up to invertible homotopy

Two right Kan extensions over `q` with the same values on the chains in `P` are the ends of a
homotopy with invertible components: such a homotopy exists in both directions, and the
composites are compared with the constant one on the chains of `Q × [2]` (Lurie, *Higher topos
theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.KanExtension.exists_extension_of_faces`
* `InfinityCat.KanExtension.exists_invertible_homotopy`,
  `InfinityCat.KanExtension.exists_invertible_homotopy_within`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {P : Q → Prop} {k : ℕ}

/-- The cone of the objects of `P` under an outside object, in both forms. -/
theorem outsideCone_eq_cone (b : Qᵒᵖ) :
    outsideCone (fun a : Qᵒᵖ ↦ P a.unop) b =
      cone (fun a : Qᵒᵖ ↦ P a.unop) (ComposableArrows.mk₀ b) := by
  rw [outsideCone, coneFunctor_zero _ rfl]
  rfl

/-- A chain at a single time lies in the slice. -/
theorem eq_slice {t : Fin (k + 1)} {d : SimplexCategoryᵒᵖ} {x : (nerve (Q × Fin (k + 1))).obj d}
    (h : ∀ i, ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 = t) :
    x = (slice Q t).app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x) :=
  chain_ext h fun _ _ _ ↦ rfl

/-- The edge of an object between two times. -/
abbrev timeEdge (a : Q) {s t : Fin (k + 1)} (h : s ≤ t) : (nerve (Q × Fin (k + 1))) _⦋1⦌ :=
  ComposableArrows.mk₁ (Prod.mkHom (𝟙 a) (homOfLE h) : (a, s) ⟶ (a, t))

variable {X S : SSet.{max u v}} {q : X ⟶ S} {v : nerve Q ⟶ S}

open Classical in
/-- **Extension from the faces.**  Maps on the chains missing each time that agree with each
other, and with a map on the chains in `P`, extend to all chains if the map at the last time is
a right Kan extension. -/
theorem exists_extension_of_faces [InnerFibration q] (hk : k ≠ 0) (F G₀ : nerve Q ⟶ X)
    (g : Fin (k + 1) → (nerve (Q × Fin (k + 1)) ⟶ X))
    (hFv : F ≫ q = v) (hgv : ∀ l, g l ≫ q = nerveMap (CategoryTheory.Prod.fst _ _) ≫ v)
    (hgP : ∀ l d (x : (nerve (Q × Fin (k + 1))).obj d), x ∈ (within P k).obj d →
      (g l).app d x = F.app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x))
    (hgg : ∀ l m d (x : (nerve (Q × Fin (k + 1))).obj d),
      (∀ i, ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 ≠ l) →
      (∀ i, ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 ≠ m) →
        (g l).app d x = (g m).app d x)
    (hlast : ∀ d y, (g 0).app d ((slice Q (Fin.last k)).app d y) = G₀.app d y)
    (hG₀ : IsRightKanExtension q P G₀) :
    ∃ Φ : nerve (Q × Fin (k + 1)) ⟶ X, Φ ≫ q = nerveMap (CategoryTheory.Prod.fst _ _) ≫ v ∧
      (∀ d x, x ∈ (within P k).obj d →
        Φ.app d x = F.app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x)) ∧
      ∀ l d x, (∀ i, ((x : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 ≠ l) →
        Φ.app d x = (g l).app d x := by
  let R := boundaryPart (fun a : Qᵒᵖ ↦ P a.unop) k
  let fst' : nerve (Q × Fin (k + 1)) ⟶ nerve Q := nerveMap (CategoryTheory.Prod.fst _ _)
  let val : ∀ d, (R : SSet.{max u v}).obj d → X.obj d := fun d x ↦
    if h : x.1 ∈ (within P k).obj d then F.app d (fst'.app d x.1) else
      (g (Or.resolve_left x.2 h).choose).app d x.1
  have hvalP : ∀ d (x : (R : SSet.{max u v}).obj d), x.1 ∈ (within P k).obj d →
      val d x = F.app d (fst'.app d x.1) := fun d x h ↦ dif_pos h
  have hval : ∀ l d (x : (R : SSet.{max u v}).obj d),
      (∀ i, ((x.1 : ComposableArrows (Q × Fin (k + 1)) _).obj i).2 ≠ l) →
        val d x = (g l).app d x.1 := fun l d x hl ↦ by
    by_cases h : x.1 ∈ (within P k).obj d
    · rw [hvalP d x h, hgP l d x.1 h]
    · exact (dif_neg h).trans (hgg _ _ d x.1 (Or.resolve_left x.2 h).choose_spec hl)
  let f : (R : SSet.{max u v}) ⟶ X :=
    { app := fun d ↦ ↾(val d)
      naturality := fun d d' θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        change val d' ((R : SSet.{max u v}).map θ x) = X.map θ (val d x)
        rcases x.2 with h | ⟨l, hl⟩
        · rw [hvalP d x h, hvalP d' ((R : SSet.{max u v}).map θ x) ((within P k).map θ h :)]
          exact NatTrans.naturality_apply (fst' ≫ F) θ x.1
        · rw [hval l d x hl, hval l d' ((R : SSet.{max u v}).map θ x) fun i ↦ hl _]
          exact NatTrans.naturality_apply (g l) θ x.1 }
  have hfv : f ≫ q = R.ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ v := by
    ext d x
    change q.app d (val d x) = _
    rcases x.2 with h | ⟨l, hl⟩
    · rw [hvalP d x h]
      exact congrArg (fun φ : nerve Q ⟶ S ↦ φ.app d (fst'.app d x.1)) hFv
    · rw [hval l d x hl]
      exact congrArg (fun φ : nerve (Q × Fin (k + 1)) ⟶ S ↦ φ.app d x.1) (hgv l)
  obtain ⟨Φ, hΦ, hΦv⟩ := exists_boundaryPart_extension hk f hfv G₀
    (fun d y hy ↦ (hval 0 d ⟨_, hy⟩ fun i e ↦ hk (congrArg Fin.val
      (show Fin.last k = 0 from e))).trans (hlast d y))
    (fun b hb ↦ by rw [outsideCone_eq_cone]; exact hG₀ b hb)
  refine ⟨Φ, hΦv, fun d x h ↦ ?_, fun l d x hl ↦ ?_⟩
  · exact (congrArg (fun φ ↦ φ.app d (⟨x, Or.inl h⟩ : (R : SSet.{max u v}).obj d)) hΦ).trans
      (hvalP d ⟨x, Or.inl h⟩ h)
  · exact (congrArg (fun φ ↦ φ.app d (⟨x, Or.inr ⟨l, hl⟩⟩ : (R : SSet.{max u v}).obj d)) hΦ).trans
      (hval l d ⟨x, Or.inr ⟨l, hl⟩⟩ hl)

/-- A homotopy from one map to another with the same values on the chains in `P`. -/
theorem exists_homotopy_times [InnerFibration q] {F F' : nerve Q ⟶ X} (hFv : F ≫ q = v)
    (hF'v : F' ≫ q = v) (hF' : IsRightKanExtension q P F')
    (heq : ∀ d (x : (nerve Q).obj d),
      (∀ i, P ((x : ComposableArrows Q _).obj i)) → F.app d x = F'.app d x) :
    ∃ Φ : nerve (Q × Fin (1 + 1)) ⟶ X,
      Φ ≫ q = nerveMap (CategoryTheory.Prod.fst _ _) ≫ v ∧
        (∀ d x, x ∈ (within P 1).obj d →
          Φ.app d x = F.app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x)) ∧
        (∀ d y, Φ.app d ((slice Q 0).app d y) = F.app d y) ∧
        ∀ d y, Φ.app d ((slice Q 1).app d y) = F'.app d y := by
  let g : Fin (1 + 1) → (nerve (Q × Fin (1 + 1)) ⟶ X) :=
    ![nerveMap (CategoryTheory.Prod.fst _ _) ≫ F', nerveMap (CategoryTheory.Prod.fst _ _) ≫ F]
  obtain ⟨Φ, hΦv, hΦP, hΦ⟩ := exists_extension_of_faces (q := q) (P := P) one_ne_zero F F' g hFv
    (Fin.forall_fin_two.2 ⟨by simp [g, hF'v], by simp [g, hFv]⟩)
    (Fin.forall_fin_two.2 ⟨fun d x h ↦ (heq d _ fun i ↦ h i).symm, fun d x _ ↦ rfl⟩)
    (fun l m d x hl hm ↦ by
      obtain rfl : l = m := by
        have h := hl 0
        have h' := hm 0
        generalize ((x : ComposableArrows (Q × Fin (1 + 1)) _).obj 0).2 = t at h h'
        omega
      rfl)
    (fun d y ↦ rfl) hF'
  exact ⟨Φ, hΦv, hΦP,
    fun d y ↦ hΦ 1 d _ fun i e ↦ (show (0 : Fin (1 + 1)) ≠ 1 by decide) e,
    fun d y ↦ hΦ 0 d _ fun i e ↦ (show (1 : Fin (1 + 1)) ≠ 0 by decide) e⟩

/-- Keeping the given times apart and identifying the one missed with a neighbour. -/
abbrev collapseTimes (r : Fin (2 + 1) →o Fin (1 + 1)) :
    nerve (Q × Fin (2 + 1)) ⟶ nerve (Q × Fin (1 + 1)) :=
  nerveMap ((𝟭 Q).prod r.monotone.functor)

/-- Two homotopies in opposite directions compose to the constant one. -/
theorem exists_triangle [InnerFibration q] {F F' : nerve Q ⟶ X} (hFv : F ≫ q = v)
    (hF : IsRightKanExtension q P F) (Φ Φ' : nerve (Q × Fin (1 + 1)) ⟶ X)
    (hΦv : Φ ≫ q = nerveMap (CategoryTheory.Prod.fst _ _) ≫ v)
    (hΦ'v : Φ' ≫ q = nerveMap (CategoryTheory.Prod.fst _ _) ≫ v)
    (hΦP : ∀ d x, x ∈ (within P 1).obj d →
      Φ.app d x = F.app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x))
    (hΦ'P : ∀ d x, x ∈ (within P 1).obj d →
      Φ'.app d x = F.app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x))
    (hΦ₀ : ∀ d y, Φ.app d ((slice Q 0).app d y) = F.app d y)
    (hΦ₁ : ∀ d y, Φ.app d ((slice Q 1).app d y) = F'.app d y)
    (hΦ'₀ : ∀ d y, Φ'.app d ((slice Q 0).app d y) = F'.app d y)
    (hΦ'₁ : ∀ d y, Φ'.app d ((slice Q 1).app d y) = F.app d y) (a : Q) :
    ∃ z : X _⦋2⦌, X.δ 2 z = Φ.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1)))) ∧
      X.δ 0 z = Φ'.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1)))) ∧
      X.δ 1 z = X.σ 0 (F.app _ (nerveEquiv.symm a)) := by
  let r₀ : Fin (2 + 1) →o Fin (1 + 1) := ⟨![0, 0, 1], by decide⟩
  let r₂ : Fin (2 + 1) →o Fin (1 + 1) := ⟨![0, 1, 1], by decide⟩
  let fst' : nerve (Q × Fin (2 + 1)) ⟶ nerve Q := nerveMap (CategoryTheory.Prod.fst _ _)
  let g : Fin (2 + 1) → (nerve (Q × Fin (2 + 1)) ⟶ X) :=
    ![collapseTimes r₀ ≫ Φ', fst' ≫ F, collapseTimes r₂ ≫ Φ]
  have h01 : ∀ d (x : (nerve (Q × Fin (2 + 1))).obj d),
      (∀ i, ((x : ComposableArrows (Q × Fin (2 + 1)) _).obj i).2 = 2) →
        (g 0).app d x = (g 1).app d x := fun d x h ↦ by
    rw [eq_slice h]
    exact hΦ'₁ d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x)
  have h12 : ∀ d (x : (nerve (Q × Fin (2 + 1))).obj d),
      (∀ i, ((x : ComposableArrows (Q × Fin (2 + 1)) _).obj i).2 = 0) →
        (g 1).app d x = (g 2).app d x := fun d x h ↦ by
    rw [eq_slice h]
    exact (hΦ₀ d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x)).symm
  have h02 : ∀ d (x : (nerve (Q × Fin (2 + 1))).obj d),
      (∀ i, ((x : ComposableArrows (Q × Fin (2 + 1)) _).obj i).2 = 1) →
        (g 0).app d x = (g 2).app d x := fun d x h ↦ by
    rw [eq_slice h]
    exact (hΦ'₀ d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x)).trans
      (hΦ₁ d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x)).symm
  obtain ⟨Ψ, -, -, hΨ⟩ := exists_extension_of_faces (q := q) (P := P) two_ne_zero F F g hFv
    (fun l ↦ by
      fin_cases l
      · exact (Category.assoc _ _ _).trans (congrArg (collapseTimes r₀ ≫ ·) hΦ'v)
      · exact (Category.assoc _ _ _).trans (congrArg (fst' ≫ ·) hFv)
      · exact (Category.assoc _ _ _).trans (congrArg (collapseTimes r₂ ≫ ·) hΦv))
    (fun l d x hx ↦ by
      fin_cases l
      · exact hΦ'P d _ fun i ↦ hx i
      · rfl
      · exact hΦP d _ fun i ↦ hx i)
    (fun l m d x hl hm ↦ by
      have key : ∀ t : Fin (2 + 1), (t ≠ 0 → t ≠ 1 → t = 2) ∧ (t ≠ 0 → t ≠ 2 → t = 1) ∧
        (t ≠ 1 → t ≠ 2 → t = 0) := by decide
      fin_cases l <;> fin_cases m
      · rfl
      · exact h01 d x fun i ↦ (key _).1 (hl i) (hm i)
      · exact h02 d x fun i ↦ (key _).2.1 (hl i) (hm i)
      · exact (h01 d x fun i ↦ (key _).1 (hm i) (hl i)).symm
      · rfl
      · exact h12 d x fun i ↦ (key _).2.2 (hl i) (hm i)
      · exact (h02 d x fun i ↦ (key _).2.1 (hm i) (hl i)).symm
      · exact (h12 d x fun i ↦ (key _).2.2 (hm i) (hl i)).symm
      · rfl)
    (fun d y ↦ hΦ'₁ d y) hF
  let c : (nerve (Q × Fin (2 + 1))) _⦋2⦌ :=
    ComposableArrows.mk₂ (Prod.mkHom (𝟙 a) (homOfLE (by decide)) : (a, (0 : Fin 3)) ⟶ (a, 1))
      (Prod.mkHom (𝟙 a) (homOfLE (by decide)) : (a, (1 : Fin 3)) ⟶ (a, 2))
  refine ⟨Ψ.app _ c, ?_, ?_, ?_⟩
  · rw [← SSet.δ_naturality_apply, nerve.δ₂_mk₂_eq]
    refine (hΨ 2 _ _ (Fin.forall_fin_two.2
      ⟨fun e ↦ absurd e (show (0 : Fin 3) ≠ 2 by decide),
        fun e ↦ absurd e (show (1 : Fin 3) ≠ 2 by decide)⟩)).trans ?_
    exact congrArg (Φ.app _) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · rw [← SSet.δ_naturality_apply, nerve.δ₀_mk₂_eq]
    refine (hΨ 0 _ _ (Fin.forall_fin_two.2
      ⟨fun e ↦ absurd e (show (1 : Fin 3) ≠ 0 by decide),
        fun e ↦ absurd e (show (2 : Fin 3) ≠ 0 by decide)⟩)).trans ?_
    exact congrArg (Φ'.app _) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · rw [← SSet.δ_naturality_apply, nerve.δ₁_mk₂_eq]
    refine (hΨ 1 _ _ (Fin.forall_fin_two.2
      ⟨fun e ↦ absurd e (show (0 : Fin 3) ≠ 1 by decide),
        fun e ↦ absurd e (show (2 : Fin 3) ≠ 1 by decide)⟩)).trans ?_
    refine (congrArg (F.app _) ?_).trans (σ_naturality_apply F 0 (nerveEquiv.symm a))
    refine Eq.trans (b := ComposableArrows.mk₁ (𝟙 a)) ?_ (nerve.σ₀_mk₀_eq a).symm
    exact ComposableArrows.ext₁ rfl rfl (by
      change 𝟙 a ≫ 𝟙 a = 𝟙 a ≫ 𝟙 a ≫ 𝟙 a
      simp only [Category.comp_id])

/-- **Right Kan extensions are unique.**  Two with the same values on the chains in `P` are the
ends of a homotopy with invertible components which is constant on these chains. -/
theorem exists_invertible_homotopy_within [InnerFibration q] {F F' : nerve Q ⟶ X}
    (hFv : F ≫ q = v) (hF'v : F' ≫ q = v) (hF : IsRightKanExtension q P F)
    (hF' : IsRightKanExtension q P F')
    (heq : ∀ d (x : (nerve Q).obj d),
      (∀ i, P ((x : ComposableArrows Q _).obj i)) → F.app d x = F'.app d x) :
    ∃ H : Δ[1] ⊗ nerve Q ⟶ X, atEnd 0 H = F ∧ atEnd 1 H = F' ∧ H ≫ q = snd _ _ ≫ v ∧
      (∀ a, Nonempty (Edge.mk' (component H a)).InvStruct) ∧
      ∀ d t (x : (nerve Q).obj d), (∀ i, P ((x : ComposableArrows Q _).obj i)) →
        H.app d (t, x) = F.app d x := by
  obtain ⟨Φ, hΦv, hΦP, hΦ₀, hΦ₁⟩ := exists_homotopy_times hFv hF'v hF' heq
  obtain ⟨Φ', hΦ'v, hΦ'P, hΦ'₀, hΦ'₁⟩ := exists_homotopy_times hF'v hFv hF
    fun d x h ↦ (heq d x h).symm
  have hP : ∀ d x, x ∈ (within P 1).obj d →
      Φ'.app d x = F.app d ((nerveMap (CategoryTheory.Prod.fst _ _)).app d x) :=
    fun d x h ↦ (hΦ'P d x h).trans (heq d _ fun i ↦ h i).symm
  let J : Δ[1] ⊗ nerve Q ⟶ nerve (Q × Fin (1 + 1)) :=
    lift (snd _ _) (fst _ _) ≫ timesJoin Q 1
  have hJ : ∀ (ε : Fin 2) d y,
      (atEnd ε J).app d y = (slice Q ε).app d y := fun ε d y ↦ by
    refine chain_ext (fun _ ↦ rfl) fun i j h ↦ ?_
    rfl
  refine ⟨J ≫ Φ, ?_, ?_, ?_, fun v₀ ↦ ?_, fun d t x hx ↦ hΦP d _ hx⟩
  · ext d y
    exact (congrArg (Φ.app d) (hJ 0 d y)).trans (hΦ₀ d y)
  · ext d y
    exact (congrArg (Φ.app d) (hJ 1 d y)).trans (hΦ₁ d y)
  · rw [Category.assoc, hΦv]
    ext d ⟨s, y⟩
    rfl
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v₀
  have e : component (J ≫ Φ) (nerveEquiv.symm a) =
      Φ.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1)))) := by
    change SSet.yonedaEquiv ((_ ≫ J) ≫ Φ) = _
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (Φ.app _) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [e]
  obtain ⟨z, hz₂, hz₀, hz₁⟩ :=
    exists_triangle hFv hF Φ Φ' hΦv hΦ'v hΦP hP hΦ₀ hΦ₁ hΦ'₀ hΦ'₁ a
  obtain ⟨z', hz'₂, hz'₀, hz'₁⟩ := exists_triangle hF'v hF' Φ' Φ hΦ'v hΦv hΦ'P
    (fun d x h ↦ (hΦP d x h).trans (heq d _ fun i ↦ h i)) hΦ'₀ hΦ'₁ hΦ₀ hΦ₁ a
  have hsrc : ∀ (Θ : nerve (Q × Fin (1 + 1)) ⟶ X) (ε : Fin 2) (G : nerve Q ⟶ X),
      (∀ d y, Θ.app d ((slice Q ε).app d y) = G.app d y) →
      X.δ (Fin.rev ε) (Θ.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1))))) =
        G.app (op ⦋0⦌) (nerveEquiv.symm a) := fun Θ ε G h ↦ by
    rw [← SSet.δ_naturality_apply]
    refine (congrArg (Θ.app _) ?_).trans (h _ _)
    fin_cases ε <;> exact ComposableArrows.ext₀ rfl
  let e₁ : Edge (F.app _ (nerveEquiv.symm a)) (F'.app _ (nerveEquiv.symm a)) :=
    Edge.mk (Φ.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1))))) (hsrc Φ 0 F hΦ₀)
      (hsrc Φ 1 F' hΦ₁)
  let e₂ : Edge (F'.app _ (nerveEquiv.symm a)) (F.app _ (nerveEquiv.symm a)) :=
    Edge.mk (Φ'.app _ (timeEdge a (Fin.zero_le (1 : Fin (1 + 1))))) (hsrc Φ' 0 F' hΦ'₀)
      (hsrc Φ' 1 F hΦ'₁)
  have I : e₁.InvStruct :=
    { inv := e₂
      homInvId := Edge.CompStruct.mk z hz₂ hz₀ hz₁
      invHomId := Edge.CompStruct.mk z' hz'₂ hz'₀ hz'₁ }
  exact ⟨I.ofEq rfl⟩

/-- Two right Kan extensions with the same values on the chains in `P` are the ends of a homotopy
with invertible components. -/
theorem exists_invertible_homotopy [InnerFibration q] {F F' : nerve Q ⟶ X} (hFv : F ≫ q = v)
    (hF'v : F' ≫ q = v) (hF : IsRightKanExtension q P F) (hF' : IsRightKanExtension q P F')
    (heq : ∀ d (x : (nerve Q).obj d),
      (∀ i, P ((x : ComposableArrows Q _).obj i)) → F.app d x = F'.app d x) :
    ∃ H : Δ[1] ⊗ nerve Q ⟶ X, atEnd 0 H = F ∧ atEnd 1 H = F' ∧ H ≫ q = snd _ _ ≫ v ∧
      ∀ a, Nonempty (Edge.mk' (component H a)).InvStruct := by
  obtain ⟨H, h₀, h₁, hv, hi, -⟩ := exists_invertible_homotopy_within hFv hF'v hF hF' heq
  exact ⟨H, h₀, h₁, hv, hi⟩

end InfinityCat.KanExtension
