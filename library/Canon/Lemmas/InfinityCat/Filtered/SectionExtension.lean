/-
Extension of lifts along a monomorphism of shapes, after raising an index.
-/
import Canon.Lemmas.InfinityCat.Filtered.Eventual

/-!
# Extending lifts after raising an index

Let `q : L ⟶ S` be a left fibration, let `j : D ⟶ W` be a monomorphism of shapes, and let
`z : W ⊗ T ⟶ S` be a family over `T` of diagrams of shape `W` whose restrictions to `D` are lifted
by `e : D ⊗ T ⟶ L`. The lifts of `z` that extend `e` form a left fibration over `T`. For
`T = B ⊗ N`, with `B` finite and `N` a simplicial set of indices, a lift over `B` at some index
exists as soon as a lift on the boundary of a simplex of `B` extends to the simplex after it has
been transported along some edge of `N`.

## Main definitions

* `SSet.Eventual.extensionSpace`: the lifts extending `e`, over the parameters.

## Main results

* `SSet.Eventual.leftFibrations_extensionBase`: they form a left fibration over the parameters.
* `SSet.Eventual.exists_extension_of_cells`: a lift exists at some index if cells can be filled.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

namespace SSet.Eventual

variable {L S D W T A A' B N : SSet.{u}} (q : L ⟶ S) (j : D ⟶ W) (z : W ⊗ T ⟶ S) (e : D ⊗ T ⟶ L)

/-- The lifts of `z` that extend `e`. -/
noncomputable abbrev extensionSpace : SSet.{u} :=
  pullback (lift ((ihom W).map q) ((pre j).app L)) (lift (curry z) (curry e))

/-- The parameter of a lift. -/
noncomputable def extensionBase : extensionSpace q j z e ⟶ T :=
  pullback.snd _ _

variable {q j z e}

/-- A family of lifts, as a map out of the product with the shape. -/
noncomputable def extensionEval (f : A ⟶ extensionSpace q j z e) : W ⊗ A ⟶ L :=
  uncurry (f ≫ pullback.fst _ _)

/-- A family of lifts lies over `z`. -/
lemma extensionEval_comp (f : A ⟶ extensionSpace q j z e) :
    extensionEval f ≫ q = W ◁ (f ≫ extensionBase q j z e) ≫ z := by
  have h : f ≫ pullback.fst _ _ ≫ (ihom W).map q = f ≫ pullback.snd _ _ ≫ curry z := by
    have h₀ := (f ≫= pullback.condition (f := lift ((ihom W).map q) ((pre j).app L))
      (g := lift (curry z) (curry e))) =≫ fst _ _
    simpa only [Category.assoc, lift_fst] using h₀
  rw [extensionEval, ← uncurry_natural_right, Category.assoc, h, ← Category.assoc,
    uncurry_natural_left, uncurry_curry]
  rfl

/-- A family of lifts extends `e`. -/
lemma extensionEval_restrict (f : A ⟶ extensionSpace q j z e) :
    j ▷ A ≫ extensionEval f = D ◁ (f ≫ extensionBase q j z e) ≫ e := by
  have h : f ≫ pullback.fst _ _ ≫ (pre j).app L = f ≫ pullback.snd _ _ ≫ curry e := by
    have h₀ := (f ≫= pullback.condition (f := lift ((ihom W).map q) ((pre j).app L))
      (g := lift (curry z) (curry e))) =≫ snd _ _
    simpa only [Category.assoc, lift_snd] using h₀
  rw [extensionEval, ← uncurry_pre_app, Category.assoc, h, ← Category.assoc,
    uncurry_natural_left, uncurry_curry]
  rfl

/-- Evaluation is natural. -/
@[reassoc]
lemma extensionEval_naturality (g : A' ⟶ A) (f : A ⟶ extensionSpace q j z e) :
    W ◁ g ≫ extensionEval f = extensionEval (g ≫ f) := by
  rw [extensionEval, extensionEval, ← uncurry_natural_left, Category.assoc]

/-- The family of lifts given by a map out of the product with the shape. -/
noncomputable def extensionMk (H : W ⊗ A ⟶ L) (t : A ⟶ T) (hH : H ≫ q = W ◁ t ≫ z)
    (hH' : j ▷ A ≫ H = D ◁ t ≫ e) : A ⟶ extensionSpace q j z e :=
  pullback.lift (curry H) t <| CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, Category.assoc, lift_fst, lift_fst, ← curry_natural_right, hH,
      curry_natural_left])
    (by rw [Category.assoc, Category.assoc, lift_snd, lift_snd, curry_pre_app, hH',
      curry_natural_left])

/-- A family of lifts built from a map evaluates to it. -/
@[simp]
lemma extensionEval_mk (H : W ⊗ A ⟶ L) (t : A ⟶ T) (hH : H ≫ q = W ◁ t ≫ z)
    (hH' : j ▷ A ≫ H = D ◁ t ≫ e) : extensionEval (extensionMk H t hH hH') = H := by
  rw [extensionEval, extensionMk, pullback.lift_fst, uncurry_curry]

/-- A family of lifts built from a map has the given parameters. -/
@[simp]
lemma extensionMk_base (H : W ⊗ A ⟶ L) (t : A ⟶ T) (hH : H ≫ q = W ◁ t ≫ z)
    (hH' : j ▷ A ≫ H = D ◁ t ≫ e) :
    extensionMk H t hH hH' ≫ extensionBase q j z e = t :=
  pullback.lift_snd _ _ _

/-- Families of lifts are determined by their parameters and values. -/
lemma extension_hom_ext {f g : A ⟶ extensionSpace q j z e}
    (h : extensionEval f = extensionEval g)
    (h' : f ≫ extensionBase q j z e = g ≫ extensionBase q j z e) : f = g :=
  pullback.hom_ext (uncurry_injective h) h'

/-- For a left fibration `q` and a monomorphism `j` the lifts form a left fibration over the
parameters. -/
theorem leftFibrations_extensionBase (hq : leftFibrations q) [Mono j] (he : e ≫ q = j ▷ T ≫ z) :
    leftFibrations (extensionBase q j z e) := by
  intro A A' i hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨H, hH, hHj, hHi⟩ := hq.exists_lift_pushoutProduct j i
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hi))
    (W ◁ b ≫ z) (D ◁ b ≫ e) (extensionEval a)
    (by rw [Category.assoc, he, whisker_exchange_assoc])
    (by rw [extensionEval_comp, sq.w, whiskerLeft_comp, Category.assoc])
    (by rw [extensionEval_restrict, sq.w, whiskerLeft_comp, Category.assoc])
  refine CommSq.HasLift.mk' { l := extensionMk H b hH hHj, fac_left := ?_, fac_right := ?_ }
  · refine extension_hom_ext ?_ ?_
    · rw [← extensionEval_naturality, extensionEval_mk, hHi]
    · rw [Category.assoc, extensionMk_base, sq.w]
  · exact extensionMk_base _ _ _ _

/-- **Extension after raising an index.** Suppose that a lift on the boundary of a simplex `σ` of
`B` at an index `k`, transported along some edge out of `k`, extends to the simplex. If `B` is
finite, some index has a lift over all of `B`. -/
theorem exists_extension_of_cells {z : W ⊗ (B ⊗ N) ⟶ S} {e : D ⊗ (B ⊗ N) ⟶ L}
    (hq : leftFibrations q) [Mono j] (he : e ≫ q = j ▷ _ ≫ z) [B.Finite] (k₀ : N _⦋0⦌)
    (hfill : ∀ (d : ℕ) (σ : Δ[d] ⟶ B) (k : N _⦋0⦌) (u : W ⊗ (∂Δ[d] : SSet.{u}) ⟶ L),
      u ≫ q = W ◁ lift (∂Δ[d].ι ≫ σ) (const k) ≫ z →
      j ▷ _ ≫ u = D ◁ lift (∂Δ[d].ι ≫ σ) (const k) ≫ e →
      ∃ (k' : N _⦋0⦌) (ε : Edge k k'), ∀ H : W ⊗ ((∂Δ[d] : SSet.{u}) ⊗ Δ[1]) ⟶ L,
        H ≫ q = W ◁ lift (fst _ _ ≫ ∂Δ[d].ι ≫ σ) (snd _ _ ≫ ε.toMap) ≫ z →
        j ▷ _ ≫ H = D ◁ lift (fst _ _ ≫ ∂Δ[d].ι ≫ σ) (snd _ _ ≫ ε.toMap) ≫ e →
        W ◁ ι₀ ≫ H = u →
        ∃ w : W ⊗ Δ[d] ⟶ L, w ≫ q = W ◁ lift σ (const k') ≫ z ∧
          j ▷ _ ≫ w = D ◁ lift σ (const k') ≫ e ∧ W ◁ ∂Δ[d].ι ≫ w = W ◁ ι₁ ≫ H) :
    ∃ (k : N _⦋0⦌) (h : W ⊗ B ⟶ L), h ≫ q = W ◁ lift (𝟙 B) (const k) ≫ z ∧
      j ▷ _ ≫ h = D ◁ lift (𝟙 B) (const k) ≫ e := by
  have hX : leftFibrations (extensionBase q j z e) := leftFibrations_extensionBase hq he
  have hcells : ∀ (d : ℕ) (σ : Δ[d] ⟶ B) (k : N _⦋0⦌)
      (u : (∂Δ[d] : SSet.{u}) ⟶ extensionSpace q j z e),
      u ≫ extensionBase q j z e = lift (∂Δ[d].ι ≫ σ) (const k) →
        Solvable (extensionBase q j z e) ∂Δ[d].ι σ k u := by
    intro d σ k u hu
    obtain ⟨k', ε, hε⟩ := hfill d σ k (extensionEval u) (by rw [extensionEval_comp, hu])
      (by rw [extensionEval_restrict, hu])
    obtain ⟨H, hH, hH₀⟩ := exists_transport hX u hu ε
    obtain ⟨w, hw, hwj, hw₁⟩ := hε (extensionEval H) (by rw [extensionEval_comp, hH])
      (by rw [extensionEval_restrict, hH]) (by rw [extensionEval_naturality, hH₀])
    refine .step ε H hH hH₀ ?_
    have hbase : extensionMk w (lift σ (const k')) hw hwj ≫ extensionBase q j z e =
        lift σ (const k') := extensionMk_base _ _ _ _
    rw [show ι₁ ≫ H = ∂Δ[d].ι ≫ extensionMk w (lift σ (const k')) hw hwj from extension_hom_ext
      (by rw [← extensionEval_naturality, ← extensionEval_naturality, extensionEval_mk, hw₁])
      (by rw [Category.assoc, Category.assoc, hH, hbase, comp_lift, comp_lift, ι₁_fst_assoc,
        Edge.ι₁_snd_toMap, comp_const])]
    exact .base _ hbase
  have : Mono (⊥ : B.Subcomplex).ι := inferInstance
  let u₀ : ((⊥ : B.Subcomplex) : SSet.{u}) ⟶ extensionSpace q j z e :=
    { app := fun n => ↾fun x => x.2.elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim }
  have hsolv := solvable_of_cells hX hcells (i := (⊥ : B.Subcomplex).ι) (v := 𝟙 B)
    (k := k₀) (u := u₀) (by ext n ⟨_, hx⟩ <;> exact hx.elim)
  obtain ⟨k, w, hw⟩ : ∃ (k : N _⦋0⦌) (w : B ⟶ extensionSpace q j z e),
      w ≫ extensionBase q j z e = lift (𝟙 B) (const k) := by
    revert hsolv
    generalize u₀ = u
    intro hsolv
    induction hsolv with
    | base w hw => exact ⟨_, w, hw⟩
    | step _ _ _ _ _ ih => exact ih
  exact ⟨k, extensionEval w, by rw [extensionEval_comp, hw], by rw [extensionEval_restrict, hw]⟩

end SSet.Eventual
