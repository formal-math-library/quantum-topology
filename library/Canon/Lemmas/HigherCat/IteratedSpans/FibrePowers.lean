import Canon.Lemmas.HigherCat.IteratedSpans.FibreProducts
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Fibre powers of maps of spaces

The families of points in one fibre of a map, indexed by a set, form a space that is contravariant
in the set.  For a Kan fibration these are iterated homotopy fibre products.

## Main definitions

* `HigherCat.SpanLegs.fibrePower f K`: the families of points in one fibre of `f` indexed by `K`.
* `HigherCat.SpanLegs.fibrePowers f`: the fibre powers of a map of diagrams, as a functor.

## Main results

* `HigherCat.SpanLegs.fibrePower.isPullback_map`: unions of index sets become fibre products.
* `HigherCat.SpanLegs.fibrePower.fibration_map`: restriction to a part of the index set.
* `HigherCat.SpanLegs.isSpanDiagram_fibrePowers`: finite fibre powers of grids of iterated spans.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen
  CobordismSingularities.Pullback

namespace HigherCat.SpanLegs

noncomputable section

section Power

variable {A B : SSet.{0}} (f : A ⟶ B) (K : Type)

/-- The fibre power of a map: families of points of a fibre indexed by `K`. -/
def fibrePower : SSet.{0} :=
  widePullback B (fun _ : K => A) fun _ => f

namespace fibrePower

/-- The fibre in which a family lies. -/
def base : fibrePower f K ⟶ B :=
  WidePullback.base fun _ => f

variable {K} in
/-- A member of the family. -/
def proj (u : K) : fibrePower f K ⟶ A :=
  WidePullback.π (fun _ => f) u

@[reassoc (attr := simp)]
theorem proj_comp (u : K) : proj f u ≫ f = base f K :=
  WidePullback.π_arrow (fun _ => f) u

variable {f K} {X : SSet.{0}}

/-- The map given by its members. -/
def lift (b : X ⟶ B) (a : K → (X ⟶ A)) (h : ∀ u, a u ≫ f = b) : X ⟶ fibrePower f K :=
  WidePullback.lift b a h

@[reassoc (attr := simp)]
theorem lift_base (b : X ⟶ B) (a : K → (X ⟶ A)) (h : ∀ u, a u ≫ f = b) :
    lift b a h ≫ base f K = b :=
  WidePullback.lift_base (fun _ => f) b a h

@[reassoc (attr := simp)]
theorem lift_proj (b : X ⟶ B) (a : K → (X ⟶ A)) (h : ∀ u, a u ≫ f = b) (u : K) :
    lift b a h ≫ proj f u = a u :=
  WidePullback.lift_π (fun _ => f) b a h u

@[ext]
theorem hom_ext {g g' : X ⟶ fibrePower f K} (hb : g ≫ base f K = g' ≫ base f K)
    (h : ∀ u : K, g ≫ proj f u = g' ≫ proj f u) : g = g' :=
  WidePullback.hom_ext (fun _ => f) _ _ h hb

variable {K₀ K₁ : Type}

variable (f) in
/-- Part of a family. -/
def map (j : K₀ → K) : fibrePower f K ⟶ fibrePower f K₀ :=
  lift (base f K) (fun u => proj f (j u)) fun _ => proj_comp _ _ _

@[reassoc (attr := simp)]
theorem map_base (j : K₀ → K) : map f j ≫ base f K₀ = base f K :=
  lift_base _ _ _

@[reassoc (attr := simp)]
theorem map_proj (j : K₀ → K) (u : K₀) : map f j ≫ proj f u = proj f (j u) :=
  lift_proj _ _ _ _

/-- Reindexing along a bijection. -/
theorem isIso_map {j : K₀ → K} (hj : Function.Bijective j) : IsIso (map f j) := by
  obtain ⟨g, h₁, h₂⟩ := Function.bijective_iff_has_inverse.1 hj
  exact ⟨map f g, hom_ext (by simp) fun u => by simp [h₂ u],
    hom_ext (by simp) fun u => by simp [h₁ u]⟩

/-- The maps to a part of a family lift whatever the given map lifts. -/
theorem hasLiftingProperty_map {X Y : SSet.{0}} (i : X ⟶ Y) [HasLiftingProperty i f]
    {j : K₀ → K} (hj : Function.Injective j) : HasLiftingProperty i (map f j) := by
  classical
  refine ⟨fun {a b} sq => ?_⟩
  have w (u : K) : CommSq (a ≫ proj f u) i f (b ≫ base f K₀) :=
    ⟨by rw [Category.assoc, proj_comp, ← sq.w_assoc, map_base]⟩
  have h (u : K) : ∃ c : Y ⟶ A, i ≫ c = a ≫ proj f u ∧ c ≫ f = b ≫ base f K₀ ∧
      ∀ v, j v = u → c = b ≫ proj f v := by
    by_cases hu : ∃ v, j v = u
    · obtain ⟨v, rfl⟩ := hu
      exact ⟨b ≫ proj f v, by rw [← sq.w_assoc, map_proj], by rw [Category.assoc, proj_comp],
        fun v' hv => by rw [hj hv]⟩
    · exact ⟨(w u).lift, (w u).fac_left, (w u).fac_right, fun v hv => (hu ⟨v, hv⟩).elim⟩
  choose c hc hc' hc'' using h
  refine ⟨⟨⟨lift (b ≫ base f K₀) c hc', ?_, ?_⟩⟩⟩
  · ext
    · rw [Category.assoc, lift_base, ← sq.w_assoc, map_base]
    · rw [Category.assoc, lift_proj, hc]
  · ext
    · rw [Category.assoc, map_base, lift_base]
    · rw [Category.assoc, map_proj, lift_proj, hc'' _ _ rfl]

/-- The maps to a part of a family are Kan fibrations if the given map is one. -/
theorem fibration_map [Fibration f] {j : K₀ → K} (hj : Function.Injective j) :
    Fibration (map f j) := by
  have h := (SSet.modelCategoryQuillen.fibration_iff f).1 inferInstance
  refine (SSet.modelCategoryQuillen.fibration_iff _).2 fun _ _ i hi => ?_
  have := h i hi
  exact hasLiftingProperty_map i hj

/-- A family indexed by a union of two sets is a pair of families with the same common part. -/
theorem isPullback_map {K₁ K₂ : Type} {j₁ : K₁ → K} {j₂ : K₂ → K} {i₁ : K₀ → K₁} {i₂ : K₀ → K₂}
    (w : ∀ u, j₁ (i₁ u) = j₂ (i₂ u)) (h₁ : Function.Injective j₁) (h₂ : Function.Injective j₂)
    (h : ∀ u, (∃ v, j₁ v = u) ∨ ∃ v, j₂ v = u)
    (h₀ : ∀ u v, j₁ u = j₂ v → ∃ t, i₁ t = u ∧ i₂ t = v) :
    IsPullback (map f j₁) (map f j₂) (map f i₁) (map f i₂) := by
  refine .mk' (hom_ext (by simp) fun u => by simp [w]) (fun X a b e₁ e₂ => hom_ext ?_ fun u => ?_)
    fun X a b e => ?_
  · simpa using e₁ =≫ base f K₁
  · obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := h u
    · simpa using e₁ =≫ proj f v
    · simpa using e₂ =≫ proj f v
  have hb : a ≫ base f K₁ = b ≫ base f K₂ := by simpa using e =≫ base f K₀
  have hp {u v} (e' : j₁ u = j₂ v) : a ≫ proj f u = b ≫ proj f v := by
    obtain ⟨t, rfl, rfl⟩ := h₀ u v e'
    simpa using e =≫ proj f t
  have key (u : K) : ∃ c : X ⟶ A, c ≫ f = a ≫ base f K₁ ∧ (∀ v, j₁ v = u → c = a ≫ proj f v) ∧
      ∀ v, j₂ v = u → c = b ≫ proj f v := by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := h u
    · exact ⟨a ≫ proj f v, by simp, fun v' e => by rw [h₁ e], fun v' e => hp e.symm⟩
    · exact ⟨b ≫ proj f v, by simp [hb], fun v' e => (hp e).symm, fun v' e => by rw [h₂ e]⟩
  choose c hc hc₁ hc₂ using key
  exact ⟨lift _ c hc, hom_ext (by simp) fun u => by simp [hc₁ _ u rfl],
    hom_ext (by simp [hb]) fun u => by simp [hc₂ _ u rfl]⟩

/-- A family with one more member. -/
theorem isPullback_option (K : Type) :
    IsPullback (map f (some : K → Option K)) (proj f none) (base f K) f :=
  .mk' (by simp) (fun X a b e₁ e₂ => hom_ext (by simpa using e₂ =≫ f) fun
      | none => e₂
      | some v => by simpa using e₁ =≫ proj f v)
    fun X a b e => ⟨lift (b ≫ f) (fun u => u.elim b fun v => a ≫ proj f v) fun
      | none => rfl
      | some v => by simp [e], hom_ext (by simp [e]) (by simp), by simp⟩

instance isIso_base [IsEmpty K] : IsIso (base f K) :=
  ⟨lift (𝟙 _) isEmptyElim isEmptyElim, hom_ext (by simp) isEmptyElim, by simp⟩

instance isIso_proj [Subsingleton K] (u : K) : IsIso (proj f u) :=
  ⟨lift f (fun _ => 𝟙 _) (by simp), hom_ext (by simp) fun v => by
    simp [Subsingleton.elim v u], by simp⟩

instance fibration_base [Fibration f] : Fibration (base f K) := by
  have := fibration_map (f := f) (K := K) (j := (PEmpty.elim : PEmpty → K)) (fun u => u.elim)
  rw [← map_base (PEmpty.elim : PEmpty → K)]
  infer_instance

/-- Fibre powers of a Kan fibration that is a weak equivalence are equivalent to its target. -/
theorem isWeakEquivalence_base [SSet.KanComplex B] [Fibration f] (hf : IsWeakEquivalence f)
    (K : Type) [Finite K] : IsWeakEquivalence (base f K) := by
  have (K : Type) : SSet.KanComplex (fibrePower f K) := isFibrant_of_fibration (base f K)
  have : SSet.KanComplex A := isFibrant_of_fibration f
  induction K using Finite.induction_empty_option with
  | @of_equiv α β e h =>
    have := isIso_map (f := f) e.bijective
    exact map_base (f := f) e ▸ (isWeakEquivalence_of_isIso (map f e)).comp h
  | h_empty => exact isWeakEquivalence_of_isIso _
  | @h_option α _ h =>
    have h' := (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ hf).1
      (isHomotopyPullback_of_isPullback_of_fibration_left (isPullback_option (f := f) α))
    exact map_base (f := f) (some : α → Option α) ▸ h'.2.comp h

end fibrePower

end Power

variable {D : Type} [SmallCategory D] {M G : D ⥤ SSet.{0}} (f : M ⟶ G)

/-- The fibre powers of a map of diagrams of spaces, contravariant in the index set. -/
def fibrePowers : Typeᵒᵖ × D ⥤ SSet.{0} where
  obj x := fibrePower (f.app x.2) x.1.unop
  map {x y} h := fibrePower.lift (fibrePower.base _ _ ≫ G.map h.2)
    (fun u => fibrePower.proj _ (h.1.unop u) ≫ M.map h.2) fun u => by
      rw [Category.assoc, f.naturality, fibrePower.proj_comp_assoc]
  map_id x := by ext <;> simp
  map_comp a b := by ext <;> simp

theorem fibrePowers_map_base {x y : Typeᵒᵖ × D} (h : x ⟶ y) :
    (fibrePowers f).map h ≫ fibrePower.base (f.app y.2) y.1.unop =
      fibrePower.base (f.app x.2) x.1.unop ≫ G.map h.2 :=
  fibrePower.lift_base _ _ _

theorem fibrePowers_map_proj {x y : Typeᵒᵖ × D} (h : x ⟶ y) (u : y.1.unop) :
    (fibrePowers f).map h ≫ fibrePower.proj (f.app y.2) u =
      fibrePower.proj (f.app x.2) (h.1.unop u) ≫ M.map h.2 :=
  fibrePower.lift_proj _ _ _ _

/-- The map to fibre powers that is given by its members. -/
def fibrePowersLift {D' : Type} [SmallCategory D'] {f : M ⟶ G} {H : D' ⥤ SSet.{0}}
    {Φ : D' ⥤ Typeᵒᵖ × D} (b : H ⟶ Φ ⋙ CategoryTheory.Prod.snd _ _ ⋙ G)
    (a : ∀ x, (Φ.obj x).1.unop → (H.obj x ⟶ M.obj (Φ.obj x).2))
    (h : ∀ x u, a x u ≫ f.app _ = b.app x)
    (ha : ∀ x y (g : x ⟶ y) u, H.map g ≫ a y u = a x ((Φ.map g).1.unop u) ≫ M.map (Φ.map g).2) :
    H ⟶ Φ ⋙ fibrePowers f where
  app x := fibrePower.lift (b.app x) (a x) (h x)
  naturality x y g := by
    refine fibrePower.hom_ext ?_ fun u => ?_
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine ((congrArg _ (fibrePower.lift_base _ _ _)).trans (b.naturality g)).trans ?_
      refine Eq.trans ?_ (congrArg _ (fibrePowers_map_base f (Φ.map g)).symm)
      exact (fibrePower.lift_base_assoc _ _ _ _).symm
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine ((congrArg _ (fibrePower.lift_proj _ _ _ _)).trans (ha _ _ g u)).trans ?_
      refine Eq.trans ?_ (congrArg _ (fibrePowers_map_proj f (Φ.map g) u).symm)
      exact (fibrePower.lift_proj_assoc _ _ _ _ _).symm

/-- For a fixed object the maps between the fibre powers are those of one map. -/
theorem fibrePowers_map_mkHom {K K₀ : Type} (j : K₀ ⟶ K) (d : D) :
    (fibrePowers f).map (Prod.mkHom j.op (𝟙 d) : (op K, d) ⟶ (op K₀, d)) =
      fibrePower.map (f.app d) j :=
  have h {A B : SSet.{0}} (g : A ⟶ B) {e : B ⟶ B} (he : e = 𝟙 B) : g ≫ e = g := by simp [he]
  fibrePower.hom_ext
    ((fibrePowers_map_base f _).trans ((h _ (G.map_id d)).trans (fibrePower.map_base _).symm))
    fun u => (fibrePowers_map_proj f _ u).trans
      ((h _ (M.map_id d)).trans (fibrePower.map_proj _ u).symm)

/-- The restriction to a part of the index set. -/
@[simps]
def fibrePowersMap {K K₀ : Type} (j : K₀ → K) :
    Prod.sectR (op K) D ⋙ fibrePowers f ⟶ Prod.sectR (op K₀) D ⋙ fibrePowers f where
  app d := fibrePower.map (f.app d) j
  naturality d d' g := by
    have h := (fibrePowers f).map_comp (X := (op K, d)) (Prod.mkHom (𝟙 _) g)
      (Prod.mkHom (↾j).op (𝟙 d'))
    have h' := (fibrePowers f).map_comp (X := (op K, d)) (Prod.mkHom (↾j).op (𝟙 d))
      (Prod.mkHom (𝟙 _) g)
    rw [fibrePowers_map_mkHom] at h h'
    refine h.symm.trans (Eq.trans (congrArg _ ?_) h')
    simp

variable {n m : ℕ} {k : Fin n → SimplexCategory} {R : Type} [SmallCategory R] {S : Set R}

/-- Diagrams of families of grids of iterated spans are closed under finite fibre powers of natural
Kan fibrations. -/
theorem isSpanDiagram_fibrePowers {M G : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}} (f : M ⟶ G)
    [hf : ∀ x, Fibration (f.app x)] (hM : IsSpanDiagram S m k M) (hG : IsSpanDiagram S m k G)
    (K : Type) [Finite K] : IsSpanDiagram S m k (Prod.sectR (op K) _ ⋙ fibrePowers f) := by
  have hb (K : Type) (x) : Fibration (fibrePower.base (f.app x) K) := by
    have := hf x
    infer_instance
  have hK (K : Type) (x) : SSet.KanComplex (fibrePower (f.app x) K) := by
    have : SSet.KanComplex (G.obj x) := (hG.1 x.2).kanComplex x.1
    have := hb K x
    exact isFibrant_of_fibration (fibrePower.base (f.app x) K)
  induction K using Finite.induction_empty_option with
  | of_equiv e h =>
    refine (isSpanDiagram_iff (fibrePowersMap f e) (fun x => ?_) (hK _) (hK _)).2 h
    have := fibrePower.isIso_map (f := f.app x) e.bijective
    exact isWeakEquivalence_of_isIso (fibrePower.map (f.app x) e)
  | h_empty =>
    refine (isSpanDiagram_iff
      { app x := fibrePower.base (f.app x) PEmpty
        naturality _ _ _ := fibrePowers_map_base f _ } (fun x => ?_) (hK _)
      fun x => (hG.1 x.2).kanComplex x.1).2 hG
    exact isWeakEquivalence_of_isIso (fibrePower.base (f.app x) PEmpty)
  | h_option h =>
    exact isSpanDiagram_of_isPullback (p := fibrePowersMap f some)
      (q := { app x := fibrePower.proj (f.app x) none
              naturality _ _ _ := fibrePowers_map_proj f _ _ })
      (f := { app x := fibrePower.base (f.app x) _
              naturality _ _ _ := fibrePowers_map_base f _ })
      (fun x => fibrePower.isPullback_option _) (hb _) h hM hG

end

end HigherCat.SpanLegs
