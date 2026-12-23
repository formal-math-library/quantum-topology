/-
Constant matrices over the corners of a multifusion 2-category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreOfCorners
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Diagonal
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Regular
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Split

/-!
# Constant matrices over the corners

Let `e i` be the projections to the simple summands of the unit of a multifusion 2-category `C`, and
`S` a regular monoid of maps of their indices.  An object `x` of `C` is *homogeneous* of shape `σ`
if `e i` acts on its left as `e (σ i)` does on its right, for all `i`.  It then gives a constant
matrix over the corners of `C`.

## Main results

* `Diagonal.isZero_of_ne`: 1-morphisms between homogeneous objects of different shapes are zero.
* `Diagonal.existsUnique_two`: a 2-morphism of constant matrices is that of one 2-morphism of `C`.
* `Diagonal.exists_hom_snd`: 1-morphisms of constant matrices are isomorphic to constant ones.
* `Diagonal.generates_snd`: constant matrices generate all monomial matrices over the corners.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.MultifusionClassification.Diagonal

open GrayCategories GrayCategories.Monomial

variable {k : Type w} [Field k]

section

variable {C : LinearGrayCat.{w, u} k (Fin 1)} {a : 𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0)} {x y : C.hom 0 0}

/-- 2-morphisms have the same class in a corner if `a` makes them equal. -/
theorem proj_eq_iff {f g : x ⟶ y} {θ θ' : f ⟶ g} :
    (killed C a 0).proj θ = (killed C a 0).proj θ' ↔ scaled C a f ≫ θ = scaled C a f ≫ θ' := by
  refine (Submodule.Quotient.eq _).trans ?_
  rw [mem_killed, Preadditive.comp_sub, sub_eq_zero]

/-- An idempotent acts as the identity in its corner. -/
theorem proj_scaled (ha : a ≫ a = a) (f : x ⟶ y) :
    (killed C a 0).proj (scaled C a f) = (killed C a 0).proj (𝟙 f) := by
  rw [proj_eq_iff, scaled_comp_self C ha, Category.comp_id]

/-- 1-morphisms are isomorphic in a corner if 2-morphisms compose to the actions of the idempotent
that cuts out the corner. -/
def cornerIso {ι : Type} {e : ι → (𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0))} {i j : ι} (he : e i ≫ e i = e i)
    {x y : (cornerPart C e).hom i j} {f g : x.1 ⟶ y.1} {u : f ⟶ g} {v : g ⟶ f}
    (h : u ≫ v = scaled C (e i) f) (h' : v ≫ u = scaled C (e i) g) :
    ((cornerPart C e).ideal i j).of (x := x) (y := y) f ≅ ((cornerPart C e).ideal i j).of g where
  hom := ((cornerPart C e).ideal i j).cls u
  inv := ((cornerPart C e).ideal i j).cls v
  hom_inv_id := (congrArg (killed C (e i) 0).proj h).trans (proj_scaled he f)
  inv_hom_id := (congrArg (killed C (e i) 0).proj h').trans (proj_scaled he g)

end

variable {ι : Type} [Fintype ι]

/-- The identity of the identity of a matrix is the sum of its rows. -/
theorem sum_row [DecidableEq ι] {S : Submonoid (Function.End ι)} {D : LinearGrayCat.{w, u} k ι}
    {σ : S} (m : ∀ l, D.hom l (σ.1 l)) : ∑ t, twoHom (S := S) (σ := σ) (fun l => if l = t then
      𝟙 (𝟙 (m l)) else (0 : 𝟙 (m l) ⟶ 𝟙 (m l))) = 𝟙 (𝟙 (inObj (shape S D) σ m)) :=
  funext fun l => (Finset.sum_apply l Finset.univ fun t l => if l = t then
    𝟙 (𝟙 (m l)) else (0 : 𝟙 (m l) ⟶ 𝟙 (m l))).trans
      ((Finset.sum_ite_eq _ l _).trans (if_pos (Finset.mem_univ l)))

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {X : Framed.{w, u} k ι E} (hX : X.IsSplit)

include hX

/-- For 1-morphisms `f i` there is one that is isomorphic to `f i` in the corner `i`. -/
theorem exists_glued {x y : X.toCentralCat.toGrayCat.hom 0 0} (f : ι → (x ⟶ y)) :
    ∃ (g : x ⟶ y) (u : ∀ i, g ⟶ f i) (v : ∀ i, f i ⟶ g), ∀ i,
      u i ≫ v i = scaled _ (X.frame i) g ∧ v i ≫ u i = scaled _ (X.frame i) (f i) := by
  classical
  have := (hX.isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1
  choose g u v huv hvu using fun i => IsIdempotentComplete.idempotents_split (f i) _
    (scaled_comp_self _ (hX.idempotent i) (f i))
  have h (i j : ι) : scaled _ (X.frame i) (g j) =
      u j ≫ scaled _ (X.frame j ≫ X.frame i) (f j) ≫ v j := by
    rw [← scaled_comp_scaled, ← hvu j, Category.assoc, Category.assoc, reassoc_of% huv j,
      ← Category.assoc, ← scaled_comp, Category.assoc, huv, Category.comp_id]
  refine ⟨⨁ g, fun i => biproduct.π g i ≫ u i, fun i => v i ≫ biproduct.ι g i, fun i => ⟨?_, ?_⟩⟩
  · refine biproduct.hom_ext' _ _ fun j => ?_
    rw [← scaled_comp, h]
    rcases eq_or_ne j i with rfl | hj
    · simp [hX.idempotent, ← hvu, reassoc_of% huv]
    · have := locallyPreadditive (X.toCentralCat.toGrayCat.hom 0 0)
      simp [hX.orthogonal hj, scaled, scalar, zero_whiskerRight, biproduct.ι_π_ne_assoc _ hj]
  · simp [hvu]

variable {S : Submonoid (Function.End ι)}

section

variable {σ τ : S} {x y : X.toCentralCat.toGrayCat.hom 0 0}

/-- An object on which one of the projections acts on both sides as the identity is homogeneous. -/
theorem obj_of_scalar (hS : IsRegular S) {i : ι} (h : scalar _ (X.frame i) x = 𝟙 _)
    (h' : coscalar _ (X.frame (σ.1 i)) x = 𝟙 _) (l : ι) :
    X.part.obj (i := l) (j := σ.1 l) x := by
  refine cornerPart_obj_iff.2 ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [h, h']
  · rw [← Category.comp_id (scalar _ _ _), ← h, ← scalar_comp, hX.orthogonal hl,
      ← Category.comp_id (coscalar _ _ _), ← h', ← coscalar_comp,
      hX.orthogonal ((hS.bijective σ).1.ne hl)]
    simp [scalar, coscalar]

/-- 1-morphisms between homogeneous objects of different shapes are zero. -/
theorem isZero_of_ne (hS : IsRegular S) (h : σ ≠ τ)
    (hx : ∀ l, X.part.obj (i := l) (j := σ.1 l) x) (hy : ∀ l, X.part.obj (i := l) (j := τ.1 l) y)
    (f : x ⟶ y) : IsZero f := by
  refine (IsZero.iff_id_eq_zero _).2 (eq_of_proj hX.sum_eq fun l => proj_eq_iff.2 ?_)
  rw [Category.comp_id, comp_zero, ← scaled_comp_self _ (hX.idempotent l)]
  nth_rw 1 [scaled]
  rw [cornerPart_obj_iff.1 (hx l), coscalar_whiskerRight, scaled_eq, cornerPart_obj_iff.1 (hy l)]
  have h' := coscalar_comp _ (X.frame (σ.1 l)) (X.frame (τ.1 l)) y
  rw [hX.orthogonal fun h' => h (hS.eq_of_apply_eq h')] at h'
  have := locallyPreadditive (X.toCentralCat.toGrayCat.hom 0 0)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, ← h']
  simp [coscalar, whiskerLeft_zero]

end

/-- A matrix of 2-morphisms between constant matrices is that of exactly one 2-morphism. -/
theorem existsUnique_two {a b : (pairs (S := S) X.part).Obj 0 0} (f g : PairPredicates.Hom a b)
    (κ : f.snd ⟶ g.snd) : ∃! θ : f.fst ⟶ g.fst, (pairs (S := S) X.part).two θ κ := by
  obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
  induction f using hom_cases with
  | zero b f hf => exact ⟨0, trivial, fun θ _ => hf.eq_of_src θ 0⟩
  | of y hy f =>
    induction g using hom_cases' with
    | zero g hg => exact ⟨0, trivial, fun θ _ => hg.eq_of_tgt θ 0⟩
    | of g =>
      obtain ⟨θ, hθ⟩ := exists_proj hX.idempotent (fun _ _ => hX.orthogonal) κ
      exact ⟨θ, (two_ofHom _).2 (funext fun l => (hθ l).symm), fun θ' h =>
        eq_of_proj hX.sum_eq fun l => (congrFun ((two_ofHom _).1 h) l).symm.trans (hθ l).symm⟩

/-- 1-morphisms of constant matrices are isomorphic to constant ones. -/
theorem exists_hom_snd {a b : (pairs (S := S) X.part).Obj 0 0} (f : a.snd ⟶ b.snd) :
    ∃ F : PairPredicates.Hom a b, Nonempty (F.snd ≅ f) := by
  obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
  obtain ⟨τ, y, hy, rfl⟩ := exists_diag b
  cases f with
  | zero =>
    have := (hX.isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1
    obtain ⟨f, hf⟩ := HasZeroObject.zero (C := x ⟶ y)
    exact ⟨zeroHom f hf, ⟨Iso.refl _⟩⟩
  | of f =>
    obtain ⟨g, u, v, h⟩ := exists_glued hX f
    exact ⟨ofHom g, ⟨twoIso (D := X.part.toGrayCat) (σ := σ) fun l =>
      cornerIso (hX.idempotent l) (x := ⟨x, hx l⟩) (y := ⟨y, hy l⟩) (h l).1 (h l).2⟩⟩

section

variable [DecidableEq ι] (hS : IsRegular S) {σ : S}

include hS

/-- A row of a matrix over the corners is cut out by a constant matrix. -/
theorem exists_row (m : ∀ l, X.part.toGrayCat.hom l (σ.1 l)) (t : ι) :
    ∃ (a : (pairs (S := S) X.part).Obj 0 0) (F : inObj (shape S X.part.toGrayCat) σ m ⟶ a.snd)
      (G : a.snd ⟶ inObj (shape S X.part.toGrayCat) σ m) (s : 𝟙 _ ⟶ F ≫ G) (p : F ≫ G ⟶ 𝟙 _),
      s ≫ p = twoHom (σ := σ) fun l => if l = t then 𝟙 (𝟙 (m l)) else
        (0 : 𝟙 (m l) ⟶ 𝟙 (m l)) := by
  have hC := hX.isMultifusion.isFiniteSemisimpleTwoCategory
  obtain ⟨y, f, g, s, p, hsp, h, h'⟩ :=
    exists_cutDown hC (hX.idempotent t) (hX.idempotent (σ.1 t)) (m t).1
  let z (l : ι) : X.part.toGrayCat.hom l (σ.1 l) := ⟨y, obj_of_scalar hX hS h h' l⟩
  have h (l : ι) : ∃ (F : m l ⟶ z l) (G : z l ⟶ m l) (s : 𝟙 (m l) ⟶ F ≫ G) (p : F ≫ G ⟶ 𝟙 (m l)),
      s ≫ p = if l = t then 𝟙 (𝟙 (m l)) else (0 : 𝟙 (m l) ⟶ 𝟙 (m l)) := by
    let I := killed _ (X.frame l) 0
    split
    · subst l
      refine ⟨f, g, I.proj s, I.proj p, (congrArg I.proj (hsp.trans ?_)).trans
        (proj_scaled (hX.idempotent t) _)⟩
      rw [scaled_id, ← cornerPart_obj_iff.1 (m t).2, ← scalar_comp, hX.idempotent]
    · have := (hC.isFiniteSemisimple (m l).1 y).1
      have := (hC.isFiniteSemisimple y (m l).1).1
      obtain ⟨F, -⟩ := HasZeroObject.zero (C := (m l).1 ⟶ y)
      obtain ⟨G, -⟩ := HasZeroObject.zero (C := y ⟶ (m l).1)
      exact ⟨F, G, I.proj (0 : 𝟙 (m l).1 ⟶ F ≫ G), I.proj (0 : F ≫ G ⟶ 𝟙 (m l).1),
        congrArg I.proj comp_zero⟩
  choose F G s p h using h
  exact ⟨diag σ y _, hom F, hom G, twoHom s, twoHom p, congrArg twoHom (funext h)⟩

/-- Constant matrices generate all monomial matrices over the corners. -/
theorem generates_snd : (matrices S X.part.toGrayCat).Generates
    fun a : (pairs (S := S) X.part).Obj 0 0 => a.snd := by
  rintro ⟨σ, m⟩
  choose a F G s p h using exists_row hX hS (σ := σ) m
  let t := (Fintype.equivFin ι).symm
  refine ⟨_, fun n => a (t n), fun n => F (t n), fun n => G (t n), fun n => s (t n),
    fun n => p (t n), (t.sum_comp fun i => s i ≫ p i).trans ?_⟩
  exact (Finset.sum_congr rfl fun i _ => h i).trans (sum_row m)

end

end FurtherProofs.MultifusionClassification.Diagonal
