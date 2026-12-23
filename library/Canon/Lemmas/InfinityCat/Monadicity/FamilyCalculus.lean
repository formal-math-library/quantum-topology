/-
Composition of families of edges.
-/
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Families of edges and their composites

A map `Z ⊗ Δ[1] ⟶ X` is an edge of the simplicial set of maps `Z ⟶ X`, and a map
`Z ⊗ Δ[2] ⟶ X` a triangle of such edges.  For an inner fibration composable families compose
over any given family of triangles of the base, and two maps `Z ⊗ Δ[2] ⟶ X` with two common
faces show that the third faces have the same class.

## Main definitions and results

* `InfinityCat.Monadicity.FamilyArrow`: families of edges and their classes.
* `InfinityCat.Monadicity.FamilyArrow.hom_comp`: a triangle composes two families.
* `InfinityCat.Monadicity.exists_family_triangle`: composites over the base exist.
* `InfinityCat.Monadicity.nerve_prism_hom_ext`: families of triangles in a nerve are determined by
  two faces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Monadicity

noncomputable section

variable {Z X S : SSet.{u}}

/-- The inclusion of `Z` at the vertex `i` of the simplex in `Z ⊗ Δ[n]`. -/
abbrev atVertex (Z : SSet.{u}) {n : ℕ} (i : Fin (n + 1)) : Z ⟶ Z ⊗ Δ[n] :=
  lift (𝟙 Z) (const (stdSimplex.obj₀Equiv.symm i))

/-- A map out of `Z` as a vertex of the maps out of `Z`. -/
def familyVertex (a : Z ⟶ X) : ((ihom Z).obj X) _⦋0⦌ :=
  yonedaEquiv (MonoidalClosed.curry (fst Z Δ[0] ≫ a))

variable (Z X) in
/-- The morphisms of the homotopy category of maps out of `Z` between two given maps. -/
abbrev FamilyClass (a b : Z ⟶ X) : Type u :=
  Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom Z).obj X)) (familyVertex a) ⟶
    Truncated.HomotopyCategory.mk (familyVertex b)

/-- An end of the edge of a family is the vertex of the end of the family. -/
theorem δ_yonedaEquiv_curry (i : Fin 2) (h : Z ⊗ Δ[1] ⟶ X) (j : Fin 2) {a : Z ⟶ X}
    (ha : lift (𝟙 Z) (const (stdSimplex.obj₀Equiv.symm j)) ≫ h = a)
    (hj : ∀ x : Fin 1, i.succAbove x = j) :
    ((ihom Z).obj X).δ i (yonedaEquiv (MonoidalClosed.curry h)) = familyVertex a := by
  subst ha
  apply yonedaEquiv.symm.injective
  rw [familyVertex, Equiv.symm_apply_apply, ← stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.symm_apply_apply, ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  rw [← Category.assoc (fst Z Δ[0])]
  refine congrArg (· ≫ h) ?_
  ext d ⟨z, t⟩
  · rfl
  · exact stdSimplex.ext _ _ fun x => hj _

/-- A family of edges of `X` parametrized by `Z`, with given ends. -/
structure FamilyArrow (a b : Z ⟶ X) where
  /-- The map out of the cylinder. -/
  map : Z ⊗ Δ[1] ⟶ X
  src : ι₀ ≫ map = a
  tgt : ι₁ ≫ map = b

namespace FamilyArrow

variable {a b c : Z ⟶ X}

/-- A family of edges as an edge of the maps out of `Z`. -/
def edge (f : FamilyArrow a b) : Edge (familyVertex a) (familyVertex b) :=
  Edge.mk (yonedaEquiv (MonoidalClosed.curry f.map))
    (δ_yonedaEquiv_curry 1 f.map _ f.src fun x => by rw [Subsingleton.elim x 0]; rfl)
    (δ_yonedaEquiv_curry 0 f.map _ f.tgt fun x => by rw [Subsingleton.elim x 0]; rfl)

/-- The class of a family of edges. -/
def hom (f : FamilyArrow a b) : FamilyClass Z X a b :=
  Truncated.HomotopyCategory.homMk f.edge.toTruncated

/-- The class depends only on the map. -/
theorem hom_congr (f g : FamilyArrow a b) (h : f.map = g.map) : f.hom = g.hom := by
  obtain ⟨m, _, _⟩ := f
  obtain ⟨m', _, _⟩ := g
  obtain rfl : m = m' := h
  rfl

/-- The ends of a family can be given by equal maps. -/
def copy (f : FamilyArrow a b) {a' b' : Z ⟶ X} (ha : a = a') (hb : b = b') : FamilyArrow a' b' :=
  ⟨f.map, f.src.trans ha, f.tgt.trans hb⟩

/-- The constant family. -/
protected def id (a : Z ⟶ X) : FamilyArrow a a :=
  ⟨fst Z Δ[1] ≫ a, by rw [ι₀_fst_assoc], by rw [ι₁_fst_assoc]⟩

/-- The class of a constant family is the identity. -/
theorem hom_id (a : Z ⟶ X) : (FamilyArrow.id a).hom = 𝟙 _ := by
  have e : (FamilyArrow.id a).edge = Edge.id (familyVertex a) := by
    refine Edge.ext ?_
    change yonedaEquiv (MonoidalClosed.curry (fst Z Δ[1] ≫ a)) =
      ((ihom Z).obj X).σ 0 (familyVertex a)
    apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, familyVertex, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, ← MonoidalClosed.curry_natural_left, whiskerLeft_fst_assoc]
  rw [hom, e]
  exact Truncated.HomotopyCategory.homMk_id _

/-- Composing with a constant family on the right changes nothing. -/
theorem hom_comp_id (f : FamilyArrow a b) : f.hom ≫ (FamilyArrow.id b).hom = f.hom :=
  (congrArg (f.hom ≫ ·) (hom_id b)).trans (Category.comp_id _)

/-- Composing with a constant family on the left changes nothing. -/
theorem id_comp_hom (f : FamilyArrow a b) : (FamilyArrow.id a).hom ≫ f.hom = f.hom :=
  (congrArg (· ≫ f.hom) (hom_id a)).trans (Category.id_comp _)

/-- A triangle of families composes two of them to the third. -/
theorem hom_comp (T : Z ⊗ Δ[2] ⟶ X) (f : FamilyArrow a b) (g : FamilyArrow b c)
    (k : FamilyArrow a c) (h₂ : Z ◁ stdSimplex.δ 2 ≫ T = f.map)
    (h₀ : Z ◁ stdSimplex.δ 0 ≫ T = g.map) (h₁ : Z ◁ stdSimplex.δ 1 ≫ T = k.map) :
    f.hom ≫ g.hom = k.hom := by
  have key : ∀ (i : Fin 3) (h : Z ⊗ Δ[1] ⟶ X), Z ◁ stdSimplex.δ i ≫ T = h →
      ((ihom Z).obj X).δ i (yonedaEquiv (MonoidalClosed.curry T)) =
        yonedaEquiv (MonoidalClosed.curry h) := by
    rintro i h rfl
    rw [MonoidalClosed.curry_natural_left]
    apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  exact Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := f.edge) (e₁₂ := g.edge) (e₀₂ := k.edge)
      (yonedaEquiv (MonoidalClosed.curry T)) (key 2 _ h₂) (key 0 _ h₀) (key 1 _ h₁)).toTruncated

/-- An equality of composites depends only on the maps. -/
theorem hom_comp_congr {f : FamilyArrow a b} {g : FamilyArrow b c} {k : FamilyArrow a c}
    (h : f.hom ≫ g.hom = k.hom) {a' b' c' : Z ⟶ X} (f' : FamilyArrow a' b')
    (g' : FamilyArrow b' c') (k' : FamilyArrow a' c') (hf : f'.map = f.map) (hg : g'.map = g.map)
    (hk : k'.map = k.map) : f'.hom ≫ g'.hom = k'.hom := by
  obtain rfl : a' = a := f'.src.symm.trans ((congrArg (ι₀ ≫ ·) hf).trans f.src)
  obtain rfl : b' = b := f'.tgt.symm.trans ((congrArg (ι₁ ≫ ·) hf).trans f.tgt)
  obtain rfl : c' = c := g'.tgt.symm.trans ((congrArg (ι₁ ≫ ·) hg).trans g.tgt)
  rw [hom_congr _ _ hf, hom_congr _ _ hg, hom_congr _ _ hk, h]

/-- An equality of classes is witnessed by a triangle. -/
theorem exists_triangle [Quasicategory X] (f : FamilyArrow a b) (g : FamilyArrow b c)
    (k : FamilyArrow a c) (h : f.hom ≫ g.hom = k.hom) :
    ∃ T : Z ⊗ Δ[2] ⟶ X, Z ◁ stdSimplex.δ 2 ≫ T = f.map ∧ Z ◁ stdSimplex.δ 0 ≫ T = g.map ∧
      Z ◁ stdSimplex.δ 1 ≫ T = k.map := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff f.edge g.edge k.edge).2 h
  have key : ∀ (i : Fin 3) (m : Z ⊗ Δ[1] ⟶ X),
      ((ihom Z).obj X).δ i s.simplex = yonedaEquiv (MonoidalClosed.curry m) →
        Z ◁ stdSimplex.δ i ≫ MonoidalClosed.uncurry (yonedaEquiv.symm s.simplex) = m := by
    intro i m hm
    apply MonoidalClosed.curry_injective
    rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry,
      stdSimplex.δ_comp_yonedaEquiv_symm, hm, Equiv.symm_apply_apply]
  exact ⟨_, key 2 _ s.d₂, key 0 _ s.d₀, key 1 _ s.d₁⟩

/-- Two composable families have a composite. -/
theorem exists_comp [Quasicategory X] (f : FamilyArrow a b) (g : FamilyArrow b c) :
    ∃ k : FamilyArrow a c, f.hom ≫ g.hom = k.hom := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (ihom Z).obj X) (f.hom ≫ g.hom)
  let m := MonoidalClosed.uncurry (yonedaEquiv.symm e.edge)
  have hm : yonedaEquiv (MonoidalClosed.curry m) = e.edge := by
    rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
  have key : ∀ (i : Fin 2) (d : Z ⟶ X), ((ihom Z).obj X).δ i e.edge = familyVertex d →
      Z ◁ stdSimplex.δ i ≫ m = fst Z Δ[0] ≫ d := fun i d hd => by
    apply MonoidalClosed.curry_injective
    rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry,
      stdSimplex.δ_comp_yonedaEquiv_symm, hd, familyVertex, Equiv.symm_apply_apply]
  have hs : ι₀ ≫ m = a := by
    refine Eq.trans ?_ ((congrArg (lift (𝟙 Z) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
      (key 1 a e.src_eq)).trans ?_)
    rotate_left
    · rw [lift_fst_assoc, Category.id_comp]
    · rw [← Category.assoc]
      refine congrArg (· ≫ m) ?_
      ext d z
      · rfl
      · exact stdSimplex.ext _ _ fun _ => rfl
  have ht : ι₁ ≫ m = c := by
    refine Eq.trans ?_ ((congrArg (lift (𝟙 Z) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
      (key 0 c e.tgt_eq)).trans ?_)
    rotate_left
    · rw [lift_fst_assoc, Category.id_comp]
    · rw [← Category.assoc]
      refine congrArg (· ≫ m) ?_
      ext d z
      · rfl
      · exact stdSimplex.ext _ _ fun _ => rfl
  refine ⟨⟨m, hs, ht⟩, he.symm.trans ?_⟩
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext hm.symm : e.toTruncated = (FamilyArrow.edge ⟨m, hs, ht⟩).toTruncated)

/-- Restriction of a family along a map of parameters. -/
def pre {W : SSet.{u}} (φ : W ⟶ Z) (f : FamilyArrow a b) : FamilyArrow (φ ≫ a) (φ ≫ b) :=
  ⟨φ ▷ Δ[1] ≫ f.map, by rw [← Category.assoc, ι₀_comp, Category.assoc, f.src],
    by rw [← Category.assoc, ι₁_comp, Category.assoc, f.tgt]⟩

/-- Restriction preserves composites. -/
theorem pre_hom_comp [Quasicategory X] {W : SSet.{u}} (φ : W ⟶ Z) {f : FamilyArrow a b}
    {g : FamilyArrow b c} {k : FamilyArrow a c} (h : f.hom ≫ g.hom = k.hom) :
    (f.pre φ).hom ≫ (g.pre φ).hom = (k.pre φ).hom := by
  obtain ⟨T, h₂, h₀, h₁⟩ := exists_triangle f g k h
  refine hom_comp (φ ▷ Δ[2] ≫ T) _ _ _ ?_ ?_ ?_
  · exact (whisker_exchange_assoc _ _ _).trans (congrArg (φ ▷ Δ[1] ≫ ·) h₂)
  · exact (whisker_exchange_assoc _ _ _).trans (congrArg (φ ▷ Δ[1] ≫ ·) h₀)
  · exact (whisker_exchange_assoc _ _ _).trans (congrArg (φ ▷ Δ[1] ≫ ·) h₁)

/-- Restriction depends only on the class. -/
theorem pre_hom_congr [Quasicategory X] {W : SSet.{u}} (φ : W ⟶ Z) {f g : FamilyArrow a b}
    (h : f.hom = g.hom) : (f.pre φ).hom = (g.pre φ).hom := by
  refine Eq.trans ?_ (pre_hom_comp φ ((hom_comp_id f).trans h))
  refine ((congrArg ((f.pre φ).hom ≫ ·) (hom_congr _ (FamilyArrow.id (φ ≫ b)) ?_)).trans
    (hom_comp_id _)).symm
  exact whiskerRight_fst_assoc _ _ _

/-- The two composites around a square of families have the same class. -/
theorem hom_comp_eq_of_square (S : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) {d : Z ⟶ X} (f : FamilyArrow a b)
    (g : FamilyArrow b c) (f' : FamilyArrow a d) (g' : FamilyArrow d c)
    (hf : ι₀ ≫ S = f.map) (hg' : ι₁ ≫ S = g'.map) (hf' : ι₀ ▷ Δ[1] ≫ S = f'.map)
    (hg : ι₁ ▷ Δ[1] ≫ S = g.map) :
    f.hom ≫ g.hom = f'.hom ≫ g'.hom := by
  let diag : Z ⊗ Δ[1] ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1] := lift (𝟙 _) (snd _ _)
  let upper : Z ⊗ Δ[2] ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (Z ◁ stdSimplex.σ 1) (snd _ _ ≫ stdSimplex.σ 0)
  let lower : Z ⊗ Δ[2] ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (Z ◁ stdSimplex.σ 0) (snd _ _ ≫ stdSimplex.σ 1)
  have hd₀ : ι₀ ≫ diag = (ι₀ : Z ⟶ _) ≫ ι₀ := by
    simp [diag, ι₀, comp_lift]
  have hd₁ : ι₁ ≫ diag = (ι₁ : Z ⟶ _) ≫ ι₁ := by
    simp [diag, ι₁, comp_lift]
  let k : FamilyArrow a c := ⟨diag ≫ S, by rw [reassoc_of% hd₀, hf, f.src],
    by rw [reassoc_of% hd₁, hg', g'.tgt]⟩
  let pair (p r : (Δ[1] : SSet.{u}) ⟶ Δ[1]) : Z ⊗ Δ[1] ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (Z ◁ p) (snd _ _ ≫ r)
  have hσ : ∀ (i : Fin 2) (j : Fin 3) (f : Fin 2 → Fin 2) (r : (Δ[1] : SSet.{u}) ⟶ Δ[1]),
      (∀ k, i.predAbove (j.succAbove k) = f k) →
      (∀ (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj d) x,
        stdSimplex.asOrderHom (r.app d t) x = f (stdSimplex.asOrderHom t x)) →
      stdSimplex.δ j ≫ stdSimplex.σ i = r := fun i j f r hk hr => by
    ext d t
    exact stdSimplex.ext _ _ fun x => (hk (stdSimplex.asOrderHom t x)).trans (hr d t x).symm
  have hid : ∀ (i : Fin 2) (j : Fin 3), (∀ k, i.predAbove (j.succAbove k) = k) →
      stdSimplex.δ j ≫ stdSimplex.σ i = 𝟙 (Δ[1] : SSet.{u}) := fun i j h =>
    hσ i j id _ h fun _ _ _ => rfl
  have hc : ∀ (c : Fin 2) (i : Fin 2) (j : Fin 3), (∀ k, i.predAbove (j.succAbove k) = c) →
      stdSimplex.δ j ≫ stdSimplex.σ i =
        const (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm c) := fun c i j h =>
    hσ i j _ _ h fun _ _ _ => rfl
  have hupper : ∀ (j : Fin 3), Z ◁ stdSimplex.δ j ≫ upper ≫ S =
      pair (stdSimplex.δ j ≫ stdSimplex.σ 1) (stdSimplex.δ j ≫ stdSimplex.σ 0) ≫ S := fun j => by
    rw [← Category.assoc]
    simp [upper, pair, comp_lift]
  have hlower : ∀ (j : Fin 3), Z ◁ stdSimplex.δ j ≫ lower ≫ S =
      pair (stdSimplex.δ j ≫ stdSimplex.σ 0) (stdSimplex.δ j ≫ stdSimplex.σ 1) ≫ S := fun j => by
    rw [← Category.assoc]
    simp [lower, pair, comp_lift]
  have e₀ : pair (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) = ι₀ := by
    simp [pair, ι₀]
  have e₁ : pair (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) = ι₁ := by
    simp [pair, ι₁]
  have e₀' : pair (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) = (ι₀ : Z ⟶ _) ▷ Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pair, ι₀]
    · simp [pair]
  have e₁' : pair (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) = (ι₁ : Z ⟶ _) ▷ Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pair, ι₁]
    · simp [pair]
  have ed : pair (𝟙 _) (𝟙 _) = diag := by
    simp [pair, diag]
  refine (hom_comp (upper ≫ S) f g k ?_ ?_ ?_).trans (hom_comp (lower ≫ S) f' g' k ?_ ?_ ?_).symm
  · rw [hupper, hid 1 2 (by decide), hc 0 0 2 (by decide), e₀, hf]
  · rw [hupper, hc 1 1 0 (by decide), hid 0 0 (by decide), e₁', hg]
  · rw [hupper, hid 1 1 (by decide), hid 0 1 (by decide), ed]
  · rw [hlower, hc 0 0 2 (by decide), hid 1 2 (by decide), e₀', hf']
  · rw [hlower, hid 0 0 (by decide), hc 1 1 0 (by decide), e₁, hg']
  · rw [hlower, hid 0 1 (by decide), hid 1 1 (by decide), ed]

/-- A family given on a simplicial subset extends, if it has the class of the restriction of a
family on the whole. -/
theorem exists_extension_of_hom_eq [Quasicategory X] (A : Z.Subcomplex) (f : FamilyArrow a b)
    (g : FamilyArrow (A.ι ≫ a) (A.ι ≫ b)) (h : (f.pre A.ι).hom = g.hom) :
    ∃ f' : FamilyArrow a b, A.ι ▷ Δ[1] ≫ f'.map = g.map := by
  obtain ⟨T, h₂, h₀, h₁⟩ := exists_triangle (f.pre A.ι) (FamilyArrow.id _) g
    ((hom_comp_id _).trans h)
  let a₁ : Z ⊗ (Λ[2, 1] : SSet.{u}) ⟶ X := MonoidalClosed.uncurry
    (horn₂₁.isPushout.{u}.desc (MonoidalClosed.curry f.map)
      (MonoidalClosed.curry (fst Z Δ[1] ≫ b)) (by
        rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
          whiskerLeft_fst_assoc]
        refine congrArg MonoidalClosed.curry (Eq.trans ?_ (congrArg (fst Z Δ[0] ≫ ·) f.tgt))
        refine Eq.trans (congrArg (· ≫ f.map) ?_) (Category.assoc _ _ _)
        ext d ⟨z, t⟩
        · rfl
        · exact stdSimplex.ext _ _ fun i => by
            change (0 : Fin 2).succAbove (stdSimplex.asOrderHom t i) = (1 : Fin 2)
            rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom t i) 0]
            rfl))
  have ha : A.ι ▷ (Λ[2, 1] : SSet.{u}) ≫ a₁ =
      (A : SSet.{u}) ◁ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ T := by
    apply MonoidalClosed.curry_injective
    apply horn₂₁.isPushout.hom_ext
    · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
        whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left,
        horn₂₁.isPushout.inl_desc, MonoidalClosed.uncurry_curry, ← whiskerLeft_comp_assoc]
      refine congrArg MonoidalClosed.curry (h₂.symm.trans ?_)
      exact congrArg (fun φ => (A : SSet.{u}) ◁ φ ≫ T) (horn.ι_ι 1 2 (by simp)).symm
    · rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
        whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left,
        horn₂₁.isPushout.inr_desc, MonoidalClosed.uncurry_curry, ← whiskerLeft_comp_assoc]
      refine congrArg MonoidalClosed.curry ?_
      refine Eq.trans ?_ (h₀.symm.trans
        (congrArg (fun φ => (A : SSet.{u}) ◁ φ ≫ T) (horn.ι_ι 1 0 (by simp)).symm))
      exact whiskerRight_fst_assoc _ _ _
  obtain ⟨F, hF⟩ := exists_inner_extension
    (innerAnodyneExtensions_unionProd_ι A (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
      (innerAnodyneExtensions.horn_ι (by decide) (by decide)))
    ((Subcomplex.unionProd.isPushout A (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)).desc a₁ T ha)
  have hF₁ : Z ◁ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ F = a₁ := by
    rw [← Subcomplex.unionProd.ι₁_ι A, Category.assoc, hF, IsPushout.inl_desc]
  have hF₂ : A.ι ▷ Δ[2] ≫ F = T := by
    rw [← Subcomplex.unionProd.ι₂_ι A (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex),
      Category.assoc, hF, IsPushout.inr_desc]
  have face : ∀ (j : Fin 3) (m : Z ⊗ Δ[1] ⟶ X) (e : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 1] : SSet.{u})),
      e ≫ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι = stdSimplex.δ j →
      Z ◁ e ≫ a₁ = m → Z ◁ stdSimplex.δ j ≫ F = m := by
    intro j m e he hm
    rw [← he, whiskerLeft_comp_assoc, hF₁, hm]
  have f₂ : Z ◁ stdSimplex.δ 2 ≫ F = f.map := face 2 _ horn₂₁.ι₀₁ (horn.ι_ι 1 2 (by simp)) (by
    rw [← MonoidalClosed.uncurry_natural_left, horn₂₁.isPushout.inl_desc,
      MonoidalClosed.uncurry_curry])
  have f₀ : Z ◁ stdSimplex.δ 0 ≫ F = fst Z Δ[1] ≫ b :=
    face 0 _ horn₂₁.ι₁₂ (horn.ι_ι 1 0 (by simp)) (by
      rw [← MonoidalClosed.uncurry_natural_left, horn₂₁.isPushout.inr_desc,
        MonoidalClosed.uncurry_curry])
  refine ⟨⟨Z ◁ stdSimplex.δ 1 ≫ F, ?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, f₂, f.src]
  · rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, f₀, ι₁_fst_assoc]
  · exact (whisker_exchange_assoc _ _ _).symm.trans ((congrArg (_ ≫ ·) hF₂).trans h₁)

end FamilyArrow

/-- Composable families of edges of an inner fibration compose over a given family of triangles of
the base. -/
theorem exists_family_triangle {p : X ⟶ S} [InnerFibration p] (h₀₁ h₁₂ : Z ⊗ Δ[1] ⟶ X)
    (hcomp : atVertex Z 1 ≫ h₀₁ = atVertex Z 0 ≫ h₁₂) (w : Z ⊗ Δ[2] ⟶ S)
    (hw₂ : h₀₁ ≫ p = Z ◁ stdSimplex.δ 2 ≫ w) (hw₀ : h₁₂ ≫ p = Z ◁ stdSimplex.δ 0 ≫ w) :
    ∃ T : Z ⊗ Δ[2] ⟶ X,
      Z ◁ stdSimplex.δ 2 ≫ T = h₀₁ ∧ Z ◁ stdSimplex.δ 0 ≫ T = h₁₂ ∧ T ≫ p = w := by
  let u := horn₂₁.isPushout.{u}.desc (MonoidalClosed.curry h₀₁) (MonoidalClosed.curry h₁₂) (by
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    refine Eq.trans ?_ ((congrArg (fst Z Δ[0] ≫ ·) hcomp).trans ?_)
    · rw [← Category.assoc]
      refine congrArg (· ≫ h₀₁) ?_
      ext d ⟨z, t⟩
      · rfl
      · exact stdSimplex.ext _ _ fun x => by
          change Fin.succAbove 0 (stdSimplex.asOrderHom t x) = (1 : Fin 2)
          rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom t x) 0]
          rfl
    · rw [← Category.assoc]
      refine congrArg (· ≫ h₁₂) ?_
      ext d ⟨z, t⟩
      · rfl
      · exact stdSimplex.ext _ _ fun x => by
          change (0 : Fin 2) = Fin.succAbove 1 (stdSimplex.asOrderHom t x)
          rw [Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom t x) 0]
          rfl)
  have hu₀₁ : horn₂₁.ι₀₁ ≫ u = MonoidalClosed.curry h₀₁ := horn₂₁.isPushout.inl_desc _ _ _
  have hu₁₂ : horn₂₁.ι₁₂ ≫ u = MonoidalClosed.curry h₁₂ := horn₂₁.isPushout.inr_desc _ _ _
  have sq : CommSq u Λ[2, 1].ι ((ihom Z).map p) (MonoidalClosed.curry w) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [reassoc_of% hu₀₁, ← MonoidalClosed.curry_natural_right, hw₂,
        MonoidalClosed.curry_natural_left, ← Category.assoc]
      exact congrArg (· ≫ MonoidalClosed.curry w) (horn.ι_ι 1 2 (by simp)).symm
    · rw [reassoc_of% hu₁₂, ← MonoidalClosed.curry_natural_right, hw₀,
        MonoidalClosed.curry_natural_left, ← Category.assoc]
      exact congrArg (· ≫ MonoidalClosed.curry w) (horn.ι_ι 1 0 (by simp)).symm⟩
  have : HasLiftingProperty (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ((ihom Z).map p) :=
    mem_innerFibrations _ _ (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  refine ⟨MonoidalClosed.uncurry sq.lift, ?_, ?_, ?_⟩
  · refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry]
    refine Eq.trans ?_ hu₀₁
    conv_rhs => rw [← sq.fac_left]
    rw [← Category.assoc]
    exact congrArg (· ≫ sq.lift) (horn.ι_ι 1 2 (by simp)).symm
  · refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry]
    refine Eq.trans ?_ hu₁₂
    conv_rhs => rw [← sq.fac_left]
    rw [← Category.assoc]
    exact congrArg (· ≫ sq.lift) (horn.ι_ι 1 0 (by simp)).symm
  · rw [← MonoidalClosed.uncurry_natural_right, sq.fac_right, MonoidalClosed.uncurry_curry]

/-- A family of triangles in a nerve is determined by its faces opposite to the vertices `2`
and `0`. -/
theorem nerve_prism_hom_ext {D : Type u} [Category.{0} D] {w w' : Z ⊗ Δ[2] ⟶ nerve D}
    (h₂ : Z ◁ stdSimplex.δ 2 ≫ w = Z ◁ stdSimplex.δ 2 ≫ w')
    (h₀ : Z ◁ stdSimplex.δ 0 ≫ w = Z ◁ stdSimplex.δ 0 ≫ w') : w = w' := by
  have face : ∀ (i : Fin 3) {n : SimplexCategoryᵒᵖ} (z : Z.obj n)
      (t : (Δ[1] : SSet.{u}).obj n), (i = 2 ∨ i = 0) →
      w.app n (z, (stdSimplex.δ i).app n t) = w'.app n (z, (stdSimplex.δ i).app n t) := by
    rintro i n z t (rfl | rfl)
    · exact congrArg (fun φ : Z ⊗ Δ[1] ⟶ nerve D => φ.app n (z, t)) h₂
    · exact congrArg (fun φ : Z ⊗ Δ[1] ⟶ nerve D => φ.app n (z, t)) h₀
  have cases : ∀ (r : SimplexCategory) (g : r ⟶ ⦋2⦌), (∀ x, g.toOrderHom x ≠ 2) →
      ∃ g', g' ≫ SimplexCategory.δ (2 : Fin 3) = g := fun r g hg =>
    ⟨SimplexCategory.Hom.mk ⟨fun x => Fin.predAbove 1 (g.toOrderHom x),
        fun _ _ h => Fin.predAbove_right_monotone _ (g.toOrderHom.monotone h)⟩, by
      ext x : 3
      change (2 : Fin 3).succAbove ((1 : Fin 2).predAbove (g.toOrderHom x)) = g.toOrderHom x
      have := hg x
      generalize g.toOrderHom x = a at this
      fin_cases a
      · rfl
      · rfl
      · exact absurd rfl this⟩
  have cases₀ : ∀ (r : SimplexCategory) (g : r ⟶ ⦋2⦌), (∀ x, g.toOrderHom x ≠ 0) →
      ∃ g', g' ≫ SimplexCategory.δ (0 : Fin 3) = g := fun r g hg =>
    ⟨SimplexCategory.Hom.mk ⟨fun x => Fin.predAbove 0 (g.toOrderHom x),
        fun _ _ h => Fin.predAbove_right_monotone _ (g.toOrderHom.monotone h)⟩, by
      ext x : 3
      change (0 : Fin 3).succAbove ((0 : Fin 2).predAbove (g.toOrderHom x)) = g.toOrderHom x
      have := hg x
      generalize g.toOrderHom x = a at this
      fin_cases a
      · exact absurd rfl this
      · rfl
      · rfl⟩
  refine SSet.nerve_hom_ext_of_edges fun e => ?_
  obtain ⟨z, g, rfl⟩ : ∃ z g, e = (z, stdSimplex.objEquiv.symm g) :=
    ⟨e.1, stdSimplex.objEquiv e.2, Prod.ext rfl (Equiv.symm_apply_apply _ _).symm⟩
  by_cases hg : ∀ x, g.toOrderHom x ≠ 2
  · obtain ⟨g', rfl⟩ := cases _ g hg
    exact face 2 z (stdSimplex.objEquiv.symm g') (Or.inl rfl)
  by_cases hg₀ : ∀ x, g.toOrderHom x ≠ 0
  · obtain ⟨g', rfl⟩ := cases₀ _ g hg₀
    exact face 0 z (stdSimplex.objEquiv.symm g') (Or.inr rfl)
  -- the edge from `0` to `2` is the long edge of a triangle over the whole of `Δ[2]`
  let y : (Z ⊗ Δ[2] : SSet.{u}) _⦋2⦌ :=
    (Z.σ 1 z, stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hface : ∀ k : Fin 3, (Z ⊗ Δ[2] : SSet.{u}).δ k y =
      (Z.δ k (Z.σ 1 z), (stdSimplex.δ k).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun k =>
    Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl)
  have hy : w.app _ y = w'.app _ y := nerve_ext_two
    (by rw [← δ_naturality_apply, ← δ_naturality_apply, hface]; exact face 2 _ _ (Or.inl rfl))
    (by rw [← δ_naturality_apply, ← δ_naturality_apply, hface]; exact face 0 _ _ (Or.inr rfl))
  have he : (Z ⊗ Δ[2] : SSet.{u}).δ 1 y = (z, stdSimplex.objEquiv.symm g) := by
    refine Prod.ext (δ_comp_σ_self_apply (i := (1 : Fin 2)) z) ?_
    refine stdSimplex.ext _ _ fun x => ?_
    push Not at hg hg₀
    obtain ⟨a, ha⟩ := hg
    obtain ⟨b, hb⟩ := hg₀
    have h01 : g.toOrderHom 0 = 0 :=
      le_antisymm ((g.toOrderHom.monotone (Fin.zero_le b)).trans hb.le) (Fin.zero_le _)
    have h12 : g.toOrderHom 1 = 2 :=
      le_antisymm (Fin.le_last _) (ha.ge.trans (g.toOrderHom.monotone (Fin.le_last a)))
    fin_cases x
    · exact h01.symm
    · exact h12.symm
  rw [← he, δ_naturality_apply w 1 y, δ_naturality_apply w' 1 y, hy]

/-- Families over a triangle of the base compose. -/
theorem FamilyArrow.exists_comp_over {p : X ⟶ S} [InnerFibration p] {a b c : Z ⟶ X}
    (f : FamilyArrow a b) (g : FamilyArrow b c) (w : Z ⊗ Δ[2] ⟶ S)
    (hw₂ : f.map ≫ p = Z ◁ stdSimplex.δ 2 ≫ w) (hw₀ : g.map ≫ p = Z ◁ stdSimplex.δ 0 ≫ w) :
    ∃ k : FamilyArrow a c, k.map ≫ p = Z ◁ stdSimplex.δ 1 ≫ w ∧ f.hom ≫ g.hom = k.hom := by
  obtain ⟨T, h₂, h₀, hT⟩ := exists_family_triangle f.map g.map (f.tgt.trans g.src.symm) w hw₂ hw₀
  refine ⟨⟨Z ◁ stdSimplex.δ 1 ≫ T, ?_, ?_⟩, by rw [Category.assoc, hT],
    FamilyArrow.hom_comp T f g _ h₂ h₀ rfl⟩
  · rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, h₂, f.src]
  · rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, h₀, g.tgt]

end

end InfinityCat.Monadicity
