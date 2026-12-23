import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Gluing
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangulation
import Canon.Lemmas.Surface.IdealRealization.ModelPattern
import Canon.Lemmas.Surface.IdealRealization.TruncatedType
import Canon.Lemmas.Surface.DiscType

/-!
# Flags of genus zero glue to a sphere

Finitely many flags with three changes, all involutions that reverse a sign, glue their triangles
to a closed oriented surface: read counterclockwise for the flags of positive sign and clockwise
for the others, the triangles are those of a labelling of sides. The surface is a sphere when the
flags are connected and twice the number of classes of corners exceeds the number of flags by
four, which says that the Euler characteristic is two.

## Main definitions

* `LatticeConjectures.FlagSurface.side`: the labels of the sides of the triangles.
* `LatticeConjectures.FlagSurface.spaceHomeomorph`: the glued space is that of the labelling.

## Main results

* `LatticeConjectures.FlagSurface.nonempty_homeomorph_sphere`: genus zero gives the sphere.
-/

open Function Set Surface Metric
open scoped Manifold

noncomputable section

namespace LatticeConjectures.FlagSurface

universe u

variable {Φ : Type u} (c : Fin 3 → Φ → Φ) (ε : Φ → Bool)

/-- The entry at the corner `k` of the triangle of a flag with sign `b`: the triangles of negative
flags are mirrored, so that all are read counterclockwise. -/
def cornerEntry (b : Bool) (k : Fin 3) : Fin 3 :=
  bif b then k else -k

/-- Reading the corners is an involution. -/
theorem involutive_cornerEntry (b : Bool) : Involutive (cornerEntry b) := by
  intro k
  cases b <;> simp [cornerEntry]

/-- The flags of positive sign name the sides: the positive one of two flags that differ in the
entry `i`. -/
def positiveFlag (hε : ∀ i f, ε (c i f) = !ε f) (i : Fin 3) (f : Φ) : {f // ε f = true} :=
  if h : ε f then ⟨f, h⟩ else ⟨c i f, by rw [hε]; simpa using h⟩

variable {c ε} (hinv : ∀ i, Involutive (c i)) (hε : ∀ i f, ε (c i f) = !ε f)

/-- The labels of the sides: the side `k` of a flag is named by the entry opposite to it and the
positive flag there. -/
def side (f : Φ) (k : Fin 3) : Fin 3 × {f // ε f = true} :=
  (cornerEntry (ε f) (k + 2), positiveFlag c ε hε (cornerEntry (ε f) (k + 2)) f)

include hinv in
/-- Two sides have one label exactly when they are opposite to one entry and their flags are
equal or differ in it. -/
theorem side_eq_iff (f g : Φ) (k l : Fin 3) :
    side hε f k = side hε g l ↔ cornerEntry (ε f) (k + 2) = cornerEntry (ε g) (l + 2) ∧
      (g = f ∨ g = c (cornerEntry (ε f) (k + 2)) f) := by
  simp only [side, Prod.ext_iff, and_congr_right_iff]
  intro h
  rw [← h]
  generalize cornerEntry (ε f) (k + 2) = i
  simp only [positiveFlag]
  constructor
  · intro he
    split_ifs at he with hf hg hg <;> simp only [Subtype.mk.injEq] at he
    · exact Or.inl he.symm
    · exact Or.inr (by rw [he, hinv i g])
    · exact Or.inr he.symm
    · exact Or.inl ((hinv i).injective he).symm
  · rintro (rfl | rfl)
    · rfl
    · split_ifs with hf hg hg
      · rw [hε] at hg
        simp [hf] at hg
      · simp [hinv i f]
      · rfl
      · rw [hε] at hg
        simp [hf] at hg

include hinv in
/-- Two different sides with one label belong to two flags that differ in their entry. -/
theorem eq_change_of_side_eq {f g : Φ} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (h : side hε f k = side hε g l) : g = c (cornerEntry (ε f) (k + 2)) f := by
  obtain ⟨h₁, rfl | h₂⟩ := (side_eq_iff hinv hε f g k l).1 h
  · have hkl : k = l := add_right_cancel ((involutive_cornerEntry _).injective h₁)
    exact absurd (by rw [hkl]) hne
  · exact h₂

include hinv in
/-- No label names three sides. -/
theorem sideLeTwo_side : SideLeTwo (side hε) :=
  sideLeTwo_of_injOn ε fun p q hpq h => by
    by_contra hne
    have h' := eq_change_of_side_eq hinv hε hne h
    rw [h', hε] at hpq
    simp at hpq

/-- Every label names a side. -/
theorem exists_side_eq (e : Fin 3 × {f // ε f = true}) : ∃ f k, side hε f k = e := by
  obtain ⟨i, f, hf⟩ := e
  refine ⟨f, i - 2, ?_⟩
  simp [side, cornerEntry, hf, positiveFlag]

include hinv in
/-- Every side is glued to another one. -/
theorem exists_ne_side_eq (p : Φ × Fin 3) :
    ∃ q, q ≠ p ∧ side hε q.1 q.2 = side hε p.1 p.2 := by
  obtain ⟨f, k⟩ := p
  set i := cornerEntry (ε f) (k + 2) with hi
  refine ⟨(c i f, cornerEntry (!ε f) i - 2), fun h => ?_,
    ((side_eq_iff hinv hε f (c i f) k _).2 ⟨?_, Or.inr rfl⟩).symm⟩
  · have := congrArg ε (congrArg Prod.fst h)
    rw [hε] at this
    simp at this
  · rw [hε, sub_add_cancel, involutive_cornerEntry]

/-- Read the coordinates of a triangle at its corners. -/
def reindex (b : Bool) (t : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => (t : Fin 3 → ℝ) (cornerEntry b k), fun _ => t.2.1 _,
    (Equiv.sum_comp (involutive_cornerEntry b).toPerm (t : Fin 3 → ℝ)).trans t.2.2⟩

/-- The coordinate read at a corner. -/
theorem coe_reindex (b : Bool) (t : stdSimplex ℝ (Fin 3)) :
    (reindex b t : Fin 3 → ℝ) = fun k => (t : Fin 3 → ℝ) (cornerEntry b k) :=
  rfl

/-- Reading twice gives back the coordinates. -/
theorem reindex_reindex (b : Bool) (t : stdSimplex ℝ (Fin 3)) : reindex b (reindex b t) = t :=
  Subtype.ext (funext fun k => congrArg (t : Fin 3 → ℝ) (involutive_cornerEntry b k))

/-- Reading is continuous. -/
theorem continuous_reindex (b : Bool) : Continuous (reindex b) :=
  Continuous.subtype_mk
    (continuous_pi fun k => SimplexGluing.continuous_simplexCoord (cornerEntry b k)) _

include hinv in
/-- The space glued from the triangles of the flags is the glued space of the labelling. -/
def spaceHomeomorph : SimplexGluing.Space c ≃ₜ ClosedRealization (side hε) where
  toFun := Quot.lift (fun a => ClosedRealization.mk (side hε) a.1 (reindex (ε a.1) a.2)) (by
    rintro ⟨f, t⟩ ⟨g, u⟩ ⟨i, rfl, rfl, hi⟩
    have key : ∀ (b : Bool) (i : Fin 3),
        cornerEntry b (cornerEntry b i + 1 + 2) = i ∧
        cornerEntry (!b) (cornerEntry (!b) i + 1 + 2) = i ∧
        cornerEntry (!b) (cornerEntry (!b) i + 1) = cornerEntry b (cornerEntry b i + 1 + 1) ∧
        cornerEntry (!b) (cornerEntry (!b) i + 1 + 1) = cornerEntry b (cornerEntry b i + 1) := by
      decide
    obtain ⟨k₁, k₂, k₃, k₄⟩ := key (ε f) i
    refine Quot.sound ⟨cornerEntry (ε f) i + 1, cornerEntry (!ε f) i + 1, fun h => ?_,
      (side_eq_iff hinv hε f _ _ _).2 ⟨?_, Or.inr ?_⟩, ?_, ?_, ?_, ?_⟩
    · have := congrArg ε (congrArg Prod.fst h)
      rw [hε] at this
      simp at this
    · rw [hε, k₁, k₂]
    · rw [k₁]
    · simpa only [coe_reindex, k₁] using hi
    · simpa only [coe_reindex, hε, k₂] using hi
    · simp only [coe_reindex, hε, k₃]
    · simp only [coe_reindex, hε, k₄])
  invFun := Quot.lift (fun a => SimplexGluing.mk c a.1 (reindex (ε a.1) a.2)) (by
    rintro ⟨f, x⟩ ⟨g, y⟩ ⟨k, l, hne, hs, hx, hy, h₁, h₂⟩
    obtain ⟨hi, -⟩ := (side_eq_iff hinv hε f g k l).1 hs
    obtain rfl := eq_change_of_side_eq hinv hε hne hs
    set i := cornerEntry (ε f) (k + 2) with hidef
    have hc : ∀ (b : Bool) (k l : Fin 3), cornerEntry b (k + 2) = cornerEntry (!b) (l + 2) →
        ∀ j, (cornerEntry b j = k + 2 ∧ cornerEntry (!b) j = l + 2) ∨
          (cornerEntry b j = k + 1 ∧ cornerEntry (!b) j = l) ∨
          (cornerEntry b j = k ∧ cornerEntry (!b) j = l + 1) := by
      decide
    rw [hε] at hi
    refine Quot.sound ⟨i, rfl, Subtype.ext (funext fun j => ?_), ?_⟩
    · change (x : Fin 3 → ℝ) (cornerEntry (ε f) j) = (y : Fin 3 → ℝ) (cornerEntry (ε (c i f)) j)
      rw [hε]
      rcases hc (ε f) k l hi j with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact hx.trans hy.symm
      · exact h₁.symm
      · exact h₂.symm
    · change (x : Fin 3 → ℝ) (cornerEntry (ε f) i) = 0
      rw [hidef, involutive_cornerEntry]
      exact hx)
  left_inv y := by
    obtain ⟨⟨f, t⟩, rfl⟩ := Quot.exists_rep y
    exact congrArg (SimplexGluing.mk c f) (reindex_reindex _ _)
  right_inv y := by
    obtain ⟨⟨f, t⟩, rfl⟩ := Quot.exists_rep y
    exact congrArg (ClosedRealization.mk (side hε) f) (reindex_reindex _ _)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun f =>
    (continuous_quot_mk.comp continuous_sigmaMk).comp (continuous_reindex (ε f)))
  continuous_invFun := continuous_quot_lift _ (continuous_sigma fun f =>
    (SimplexGluing.continuous_mk c f).comp (continuous_reindex (ε f)))

/-- The class of a corner: its entry and its flag up to changes of the other entries. -/
def cornerClass (p : Φ × Fin 3) :
    Σ i : Fin 3, Quotient (SimplexGluing.changeSetoid c {j | j ≠ i}) :=
  ⟨cornerEntry (ε p.1) p.2, Quotient.mk _ p.1⟩

include hinv in
/-- The classes of corners are the classes of flags under the changes of two entries. -/
theorem card_quot_cornerGlued :
    Nat.card (Quot (CornerGlued (side hε))) =
      Nat.card (Σ i : Fin 3, Quotient (SimplexGluing.changeSetoid c {j | j ≠ i})) := by
  refine card_quot_eq_of_forall (cornerClass (ε := ε)) ?_ ?_ ?_
  · rintro ⟨f, k⟩ ⟨g, l⟩ ⟨hne, h⟩
    obtain ⟨hi, -⟩ := (side_eq_iff hinv hε f g k (l + 2)).1 h
    obtain rfl := eq_change_of_side_eq hinv hε hne h
    rw [hε] at hi
    have key : ∀ (b : Bool) (k l : Fin 3),
        cornerEntry b (k + 2) = cornerEntry (!b) (l + 2 + 2) →
        cornerEntry b k = cornerEntry (!b) l ∧ cornerEntry b (k + 2) ≠ cornerEntry b k := by
      decide
    obtain ⟨he, hne'⟩ := key _ _ _ hi
    rw [cornerClass, cornerClass, hε]
    dsimp only
    have hq : ∀ i i' : Fin 3, i = i' → cornerEntry (ε f) (k + 2) ≠ i →
        (⟨i, Quotient.mk _ f⟩ : Σ i : Fin 3, Quotient (SimplexGluing.changeSetoid c {j | j ≠ i})) =
          ⟨i', Quotient.mk _ (c (cornerEntry (ε f) (k + 2)) f)⟩ := by
      rintro i _ rfl hi'
      exact Sigma.ext rfl (heq_of_eq (Quotient.sound (SimplexGluing.changeSetoid_change c hi' f)))
    exact hq _ _ he hne'
  · rintro ⟨i, q⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep q
    exact ⟨(f, cornerEntry (ε f) i), by rw [cornerClass, involutive_cornerEntry]⟩
  · rintro ⟨f, k⟩ ⟨g, l⟩ h
    obtain ⟨hi, hfg⟩ := Sigma.mk.inj_iff.1 h
    have key : ∀ i : Fin 3, ∀ f g, SimplexGluing.changeSetoid c {j | j ≠ i} f g →
        Quot.mk (CornerGlued (side hε)) (f, cornerEntry (ε f) i) =
          Quot.mk _ (g, cornerEntry (ε g) i) := by
      intro i f g hfg
      refine SimplexGluing.changeSetoid_induction c
        (fun f => Quot.mk (CornerGlued (side hε)) (f, cornerEntry (ε f) i)) (fun j hj a => ?_) hfg
      have hd : ∀ (b : Bool) (i j : Fin 3), j ≠ i →
          cornerEntry b (cornerEntry b i + 2) = j ∧
            cornerEntry (!b) (cornerEntry (!b) i + 2 + 2) = j ∨
          cornerEntry (!b) (cornerEntry (!b) i + 2) = j ∧
            cornerEntry b (cornerEntry b i + 2 + 2) = j := by
        decide
      have hne : ∀ k l : Fin 3, (a, k) ≠ (c j a, l) := fun k l h => by
        have := congrArg ε (congrArg Prod.fst h)
        rw [hε] at this
        simp at this
      rcases hd (ε a) i j hj with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · refine (Quot.sound ⟨hne _ _, ?_⟩).symm
        refine (side_eq_iff hinv hε _ _ _ _).2 ⟨?_, Or.inr ?_⟩
        · rw [hε, e₁, e₂]
        · rw [e₁]
      · refine Quot.sound ⟨(hne _ _).symm, ?_⟩
        refine (side_eq_iff hinv hε _ _ _ _).2 ⟨?_, Or.inr ?_⟩
        · rw [hε, e₁, e₂]
        · rw [hε, e₁, hinv j a]
    refine Quot.eqvGen_exact ?_
    rw [← involutive_cornerEntry (ε f) k, ← involutive_cornerEntry (ε g) l, ← hi]
    refine key _ f g ?_
    have hfg' : ∀ i i' : Fin 3, i = i' →
        HEq (Quotient.mk (SimplexGluing.changeSetoid c {j | j ≠ i}) f)
          (Quotient.mk (SimplexGluing.changeSetoid c {j | j ≠ i'}) g) →
        SimplexGluing.changeSetoid c {j | j ≠ i} f g := by
      rintro i _ rfl h
      exact Quotient.exact (eq_of_heq h)
    exact hfg' _ _ hi hfg

include hinv hε in
/-- The glued space of the labelling is connected when the flags are. -/
theorem connectedSpace_side (f₀ : Φ)
    (hconn : ∀ f, SimplexGluing.changeSetoid c Set.univ f f₀) :
    ConnectedSpace (IdealRealization (side hε)) := by
  refine IdealRealization.connectedSpace_of_faceLinked f₀ fun f => ?_
  have hstep : ∀ i a, FaceLinked (side hε) a (c i a) := fun i a =>
    ⟨cornerEntry (ε a) i - 2, cornerEntry (!ε a) i - 2, (side_eq_iff hinv hε _ _ _ _).2
      ⟨by rw [hε, sub_add_cancel, sub_add_cancel, involutive_cornerEntry, involutive_cornerEntry],
        Or.inr (by rw [sub_add_cancel, involutive_cornerEntry])⟩⟩
  have h := SimplexGluing.changeSetoid_induction c
    (fun a => Relation.ReflTransGen (FaceLinked (side hε)) a f₀) (fun i _ a => ?_) (hconn f)
  · rw [h]
  · refine propext ⟨fun h => Relation.ReflTransGen.head (hstep i a) h, fun h => ?_⟩
    refine Relation.ReflTransGen.head ?_ h
    have := hstep i (c i a)
    rwa [hinv i a] at this

include hinv hε in
/-- Connected flags glue their triangles, corners removed, to a surface whose genus is counted by
flags and classes of corners. -/
theorem exists_isOfType_side [Finite Φ] [Nonempty Φ]
    (hconn : ∀ f g, SimplexGluing.changeSetoid c Set.univ f g) :
    ∃ g, IsOfType (IdealRealization (side hε)) g 0 (Nat.card (Quot (CornerGlued (side hε)))) ∧
      4 * g + 2 * Nat.card (Σ i : Fin 3, Quotient (SimplexGluing.changeSetoid c {j | j ≠ i})) =
        Nat.card Φ + 4 := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  have hs := sideLeTwo_side hinv hε
  have : Fact (SideLeTwo (side hε)) := ⟨hs⟩
  obtain ⟨f₀⟩ := (inferInstance : Nonempty Φ)
  have := connectedSpace_side hinv hε f₀ (fun f => hconn f f₀)
  obtain ⟨g, hg, hcount⟩ :=
    IdealRealization.exists_isOfType hs (exists_side_eq hε) (exists_ne_side_eq hinv hε)
  refine ⟨g, hg, ?_⟩
  have hhalf : Fintype.card {f // ε f = true} = Fintype.card {f // ¬ε f = true} :=
    Fintype.card_congr ((hinv 0).toPerm.subtypeEquiv fun f => by simp [hε])
  have hsum := Fintype.card_congr (Equiv.sumCompl fun f => ε f = true)
  rw [Fintype.card_sum] at hsum
  rw [Fintype.card_prod, Fintype.card_fin, card_quot_cornerGlued hinv hε] at hcount
  rw [Nat.card_eq_fintype_card (α := Φ)]
  omega

include hinv hε in
/-- **Genus zero gives the sphere.** Connected flags whose changes are involutions reversing a
sign glue their triangles to a sphere when twice the number of classes of corners is the number
of flags plus four. -/
theorem nonempty_homeomorph_sphere [Finite Φ] [Nonempty Φ]
    (hconn : ∀ f g, SimplexGluing.changeSetoid c Set.univ f g)
    (hchi : 2 * Nat.card (Σ i : Fin 3, Quotient (SimplexGluing.changeSetoid c {j | j ≠ i})) =
      Nat.card Φ + 4) :
    Nonempty (SimplexGluing.Space c ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  have hs := sideLeTwo_side hinv hε
  have : Fact (SideLeTwo (side hε)) := ⟨hs⟩
  obtain ⟨f₀⟩ := (inferInstance : Nonempty Φ)
  have := connectedSpace_side hinv hε f₀ (fun f => hconn f f₀)
  have hsurj := exists_side_eq hε
  have hclosed := exists_ne_side_eq hinv hε
  obtain ⟨g, hg, hcount⟩ := exists_isOfType_side hinv hε hconn
  obtain rfl : g = 0 := by omega
  obtain ⟨K, _, _, _, o, W, T, U, lam, -, -, -, hK, -, hside, -⟩ :=
    IdealRealization.exists_closedTriangulation (side := side hε) hsurj
      (fun f k hb => by
        obtain ⟨⟨g, l⟩, hne, hgl⟩ := hclosed (f, k)
        exact hne (hb (g, l) hgl))
      hg
  obtain ⟨h⟩ := nonempty_homeomorph_of_isOfType hK
    (isOfType_of_homeomorph_standard (Homeomorph.setCongr standard_zero_eq_sphere.symm) :
      IsOfType (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 0 0)
  obtain ⟨side', _, _, _, e, _⟩ := T
  obtain rfl : side' = side hε := hside
  exact ⟨((spaceHomeomorph hinv hε).trans e).trans h⟩

end LatticeConjectures.FlagSurface
