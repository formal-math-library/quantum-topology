import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Truncation

/-!
# The handedness of the braiding of a truncation

Let the two products of a connected triple Segal space be compared with the tensor product of
graded lines along a fully faithful monoidal functor, the lines being graded by the integers and
braided by `2 ^ (x y)`.  Then every braiding of the truncation with comparisons to these
products braids an object of degree `x` with itself by `2 ^ (x x)`.  So at most one of a
braiding and its reverse has comparisons.

Indeed the comparisons and those along the functor differ at a point over a triangle by a factor
which only depends on the degrees of the two edges.  On the squares with entries `0, x, x, 0`
and `x, 0, 0, x` the interchange has the same factors on its rows and on its columns, so the
self-braidings of degree `x` agree.

## Main results

* `HigherFusion.scalar_braiding_self_eq`: the self-braiding is that of the lines.
* `HigherFusion.exists_handed_comparisons`: on the grid delooping of the lines a braiding has
  comparisons and its reverse has none.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CategoryTheory.RibbonBalancedSanity
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace HigherFusion

/-- The scalar of an isomorphism of lines is not zero. -/
theorem scalar_ne_zero {X Y : Ln ℤ} (f : X ⟶ Y) [IsIso f] : v f ≠ 0 := fun h => by
  have h' : v f * v (inv f) = 1 := congrArg v (IsIso.hom_inv_id f)
  rw [h, zero_mul] at h'
  exact zero_ne_one h'

section OneDirection

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}
  [MonoidalCategory (hoCat (X _⦋1⦌))] {G : hoCat (X _⦋1⦌) ⥤ Ln ℤ} [G.Monoidal]
  (τ : EdgeProduct X) (γ : ProductAlong G)

/-- The factor between two comparisons of the product at a point over a triangle. -/
def productRatio (t : hoCat (X _⦋2⦌)) : ℂ :=
  v (μ G _ _ ≫ G.map (τ.hom.app t)) / v (γ.hom.app t)

/-- The factor is not zero. -/
theorem productRatio_ne_zero (t : hoCat (X _⦋2⦌)) : productRatio τ γ t ≠ 0 :=
  div_ne_zero (scalar_ne_zero _) (scalar_ne_zero _)

/-- A component is the factor times the other comparison. -/
theorem scalar_at (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) :
    v (μ G a b ≫ G.map (τ.at t ha hb hc).hom) = productRatio τ γ t * v (γ.at t ha hb hc) := by
  subst ha hb hc
  simp only [EdgeProduct.at, ProductAlong.at, eqToIso_refl, Iso.trans_hom,
    MonoidalCategory.tensorIso_hom, Iso.refl_hom, id_tensorHom_id, Category.id_comp,
    Category.comp_id, eqToHom_refl, CategoryTheory.Functor.map_id, Iso.app_hom, productRatio]
  refine (div_mul_cancel₀ _ (scalar_ne_zero (γ.hom.app t))).symm.trans ?_
  exact congrArg₂ (· * ·) rfl (mul_one _).symm

omit [MonoidalCategory (hoCat (X _⦋1⦌))] [G.Monoidal] in
/-- The scalar of a comparison between named edges is not zero. -/
theorem scalar_at_ne_zero (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) : v (γ.at t ha hb hc) ≠ 0 := by
  subst ha hb hc
  have : IsIso (γ.at t rfl rfl rfl) := by
    simp only [ProductAlong.at, eqToHom_refl, CategoryTheory.Functor.map_id]
    infer_instance
  exact scalar_ne_zero _

/-- The factor is the same at isomorphic points. -/
theorem productRatio_eq_of_iso {t t' : hoCat (X _⦋2⦌)} (θ : t ≅ t') :
    productRatio τ γ t = productRatio τ γ t' := by
  let f₂ := (hoCat.map (X.δ 2)).map θ.hom
  let f₀ := (hoCat.map (X.δ 0)).map θ.hom
  let f₁ := (hoCat.map (X.δ 1)).map θ.hom
  have h : (f₂ ⊗ₘ f₀) ≫ τ.hom.app t' = τ.hom.app t ≫ f₁ := τ.hom.naturality θ.hom
  have h' : (G.map f₂ ⊗ₘ G.map f₀) ≫ μ G _ _ ≫ G.map (τ.hom.app t') =
      (μ G _ _ ≫ G.map (τ.hom.app t)) ≫ G.map f₁ := by
    rw [μ_natural_assoc, ← G.map_comp, h, G.map_comp, Category.assoc]
    rfl
  have e : v (G.map f₂) * v (G.map f₀) *
        (v (μ G ((hoCat.map (X.δ 2)).obj t') ((hoCat.map (X.δ 0)).obj t')) *
          v (G.map (τ.hom.app t'))) =
      v (μ G ((hoCat.map (X.δ 2)).obj t) ((hoCat.map (X.δ 0)).obj t)) *
          v (G.map (τ.hom.app t)) * v (G.map f₁) :=
    congrArg v h'
  have e' : v (G.map f₂) * v (G.map f₀) * v (γ.hom.app t') =
      v (γ.hom.app t) * v (G.map f₁) :=
    congrArg v (γ.hom.naturality θ.hom)
  have hf : v (G.map f₁) ≠ 0 := scalar_ne_zero _
  have hg : v (γ.hom.app t') ≠ 0 := scalar_ne_zero _
  have hg' : v (γ.hom.app t) ≠ 0 := scalar_ne_zero _
  change v (μ G ((hoCat.map (X.δ 2)).obj t) ((hoCat.map (X.δ 0)).obj t)) *
        v (G.map (τ.hom.app t)) / v (γ.hom.app t) =
      v (μ G ((hoCat.map (X.δ 2)).obj t') ((hoCat.map (X.δ 0)).obj t')) *
        v (G.map (τ.hom.app t')) / v (γ.hom.app t')
  rw [div_eq_div_iff hg' hg]
  refine mul_left_cancel₀ hf ?_
  linear_combination -(v (γ.hom.app t')) * e +
    (v (μ G ((hoCat.map (X.δ 2)).obj t') ((hoCat.map (X.δ 0)).obj t')) *
      v (G.map (τ.hom.app t'))) * e'

omit [MonoidalCategory (hoCat (X _⦋1⦌))] [G.Monoidal] in
include γ in
/-- The composite edge has the sum of the degrees of the two edges. -/
theorem degree_composite (t : hoCat (X _⦋2⦌)) :
    (G.obj ((hoCat.map (X.δ 1)).obj t)).as =
      (G.obj ((hoCat.map (X.δ 2)).obj t)).as + (G.obj ((hoCat.map (X.δ 0)).obj t)).as :=
  (as_eq_of_iso (Iso.app γ t)).symm

variable [G.Full] [G.Faithful] (hX : IsSegalObject X)

include hX in
/-- In a Segal object the factor only depends on the degrees of the two edges. -/
theorem productRatio_eq_of_degree {t t' : hoCat (X _⦋2⦌)}
    (h₂ : (G.obj ((hoCat.map (X.δ 2)).obj t)).as = (G.obj ((hoCat.map (X.δ 2)).obj t')).as)
    (h₀ : (G.obj ((hoCat.map (X.δ 0)).obj t)).as = (G.obj ((hoCat.map (X.δ 0)).obj t')).as) :
    productRatio τ γ t = productRatio τ γ t' := by
  have : ((hoCat.map (X.δ 2)).prod' (hoCat.map (X.δ 0))).IsEquivalence :=
    hX.isEquivalence_split_of_eq (m := 1) (n := 1) rfl
      (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
      (by decide) (by decide)
  exact productRatio_eq_of_iso τ γ
    (((hoCat.map (X.δ 2)).prod' (hoCat.map (X.δ 0))).preimageIso
      (Iso.prod (G.preimageIso (isoOfEq h₂)) (G.preimageIso (isoOfEq h₀))))

end OneDirection

section Truncation

variable {Y : NUpleSimplicialSpace.{u} (2 + 1)} [MonoidalCategory (BraidedTruncation Y)]
  {G : BraidedTruncation Y ⥤ Ln ℤ}

variable [G.Monoidal]

/-- The scalar of a braiding of the truncation read in the lines. -/
def braidingScalar (b : BraidedCategory (BraidedTruncation Y)) (p q : BraidedTruncation Y) : ℂ :=
  v (μ G p q ≫ G.map (b.braiding p q).hom ≫ δ G q p)

/-- The scalar of a braiding only depends on the degrees. -/
theorem braidingScalar_eq_of_degree [G.Full] [G.Faithful]
    (b : BraidedCategory (BraidedTruncation Y)) {p p' q q' : BraidedTruncation Y}
    (hp : (G.obj p).as = (G.obj p').as) (hq : (G.obj q).as = (G.obj q').as) :
    braidingScalar (G := G) b p q = braidingScalar (G := G) b p' q' := by
  let f := G.preimageIso (isoOfEq hp)
  let g := G.preimageIso (isoOfEq hq)
  have hn : (G.map f.hom ⊗ₘ G.map g.hom) ≫ μ G p' q' ≫ G.map (b.braiding p' q').hom ≫ δ G q' p' =
      (μ G p q ≫ G.map (b.braiding p q).hom ≫ δ G q p) ≫ (G.map g.hom ⊗ₘ G.map f.hom) := by
    rw [μ_natural_assoc, ← G.map_comp_assoc, @BraidedCategory.braiding_naturality _ _ _ b,
      G.map_comp_assoc, Category.assoc, Category.assoc, δ_natural]
  have e := congrArg v hn
  simp only [v_comp, v_tensorHom] at e
  have h0 : v (G.map f.hom) * v (G.map g.hom) ≠ 0 :=
    mul_ne_zero (scalar_ne_zero _) (scalar_ne_zero _)
  simp only [braidingScalar, v_comp]
  refine mul_left_cancel₀ h0 ?_
  linear_combination -e

/-- On an object and itself it is the scalar of the image of the braiding. -/
theorem braidingScalar_self (b : BraidedCategory (BraidedTruncation Y))
    (p : BraidedTruncation Y) :
    braidingScalar (G := G) b p p = v (G.map (b.braiding p p).hom) := by
  have h : v (μ G p p) * v (δ G p p) = 1 :=
    congrArg v (Functor.Monoidal.μ_δ G p p)
  simp only [braidingScalar, v_comp]
  linear_combination v (G.map (b.braiding p p).hom) * h

/-- A braiding has scalar `1` on the units. -/
theorem braidingScalar_unit (b : BraidedCategory (BraidedTruncation Y)) :
    braidingScalar (G := G) b (𝟙_ _) (𝟙_ _) = 1 := by
  rw [braidingScalar_self]
  have h := @braiding_rightUnitor _ _ _ b (𝟙_ (BraidedTruncation Y))
  rw [unitors_equal] at h
  have h' := congrArg (fun f => v (G.map f)) h
  simp only [Functor.map_comp, v_comp] at h'
  exact mul_right_cancel₀ (scalar_ne_zero _) (h'.trans (one_mul _).symm)

/-- The image of an exchange of middle factors, in scalars. -/
theorem scalar_tensorμ (b : BraidedCategory (BraidedTruncation Y)) (p q r s : BraidedTruncation Y) :
    v (μ G p q) * v (μ G r s) * v (μ G (p ⊗ q) (r ⊗ s)) *
        v (G.map (@tensorμ _ _ _ b p q r s)) =
      braidingScalar (G := G) b q r * (v (μ G p r) * v (μ G q s) * v (μ G (p ⊗ r) (q ⊗ s))) := by
  have hn : ∀ x y, v (μ G x y) ≠ 0 := fun x y => scalar_ne_zero _
  have ha : ∀ x y z, v (G.map (α_ x y z).hom) =
      v (μ G y z) * v (μ G x (y ⊗ z)) / (v (μ G x y) * v (μ G (x ⊗ y) z)) := fun x y z => by
    have h := congrArg v (Functor.LaxMonoidal.associativity G x y z)
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_associator_hom] at h
    rw [eq_div_iff (mul_ne_zero (hn _ _) (hn _ _))]
    linear_combination h
  have ha' : ∀ x y z, v (G.map (α_ x y z).inv) =
      v (μ G x y) * v (μ G (x ⊗ y) z) / (v (μ G y z) * v (μ G x (y ⊗ z))) := fun x y z => by
    have h := congrArg (fun f => v (G.map f)) (α_ x y z).hom_inv_id
    simp only [Functor.map_comp, CategoryTheory.Functor.map_id, v_comp, v_id, ha] at h
    rw [eq_div_iff (mul_ne_zero (hn _ _) (hn _ _))]
    have := hn x y
    have := hn (x ⊗ y) z
    field_simp at h
    linear_combination h
  have hl : ∀ (x : BraidedTruncation Y) {y z : BraidedTruncation Y} (f : y ⟶ z),
      v (G.map (x ◁ f)) = v (μ G x z) * v (G.map f) / v (μ G x y) := fun x {y z} f => by
    have h := congrArg v (μ_natural_right G x f)
    simp only [v_comp, v_whiskerLeft] at h
    rw [eq_div_iff (hn _ _)]
    linear_combination -h
  have hr : ∀ (x : BraidedTruncation Y) {y z : BraidedTruncation Y} (f : y ⟶ z),
      v (G.map (f ▷ x)) = v (μ G z x) * v (G.map f) / v (μ G y x) := fun x {y z} f => by
    have h := congrArg v (μ_natural_left G f x)
    simp only [v_comp, v_whiskerRight] at h
    rw [eq_div_iff (hn _ _)]
    linear_combination -h
  have hd : v (δ G r q) = 1 / v (μ G r q) := by
    have h : v (μ G r q) * v (δ G r q) = 1 := congrArg v (Functor.Monoidal.μ_δ G r q)
    rw [eq_div_iff (hn _ _)]
    linear_combination h
  simp only [braidingScalar, tensorμ, Functor.map_comp, v_comp, hl, hr, ha, ha', hd]
  have := hn p q; have := hn r s; have := hn (p ⊗ q) (r ⊗ s); have := hn q (r ⊗ s)
  have := hn p (q ⊗ (r ⊗ s)); have := hn q r; have := hn (q ⊗ r) s; have := hn p ((q ⊗ r) ⊗ s)
  have := hn r q; have := hn (r ⊗ q) s; have := hn p ((r ⊗ q) ⊗ s); have := hn q s
  have := hn r (q ⊗ s); have := hn p (r ⊗ (q ⊗ s)); have := hn p r; have := hn (p ⊗ r) (q ⊗ s)
  field_simp

/-- An interchange in the truncation divided by one of the lines. -/
theorem factors_of_interchange (b : BraidedCategory (BraidedTruncation Y))
    {p q r s P R Q S Z : BraidedTruncation Y} {f₁ : p ⊗ q ⟶ P} {f₂ : r ⊗ s ⟶ R} {f : P ⊗ R ⟶ Z}
    {g₁ : p ⊗ r ⟶ Q} {g₂ : q ⊗ s ⟶ S} {g : Q ⊗ S ⟶ Z}
    {f₁' : G.obj p ⊗ G.obj q ⟶ G.obj P} {f₂' : G.obj r ⊗ G.obj s ⟶ G.obj R}
    {f' : G.obj P ⊗ G.obj R ⟶ G.obj Z} {g₁' : G.obj p ⊗ G.obj r ⟶ G.obj Q}
    {g₂' : G.obj q ⊗ G.obj s ⟶ G.obj S} {g' : G.obj Q ⊗ G.obj S ⟶ G.obj Z}
    {c₁ c₂ c d₁ d₂ d : ℂ}
    (e₁ : v (μ G p q ≫ G.map f₁) = c₁ * v f₁') (e₂ : v (μ G r s ≫ G.map f₂) = c₂ * v f₂')
    (e : v (μ G P R ≫ G.map f) = c * v f') (u₁ : v (μ G p r ≫ G.map g₁) = d₁ * v g₁')
    (u₂ : v (μ G q s ≫ G.map g₂) = d₂ * v g₂') (u : v (μ G Q S ≫ G.map g) = d * v g')
    (h : (f₁ ⊗ₘ f₂) ≫ f = @tensorμ _ _ _ b p q r s ≫ (g₁ ⊗ₘ g₂) ≫ g)
    (h' : (f₁' ⊗ₘ f₂') ≫ f' =
      tensorμ (G.obj p) (G.obj q) (G.obj r) (G.obj s) ≫ (g₁' ⊗ₘ g₂') ≫ g')
    (hg₁ : v g₁' ≠ 0) (hg₂ : v g₂' ≠ 0) (hg : v g' ≠ 0) :
    c₁ * c₂ * c * (2 : ℂ) ^ ((G.obj q).as * (G.obj r).as) =
      braidingScalar (G := G) b q r * (d₁ * d₂ * d) := by
  have hn : ∀ x y, v (μ G x y) ≠ 0 := fun x y => scalar_ne_zero _
  have ht : ∀ {x y z w : BraidedTruncation Y} (k : x ⟶ y) (l : z ⟶ w),
      v (G.map (k ⊗ₘ l)) = v (μ G y w) * v (G.map k) * v (G.map l) / v (μ G x z) :=
    fun {x y z w} k l => by
      have h := congrArg v (μ_natural G k l)
      simp only [v_comp, v_tensorHom] at h
      rw [eq_div_iff (hn _ _)]
      linear_combination -h
  have hi := congrArg (fun k => v (G.map k)) h
  have hm := scalar_tensorμ (G := G) b p q r s
  have hl := congrArg v h'
  simp only [Functor.map_comp, v_comp, ht] at hi e₁ e₂ e u₁ u₂ u
  simp only [v_comp, v_tensorHom, tensorμ, v_whiskerLeft, v_whiskerRight, v_associator_hom,
    v_associator_inv, v_braidingZ, one_mul, mul_one] at hl
  have hi' : (v (μ G p q) * v (G.map f₁)) * (v (μ G r s) * v (G.map f₂)) *
      (v (μ G P R) * v (G.map f)) = braidingScalar (G := G) b q r *
        ((v (μ G p r) * v (G.map g₁)) * (v (μ G q s) * v (G.map g₂)) *
          (v (μ G Q S) * v (G.map g))) := by
    have := hn (p ⊗ q) (r ⊗ s)
    have := hn (p ⊗ r) (q ⊗ s)
    field_simp at hi
    refine mul_left_cancel₀ (hn (p ⊗ r) (q ⊗ s)) ?_
    linear_combination v (μ G p q) * v (μ G r s) * hi +
      v (μ G Q S) * v (G.map g₁) * v (G.map g₂) * v (G.map g) * hm
  rw [e₁, e₂, e, u₁, u₂, u] at hi'
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hg₁ hg₂) hg) ?_
  linear_combination hi' - c₁ * c₂ * c * hl

variable [G.Full] [G.Faithful]

/-- **The self-braiding is fixed by the two products**: a braiding with comparisons braids an
object of degree `x` with itself by `2 ^ (x x)`. -/
theorem scalar_braiding_self_eq (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)
    (A : AlongComparisons G) (b : BraidedCategory (BraidedTruncation Y))
    (C : @BraidedTruncationComparisons Y _ b) (p : BraidedTruncation Y) :
    v (G.map (b.braiding p p).hom) = (2 : ℂ) ^ ((G.obj p).as * (G.obj p).as) := by
  let X₂ := secondDirection Y ⦋1⦌
  let : MonoidalCategory (hoCat (X₂ _⦋1⦌)) :=
    (inferInstance : MonoidalCategory (BraidedTruncation Y))
  let G' : hoCat (X₂ _⦋1⦌) ⥤ Ln ℤ := G
  let : G'.Monoidal := (inferInstance : G.Monoidal)
  have : G'.Full := (inferInstance : G.Full)
  have : G'.Faithful := (inferInstance : G.Faithful)
  let γ₂ : ProductAlong G' := A.stackIso
  let υ : EdgeProduct X₂ := @BraidedTruncationComparisons.stackIso _ _ b C
  let τ : EdgeProduct (firstDirection Y ⦋1⦌) := @BraidedTruncationComparisons.tensorIso _ _ b C
  let φ := productRatio (G := G) τ A.tensorIso
  let ψ := productRatio (G := G') υ γ₂
  let row : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌)) → Fin 3 → _ := fun t i =>
    (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t
  let column : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌)) → Fin 3 → hoCat (X₂ _⦋2⦌) := fun t i =>
    (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t
  let edge : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌)) → Fin 3 → Fin 3 → BraidedTruncation Y :=
    fun t i j => (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj (row t j)
  -- the interchanges of the two structures, divided
  have key : ∀ t, φ (row t 2) * φ (row t 0) * ψ (column t 1) *
        (2 : ℂ) ^ ((G.obj (edge t 0 2)).as * (G.obj (edge t 2 0)).as) =
      braidingScalar (G := G) b (edge t 0 2) (edge t 2 0) *
        (ψ (column t 2) * ψ (column t 0) * φ (row t 1)) := by
    intro t
    have r₂ := scalar_at τ A.tensorIso (row t 2) (a := edge t 2 2) (b := edge t 0 2)
      (c := edge t 1 2) rfl rfl rfl
    have r₀ := scalar_at τ A.tensorIso (row t 0) (a := edge t 2 0) (b := edge t 0 0)
      (c := edge t 1 0) rfl rfl rfl
    have r₁ := scalar_at τ A.tensorIso (row t 1) (a := edge t 2 1) (b := edge t 0 1) rfl rfl
      (hoCatObj_map_comm Y _ _ t).symm
    have c₁ := scalar_at (G := G') υ γ₂ (column t 1) (a := edge t 1 2) (b := edge t 1 0)
      (c := (hoCat.map (X₂.δ 1)).obj (column t 1))
      (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm rfl
    have c₂ := scalar_at (G := G') υ γ₂ (column t 2) (a := edge t 2 2) (b := edge t 2 0)
      (c := edge t 2 1) (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm
      (hoCatObj_map_comm Y _ _ t)
    have c₀ := scalar_at (G := G') υ γ₂ (column t 0) (a := edge t 0 2) (b := edge t 0 0)
      (c := edge t 0 1) (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm
      (hoCatObj_map_comm Y _ _ t)
    exact factors_of_interchange b r₂ r₀ c₁ c₂ c₀ r₁
      (@BraidedTruncationComparisons.interchange_eq _ _ b C t) (A.interchange_eq t)
      (scalar_at_ne_zero γ₂ _ _ _ _) (scalar_at_ne_zero γ₂ _ _ _ _)
      (scalar_at_ne_zero A.tensorIso _ _ _ _)
  -- squares with given degrees
  have hedge : ∀ t i j, edge t i j = (hoCat.map (X₂.δ j)).obj (column t i) := fun t i j =>
    (hoCatObj_map_comm Y _ _ t).symm
  have hX₁ := isSegalObject_firstDirection hY hc
  have hX₂ : IsSegalObject X₂ := isSegalObject_secondDirection hY hc
  have square : ∀ a c d e : BraidedTruncation Y, ∃ t,
      (G.obj (edge t 2 2)).as = (G.obj a).as ∧ (G.obj (edge t 0 2)).as = (G.obj c).as ∧
        (G.obj (edge t 2 0)).as = (G.obj d).as ∧ (G.obj (edge t 0 0)).as = (G.obj e).as := by
    intro a c d e
    let P := (hoCat.map (X₂.δ (2 : Fin 3))).prod' (hoCat.map (X₂.δ (0 : Fin 3)))
    let Q := (hoCat.map ((firstDirection Y ⦋2⦌).δ (2 : Fin 3))).prod'
      (hoCat.map ((firstDirection Y ⦋2⦌).δ (0 : Fin 3)))
    have : P.IsEquivalence := hX₂.isEquivalence_split_of_eq (m := 1) (n := 1) rfl
      (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
      (by decide) (by decide)
    have : Q.IsEquivalence := (hX₁ ⦋2⦌).isEquivalence_split_of_eq (m := 1) (n := 1) rfl
      (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
      (by decide) (by decide)
    let u := P.objPreimage (a, d)
    let w := P.objPreimage (c, e)
    let t := Q.objPreimage (u, w)
    let iu : column t 2 ≅ u := (CategoryTheory.Prod.fst _ _).mapIso (Q.objObjPreimageIso (u, w))
    let iw : column t 0 ≅ w := (CategoryTheory.Prod.snd _ _).mapIso (Q.objObjPreimageIso (u, w))
    exact ⟨t,
      as_eq_of_iso (G.mapIso (eqToIso (hedge t 2 2) ≪≫ (hoCat.map (X₂.δ 2)).mapIso iu ≪≫
        (CategoryTheory.Prod.fst _ _).mapIso (P.objObjPreimageIso (a, d)))),
      as_eq_of_iso (G.mapIso (eqToIso (hedge t 0 2) ≪≫ (hoCat.map (X₂.δ 2)).mapIso iw ≪≫
        (CategoryTheory.Prod.fst _ _).mapIso (P.objObjPreimageIso (c, e)))),
      as_eq_of_iso (G.mapIso (eqToIso (hedge t 2 0) ≪≫ (hoCat.map (X₂.δ 0)).mapIso iu ≪≫
        (CategoryTheory.Prod.snd _ _).mapIso (P.objObjPreimageIso (a, d)))),
      as_eq_of_iso (G.mapIso (eqToIso (hedge t 0 0) ≪≫ (hoCat.map (X₂.δ 0)).mapIso iw ≪≫
        (CategoryTheory.Prod.snd _ _).mapIso (P.objObjPreimageIso (c, e))))⟩
  -- degrees of the composite edges
  have hrow : ∀ t j, (G.obj (edge t 1 j)).as =
      (G.obj (edge t 2 j)).as + (G.obj (edge t 0 j)).as := fun t j =>
    degree_composite A.tensorIso (row t j)
  have hcol : ∀ t i, (G.obj (edge t i 1)).as =
      (G.obj (edge t i 2)).as + (G.obj (edge t i 0)).as := fun t i => by
    rw [hedge t i 1, hedge t i 2, hedge t i 0]
    exact degree_composite γ₂ (column t i)
  have hφ : ∀ t t' j j', (G.obj (edge t 2 j)).as = (G.obj (edge t' 2 j')).as →
      (G.obj (edge t 0 j)).as = (G.obj (edge t' 0 j')).as → φ (row t j) = φ (row t' j') :=
    fun t t' j j' h₂ h₀ => productRatio_eq_of_degree τ A.tensorIso (hX₁ ⦋1⦌) h₂ h₀
  have hψ : ∀ t t' i i', (G.obj (edge t i 2)).as = (G.obj (edge t' i' 2)).as →
      (G.obj (edge t i 0)).as = (G.obj (edge t' i' 0)).as → ψ (column t i) = ψ (column t' i') :=
    fun t t' i i' h₂ h₀ => by
      rw [hedge t i 2, hedge t' i' 2] at h₂
      rw [hedge t i 0, hedge t' i' 0] at h₀
      exact productRatio_eq_of_degree (G := G') υ γ₂ hX₂ h₂ h₀
  have h0 : (G.obj (𝟙_ (BraidedTruncation Y))).as = 0 :=
    (as_eq_of_iso (Functor.Monoidal.εIso G)).symm
  obtain ⟨t, t₂₂, t₀₂, t₂₀, t₀₀⟩ := square (𝟙_ _) p p (𝟙_ _)
  obtain ⟨t', t'₂₂, t'₀₂, t'₂₀, t'₀₀⟩ := square p (𝟙_ _) (𝟙_ _) p
  have k := key t
  have k' := key t'
  rw [braidingScalar_eq_of_degree b t'₀₂ t'₂₀, braidingScalar_unit, one_mul, t'₀₂, t'₂₀, h0,
    mul_zero, zpow_zero, mul_one] at k'
  rw [braidingScalar_eq_of_degree b t₀₂ t₂₀, braidingScalar_self, t₀₂, t₂₀,
    hφ t t' 2 0 (t₂₂.trans t'₂₀.symm) (t₀₂.trans t'₀₀.symm),
    hφ t t' 0 2 (t₂₀.trans t'₂₂.symm) (t₀₀.trans t'₀₂.symm),
    hψ t t' 2 0 (t₂₂.trans t'₀₂.symm) (t₂₀.trans t'₀₀.symm),
    hψ t t' 0 2 (t₀₂.trans t'₂₂.symm) (t₀₀.trans t'₂₀.symm),
    hψ t t' 1 1 (by simp only [hrow, t₂₂, t₀₂, t'₂₂, t'₀₂, h0, zero_add, add_zero])
      (by simp only [hrow, t₂₀, t₀₀, t'₂₀, t'₀₀, h0, zero_add, add_zero]),
    hφ t t' 1 1 (by simp only [hcol, t₂₂, t₂₀, t'₂₂, t'₂₀, h0, zero_add, add_zero])
      (by simp only [hcol, t₀₂, t₀₀, t'₀₂, t'₀₀, h0, zero_add, add_zero])] at k
  have hne : φ (row t' 2) * φ (row t' 0) * ψ (column t' 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (productRatio_ne_zero _ _ _) (productRatio_ne_zero _ _ _))
      (productRatio_ne_zero _ _ _)
  refine (mul_left_cancel₀ hne ?_).symm
  linear_combination k - v (G.map (b.braiding p p).hom) * k'

end Truncation

/-- **The truncation knows the handedness of the braiding**: on the grid delooping of the
graded lines a braiding has comparisons, the reversed one has none, and read in the lines it
braids an object of degree `x` with itself by `2 ^ (x x)`, not by `2 ^ -(x x)`. -/
theorem exists_handed_comparisons :
    ∃ (m : MonoidalCategory (BraidedTruncation (gridDelooping (Ln ℤ))))
      (b : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m),
      Nonempty (@BraidedTruncationComparisons _ m b) ∧
        (∀ b' : @BraidedCategory (BraidedTruncation (gridDelooping (Ln ℤ))) _ m,
          (∀ p q, (b'.braiding p q).hom = (b.braiding q p).inv) →
            IsEmpty (@BraidedTruncationComparisons _ m b')) ∧
          ∀ p, v ((gridValue (Ln ℤ)).map (b.braiding p p).hom) =
            (2 : ℂ) ^ (((gridValue (Ln ℤ)).obj p).as * ((gridValue (Ln ℤ)).obj p).as) := by
  obtain ⟨m, b, hG, -, -, -, -, ⟨C₀⟩⟩ := exists_braided_gridValue (Ln ℤ)
  have h₁ := scalar_braiding_self_eq (isKMonoidal_gridDelooping (Ln ℤ)).1.1
    ((isKMonoidal_gridDelooping (Ln ℤ)).2 1 rfl) (gridAlong (Ln ℤ))
  refine ⟨m, b, ⟨C₀⟩, fun b' hb' => ⟨fun C => ?_⟩, h₁ b C₀⟩
  let G := gridValue (Ln ℤ)
  let p := G.objPreimage ⟨1⟩
  have hp : (G.obj p).as = 1 := as_eq_of_iso (G.objObjPreimageIso ⟨1⟩)
  have h := h₁ b' C p
  have hi : v (G.map (b.braiding p p).inv) * v (G.map (b.braiding p p).hom) = 1 :=
    congrArg v ((G.map_comp _ _).symm.trans ((congrArg G.map (b.braiding p p).inv_hom_id).trans
      (G.map_id _)))
  change v (G.map (b'.braiding p p).hom) = (2 : ℂ) ^ ((G.obj p).as * (G.obj p).as) at h
  have h₀ : v (G.map (b.braiding p p).hom) = (2 : ℂ) ^ ((G.obj p).as * (G.obj p).as) := h₁ b C₀ p
  rw [hb'] at h
  rw [h, h₀, hp] at hi
  norm_num at hi

end HigherFusion

end
