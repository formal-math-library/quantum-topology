/-
Pentagon scalars over the simplices of an order.
-/
import Canon.Lemmas.TensorCat.GradedExtension.PentagonComparison

/-!
# Pentagon scalars over an order

Let `M` assign invertible bimodule categories to the edges `i ≤ j` of a preorder, `t` products to
its triangles and `a` associativity isomorphisms to its tetrahedra, as over a simplex of a nerve.

* `FurtherTheory.FourthInvariant.IsOrderPentagonScalar t a z`: the pentagons of `a` fail by `z`.
* `FurtherTheory.FourthInvariant.IsOrderPentagonScalar.cocycle`: `z` is a cocycle on six vertices.
* `FurtherTheory.FourthInvariant.eq_mul_differential_order`: scalars between two choices change the
  pentagon scalar by their differential.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.BimodClass

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- Some fourfold pure object is nonzero. -/
theorem exists_quad_not_isZero' [Simple (𝟙_ C.carrier)] {A B D E AB ABD X : FinBimodCat k C C}
    (hX : X.IsInvertible) (c₁ : Composite A B AB) (c₂ : Composite AB D ABD)
    (c₃ : Composite ABD E X) :
    ∃ (u : A.carrier) (v : B.carrier) (r : D.carrier) (s : E.carrier),
      ¬ IsZero ((c₃.functor.functor.obj ((c₂.functor.functor.obj
        ((c₁.functor.functor.obj u).obj v)).obj r)).obj s) := by
  obtain ⟨x, hx⟩ := hX.exists_not_isZero
  obtain ⟨q, s, π, hπ⟩ := c₃.exists_epi_pure x
  obtain ⟨q', r, π', hπ'⟩ := c₂.exists_epi_pure q
  obtain ⟨u, v, π'', hπ''⟩ := c₁.exists_epi_pure q'
  have h₁ := c₂.epi_map_app π'' r
  have h₂ := c₃.epi_map_app ((c₂.functor.functor.map π'').app r ≫ π') s
  exact ⟨u, v, r, s, fun hz => hx (IsZero.of_epi
    ((c₃.functor.functor.map ((c₂.functor.functor.map π'').app r ≫ π')).app s ≫ π) hz)⟩

variable {ι : Type t} [Preorder ι] {M M' : ∀ {i j : ι}, i ≤ j → FinBimodCat k C C}
  {t : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), Composite (M p) (M q) (M (p.trans q))}
  {t' : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), Composite (M' p) (M' q) (M' (p.trans q))}
  {a : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
    AssocIso (t p q) (t (p.trans q) r) (t q r) (t p (q.trans r))}
  {a' : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
    AssocIso (t' p q) (t' (p.trans q) r) (t' q r) (t' p (q.trans r))}
  {z : ∀ {i j l m n : ι}, i ≤ j → j ≤ l → l ≤ m → m ≤ n → kˣ}

/-- The pentagons of `a` fail by `z`. -/
def IsOrderPentagonScalar
    (t : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), Composite (M p) (M q) (M (p.trans q)))
    (a : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      AssocIso (t p q) (t (p.trans q) r) (t q r) (t p (q.trans r)))
    (z : ∀ {i j l m n : ι}, i ≤ j → j ≤ l → l ≤ m → m ≤ n → kˣ) : Prop :=
  ∀ {i j l m n : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n)
    (u : (M p).carrier) (v : (M q).carrier) (x : (M r).carrier) (y : (M s).carrier),
    ((a (p.trans q) r s).iso (((t p q).functor.functor.obj u).obj v) x y).hom ≫
        ((a p q (r.trans s)).iso u v (((t r s).functor.functor.obj x).obj y)).hom =
      (z p q r s : k) •
        (((t ((p.trans q).trans r) s).functor.functor.map ((a p q r).iso u v x).hom).app y ≫
          ((a p (q.trans r) s).iso u (((t q r).functor.functor.obj v).obj x) y).hom ≫
            ((t p ((q.trans r).trans s)).functor.functor.obj u).map ((a q r s).iso v x y).hom)

/-- The pentagon scalars satisfy the cocycle identity. -/
theorem IsOrderPentagonScalar.cocycle [Simple (𝟙_ C.carrier)]
    (hM : ∀ {i j : ι} (p : i ≤ j), (M p).IsInvertible) (hz : IsOrderPentagonScalar t a z)
    {i₀ i₁ i₂ i₃ i₄ i₅ : ι} (h₁ : i₀ ≤ i₁) (h₂ : i₁ ≤ i₂) (h₃ : i₂ ≤ i₃) (h₄ : i₃ ≤ i₄)
    (h₅ : i₄ ≤ i₅) :
    z (h₁.trans h₂) h₃ h₄ h₅ * z h₁ h₂ (h₃.trans h₄) h₅ * z h₁ h₂ h₃ h₄ =
      z h₂ h₃ h₄ h₅ * z h₁ (h₂.trans h₃) h₄ h₅ * z h₁ h₂ h₃ (h₄.trans h₅) := by
  have h₀₂ := h₁.trans h₂
  have h₁₃ := h₂.trans h₃
  have h₂₄ := h₃.trans h₄
  have h₃₅ := h₄.trans h₅
  have h₀₃ := h₀₂.trans h₃
  have h₁₄ := h₁₃.trans h₄
  have h₂₅ := h₂₄.trans h₅
  have h₀₄ := h₀₃.trans h₄
  have h₁₅ := h₁₄.trans h₅
  obtain ⟨x, hx⟩ := (hM (h₀₄.trans h₅)).exists_not_isZero
  obtain ⟨xq, E, π, hπ⟩ := (t h₀₄ h₅).exists_epi_pure x
  obtain ⟨xf, D, π₁, hπ₁⟩ := (t h₀₃ h₄).exists_epi_pure xq
  obtain ⟨xe, C', π₂, hπ₂⟩ := (t h₀₂ h₃).exists_epi_pure xf
  obtain ⟨A, B, π₃, hπ₃⟩ := (t h₁ h₂).exists_epi_pure xe
  have hne : ¬ IsZero (((t h₀₄ h₅).functor.functor.obj (((t h₀₃ h₄).functor.functor.obj
      (((t h₀₂ h₃).functor.functor.obj (((t h₁ h₂).functor.functor.obj A).obj B)).obj C')).obj
        D)).obj E) := by
    have := (t h₀₂ h₃).epi_map_app π₃ C'
    have := (t h₀₃ h₄).epi_map_app (((t h₀₂ h₃).functor.functor.map π₃).app C' ≫ π₂) D
    have := (t h₀₄ h₅).epi_map_app
      (((t h₀₃ h₄).functor.functor.map (((t h₀₂ h₃).functor.functor.map π₃).app C' ≫ π₂)).app D ≫
        π₁) E
    exact fun hz => hx (IsZero.of_epi (((t h₀₄ h₅).functor.functor.map
      (((t h₀₃ h₄).functor.functor.map (((t h₀₂ h₃).functor.functor.map π₃).app C' ≫ π₂)).app D ≫
        π₁)).app E ≫ π) hz)
  let AB := ((t h₁ h₂).functor.functor.obj A).obj B
  let BC := ((t h₂ h₃).functor.functor.obj B).obj C'
  let CD := ((t h₃ h₄).functor.functor.obj C').obj D
  let DE := ((t h₄ h₅).functor.functor.obj D).obj E
  let iA := (a h₁ h₂ h₃).iso A B C'
  let iB := (a h₁ h₁₃ h₄).iso A BC D
  let iC := (a h₁ h₁₄ h₅).iso A (((t h₁₃ h₄).functor.functor.obj BC).obj D) E
  let iD := (a h₂ h₃ h₄).iso B C' D
  let iE := (a h₂ h₂₄ h₅).iso B CD E
  let iF := (a h₃ h₄ h₅).iso C' D E
  let R := ((t h₀₄ h₅).functor.functor.mapIso (((t h₀₃ h₄).functor.functor.mapIso iA).app D)).app E
    ≪≫
    ((t h₀₄ h₅).functor.functor.mapIso iB).app E ≪≫ iC ≪≫
      ((t h₁ h₁₅).functor.functor.obj A).mapIso (((t h₁₄ h₅).functor.functor.mapIso iD).app E) ≪≫
        ((t h₁ h₁₅).functor.functor.obj A).mapIso iE ≪≫
          ((t h₁ h₁₅).functor.functor.obj A).mapIso (((t h₂ h₂₅).functor.functor.obj B).mapIso iF)
  let TOP := ((a h₀₃ h₄ h₅).iso (((t h₀₂ h₃).functor.functor.obj AB).obj C') D E).hom ≫
    ((a h₀₂ h₃ h₃₅).iso AB C' DE).hom ≫
      ((a h₁ h₂ h₂₅).iso A B (((t h₃ h₃₅).functor.functor.obj C').obj DE)).hom
  have e₁ : TOP = ((z h₀₂ h₃ h₄ h₅ * z h₁ h₂ h₂₄ h₅ * z h₁ h₂ h₃ h₄ : kˣ) : k) • R.hom := by
    have r₁ := hz h₀₂ h₃ h₄ h₅ AB C' D E
    have r₂ := hz h₁ h₂ h₂₄ h₅ A B CD E
    have r₃ := congrArg (fun f => ((t h₀₄ h₅).functor.functor.map f).app E)
      (hz h₁ h₂ h₃ h₄ A B C' D)
    simp only [Functor.map_comp, NatTrans.comp_app, Composite.map_smul_left] at r₃
    simp only [TOP]
    rw [reassoc_of% r₁]
    simp only [Linear.smul_comp, Category.assoc]
    rw [AssocIso.naturality₃, reassoc_of% r₂]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [reassoc_of% r₃]
    simp only [Linear.smul_comp, Category.assoc, smul_smul, AB, BC, CD,
      R, iA, iB, iC, iD, iE, iF, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      AssocIso.naturality₂_assoc, Units.val_mul, mul_assoc]
  have e₂ : TOP = ((z h₂ h₃ h₄ h₅ * z h₁ h₁₃ h₄ h₅ * z h₁ h₂ h₃ h₃₅ : kˣ) : k) • R.hom := by
    have r₁ := hz h₁ h₂ h₃ h₃₅ A B C' DE
    have r₂ := hz h₁ h₁₃ h₄ h₅ A BC D E
    have r₃ := congrArg ((t h₁ h₁₅).functor.functor.obj A).map
      (hz h₂ h₃ h₄ h₅ B C' D E)
    simp only [Functor.map_comp, Composite.map_smul_right] at r₃
    simp only [TOP]
    rw [r₁]
    simp only [Linear.comp_smul]
    rw [← AssocIso.naturality₁_assoc, reassoc_of% r₂]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [r₃]
    simp only [Linear.comp_smul, smul_smul, BC, DE,
      R, iA, iB, iC, iD, iE, iF, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      Units.val_mul]
    congr 1
    ring
  exact Units.ext (smul_iso_hom_injective hne R (e₁.symm.trans e₂))


/-- Scalars between the associativity isomorphisms of two families change the pentagon scalars by
their differential. -/
theorem eq_mul_differential_order [Simple (𝟙_ C.carrier)]
    (hM : ∀ {i j : ι} (p : i ≤ j), (M p).IsInvertible) (Φ : ∀ {i j : ι} (p : i ≤ j), M p ⟶ M' p)
    (hΦ : ∀ {i j : ι} (p : i ≤ j), (Φ p).toFunctor.IsEquivalence)
    (θ : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l) (u : (M p).carrier) (v : (M q).carrier),
      (Φ (p.trans q)).toFunctor.obj (((t p q).functor.functor.obj u).obj v) ≅
        ((t' p q).functor.functor.obj ((Φ p).toFunctor.obj u)).obj ((Φ q).toFunctor.obj v))
    (hθ : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
      (t p q).IsInducedIso (t' p q) (Φ p) (Φ q) (Φ (p.trans q)) (θ p q))
    (β : ∀ {i j l m : ι}, i ≤ j → j ≤ l → l ≤ m → kˣ)
    (hβ : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (u : (M p).carrier)
      (v : (M q).carrier) (x : (M r).carrier),
      (Φ (p.trans (q.trans r))).toFunctor.map ((a p q r).iso u v x).hom ≫
          (θ p (q.trans r) u (((t q r).functor.functor.obj v).obj x)).hom ≫
            ((t' p (q.trans r)).functor.functor.obj ((Φ p).toFunctor.obj u)).map (θ q r v x).hom =
        (β p q r : k) • ((θ (p.trans q) r (((t p q).functor.functor.obj u).obj v) x).hom ≫
          ((t' (p.trans q) r).functor.functor.map (θ p q u v).hom).app ((Φ r).toFunctor.obj x) ≫
            ((a' p q r).iso ((Φ p).toFunctor.obj u) ((Φ q).toFunctor.obj v)
              ((Φ r).toFunctor.obj x)).hom))
    {i₀ i₁ i₂ i₃ i₄ : ι} (h₁ : i₀ ≤ i₁) (h₂ : i₁ ≤ i₂) (h₃ : i₂ ≤ i₃) (h₄ : i₃ ≤ i₄) {z z' : kˣ}
    (hz : ∀ u v x y, ((a (h₁.trans h₂) h₃ h₄).iso
          (((t h₁ h₂).functor.functor.obj u).obj v) x y).hom ≫
        ((a h₁ h₂ (h₃.trans h₄)).iso u v (((t h₃ h₄).functor.functor.obj x).obj y)).hom =
      (z : k) •
        (((t ((h₁.trans h₂).trans h₃) h₄).functor.functor.map
            ((a h₁ h₂ h₃).iso u v x).hom).app y ≫
          ((a h₁ (h₂.trans h₃) h₄).iso u (((t h₂ h₃).functor.functor.obj v).obj x) y).hom ≫
            ((t h₁ ((h₂.trans h₃).trans h₄)).functor.functor.obj u).map
              ((a h₂ h₃ h₄).iso v x y).hom))
    (hz' : ∀ u v x y, ((a' (h₁.trans h₂) h₃ h₄).iso
          (((t' h₁ h₂).functor.functor.obj u).obj v) x y).hom ≫
        ((a' h₁ h₂ (h₃.trans h₄)).iso u v (((t' h₃ h₄).functor.functor.obj x).obj y)).hom =
      (z' : k) •
        (((t' ((h₁.trans h₂).trans h₃) h₄).functor.functor.map
            ((a' h₁ h₂ h₃).iso u v x).hom).app y ≫
          ((a' h₁ (h₂.trans h₃) h₄).iso u (((t' h₂ h₃).functor.functor.obj v).obj x) y).hom ≫
            ((t' h₁ ((h₂.trans h₃).trans h₄)).functor.functor.obj u).map
              ((a' h₂ h₃ h₄).iso v x y).hom)) :
    z' * (β h₁ h₂ (h₃.trans h₄) * β (h₁.trans h₂) h₃ h₄) =
      z * (β h₂ h₃ h₄ * β h₁ (h₂.trans h₃) h₄ * β h₁ h₂ h₃) := by
  have θ₁ : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l) {u u' : (M p).carrier} (f : u ⟶ u')
      (v : (M q).carrier),
      (Φ (p.trans q)).toFunctor.map (((t p q).functor.functor.map f).app v) ≫ (θ p q u' v).hom =
        (θ p q u v).hom ≫ ((t' p q).functor.functor.map ((Φ p).toFunctor.map f)).app
          ((Φ q).toFunctor.obj v) := fun {i j l} p q {u u'} f v => by
    simpa using (hθ p q).1 f (𝟙 v)
  have θ₂ : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l) (u : (M p).carrier) {v v' : (M q).carrier}
      (f : v ⟶ v'),
      (Φ (p.trans q)).toFunctor.map (((t p q).functor.functor.obj u).map f) ≫ (θ p q u v').hom =
        (θ p q u v).hom ≫ ((t' p q).functor.functor.obj ((Φ p).toFunctor.obj u)).map
          ((Φ q).toFunctor.map f) := fun {i j l} p q u {v v'} f => by
    simpa using (hθ p q).1 (𝟙 u) f
  have h₀₂ := h₁.trans h₂
  have h₁₃ := h₂.trans h₃
  have h₂₄ := h₃.trans h₄
  have h₀₃ := h₀₂.trans h₃
  have h₁₄ := h₁₃.trans h₄
  have h₀₄ := h₀₃.trans h₄
  obtain ⟨A, B, Γ, D, hne⟩ := exists_quad_not_isZero' (hM _) (t h₁ h₂) (t h₀₂ h₃) (t h₀₃ h₄)
  let AB := ((t h₁ h₂).functor.functor.obj A).obj B
  let BC := ((t h₂ h₃).functor.functor.obj B).obj Γ
  let CD := ((t h₃ h₄).functor.functor.obj Γ).obj D
  let A₀ := (Φ h₁).toFunctor.obj A
  let B₀ := (Φ h₂).toFunctor.obj B
  let Γ₀ := (Φ h₃).toFunctor.obj Γ
  let D₀ := (Φ h₄).toFunctor.obj D
  let W := θ h₀₃ h₄ (((t h₀₂ h₃).functor.functor.obj AB).obj Γ) D ≪≫
    ((t' h₀₃ h₄).functor.functor.mapIso (θ h₀₂ h₃ AB Γ)).app D₀ ≪≫
      ((t' h₀₃ h₄).functor.functor.mapIso (((t' h₀₂ h₃).functor.functor.mapIso (θ h₁ h₂ A B)).app
        Γ₀)).app D₀
  let A' := ((t' h₁ h₂).functor.functor.obj A₀).obj B₀
  let BC' := ((t' h₂ h₃).functor.functor.obj B₀).obj Γ₀
  let CD' := ((t' h₃ h₄).functor.functor.obj Γ₀).obj D₀
  let bot' := ((t' h₀₃ h₄).functor.functor.mapIso ((a' h₁ h₂ h₃).iso A₀ B₀ Γ₀)).app D₀ ≪≫
    (a' h₁ h₁₃ h₄).iso A₀ BC' D₀ ≪≫
      ((t' h₁ h₁₄).functor.functor.obj A₀).mapIso ((a' h₂ h₃ h₄).iso B₀ Γ₀ D₀)
  let Wend := (θ h₁ h₁₄ A (((t h₂ h₂₄).functor.functor.obj B).obj CD)).hom ≫
    ((t' h₁ h₁₄).functor.functor.obj A₀).map (θ h₂ h₂₄ B CD).hom ≫
      ((t' h₁ h₁₄).functor.functor.obj A₀).map (((t' h₂ h₂₄).functor.functor.obj B₀).map (θ h₃ h₄ Γ
        D).hom)
  let TOP := (Φ h₀₄).toFunctor.map
    (((a h₀₂ h₃ h₄).iso AB Γ D).hom ≫ ((a h₁ h₂ h₂₄).iso A B CD).hom)
  let TOP' := ((a' h₀₂ h₃ h₄).iso A' Γ₀ D₀).hom ≫ ((a' h₁ h₂ h₂₄).iso A₀ B₀ CD').hom
  have e₁ : TOP ≫ Wend = ((β h₁ h₂ h₂₄ * β h₀₂ h₃ h₄ : kˣ) : k) • (W.hom ≫ TOP') := by
    simp only [TOP, TOP', Wend, Functor.map_comp, Category.assoc]
    rw [reassoc_of% hβ h₁ h₂ h₂₄ A B CD]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [← AssocIso.naturality₃, ← (((t' h₀₂ h₂₄).functor.functor.map
      (θ h₁ h₂ A B).hom).naturality_assoc (θ h₃ h₄ Γ D).hom), reassoc_of% hβ h₀₂ h₃ h₄ AB Γ D]
    simp only [Linear.smul_comp, smul_smul, Category.assoc, W, AB, A', CD', A₀, B₀, Γ₀, D₀,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, AssocIso.naturality₁_assoc, Units.val_mul]
  have e₂ : TOP ≫ Wend = ((z * (β h₂ h₃ h₄ * β h₁ h₁₃ h₄ * β h₁ h₂ h₃) : kˣ) : k) •
      (W.hom ≫ bot'.hom) := by
    obtain ⟨_, _, -⟩ := (Φ h₀₄).isRightExactLinear
    have r := hz A B Γ D
    have s := congrArg ((t' h₁ h₁₄).functor.functor.obj A₀).map (hβ h₂ h₃ h₄ B Γ D)
    have s' := congrArg (fun f => ((t' h₀₃ h₄).functor.functor.map f).app D₀) (hβ h₁ h₂ h₃ A B Γ)
    simp only [Functor.map_comp, NatTrans.comp_app, Composite.map_smul_right,
      Composite.map_smul_left] at s s'
    simp only [TOP, Wend]
    rw [r, Functor.map_smul]
    simp only [Functor.map_comp, Linear.smul_comp, Category.assoc]
    rw [reassoc_of% θ₂ h₁ h₁₄ A ((a h₂ h₃ h₄).iso B Γ D).hom, s]
    simp only [Linear.comp_smul, smul_smul]
    rw [reassoc_of% hβ h₁ h₁₃ h₄ A BC D]
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc]
    rw [reassoc_of% θ₁ h₀₃ h₄ ((a h₁ h₂ h₃).iso A B Γ).hom D, ← AssocIso.naturality₂_assoc,
      reassoc_of% s']
    simp only [Linear.comp_smul, Linear.smul_comp, smul_smul, Category.assoc, W, bot', BC',
      A₀, B₀, Γ₀, D₀, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Units.val_mul]
    congr 1
    ring
  have e₃ : TOP' = (z' : k) • bot'.hom :=
    hz' A₀ B₀ Γ₀ D₀
  rw [e₃, Linear.comp_smul, smul_smul] at e₁
  have hne' : ¬ IsZero ((Φ h₀₄).toFunctor.obj (((t h₀₃ h₄).functor.functor.obj
      (((t h₀₂ h₃).functor.functor.obj AB).obj Γ)).obj D)) := fun h' => hne (by
    obtain ⟨_, _, -⟩ := (Φ h₀₄).isRightExactLinear
    have := hΦ h₀₄
    exact (IsZero.iff_id_eq_zero _).2 ((Φ h₀₄).toFunctor.map_injective (by
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]
      exact (IsZero.iff_id_eq_zero _).1 h')))
  refine Units.ext ?_
  rw [Units.val_mul, mul_comm]
  exact smul_iso_hom_injective hne' (W ≪≫ bot') (e₁.symm.trans e₂)


end FurtherTheory.FourthInvariant

end
