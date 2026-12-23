import Canon.Lemmas.InfinityCat.LocalObjects.HomotopyLifting
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Orthogonality of maps of diagrams to a fibration

Let `π : R ⟶ C` be a map and `p : W ⟶ C` a diagram.  A map `i : A ⟶ W` is orthogonal to `π` over
`p` if lifts of `p` to `R` extend uniquely up to coherent homotopy from `A` to `W`: for every
simplicial set `N` with a simplicial subset `M`, compatible families of lifts on `N ⊗ A` and on
`M ⊗ W` extend to `N ⊗ W`.  For the fat slice `π : C // z ⟶ C` of a quasicategory this says that
restriction of cocones with vertex `z` from `W` to `A` is a trivial fibration.

When `π` lifts homotopies from the end `1`, the inclusion of the end `1` in a cylinder is
orthogonal, and the class satisfies two out of three for monomorphisms.

## Main definitions and results

* `InfinityCat.IsOrth π p i`: the property.
* `InfinityCat.IsOrth.comp`, `InfinityCat.IsOrth.of_comp_right`,
  `InfinityCat.IsOrth.of_comp_left`: composition and the two cancellations.
* `InfinityCat.IsOrth.of_isPushout`, `InfinityCat.IsOrth.of_retract`: closure properties.
* `InfinityCat.LiftsHomotopiesFromOne.isOrth_unionProd`: relative cylinders.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {R C A B W : SSet.{u}} {π : R ⟶ C} {p : W ⟶ C}

/-- The map `i : A ⟶ W` is orthogonal to `π : R ⟶ C` over the diagram `p : W ⟶ C`: compatible
families of lifts of `p` on `N ⊗ A` and on `M ⊗ W`, for a simplicial subset `M` of `N`, extend to
a family of lifts on `N ⊗ W`. -/
def IsOrth (π : R ⟶ C) (p : W ⟶ C) (i : A ⟶ W) : Prop :=
  ∀ ⦃N : SSet.{u}⦄ (M : N.Subcomplex) (g₁ : N ⊗ A ⟶ R) (g₂ : (M : SSet.{u}) ⊗ W ⟶ R),
    g₁ ≫ π = snd _ _ ≫ i ≫ p → g₂ ≫ π = snd _ _ ≫ p →
      M.ι ▷ A ≫ g₁ = (M : SSet.{u}) ◁ i ≫ g₂ →
        ∃ g : N ⊗ W ⟶ R, N ◁ i ≫ g = g₁ ∧ M.ι ▷ W ≫ g = g₂ ∧ g ≫ π = snd _ _ ≫ p

/-- There is one map out of the empty simplicial subset times any simplicial set. -/
theorem bot_tensor_hom_ext {N X Y : SSet.{u}}
    (f g : ((⊥ : N.Subcomplex) : SSet.{u}) ⊗ X ⟶ Y) : f = g := by
  ext d ⟨⟨x, hx⟩, -⟩
  exact hx.elim

/-- The map out of the empty simplicial subset times any simplicial set. -/
theorem exists_hom_bot_tensor (N X Y : SSet.{u}) :
    Nonempty (((⊥ : N.Subcomplex) : SSet.{u}) ⊗ X ⟶ Y) :=
  ⟨{ app := fun d => ↾fun x => x.1.2.elim
     naturality := fun d d' φ => by
      ext ⟨⟨x, hx⟩, -⟩
      exact hx.elim }⟩

/-- The identity is orthogonal. -/
theorem IsOrth.id (π : R ⟶ C) (p : W ⟶ C) : IsOrth π p (𝟙 W) := fun N M g₁ g₂ h₁ _ h =>
  ⟨g₁, by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp],
    by rw [h, MonoidalCategory.whiskerLeft_id, Category.id_comp],
    by rw [h₁, Category.id_comp]⟩

/-- Orthogonal maps compose. -/
theorem IsOrth.comp {i : A ⟶ B} {j : B ⟶ W} (hi : IsOrth π (j ≫ p) i) (hj : IsOrth π p j) :
    IsOrth π p (i ≫ j) := by
  intro N M g₁ g₂ h₁ h₂ h
  obtain ⟨g, hg₁, hg₂, hg⟩ := hi M g₁ ((M : SSet.{u}) ◁ j ≫ g₂) (by simpa using h₁)
    (by rw [Category.assoc, h₂, whiskerLeft_snd_assoc]) (by simpa using h)
  obtain ⟨k, hk₁, hk₂, hk⟩ := hj M g g₂ hg h₂ hg₂
  exact ⟨k, by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hk₁, hg₁], hk₂, hk⟩

/-- Two maps with orthogonal composite, the second orthogonal: the first is orthogonal. -/
theorem IsOrth.of_comp_right {i : A ⟶ B} {j : B ⟶ W} (hij : IsOrth π p (i ≫ j))
    (hj : IsOrth π p j) : IsOrth π (j ≫ p) i := by
  intro N M g₁ g₂ h₁ h₂ h
  obtain ⟨e⟩ := exists_hom_bot_tensor (M : SSet.{u}) W R
  obtain ⟨k, hk, -, hkπ⟩ := hj (⊥ : (M : SSet.{u}).Subcomplex) g₂ e h₂
    (bot_tensor_hom_ext _ _) (bot_tensor_hom_ext _ _)
  obtain ⟨g, hg₁, hg₂, hg⟩ := hij M g₁ k (by rw [h₁, Category.assoc]) hkπ
    (by rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc, hk])
  refine ⟨N ◁ j ≫ g, by rw [← hg₁, MonoidalCategory.whiskerLeft_comp, Category.assoc], ?_, ?_⟩
  · rw [← whisker_exchange_assoc, hg₂, hk]
  · rw [Category.assoc, hg, whiskerLeft_snd_assoc]

/-- A retract of an orthogonal map is orthogonal. -/
theorem IsOrth.of_retract {A' W' : SSet.{u}} {i : A ⟶ W} {i' : A' ⟶ W'} {sA : A ⟶ A'}
    {rA : A' ⟶ A} {sW : W ⟶ W'} {rW : W' ⟶ W} (hA : sA ≫ rA = 𝟙 A) (hW : sW ≫ rW = 𝟙 W)
    (hs : i ≫ sW = sA ≫ i') (hr : i' ≫ rW = rA ≫ i) (h' : IsOrth π (rW ≫ p) i') :
    IsOrth π p i := by
  intro N M g₁ g₂ h₁ h₂ h
  obtain ⟨g, hg₁, hg₂, hg⟩ := h' M (N ◁ rA ≫ g₁) ((M : SSet.{u}) ◁ rW ≫ g₂)
    (by rw [Category.assoc, h₁, whiskerLeft_snd_assoc, reassoc_of% hr])
    (by rw [Category.assoc, h₂, whiskerLeft_snd_assoc])
    (by rw [← whisker_exchange_assoc, h, ← whiskerLeft_comp_assoc, ← hr, whiskerLeft_comp_assoc])
  refine ⟨N ◁ sW ≫ g, ?_, ?_, ?_⟩
  · rw [← whiskerLeft_comp_assoc, hs, whiskerLeft_comp_assoc, hg₁, ← whiskerLeft_comp_assoc, hA,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [← whisker_exchange_assoc, hg₂, ← whiskerLeft_comp_assoc, hW,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [Category.assoc, hg, whiskerLeft_snd_assoc, reassoc_of% hW]

/-- Orthogonality does not see an isomorphism of the source. -/
theorem IsOrth.iso_comp {A' : SSet.{u}} (e : A' ≅ A) {i : A ⟶ W} (h : IsOrth π p i) :
    IsOrth π p (e.hom ≫ i) :=
  IsOrth.of_retract (i' := i) (sA := e.hom) (rA := e.inv) (sW := 𝟙 W) (rW := 𝟙 W) e.hom_inv_id
    (Category.id_comp _) (by simp) (by simp) (by rwa [Category.id_comp])

/-- A cobase change of an orthogonal map is orthogonal. -/
theorem IsOrth.of_isPushout {A' W' : SSet.{u}} {a : A ⟶ A'} {i : A ⟶ W} {i' : A' ⟶ W'}
    {b : W ⟶ W'} (sq : IsPushout a i i' b) {p' : W' ⟶ C} (h : IsOrth π (b ≫ p') i) :
    IsOrth π p' i' := by
  intro N M g₁ g₂ h₁ h₂ hc
  have sqN : IsPushout (N ◁ a) (N ◁ i) (N ◁ i') (N ◁ b) := sq.map (tensorLeft N)
  have sqM : IsPushout ((M : SSet.{u}) ◁ a) ((M : SSet.{u}) ◁ i) ((M : SSet.{u}) ◁ i')
      ((M : SSet.{u}) ◁ b) := sq.map (tensorLeft (M : SSet.{u}))
  obtain ⟨g, hg₁, hg₂, hg⟩ := h M (N ◁ a ≫ g₁) ((M : SSet.{u}) ◁ b ≫ g₂)
    (by rw [Category.assoc, h₁, whiskerLeft_snd_assoc, reassoc_of% sq.w])
    (by rw [Category.assoc, h₂, whiskerLeft_snd_assoc])
    (by rw [← whisker_exchange_assoc, hc, reassoc_of% sqM.w])
  refine ⟨sqN.desc g₁ g hg₁.symm, sqN.inl_desc _ _ _, sqM.hom_ext ?_ ?_, sqN.hom_ext ?_ ?_⟩
  · rw [whisker_exchange_assoc, sqN.inl_desc, hc]
  · rw [whisker_exchange_assoc, sqN.inr_desc, hg₂]
  · rw [sqN.inl_desc_assoc, h₁, whiskerLeft_snd_assoc]
  · rw [sqN.inr_desc_assoc, hg, whiskerLeft_snd_assoc]

variable {N X : SSet.{u}}

/-- Two maps out of a union of `M ⊗ X` and `N ⊗ S` that agree on `M ⊗ S`. -/
theorem exists_desc_unionProd_of_eq (M : N.Subcomplex) (S : X.Subcomplex)
    (g₁ : N ⊗ (S : SSet.{u}) ⟶ R) (g₂ : (M : SSet.{u}) ⊗ X ⟶ R)
    (h : M.ι ▷ (S : SSet.{u}) ≫ g₁ = (M : SSet.{u}) ◁ S.ι ≫ g₂) :
    ∃ g : (M.unionProd S : SSet.{u}) ⟶ R,
      Subcomplex.unionProd.ι₁ M S ≫ g = g₁ ∧ Subcomplex.unionProd.ι₂ M S ≫ g = g₂ :=
  ⟨(Subcomplex.unionProd.isPushout M S).desc g₁ g₂ h,
    (Subcomplex.unionProd.isPushout M S).inl_desc _ _ _,
    (Subcomplex.unionProd.isPushout M S).inr_desc _ _ _⟩

/-- A relative cylinder on the end `1` is orthogonal to a map that lifts homotopies from that
end. -/
theorem LiftsHomotopiesFromOne.isOrth_unionProd (hπ : LiftsHomotopiesFromOne π)
    (A : B.Subcomplex) (p : B ⊗ Δ[1] ⟶ C) :
    IsOrth π p (A.unionProd (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)).ι := by
  intro N M g₁ g₂ h₁ h₂ h
  let Λ : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 1]
  let e₁ : (B : SSet.{u}) ⟶ (A.unionProd Λ : SSet.{u}) :=
    CartesianMonoidalCategory.lift (𝟙 B) (SSet.const hornOneVertex) ≫
      Subcomplex.unionProd.ι₁ A Λ
  have he₁ : e₁ ≫ (A.unionProd Λ).ι = ι₁ := by
    rw [Category.assoc, Subcomplex.unionProd.ι₁_ι, lift_whiskerLeft, const_comp]
    rfl
  -- the lift on the simplicial subset, and on the end
  obtain ⟨k, hk₁, hk₂⟩ := exists_desc_unionProd_of_eq M A
    (MonoidalClosed.curry ((β_ _ _).hom ≫ (α_ N (A : SSet.{u}) Δ[1]).hom ≫
      N ◁ Subcomplex.unionProd.ι₂ A Λ ≫ g₁))
    (MonoidalClosed.curry ((β_ _ _).hom ≫ (α_ (M : SSet.{u}) B Δ[1]).hom ≫ g₂)) (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg MonoidalClosed.curry ?_
      ext d ⟨t, m, a⟩
      exact congrArg (fun φ => φ.app d (m,
        ((Subcomplex.unionProd.ι₂ A Λ).app d (a, t) : (A.unionProd Λ : SSet.{u}).obj d))) h)
  let gA : (M.unionProd A : SSet.{u}) ⊗ Δ[1] ⟶ R := (β_ _ _).hom ≫ MonoidalClosed.uncurry k
  have hA₁ : Subcomplex.unionProd.ι₁ M A ▷ Δ[1] ≫ gA =
      (α_ N (A : SSet.{u}) Δ[1]).hom ≫ N ◁ Subcomplex.unionProd.ι₂ A Λ ≫ g₁ := by
    simp only [gA]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hk₁,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  have hA₂ : Subcomplex.unionProd.ι₂ M A ▷ Δ[1] ≫ gA =
      (α_ (M : SSet.{u}) B Δ[1]).hom ≫ g₂ := by
    simp only [gA]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hk₂,
      uncurry_curry, SymmetricCategory.symmetry_assoc]
  have sq := (Subcomplex.unionProd.isPushout M A).map (tensorRight (Δ[1] : SSet.{u}))
  obtain ⟨L, hLA, hLf, hL⟩ := hπ (M.unionProd A) ((α_ N B Δ[1]).hom ≫ snd _ _ ≫ p) gA
    (N ◁ e₁ ≫ g₁)
    (sq.hom_ext
      (by
        change Subcomplex.unionProd.ι₁ M A ▷ Δ[1] ≫ _ = Subcomplex.unionProd.ι₁ M A ▷ Δ[1] ≫ _
        rw [reassoc_of% hA₁, h₁, whiskerLeft_snd_assoc]
        rfl)
      (by
        change Subcomplex.unionProd.ι₂ M A ▷ Δ[1] ≫ _ = Subcomplex.unionProd.ι₂ M A ▷ Δ[1] ≫ _
        rw [reassoc_of% hA₂, h₂]
        rfl))
    (by rw [Category.assoc, h₁, whiskerLeft_snd_assoc, reassoc_of% he₁]; rfl)
    ((Subcomplex.unionProd.isPushout M A).hom_ext
      (by
        rw [← Category.assoc, ← ι₁_comp, Category.assoc, hA₁, Subcomplex.unionProd.ι₁_ι_assoc]
        ext d ⟨n, a⟩
        refine congrArg (g₁.app d) (Prod.ext rfl (Subtype.ext ?_))
        exact Prod.ext rfl rfl)
      (by
        rw [← Category.assoc, ← ι₁_comp, Category.assoc, hA₂, Subcomplex.unionProd.ι₂_ι_assoc,
          ← whisker_exchange_assoc, h, ← whiskerLeft_comp_assoc, he₁]
        rfl))
  refine ⟨(α_ N B Δ[1]).inv ≫ L, ?_, ?_, ?_⟩
  · refine ((Subcomplex.unionProd.isPushout A Λ).map (tensorLeft N)).hom_ext ?_ ?_
    · change N ◁ Subcomplex.unionProd.ι₁ A Λ ≫ _ = N ◁ Subcomplex.unionProd.ι₁ A Λ ≫ _
      ext d ⟨n, b, ⟨t, ht⟩⟩
      refine Eq.trans ?_ ((congrArg (fun φ : N ⊗ B ⟶ R => φ.app d (n, b)) hLf).trans ?_)
      · refine congrArg (L.app d) (Prod.ext rfl ?_)
        exact (congrArg (fun φ : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1] => φ.app d ⟨t, ht⟩) horn_one_one_ι)
      · refine congrArg (g₁.app d) (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_)))
        exact (congrArg (fun φ : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1] => φ.app d ⟨t, ht⟩) horn_one_one_ι).symm
    · change N ◁ Subcomplex.unionProd.ι₂ A Λ ≫ _ = N ◁ Subcomplex.unionProd.ι₂ A Λ ≫ _
      ext d ⟨n, a, t⟩
      exact (congrArg (fun φ : (M.unionProd A : SSet.{u}) ⊗ Δ[1] ⟶ R =>
        φ.app d ((Subcomplex.unionProd.ι₁ M A).app d (n, a), t)) hLA).trans
        (congrArg (fun φ : (N ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ R => φ.app d ((n, a), t)) hA₁)
  · ext d ⟨m, b, t⟩
    exact (congrArg (fun φ : (M.unionProd A : SSet.{u}) ⊗ Δ[1] ⟶ R =>
      φ.app d ((Subcomplex.unionProd.ι₂ M A).app d (m, b), t)) hLA).trans
      (congrArg (fun φ : ((M : SSet.{u}) ⊗ B) ⊗ Δ[1] ⟶ R => φ.app d ((m, b), t)) hA₂)
  · rw [Category.assoc, hL, Iso.inv_hom_id_assoc]

/-- The end `1` of a cylinder is orthogonal to a map that lifts homotopies from that end. -/
theorem LiftsHomotopiesFromOne.isOrth_ι₁ (hπ : LiftsHomotopiesFromOne π) (p : B ⊗ Δ[1] ⟶ C) :
    IsOrth π p (ι₁ : B ⟶ B ⊗ Δ[1]) := by
  let Λ : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 1]
  let U := (⊥ : B.Subcomplex).unionProd Λ
  have hsnd : ∀ d (y : (U : SSet.{u}).obj d), y.1.2 =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : B ⟶ Δ[1]).app d y.1.1 := fun d y => by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 y.2
    · exact congrArg (fun φ : (Λ[1, 1] : SSet.{u}) ⟶ Δ[1] => φ.app d ⟨y.1.2, h⟩) horn_one_one_ι
    · exact h.elim
  let e : B ≅ (U : SSet.{u}) :=
    { hom := CartesianMonoidalCategory.lift (𝟙 B) (SSet.const hornOneVertex) ≫
        Subcomplex.unionProd.ι₁ _ _
      inv := U.ι ≫ fst _ _
      hom_inv_id := rfl
      inv_hom_id := by
        ext d y
        exact Subtype.ext (Prod.ext rfl (hsnd d y).symm) }
  have he : e.hom ≫ U.ι = ι₁ := rfl
  exact he ▸ (hπ.isOrth_unionProd ⊥ p).iso_comp e

/-- Evaluation of a curried map out of a product of three. -/
theorem ev_app_curry_pair {K Y Z : SSet.{u}} (f : K ⊗ (Y ⊗ Z) ⟶ R) (d : SimplexCategoryᵒᵖ)
    (k : K.obj d) (y : Y.obj d) (z : Z.obj d) :
    ((ihom.ev K).app R).app d (k, (MonoidalClosed.curry f).app d (y, z)) = f.app d (k, (y, z)) :=
  ev_app_curry (Y := Y ⊗ Z) f d k (y, z)

/-- A family of lifts on `N ⊗ W` can be replaced on `N ⊗ S`, for a simplicial subset `S` of `W`,
by a homotopic family without changing it over `M`. -/
theorem LiftsHomotopiesFromOne.exists_replace (hπ : LiftsHomotopiesFromOne π) (M : N.Subcomplex)
    (S : W.Subcomplex) (g₂ : (M : SSet.{u}) ⊗ W ⟶ R) (G : N ⊗ W ⟶ R)
    (H : (N ⊗ Δ[1]) ⊗ (S : SSet.{u}) ⟶ R) (h₂ : g₂ ≫ π = snd _ _ ≫ p)
    (hG : G ≫ π = snd _ _ ≫ p) (hG₂ : M.ι ▷ W ≫ G = g₂)
    (hH : H ≫ π = snd _ _ ≫ S.ι ≫ p) (hH₁ : ι₁ ▷ (S : SSet.{u}) ≫ H = N ◁ S.ι ≫ G)
    (hHM : M.ι ▷ Δ[1] ▷ (S : SSet.{u}) ≫ H = fst _ _ ▷ _ ≫ (M : SSet.{u}) ◁ S.ι ≫ g₂) :
    ∃ g : N ⊗ W ⟶ R, N ◁ S.ι ≫ g = ι₀ ▷ (S : SSet.{u}) ≫ H ∧ M.ι ▷ W ≫ g = g₂ ∧
      g ≫ π = snd _ _ ≫ p := by
  let c : N ⊗ (S : SSet.{u}) ⟶ (ihom Δ[1]).obj R := MonoidalClosed.curry
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _) (fst _ _))
      (snd _ _ ≫ snd _ _) ≫ H)
  let c' : (M : SSet.{u}) ⊗ W ⟶ (ihom Δ[1]).obj R := MonoidalClosed.curry (snd _ _ ≫ g₂)
  obtain ⟨k, hk₁, hk₂⟩ := exists_desc_unionProd_of_eq M S c c' (by
    rw [← curry_natural_left, ← curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    ext d ⟨t, m, s⟩
    exact congrArg (fun φ : ((M : SSet.{u}) ⊗ Δ[1]) ⊗ (S : SSet.{u}) ⟶ R => φ.app d ((m, t), s))
      hHM)
  let gS : (M.unionProd S : SSet.{u}) ⊗ Δ[1] ⟶ R := (β_ _ _).hom ≫ MonoidalClosed.uncurry k
  have hgS : ∀ d x t, gS.app d (x, t) = ((ihom.ev Δ[1]).app R).app d (t, k.app d x) :=
    fun d x t => congrArg (fun φ : Δ[1] ⊗ (M.unionProd S : SSet.{u}) ⟶ R => φ.app d (t, x))
      (MonoidalClosed.uncurry_eq k)
  have hS₁ : ∀ d n (s : (S : SSet.{u}).obj d) t,
      gS.app d ((Subcomplex.unionProd.ι₁ M S).app d (n, s), t) = H.app d ((n, t), s) :=
    fun d n s t => ((hgS d _ t).trans (congrArg
      (fun z => ((ihom.ev Δ[1]).app R).app d (t, z))
      (congrArg (fun φ : N ⊗ (S : SSet.{u}) ⟶ _ => φ.app d (n, s)) hk₁))).trans
        (ev_app_curry_pair _ d t n s)
  have hS₂ : ∀ d (m : (M : SSet.{u}).obj d) (w : W.obj d) t,
      gS.app d ((Subcomplex.unionProd.ι₂ M S).app d (m, w), t) = g₂.app d (m, w) :=
    fun d m w t => ((hgS d _ t).trans (congrArg
      (fun z => ((ihom.ev Δ[1]).app R).app d (t, z))
      (congrArg (fun φ : (M : SSet.{u}) ⊗ W ⟶ _ => φ.app d (m, w)) hk₂))).trans
        (ev_app_curry_pair _ d t m w)
  obtain ⟨L, hLA, -, hL⟩ := hπ (M.unionProd S) (fst _ _ ≫ snd N W ≫ p) gS G
    (by
      ext d ⟨⟨⟨n, w⟩, hy⟩, t⟩
      change π.app d (gS.app d (⟨(n, w), hy⟩, t)) = p.app d w
      obtain hy' | hy' := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
      · exact (congrArg (π.app d) (hS₁ d n ⟨w, hy'⟩ t)).trans
          (congrArg (fun φ : (N ⊗ Δ[1]) ⊗ (S : SSet.{u}) ⟶ C =>
            φ.app d ((n, t), ⟨w, hy'⟩)) hH)
      · exact (congrArg (π.app d) (hS₂ d ⟨n, hy'⟩ w t)).trans
          (congrArg (fun φ : (M : SSet.{u}) ⊗ W ⟶ C => φ.app d (⟨n, hy'⟩, w)) h₂))
    (by rw [hG, ι₁_fst_assoc])
    (by
      ext d ⟨⟨n, w⟩, hy⟩
      change gS.app d (⟨(n, w), hy⟩, _) = G.app d (n, w)
      obtain hy' | hy' := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
      · exact (hS₁ d n ⟨w, hy'⟩ _).trans
          (congrArg (fun φ : N ⊗ (S : SSet.{u}) ⟶ R => φ.app d (n, ⟨w, hy'⟩)) hH₁)
      · exact (hS₂ d ⟨n, hy'⟩ w _).trans
          (congrArg (fun φ : (M : SSet.{u}) ⊗ W ⟶ R => φ.app d (⟨n, hy'⟩, w)) hG₂).symm)
  refine ⟨ι₀ ≫ L, ?_, ?_, by rw [Category.assoc, hL, ι₀_fst_assoc]⟩
  · ext d ⟨n, s⟩
    exact (congrArg (fun φ : (M.unionProd S : SSet.{u}) ⊗ Δ[1] ⟶ R =>
      φ.app d ((Subcomplex.unionProd.ι₁ M S).app d (n, s), endSimplex d 0)) hLA).trans
        (hS₁ d n s _)
  · ext d ⟨m, w⟩
    exact (congrArg (fun φ : (M.unionProd S : SSet.{u}) ⊗ Δ[1] ⟶ R =>
      φ.app d ((Subcomplex.unionProd.ι₂ M S).app d (m, w), endSimplex d 0)) hLA).trans
        (hS₂ d m w _)

/-- Two maps with orthogonal composite, the first orthogonal and the second a monomorphism: the
second is orthogonal, for a map that lifts homotopies from the end `1`. -/
theorem IsOrth.of_comp_left (hπ : LiftsHomotopiesFromOne π) {i : A ⟶ B} {j : B ⟶ W} [Mono j]
    (hi : IsOrth π (j ≫ p) i) (hij : IsOrth π p (i ≫ j)) : IsOrth π p j := by
  intro N M g₁ g₂ h₁ h₂ h
  obtain ⟨G, hG₁, hG₂, hG⟩ := hij M (N ◁ i ≫ g₁) g₂
    (by rw [Category.assoc, h₁, whiskerLeft_snd_assoc, Category.assoc])
    h₂
    (by rw [← whisker_exchange_assoc, h, whiskerLeft_comp_assoc])
  -- a homotopy between the two lifts on `N ⊗ B`, fixed over `M`
  obtain ⟨k, hk₀, hk₁, hkM⟩ := exists_glueEnds M
    (fst _ _ ≫ MonoidalClosed.curry ((β_ B (M : SSet.{u})).hom ≫ (M : SSet.{u}) ◁ j ≫ g₂))
    (MonoidalClosed.curry ((β_ B N).hom ≫ g₁)) (MonoidalClosed.curry ((β_ B N).hom ≫ N ◁ j ≫ G))
    (by
      rw [ι₀_fst_assoc, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, h])
    (by
      rw [ι₁_fst_assoc, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
        ← whisker_exchange_assoc, hG₂])
  let M' := M.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let gM : (M' : SSet.{u}) ⊗ B ⟶ R := (β_ _ _).hom ≫ MonoidalClosed.uncurry k
  have hgM : ∀ d y b, gM.app d (y, b) = ((ihom.ev B).app R).app d (b, k.app d y) := fun d y b =>
    congrArg (fun φ : B ⊗ (M' : SSet.{u}) ⟶ R => φ.app d (b, y)) (MonoidalClosed.uncurry_eq k)
  have hev : ∀ {Y : SSet.{u}} (f : B ⊗ Y ⟶ R) d b y,
      ((ihom.ev B).app R).app d (b, (MonoidalClosed.curry f).app d y) = f.app d (b, y) :=
    fun f d b y => ev_app_curry f d b y
  have hM₀ : ∀ d y b, y.1.2 = endSimplex d 0 → gM.app d (y, b) = g₁.app d (y.1.1, b) :=
    fun d y b hy => by rw [hgM, hk₀ d y hy, hev]; rfl
  have hM₁ : ∀ d y b, y.1.2 = endSimplex d 1 →
      gM.app d (y, b) = G.app d (y.1.1, j.app d b) :=
    fun d y b hy => by rw [hgM, hk₁ d y hy, hev]; rfl
  have hMM : ∀ d y b (hy : y.1.1 ∈ M.obj d),
      gM.app d (y, b) = g₂.app d (⟨y.1.1, hy⟩, j.app d b) :=
    fun d y b hy => by rw [hgM, hkM d y hy]; exact hev _ d b _
  obtain ⟨H, hH₁, hH₂, hH⟩ := hi M' (fst N Δ[1] ▷ A ≫ N ◁ i ≫ g₁) gM
    (by
      rw [Category.assoc, Category.assoc, h₁, whiskerLeft_snd_assoc, whiskerRight_snd_assoc])
    (by
      ext d ⟨y, b⟩
      change π.app d (gM.app d (y, b)) = p.app d (j.app d b)
      obtain hy | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 y.2
      · obtain ⟨e, he⟩ := exists_eq_endSimplex_of_mem_boundary hy
        fin_cases e
        · rw [hM₀ d y b he]
          exact congrArg (fun φ : N ⊗ B ⟶ C => φ.app d (y.1.1, b)) h₁
        · rw [hM₁ d y b he]
          exact congrArg (fun φ : N ⊗ W ⟶ C => φ.app d (y.1.1, j.app d b)) hG
      · rw [hMM d y b hy]
        exact congrArg (fun φ : (M : SSet.{u}) ⊗ W ⟶ C =>
          φ.app d (⟨y.1.1, hy⟩, j.app d b)) h₂)
    (by
      ext d ⟨y, a⟩
      change g₁.app d (y.1.1, i.app d a) = gM.app d (y, i.app d a)
      obtain hy | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 y.2
      · obtain ⟨e, he⟩ := exists_eq_endSimplex_of_mem_boundary hy
        fin_cases e
        · rw [hM₀ d y _ he]
        · rw [hM₁ d y _ he]
          exact (congrArg (fun φ : N ⊗ A ⟶ R => φ.app d (y.1.1, a)) hG₁).symm
      · rw [hMM d y _ hy]
        exact congrArg (fun φ : (M : SSet.{u}) ⊗ B ⟶ R => φ.app d (⟨y.1.1, hy⟩, i.app d a)) h)
  -- extension of the homotopy to `N ⊗ W`
  let r : (Subcomplex.range j : SSet.{u}) ⟶ B := inv (Subcomplex.toRange j)
  have hr : r ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  obtain ⟨g, hg₁, hg₂, hg⟩ := hπ.exists_replace M (Subcomplex.range j) g₂ G ((N ⊗ Δ[1]) ◁ r ≫ H)
    h₂ hG hG₂ (by rw [Category.assoc, hH, whiskerLeft_snd_assoc, reassoc_of% hr])
    (by
      rw [← whisker_exchange_assoc, ← hr, whiskerLeft_comp_assoc]
      congr 1
      ext d ⟨n, b⟩
      exact (congrArg (fun φ : (M' : SSet.{u}) ⊗ B ⟶ R => φ.app d
        (⟨(n, endSimplex d 1), end_mem_cylinderRim M d n 1⟩, b)) hH₂).trans (hM₁ d _ _ rfl))
    (by
      rw [← whisker_exchange_assoc, ← hr, whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
      congr 1
      ext d ⟨⟨m, t⟩, b⟩
      exact (congrArg (fun φ : (M' : SSet.{u}) ⊗ B ⟶ R => φ.app d
        (⟨(m.1, t), mem_cylinderRim M m.2 t⟩, b)) hH₂).trans (hMM d _ _ m.2))
  refine ⟨g, ?_, hg₂, hg⟩
  rw [← Subcomplex.toRange_ι j, whiskerLeft_comp_assoc, hg₁]
  ext d ⟨n, b⟩
  refine Eq.trans ?_ ((congrArg (fun φ : (M' : SSet.{u}) ⊗ B ⟶ R => φ.app d
    (⟨(n, endSimplex d 0), end_mem_cylinderRim M d n 0⟩, b)) hH₂).trans (hM₀ d _ _ rfl))
  exact congrArg (fun φ : B ⟶ B => H.app d ((n, endSimplex d 0), φ.app d b))
    (IsIso.hom_inv_id (Subcomplex.toRange j))

end InfinityCat
