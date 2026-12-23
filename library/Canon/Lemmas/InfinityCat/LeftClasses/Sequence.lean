import Canon.Lemmas.InfinityCat.LeftClasses.Cells
import Canon.Lemmas.InfinityCat.LeftClasses.Telescope
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Morphisms into the colimit over an increasing union

Let `L` be the union of a sequence of shapes `F n` and `q` a diagram on `L` in a quasicategory
with a zero object and small colimits.  A morphism to the colimit of `q` out of an object that
meets coproducts finitely, and lifts along a map whenever everything that kills the map kills it,
comes from the colimit over one of the `F n`.

The colimit over the telescope of the sequence maps onto the colimit of `q` as far as the maps
out of it can tell, only finitely many cylinders of the telescope matter, and without them the
morphism comes from the coproduct of the colimits over the stages.

## Main results

* `InfinityCat.LeftClass.mono_coprod_desc_ends`: the ends of a cylinder form a monomorphism.
* `InfinityCat.LeftClass.exists_lift_of_sequence`: the statement.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.LeftClass

open altSlice

/-- The two ends of a cylinder are disjoint copies of its base. -/
theorem mono_coprod_desc_ends (S : SSet.{u}) :
    Mono (coprod.desc (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) SSet.ι₁) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  rw [mono_iff_injective]
  obtain ⟨-, -, hcompl⟩ := (Types.binaryCofan_isColimit_iff _).1
    ⟨isColimitMapCoconeBinaryCofanEquiv ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌))
      coprod.inl coprod.inr (isColimitOfPreserves _ (coprodIsCoprod S S))⟩
  intro x x' e
  have hne : ∀ a b : S _⦋n⦌, (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app _ a ≠
      (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app _ b := fun a b h => by
    have h2 : (0 : Fin 2) = 1 := (SSet.ι₀_app_snd_apply a 0).symm.trans
      ((congrArg (fun y : S _⦋n⦌ × (Δ[1] : SSet.{u}) _⦋n⦌ => y.2 0) h).trans
        (SSet.ι₁_app_snd_apply b 0))
    exact absurd h2 (by decide)
  have hl : ∀ a, (coprod.desc (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) SSet.ι₁).app _
      ((coprod.inl : S ⟶ S ⨿ S).app (op ⦋n⦌) a) = (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app _ a := fun a =>
    congrArg (fun φ : S ⟶ S ⊗ Δ[1] => φ.app _ a) (coprod.inl_desc _ _)
  have hr : ∀ a, (coprod.desc (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) SSet.ι₁).app _
      ((coprod.inr : S ⟶ S ⨿ S).app (op ⦋n⦌) a) = (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app _ a := fun a =>
    congrArg (fun φ : S ⟶ S ⊗ Δ[1] => φ.app _ a) (coprod.inr_desc _ _)
  rcases (Set.ext_iff.1 hcompl.codisjoint.eq_top x).2 (Set.mem_univ x) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases (Set.ext_iff.1 hcompl.codisjoint.eq_top x').2 (Set.mem_univ x') with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact congrArg _ ((congrArg Prod.fst ((hl a).symm.trans (e.trans (hl b)))))
  · exact absurd ((hl a).symm.trans (e.trans (hr b))) (hne a b)
  · exact absurd ((hl b).symm.trans (e.symm.trans (hr a))) (hne b a)
  · exact congrArg _ ((congrArg Prod.fst ((hr a).symm.trans (e.trans (hr b)))))

variable {C : SSet.{u}} [Quasicategory C]
  [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]
  {o : C _⦋0⦌} (ho : IsStronglyInitial o) (ho' : IsZero (hoObj o))

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Equal vertices have equal classes. -/
theorem cls_congr {T : SSet.{u}} {π : T ⟶ C} {c : T _⦋0⦌} (hc : IsStronglyInitial c)
    {t t' : T _⦋0⦌} (h : t = t') {z : C _⦋0⦌} (ht : π.app _ t = z) (ht' : π.app _ t' = z) :
    cls hc ht = cls hc ht' := by
  subst h
  rfl

include ho ho' in
/-- The image of a vertex joined over the identity to one that goes to the value of a section has
class zero. -/
theorem cls_map_eq_zero_of_edge {T T' : SSet.{u}} {π : T ⟶ C} {π' : T' ⟶ C}
    (hπ' : leftFibrations π') {c' : T' _⦋0⦌} (hc' : IsStronglyInitial c') (φ : T ⟶ T')
    (hφ : φ ≫ π' = π) (σ : C ⟶ T') (hσ : σ ≫ π' = 𝟙 C) {t t' : T _⦋0⦌} {z : C _⦋0⦌}
    (ht : π'.app _ (φ.app _ t) = z) (ht' : φ.app _ t' = σ.app _ z) (d : Edge t t')
    (hd : π.app _ d.edge = (Edge.id z).edge) : cls hc' ht = 0 := by
  have hσz : π'.app _ (σ.app _ z) = z := congrArg (fun ψ : C ⟶ C => ψ.app _ z) hσ
  rw [cls_eq_of_edge hπ' hc' ht hσz ((d.map φ).ofEq rfl ht')
    ((congrArg (fun ψ : T ⟶ C => ψ.app _ d.edge) hφ).trans hd)]
  exact cls_section hπ' hc' σ hσ ho ho' z hσz

/-- To lift along a morphism it is enough to test against classes of vertices. -/
theorem exists_lift_of_cls {T : SSet.{u}} {π : T ⟶ C} (hπ : leftFibrations π) {c : T _⦋0⦌}
    (hc : IsStronglyInitial c) {X Y : ((truncation 2).obj C).HomotopyCategory}
    (hX' : LiftsAlong X) (g : Y ⟶ hoObj (π.app _ c)) (α : X ⟶ hoObj (π.app _ c))
    (h : ∀ (z : C _⦋0⦌) (t : T _⦋0⦌) (ht : π.app _ t = z),
      g ≫ cls hc ht = 0 → α ≫ cls hc ht = 0) :
    ∃ β : X ⟶ Y, β ≫ g = α :=
  hX' _ _ g α fun Z f hf => by
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
    obtain ⟨t, ht, rfl⟩ := exists_cls_eq hπ hc f
    exact h z t ht hf

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- A cocone on a coproduct of shapes is given by cocones on the summands with one vertex. -/
theorem exists_glue_summands {J : Type u} (A : J → SSet.{u}) (p : ∐ A ⟶ C) {q : ∀ j, A j ⟶ C}
    (hq : ∀ j, Limits.Sigma.ι A j ≫ p = q j) {Z : SSet.{u}} (v : Z ⟶ C)
    (x : ∀ j, Z ⟶ altSlice (q j)) (hx : ∀ j, x j ≫ altSlice.forget (q j) = v) :
    ∃ g : Z ⟶ altSlice p, g ≫ altSlice.forget p = v ∧
      ∀ j, g ≫ restrictTo (Limits.Sigma.ι A j) (hq j) = x j := by
  obtain ⟨g, hgv, hg⟩ := altSlice.exists_glue (coproductIsCoproduct A) p v
    (fun j => x j.as ≫ restrictTo (𝟙 _) ((Category.id_comp _).trans (hq j.as).symm))
    (fun j => by rw [Category.assoc, restrictTo_forget, hx])
    (by
      rintro ⟨i⟩ ⟨j⟩ f
      obtain rfl : i = j := Discrete.eq_of_hom f
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      exact (congrArg _ (restrictTo_eq_id ((Discrete.functor A).map_id _) _)).trans
        (Category.comp_id _))
  refine ⟨g, hgv, fun j => ?_⟩
  have h := congrArg (· ≫ restrictTo (𝟙 (A j)) ((Category.id_comp _).trans (hq j))) (hg ⟨j⟩)
  simp only [Category.assoc, restrictTo_comp] at h
  erw [restrictTo_congr (Category.id_comp _), restrictTo_eq_id (Category.id_comp _),
    Category.comp_id] at h
  exact h

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Edges of cocones on a coproduct of shapes between two cocones glue. -/
theorem exists_edge_of_summands {J : Type u} (A : J → SSet.{u}) (p : ∐ A ⟶ C)
    {q : ∀ j, A j ⟶ C} (hq : ∀ j, Limits.Sigma.ι A j ≫ p = q j) {t t' : (altSlice p) _⦋0⦌}
    {z : C _⦋0⦌} (ht : (altSlice.forget p).app _ t = z) (ht' : (altSlice.forget p).app _ t' = z)
    (a : ∀ j, (altSlice (q j)) _⦋1⦌)
    (ha : ∀ j, (altSlice.forget (q j)).app _ (a j) = (Edge.id z).edge)
    (ha₁ : ∀ j, (altSlice (q j)).δ 1 (a j) =
      (restrictTo (Limits.Sigma.ι A j) (hq j)).app _ t)
    (ha₀ : ∀ j, (altSlice (q j)).δ 0 (a j) =
      (restrictTo (Limits.Sigma.ι A j) (hq j)).app _ t') :
    ∃ E : Edge t t', (altSlice.forget p).app _ E.edge = (Edge.id z).edge ∧
      ∀ j, (restrictTo (Limits.Sigma.ι A j) (hq j)).app _ E.edge = a j := by
  obtain ⟨G, hGv, hG⟩ := exists_glue_summands A p hq (SSet.yonedaEquiv.symm (Edge.id z).edge)
    (fun j => SSet.yonedaEquiv.symm (a j)) fun j => by rw [yonedaEquiv_symm_comp, ha]
  have hGS : ∀ j, (restrictTo (Limits.Sigma.ι A j) (hq j)).app _ (SSet.yonedaEquiv G) = a j :=
    fun j => by rw [← SSet.yonedaEquiv_comp, hG, Equiv.apply_symm_apply]
  have hGv' : (altSlice.forget p).app _ (SSet.yonedaEquiv G) = (Edge.id z).edge := by
    rw [← SSet.yonedaEquiv_comp, hGv, Equiv.apply_symm_apply]
  have hext : ∀ x y : (altSlice p) _⦋0⦌,
      (altSlice.forget p).app _ x = (altSlice.forget p).app _ y →
      (∀ j, (restrictTo (Limits.Sigma.ι A j) (hq j)).app _ x =
        (restrictTo (Limits.Sigma.ι A j) (hq j)).app _ y) → x = y := fun x y hxy h => by
    refine SSet.yonedaEquiv.symm.injective (altSlice.glue_ext (coproductIsCoproduct A) p _ _
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hxy]) fun ⟨j⟩ => ?_)
    refine comp_restrictTo_eq (Limits.Sigma.ι A j) (hq j) _ ?_
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h j]
  refine ⟨Edge.mk (SSet.yonedaEquiv G) (hext _ _ ?_ fun j => ?_) (hext _ _ ?_ fun j => ?_),
    hGv', hGS⟩
  · rw [δ_naturality_apply, hGv', ht]
    exact (Edge.id z).src_eq
  · rw [δ_naturality_apply, hGS, ha₁]
  · rw [δ_naturality_apply, hGv', ht']
    exact (Edge.id z).tgt_eq
  · rw [δ_naturality_apply, hGS, ha₀]

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Cocones on the sum of two shapes are equal if their two restrictions are. -/
theorem hom_ext_cofan {A B P Z : SSet.{u}} {i : A ⟶ P} {j : B ⟶ P}
    (hc : IsColimit (BinaryCofan.mk i j)) {p : P ⟶ C} {pA : A ⟶ C} {pB : B ⟶ C}
    (hA : i ≫ p = pA) (hB : j ≫ p = pB) (f g : Z ⟶ altSlice p)
    (hv : f ≫ altSlice.forget p = g ≫ altSlice.forget p)
    (h₁ : f ≫ restrictTo i hA = g ≫ restrictTo i hA)
    (h₂ : f ≫ restrictTo j hB = g ≫ restrictTo j hB) : f = g := by
  subst hA hB
  refine altSlice.glue_ext hc p f g hv fun k => ?_
  rcases k with ⟨_ | _⟩
  · exact h₁
  · exact h₂

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Simplices of cocones on the sum of two shapes are equal if their two restrictions are. -/
theorem simplex_ext_cofan {A B P : SSet.{u}} {i : A ⟶ P} {j : B ⟶ P}
    (hc : IsColimit (BinaryCofan.mk i j)) {p : P ⟶ C} {pA : A ⟶ C} {pB : B ⟶ C}
    (hA : i ≫ p = pA) (hB : j ≫ p = pB) {n : ℕ} (x y : (altSlice p) _⦋n⦌)
    (hv : (altSlice.forget p).app _ x = (altSlice.forget p).app _ y)
    (h₁ : (restrictTo i hA).app _ x = (restrictTo i hA).app _ y)
    (h₂ : (restrictTo j hB).app _ x = (restrictTo j hB).app _ y) : x = y :=
  SSet.yonedaEquiv.symm.injective (hom_ext_cofan hc hA hB _ _
    ((yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm hv).trans
      (yonedaEquiv_symm_comp _ _).symm))
    ((yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h₁).trans
      (yonedaEquiv_symm_comp _ _).symm))
    ((yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h₂).trans
      (yonedaEquiv_symm_comp _ _).symm)))

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Simplices with one image have one image under composites. -/
theorem app_comp_congr {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    {x y : X.obj n} (h : f.app n x = f.app n y) : (f ≫ g).app n x = (f ≫ g).app n y :=
  congrArg (g.app n) h

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Equality of restricted simplices does not depend on the name of the restricted diagram. -/
theorem app_restrictTo_eq {A L : SSet.{u}} {p : L ⟶ C} (k : A ⟶ L) {pA pA' : A ⟶ C}
    (h : k ≫ p = pA) (h' : k ≫ p = pA') {n : ℕ} {x y : (altSlice p) _⦋n⦌}
    (e : (restrictTo k h).app _ x = (restrictTo k h).app _ y) :
    (restrictTo k h').app _ x = (restrictTo k h').app _ y := by
  subst h h'
  exact e

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Equal restrictions along one map give equal restrictions along two maps composing to it. -/
theorem map_restrictTo_eq {A B L : SSet.{u}} {p : L ⟶ C} (i : B ⟶ L) (j : A ⟶ B) {k : A ⟶ L}
    (e : j ≫ i = k) {pB : B ⟶ C} {pA pA' : A ⟶ C} (hi : i ≫ p = pB) (hj : j ≫ pB = pA)
    (hk : k ≫ p = pA') {n : ℕ} {x y : (altSlice p) _⦋n⦌}
    (h : (restrictTo k hk).app _ x = (restrictTo k hk).app _ y) :
    (restrictTo j hj).app _ ((restrictTo i hi).app _ x) =
      (restrictTo j hj).app _ ((restrictTo i hi).app _ y) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, restrictTo_comp, restrictTo_congr e]
  exact app_restrictTo_eq k hk _ h

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Equal restrictions along one map give equal restrictions along maps composing through it. -/
theorem map_restrictTo_eq₂ {A A' B L : SSet.{u}} {p : L ⟶ C} (i : B ⟶ L) (j : A ⟶ B)
    (f : A ⟶ A') (k : A' ⟶ L) (e : j ≫ i = f ≫ k) {pB : B ⟶ C} {pA : A ⟶ C} {pA' : A' ⟶ C}
    (hi : i ≫ p = pB) (hj : j ≫ pB = pA) (hk : k ≫ p = pA') {n : ℕ} {x y : (altSlice p) _⦋n⦌}
    (h : (restrictTo k hk).app _ x = (restrictTo k hk).app _ y) :
    (restrictTo j hj).app _ ((restrictTo i hi).app _ x) =
      (restrictTo j hj).app _ ((restrictTo i hi).app _ y) := by
  refine map_restrictTo_eq i j e hi hj (by rw [Category.assoc, hk] : (f ≫ k) ≫ p = f ≫ pA') ?_
  rw [← restrictTo_comp k f hk (rfl : f ≫ pA' = f ≫ pA')]
  exact app_comp_congr _ _ h

include ho ho' in
/-- A relative cocone joined over the identity, rel the section, to the value of a section has
class zero. -/
theorem cls_eq_zero_of_relative_edge {A L : SSet.{u}} {r : A ⟶ L} [Mono r] {p : L ⟶ C}
    {p' : A ⟶ C} {h : r ≫ p = p'} (σ : C ⟶ altSlice p') (hσ : σ ≫ altSlice.forget p' = 𝟙 C)
    (τ : C ⟶ altSlice p) (hτσ : τ ≫ restrictTo r h = σ)
    {q : (relativeCocones r h σ) _⦋0⦌} (hq : IsStronglyInitial q)
    {z : C _⦋0⦌} {e : (relativeCocones r h σ) _⦋0⦌}
    (he : (relativeCocones.proj r h σ).app _ e = z)
    (d : (altSlice p) _⦋1⦌)
    (hd₁ : (altSlice p).δ 1 d = τ.app _ z)
    (hd₀ : (altSlice p).δ 0 d = (relativeCocones.cocone r h σ).app _ e)
    (hdr : (restrictTo r h).app _ d = σ.app _ (Edge.id z).edge) : cls hq he = 0 := by
  have hτ : τ ≫ altSlice.forget p = 𝟙 C := by
    rw [← restrictTo_forget r h, ← Category.assoc, hτσ, hσ]
  let s : C ⟶ relativeCocones r h σ :=
    pullback.lift (𝟙 C) τ ((Category.id_comp _).trans hτσ.symm)
  have hs : s ≫ relativeCocones.proj r h σ = 𝟙 C := pullback.lift_fst _ _ _
  let D : (Δ[1] : SSet.{u}) ⟶ relativeCocones r h σ :=
    pullback.lift (SSet.yonedaEquiv.symm (Edge.id z).edge) (SSet.yonedaEquiv.symm d)
      (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hdr])
  have hD₁ : (relativeCocones.proj r h σ).app _ (SSet.yonedaEquiv D) = (Edge.id z).edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hD₂ : (relativeCocones.cocone r h σ).app _ (SSet.yonedaEquiv D) = d := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hsz : (relativeCocones.proj r h σ).app _ (s.app _ z) = z :=
    congrArg (fun φ : C ⟶ C => φ.app _ z) hs
  let E : Edge (s.app _ z) e := Edge.mk (SSet.yonedaEquiv D)
    (pullback_vertex_ext (by rw [δ_naturality_apply, hD₁, hsz]; exact (Edge.id z).src_eq)
      (by
        rw [δ_naturality_apply, hD₂, hd₁]
        exact (congrArg (fun φ : C ⟶ altSlice p => φ.app _ z) (pullback.lift_snd _ _ _)).symm))
    (pullback_vertex_ext (by rw [δ_naturality_apply, hD₁, he]; exact (Edge.id z).tgt_eq)
      (by rw [δ_naturality_apply, hD₂, hd₀]))
  rw [← cls_eq_of_edge relativeCocones.leftFibrations_proj hq hsz he E hD₁]
  exact cls_section relativeCocones.leftFibrations_proj hq s hs ho ho' z hsz

/-- **Finitely many summands.**  A morphism to the colimit over a coproduct of shapes is killed by
what is zero on the colimits over finitely many of them. -/
theorem exists_finset_comp_cls_eq_zero_of_summands {J : Type u} [Small.{w} J]
    [Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory]
    (A : J → SSet.{u}) (p : ∐ A ⟶ C) {q : ∀ j, A j ⟶ C}
    (hq : ∀ j, Limits.Sigma.ι A j ≫ p = q j) {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c)
    {d : ∀ j, (altSlice (q j)) _⦋0⦌} (hd : ∀ j, IsStronglyInitial (d j))
    {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X)
    (α : X ⟶ hoObj ((altSlice.forget p).app _ c)) :
    ∃ s : Finset J, ∀ (z : C _⦋0⦌) (t : (altSlice p) _⦋0⦌)
      (ht : (altSlice.forget p).app _ t = z),
      (∀ j ∈ s, cls (hd j) ((app_map (restrictTo (Limits.Sigma.ι A j) (hq j))
        (restrictTo_forget _ _) t).trans ht) = 0) → α ≫ cls hc ht = 0 := by
  obtain ⟨s, hs⟩ := exists_finset_comp_cls_eq_zero (leftFibrations_forget p)
    (leftFibrations_forget p) hc (𝟙 _) (Category.id_comp _)
    (fun j => leftFibrations_forget (q j)) hd (fun j => restrictTo (Limits.Sigma.ι A j) (hq j))
    (fun j => restrictTo_forget _ _) (exists_glue_summands A p hq)
    (fun x y hxy h => altSlice.glue_ext (coproductIsCoproduct A) p x y hxy
      fun j => comp_restrictTo_eq _ _ _ (h j.as)) hX α
  exact ⟨s, fun z t ht h => hs z t ht h⟩

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- A cocone with a restriction equal to that of a value of a section has that value's vertex. -/
theorem vertex_eq_of_restrictTo {A L : SSet.{u}} {p : L ⟶ C} {pA : A ⟶ C} (i : A ⟶ L)
    (h : i ≫ p = pA) (σ : C ⟶ altSlice p) (hσ : σ ≫ altSlice.forget p = 𝟙 C)
    {τ : (altSlice p) _⦋0⦌} {z : C _⦋0⦌}
    (hτ : (restrictTo i h).app _ τ = (σ ≫ restrictTo i h).app _ z) :
    (altSlice.forget p).app _ τ = z := by
  have e : (σ ≫ restrictTo i h) ≫ altSlice.forget pA = 𝟙 C := by
    rw [Category.assoc, restrictTo_forget, hσ]
  rw [← app_map (restrictTo i h) (restrictTo_forget i h) τ, hτ]
  exact congrArg (fun φ : C ⟶ C => φ.app _ z) e

section Telescope

variable {F : ℕ ⥤ SSet.{u}} {cF : Cocone F} (q : cF.pt ⟶ C) (σ : C ⟶ altSlice q)

/-- The shapes of a sequence, indexed in the universe of the shapes. -/
abbrev stages (F : ℕ ⥤ SSet.{u}) (j : ULift.{u} ℕ) : SSet.{u} :=
  F.obj j.down

/-- The ends of the cylinders of a telescope. -/
noncomputable abbrev endsShape (F : ℕ ⥤ SSet.{u}) (j : ULift.{u} ℕ) : SSet.{u} :=
  F.obj j.down ⨿ F.obj j.down

/-- The cylinders of a telescope. -/
noncomputable abbrev cylinderShape (F : ℕ ⥤ SSet.{u}) (j : ULift.{u} ℕ) : SSet.{u} :=
  F.obj j.down ⊗ Δ[1]

/-- The inclusion of the ends into the cylinder. -/
noncomputable abbrev endsIncl (F : ℕ ⥤ SSet.{u}) (j : ULift.{u} ℕ) :
    endsShape F j ⟶ cylinderShape F j :=
  coprod.desc SSet.ι₀ SSet.ι₁

/-- The attaching map of the telescope: a cylinder runs from one stage to the next. -/
noncomputable abbrev attachEnds (F : ℕ ⥤ SSet.{u}) : ∐ endsShape F ⟶ ∐ stages F :=
  Limits.Sigma.desc fun j => coprod.desc (Limits.Sigma.ι (stages F) j)
    (F.map (homOfLE j.down.le_succ) ≫ Limits.Sigma.ι (stages F) ⟨j.down + 1⟩)

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Simplices of cocones on the stages that agree on the two stages at the ends of a cylinder
agree on its ends. -/
theorem attachEnds_restrict_eq (j : ULift.{u} ℕ) {p : ∐ stages F ⟶ C}
    {p' : endsShape F j ⟶ C} (hp : (Limits.Sigma.ι (endsShape F) j ≫ attachEnds F) ≫ p = p')
    {p₀ : stages F j ⟶ C} {p₁ : F.obj (j.down + 1) ⟶ C}
    (hp₀ : Limits.Sigma.ι (stages F) j ≫ p = p₀)
    (hp₁ : Limits.Sigma.ι (stages F) ⟨j.down + 1⟩ ≫ p = p₁) {n : ℕ} {x y : (altSlice p) _⦋n⦌}
    (hv : (altSlice.forget p).app _ x = (altSlice.forget p).app _ y)
    (h₀ : (restrictTo _ hp₀).app _ x = (restrictTo _ hp₀).app _ y)
    (h₁ : (restrictTo _ hp₁).app _ x = (restrictTo _ hp₁).app _ y) :
    (restrictTo _ hp).app _ x = (restrictTo _ hp).app _ y := by
  refine simplex_ext_cofan (coprodIsCoprod (F.obj j.down) (F.obj j.down))
    (rfl : coprod.inl ≫ p' = coprod.inl ≫ p') (rfl : coprod.inr ≫ p' = coprod.inr ≫ p') _ _
    ?_ ?_ ?_
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, restrictTo_forget]
    exact hv
  · refine map_restrictTo_eq (Limits.Sigma.ι (endsShape F) j ≫ attachEnds F)
      (coprod.inl : F.obj j.down ⟶ F.obj j.down ⨿ F.obj j.down) ?_ hp rfl hp₀ h₀
    rw [Limits.Sigma.ι_desc]
    exact coprod.inl_desc _ _
  · refine map_restrictTo_eq₂ (Limits.Sigma.ι (endsShape F) j ≫ attachEnds F)
      (coprod.inr : F.obj j.down ⟶ F.obj j.down ⨿ F.obj j.down) (F.map (homOfLE j.down.le_succ))
      (Limits.Sigma.ι (stages F) ⟨j.down + 1⟩) ?_ hp rfl hp₁ h₁
    rw [Limits.Sigma.ι_desc]
    exact coprod.inr_desc _ _

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Cocones that agree on a stage agree on the earlier stages. -/
theorem app_restrictTo_descend {n m : ℕ} (f : n ⟶ m) (x y : (altSlice q) _⦋0⦌)
    (h : (restrictTo (cF.ι.app m) (rfl : cF.ι.app m ≫ q = _)).app _ x =
      (restrictTo (cF.ι.app m) (rfl : cF.ι.app m ≫ q = _)).app _ y) :
    (restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ x =
      (restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ y := by
  have e : restrictTo (cF.ι.app m) (rfl : cF.ι.app m ≫ q = _) ≫
      restrictTo (F.map f) (cF.w_assoc f q) = restrictTo (cF.ι.app n) rfl :=
    (restrictTo_comp _ _ _ _).trans (restrictTo_congr (cF.w f) _)
  rw [← e]
  exact app_comp_congr _ _ h

omit [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- A cocone killed on the stages can be moved to one that is given by the section up to a
stage. -/
theorem exists_rigid_stage [∀ n, Mono (cF.ι.app n)] (hσ : σ ≫ altSlice.forget q = 𝟙 C) (n₀ : ℕ)
    {z : C _⦋0⦌} {τ₁ : (altSlice q) _⦋0⦌} (hτ₁ : (altSlice.forget q).app _ τ₁ = z)
    (d : Edge ((restrictTo (cF.ι.app n₀) (rfl : cF.ι.app n₀ ≫ q = _)).app _ τ₁)
      ((σ ≫ restrictTo (cF.ι.app n₀) (rfl : cF.ι.app n₀ ≫ q = _)).app _ z))
    (hd : (altSlice.forget (cF.ι.app n₀ ≫ q)).app _ d.edge = (Edge.id z).edge)
    {c : (altSlice q) _⦋0⦌} (hc : IsStronglyInitial c) :
    ∃ (τ : (altSlice q) _⦋0⦌) (hτ : (altSlice.forget q).app _ τ = z),
      cls hc hτ = cls hc hτ₁ ∧ ∀ n, n ≤ n₀ →
        (restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ τ =
          (σ ≫ restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ z := by
  obtain ⟨τ, hτR, e, he⟩ := exists_edge_from
    (leftFibrations_restrictTo (cF.ι.app n₀) (rfl : cF.ι.app n₀ ≫ q = _)) (t := τ₁) rfl d
  have hτ : (altSlice.forget q).app _ τ = z :=
    vertex_eq_of_restrictTo (cF.ι.app n₀) rfl σ hσ hτR
  have he' : (altSlice.forget q).app _ e.edge = (Edge.id z).edge :=
    (congrArg (fun φ : altSlice q ⟶ C => φ.app _ e.edge)
      (restrictTo_forget (cF.ι.app n₀) (rfl : cF.ι.app n₀ ≫ q = _))).symm.trans
        ((congrArg ((altSlice.forget (cF.ι.app n₀ ≫ q)).app _) he).trans hd)
  exact ⟨τ, hτ, (cls_eq_of_edge (leftFibrations_forget q) hc hτ₁ hτ e he').symm, fun n hn =>
    app_restrictTo_descend q (homOfLE hn) τ (σ.app _ z) hτR⟩

variable {T : SSet.{u}} {r : ∐ stages F ⟶ T} [Mono r] {b : ∐ cylinderShape F ⟶ T}
  (sq : IsPushout (attachEnds F) (Limits.Sigma.map (endsIncl F)) r b) (P : T ⟶ cF.pt)
  (hb : ∀ j, (Limits.Sigma.ι (cylinderShape F) j ≫ b) ≫ P = fst _ _ ≫ cF.ι.app j.down)

include ho ho' hb in
/-- A cocone that is the section up to a stage and joined to it on all stages comes to a relative
cocone on the telescope whose components at the cylinders before that stage are zero. -/
theorem comp_cls_eq_zero_of_rigid [∀ j, Mono (endsIncl F j)]
    {cT : (altSlice (P ≫ q)) _⦋0⦌} (hcT : IsStronglyInitial cT)
    {σA : C ⟶ altSlice (r ≫ P ≫ q)}
    (hσA : σ ≫ restrictTo P rfl ≫ restrictTo r rfl = σA)
    (hσA' : σA ≫ altSlice.forget (r ≫ P ≫ q) = 𝟙 C)
    {X : ((truncation 2).obj C).HomotopyCategory}
    (α : X ⟶ hoObj ((altSlice.forget (P ≫ q)).app _ cT)) {s : Finset (ULift.{u} ℕ)}
    (hs : ∀ (z : C _⦋0⦌) (e : (relativeCocones r (rfl : r ≫ P ≫ q = _) σA) _⦋0⦌)
      (he : (relativeCocones.proj r rfl σA).app _ e = z),
      (∀ j ∈ s, ∀ (x : (relativeCocones.piece sq (P ≫ q) σA j) _⦋0⦌) (hx : IsStronglyInitial x),
        cls hx ((app_map (relativeCocones.toPiece sq (P ≫ q) σA j)
          (relativeCocones.toPiece_proj sq (P ≫ q) σA j) e).trans he) = 0) →
      α ≫ cls hcT ((app_map (relativeCocones.cocone r rfl σA)
        (relativeCocones.cocone_forget hσA') e).trans he) = 0)
    {n₀ : ℕ} (hn₀ : ∀ j ∈ s, j.down < n₀) {z : C _⦋0⦌} {τ : (altSlice q) _⦋0⦌}
    (hτ : (altSlice.forget q).app _ τ = z)
    (hlow : ∀ n, n ≤ n₀ → (restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ τ =
      (σ ≫ restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _)).app _ z)
    (E : Edge ((restrictTo P (rfl : P ≫ q = _) ≫ restrictTo r rfl).app _ τ) (σA.app _ z))
    (hEv : (altSlice.forget (r ≫ P ≫ q)).app _ E.edge = (Edge.id z).edge)
    (hlowE : ∀ j : ULift.{u} ℕ, j.down ≤ n₀ → ∀ {p' : stages F j ⟶ C}
      (h : Limits.Sigma.ι (stages F) j ≫ r ≫ P ≫ q = p'),
      (restrictTo _ h).app _ E.edge = (restrictTo _ h).app _ (σA.app _ (Edge.id z).edge)) :
    α ≫ cls hcT ((app_map (restrictTo P (rfl : P ≫ q = _)) (restrictTo_forget _ _) τ).trans hτ) =
      0 := by
  obtain ⟨e₂, he₂, Ê, hÊ⟩ := exists_edge_from
    (leftFibrations_restrictTo r (rfl : r ≫ P ≫ q = _))
    (t := (restrictTo P (rfl : P ≫ q = _)).app _ τ) rfl E
  have hÊv : (altSlice.forget (P ≫ q)).app _ Ê.edge = (Edge.id z).edge :=
    (congrArg (fun φ : altSlice (P ≫ q) ⟶ C => φ.app _ Ê.edge) (restrictTo_forget r rfl)).symm.trans
      ((congrArg ((altSlice.forget _).app _) hÊ).trans hEv)
  obtain ⟨e, he₁, he₃⟩ := exists_pullback_vertex (f := σA) (g := restrictTo r rfl) z e₂ he₂.symm
  have he₂z : (altSlice.forget (P ≫ q)).app _ e₂ = z :=
    (congrArg (fun φ : altSlice (P ≫ q) ⟶ C => φ.app _ e₂) (restrictTo_forget r rfl)).symm.trans
      ((congrArg ((altSlice.forget _).app _) he₂).trans
        (congrArg (fun φ : C ⟶ C => φ.app _ z) hσA'))
  rw [cls_eq_of_edge (leftFibrations_forget (P ≫ q)) hcT _ he₂z Ê hÊv]
  have hzero := hs z e he₁ fun j hj x hx => ?_
  · subst he₃
    exact hzero
  have hn : j.down < n₀ := hn₀ j hj
  have hlj : endsIncl F j ≫ (Limits.Sigma.ι (cylinderShape F) j ≫ b) ≫ P ≫ q =
      (Limits.Sigma.ι (endsShape F) j ≫ attachEnds F) ≫ r ≫ P ≫ q :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P ≫ q) (relativeCocones.piece_comm sq j)).trans (Category.assoc _ _ _))
  have hBM : restrictTo (Limits.Sigma.ι (cylinderShape F) j ≫ b) (rfl : _ ≫ P ≫ q = _) ≫
      restrictTo (endsIncl F j) hlj = restrictTo r (rfl : r ≫ P ≫ q = _) ≫
        restrictTo (Limits.Sigma.ι (endsShape F) j ≫ attachEnds F) rfl :=
    (restrictTo_comp _ _ _ _).trans ((restrictTo_congr (relativeCocones.piece_comm sq j) _).trans
      (restrictTo_comp _ _ _ _).symm)
  have hN : restrictTo P (rfl : P ≫ q = _) ≫
      restrictTo (Limits.Sigma.ι (cylinderShape F) j ≫ b) (rfl : _ ≫ P ≫ q = _) =
        restrictTo (cF.ι.app j.down) rfl ≫ restrictTo (fst _ _)
          (by rw [← reassoc_of% (hb j), Category.assoc]) :=
    (restrictTo_comp _ _ _ _).trans
      ((restrictTo_congr (hb j) _).trans (restrictTo_comp _ _ _ _).symm)
  refine cls_eq_zero_of_relative_edge ho ho' (σA ≫ restrictTo _ rfl) ?_
    (σ ≫ restrictTo P (rfl : P ≫ q = _) ≫
      restrictTo (Limits.Sigma.ι (cylinderShape F) j ≫ b) rfl) ?_ hx _
    ((restrictTo (Limits.Sigma.ι (cylinderShape F) j ≫ b) (rfl : _ ≫ P ≫ q = _)).app _ Ê.edge)
    ?_ ?_ ?_
  · rw [Category.assoc, restrictTo_forget, hσA']
  · rw [← hσA]
    simp only [Category.assoc]
    exact congrArg (fun φ => σ ≫ restrictTo P rfl ≫ φ) hBM
  · rw [← δ_naturality_apply, Ê.src_eq]
    change (restrictTo P rfl ≫ restrictTo _ rfl).app _ τ =
      (restrictTo P rfl ≫ restrictTo _ rfl).app _ (σ.app _ z)
    rw [hN]
    exact app_comp_congr _ _ (hlow _ hn.le)
  · rw [← δ_naturality_apply, Ê.tgt_eq, ← he₃]
    exact (congrArg (fun φ : relativeCocones r (rfl : r ≫ P ≫ q = _) σA ⟶ _ => φ.app _ e)
      (relativeCocones.toPiece_cocone sq (P ≫ q) σA j)).symm
  · refine (app_app_comp_eq (f' := restrictTo r (rfl : r ≫ P ≫ q = _))
      (g' := restrictTo (Limits.Sigma.ι (endsShape F) j ≫ attachEnds F) rfl) ?_ Ê.edge).trans
        ((congrArg _ hÊ).trans ?_)
    · exact hBM
    refine attachEnds_restrict_eq j rfl rfl rfl ?_ (hlowE _ hn.le rfl) (hlowE ⟨j.down + 1⟩ hn rfl)
    exact hEv.trans (congrArg (fun φ : C ⟶ C => φ.app _ (Edge.id z).edge) hσA').symm

end Telescope

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- The edge of a value of a section over an identity is constant. -/
theorem δ_app_id_edge {T : SSet.{u}} (σ : C ⟶ T) (z : C _⦋0⦌) (i : Fin 2) :
    T.δ i (σ.app _ (Edge.id z).edge) = σ.app _ z := by
  rw [← δ_naturality_apply]
  fin_cases i
  exacts [congrArg _ (Edge.id z).tgt_eq, congrArg _ (Edge.id z).src_eq]

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- An edge between cocones on a coproduct of shapes, the second of them the value of a section,
can be made constant on the summands where the two agree. -/
private theorem exists_edge_constant_on {J : Type u} (A : J → SSet.{u}) (p : ∐ A ⟶ C)
    (σ : C ⟶ altSlice p) (hσ : σ ≫ altSlice.forget p = 𝟙 C) {t : (altSlice p) _⦋0⦌} {z : C _⦋0⦌}
    (ht : (altSlice.forget p).app _ t = z) (N : J → Prop)
    (hN : ∀ j, N j → ∃ (q : A j ⟶ C) (h : Limits.Sigma.ι A j ≫ p = q),
      (restrictTo _ h).app _ t = (restrictTo _ h).app _ (σ.app _ z))
    (D : Edge t (σ.app _ z)) (hD : (altSlice.forget p).app _ D.edge = (Edge.id z).edge) :
    ∃ E : Edge t (σ.app _ z), (altSlice.forget p).app _ E.edge = (Edge.id z).edge ∧
      ∀ j, N j → ∀ {q : A j ⟶ C} (h : Limits.Sigma.ι A j ≫ p = q),
        (restrictTo _ h).app _ E.edge = (restrictTo _ h).app _ (σ.app _ (Edge.id z).edge) := by
  have hσ' : ∀ {n : ℕ} (x : C _⦋n⦌), (altSlice.forget p).app _ (σ.app _ x) = x := fun x =>
    congrArg (fun φ : C ⟶ C => φ.app _ x) hσ
  have key : ∀ j, ∃ a : (altSlice (Limits.Sigma.ι A j ≫ p)) _⦋1⦌,
      (altSlice.forget _).app _ a = (Edge.id z).edge ∧
      (altSlice _).δ 1 a = (restrictTo (Limits.Sigma.ι A j) rfl).app _ t ∧
      (altSlice _).δ 0 a = (restrictTo (Limits.Sigma.ι A j) rfl).app _ (σ.app _ z) ∧
      (N j → a = (restrictTo _ rfl).app _ (σ.app _ (Edge.id z).edge)) := fun j => by
    by_cases hj : N j
    · obtain ⟨-, rfl, ht'⟩ := hN j hj
      refine ⟨_, ?_, ?_, ?_, fun _ => rfl⟩
      · rw [← NatTrans.comp_app_apply, restrictTo_forget, hσ']
      · rw [← δ_naturality_apply, δ_app_id_edge, ht']
      · rw [← δ_naturality_apply, δ_app_id_edge]
    · refine ⟨(restrictTo _ rfl).app _ D.edge, ?_, ?_, ?_, fun h => absurd h hj⟩
      · rw [← NatTrans.comp_app_apply, restrictTo_forget, hD]
      · rw [← δ_naturality_apply, D.src_eq]
      · rw [← δ_naturality_apply, D.tgt_eq]
  choose a ha ha₁ ha₀ haN using key
  obtain ⟨E, hE, hEa⟩ := exists_edge_of_summands A p (fun _ => rfl) ht (hσ' z) a ha ha₁ ha₀
  refine ⟨E, hE, fun j hj _ h => ?_⟩
  subst h
  exact (hEa j).trans (haN j hj)

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- An edge between images gives one between the images along a composite. -/
private theorem exists_edge_of_comp_eq {L A B : SSet.{u}} {f : L ⟶ A} {g : A ⟶ B} {h : L ⟶ B}
    (e : f ≫ g = h) {π : A ⟶ C} {π' : B ⟶ C} (hg : g ≫ π' = π) {x : L _⦋0⦌} {σ : C ⟶ L}
    {z : C _⦋0⦌} (D : Edge (f.app _ x) ((σ ≫ f).app _ z))
    (hD : π.app _ D.edge = (Edge.id z).edge) :
    ∃ D' : Edge (h.app _ x) ((σ ≫ h).app _ z), π'.app _ D'.edge = (Edge.id z).edge := by
  subst e hg
  exact ⟨D.map g, hD⟩

omit [Quasicategory C] [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Equal values along a composite. -/
private theorem app_eq_of_comp_eq {L A B : SSet.{u}} {f : L ⟶ A} {g : A ⟶ B} {h : L ⟶ B}
    (e : f ≫ g = h) {σ : C ⟶ L} {x : L _⦋0⦌} {z : C _⦋0⦌}
    (hx : h.app _ x = (σ ≫ h).app _ z) : g.app _ (f.app _ x) = g.app _ ((σ ≫ f).app _ z) := by
  subst e
  exact hx

include ho ho' in
/-- A morphism to the colimit over a coproduct of shapes comes from every left fibration that maps
to the cocones on finitely many of the summands. -/
private theorem exists_finset_lift_of_summands {J : Type u} [Small.{w} J]
    [Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory]
    (A : J → SSet.{u}) (p : ∐ A ⟶ C) {q : ∀ j, A j ⟶ C}
    (hq : ∀ j, Limits.Sigma.ι A j ≫ p = q j)
    (hcolim : ∀ j, ∃ c : (altSlice (q j)) _⦋0⦌, IsStronglyInitial c)
    {cA : (altSlice p) _⦋0⦌} (hcA : IsStronglyInitial cA) {L : SSet.{u}} {π : L ⟶ C}
    (hπ : leftFibrations π) {c : L _⦋0⦌} (hc : IsStronglyInitial c) (ψ : L ⟶ altSlice p)
    (hψ : ψ ≫ altSlice.forget p = π) (σ : C ⟶ L) (hσ : σ ≫ π = 𝟙 C)
    {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X) (hX' : LiftsAlong X)
    {α : X ⟶ hoObj (π.app _ c)} {β : X ⟶ hoObj ((altSlice.forget p).app _ cA)}
    (hβ : β ≫ cls hcA (app_map ψ hψ c) = α) :
    ∃ s : Finset J, ∀ {B : SSet.{u}} {π' : B ⟶ C} (_ : leftFibrations π') (R : L ⟶ B)
      (hR : R ≫ π' = π) (_ : ∀ j ∈ s, ∃ φ : B ⟶ altSlice (q j), φ ≫ altSlice.forget (q j) = π' ∧
        R ≫ φ = ψ ≫ restrictTo (Limits.Sigma.ι A j) (hq j))
      {b : B _⦋0⦌} (hb : IsStronglyInitial b),
      ∃ β' : X ⟶ hoObj (π'.app _ b), β' ≫ cls hb (app_map R hR c) = α := by
  choose cj hcj using hcolim
  obtain ⟨s, hs⟩ := exists_finset_comp_cls_eq_zero_of_summands A p hq hcA hcj hX β
  refine ⟨s, fun {B π'} hπ' R hR hφ {b} hb => exists_lift_of_cls hπ hc hX' _ α
    fun z τ hτ hf => ?_⟩
  have hσz : π.app _ (σ.app _ z) = z := congrArg (fun φ : C ⟶ C => φ.app _ z) hσ
  have hσR : (σ ≫ R) ≫ π' = 𝟙 C := by rw [Category.assoc, hR, hσ]
  have hτn := (app_map R hR τ).trans hτ
  have hσzn := (app_map R hR (σ.app _ z)).trans hσz
  obtain ⟨d, hd⟩ := exists_edge_of_cls_eq hπ' hb hτn hσzn
    (((cls_map hπ' hc hb R hR hτ (app_map R hR c) hτn).trans hf).trans
      (cls_section hπ' hb _ hσR ho ho' z hσzn).symm)
  have hτA := (app_map ψ hψ τ).trans hτ
  rw [← hβ, Category.assoc, ← cls_map (leftFibrations_forget p) hc hcA ψ hψ hτ
    (app_map ψ hψ c) hτA]
  refine hs z (ψ.app _ τ) hτA fun j hj => ?_
  obtain ⟨φ, hφ', e⟩ := hφ j hj
  have e' : ∀ t : L _⦋0⦌, φ.app _ (R.app _ t) =
      (restrictTo (Limits.Sigma.ι A j) (hq j)).app _ (ψ.app _ t) := fun t => by
    rw [← NatTrans.comp_app_apply, e, NatTrans.comp_app_apply]
  have hσψ : ((σ ≫ ψ) ≫ restrictTo (Limits.Sigma.ι A j) (hq j)) ≫ altSlice.forget (q j) = 𝟙 C := by
    rw [Category.assoc, restrictTo_forget, Category.assoc, hψ, hσ]
  have hz : φ.app _ (R.app _ (σ.app _ z)) =
      ((σ ≫ ψ) ≫ restrictTo (Limits.Sigma.ι A j) (hq j)).app _ z := by
    rw [e', NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  exact (cls_congr (hcj j) (e' τ) _ _).symm.trans (cls_map_eq_zero_of_edge ho ho'
    (leftFibrations_forget _) (hcj j) φ hφ' _ hσψ ((app_map φ hφ' _).trans hτn) hz d hd)

include ho ho' in
/-- **A sequence.**  A morphism to the colimit over the union of a sequence of shapes comes from
the colimit over one of them. -/
theorem exists_lift_of_sequence
    [Limits.HasColimitsOfShape (Discrete (ULift.{u} ℕ)) ((truncation 2).obj C).HomotopyCategory]
    (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
    (hcolim : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)] (p : K ⟶ C),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    {F : ℕ ⥤ SSet.{u}} {cF : Cocone F} (hF : IsColimit cF)
    [∀ n m, Small.{w} ((F.obj n).obj m)] [∀ n, Mono (cF.ι.app n)] (q : cF.pt ⟶ C)
    {c : (altSlice q) _⦋0⦌} (hc : IsStronglyInitial c)
    {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X) (hX' : LiftsAlong X)
    (α : X ⟶ hoObj ((altSlice.forget q).app _ c)) :
    ∃ n, ∀ (cn : (altSlice (cF.ι.app n ≫ q)) _⦋0⦌) (hcn : IsStronglyInitial cn),
      ∃ β : X ⟶ hoObj ((altSlice.forget (cF.ι.app n ≫ q)).app _ cn),
        β ≫ cls hcn (app_map (restrictTo (cF.ι.app n) rfl) (restrictTo_forget _ rfl) c) = α := by
  have hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ)) := fun n =>
    have : Mono (F.map (homOfLE n.le_succ) ≫ cF.ι.app (n + 1)) := by rw [cF.w]; infer_instance
    mono_of_mono _ (cF.ι.app (n + 1))
  have hl : ∀ j, Mono (endsIncl F j) := fun j => mono_coprod_desc_ends _
  let P : pushout (attachEnds F) (Limits.Sigma.map (endsIncl F)) ⟶ cF.pt :=
    pushout.desc (Limits.Sigma.desc fun j => cF.ι.app j.down)
      (Limits.Sigma.desc fun j => fst _ _ ≫ cF.ι.app j.down) (by
      refine Limits.Sigma.hom_ext _ _ fun j => ?_
      simp only [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc]
      refine coprod.hom_ext ?_ ?_ <;> simp)
  let r := pushout.inl (attachEnds F) (Limits.Sigma.map (endsIncl F))
  let b := pushout.inr (attachEnds F) (Limits.Sigma.map (endsIncl F))
  have sq : IsPushout (attachEnds F) (Limits.Sigma.map (endsIncl F)) r b :=
    IsPushout.of_hasPushout _ _
  have : Mono r := Adhesive.mono_of_isPushout_of_mono_right sq
  have hr : ∀ j, Limits.Sigma.ι (stages F) j ≫ r ≫ P = cF.ι.app j.down := fun j =>
    (congrArg (Limits.Sigma.ι (stages F) j ≫ ·) (pushout.inl_desc _ _ _)).trans
      (Limits.Sigma.ι_desc _ _)
  have hrq : ∀ n, Limits.Sigma.ι (stages F) ⟨n⟩ ≫ r ≫ P ≫ q = cF.ι.app n ≫ q := fun n => by
    rw [reassoc_of% (hr ⟨n⟩)]
  have hb : ∀ j, (Limits.Sigma.ι (cylinderShape F) j ≫ b) ≫ P = fst _ _ ≫ cF.ι.app j.down :=
    fun j => (Category.assoc _ _ _).trans
      ((congrArg (Limits.Sigma.ι (cylinderShape F) j ≫ ·) (pushout.inr_desc _ _ _)).trans
        (Limits.Sigma.ι_desc _ _))
  have hw : ∀ j, (Limits.Sigma.ι (endsShape F) j ≫ attachEnds F) ≫ r =
      endsIncl F j ≫ Limits.Sigma.ι (cylinderShape F) j ≫ b := fun j =>
    (relativeCocones.piece_comm sq j).symm
  have hb₀ : ∀ n, SSet.ι₀ ≫ Limits.Sigma.ι (cylinderShape F) ⟨n⟩ ≫ b =
      Limits.Sigma.ι (stages F) ⟨n⟩ ≫ r := fun n => by
    have e := coprod.inl ≫= hw ⟨n⟩
    simp only [attachEnds, endsIncl, Limits.Sigma.ι_desc] at e
    erw [coprod.inl_desc_assoc, coprod.inl_desc_assoc] at e
    exact e.symm
  have hb₁ : ∀ n, SSet.ι₁ ≫ Limits.Sigma.ι (cylinderShape F) ⟨n⟩ ≫ b =
      F.map (homOfLE n.le_succ) ≫ Limits.Sigma.ι (stages F) ⟨n + 1⟩ ≫ r := fun n => by
    have e := coprod.inr ≫= hw ⟨n⟩
    simp only [attachEnds, endsIncl, Limits.Sigma.ι_desc] at e
    erw [coprod.inr_desc_assoc, coprod.inr_desc_assoc] at e
    exact e.symm.trans (Category.assoc _ _ _)
  have : ∀ j m, Small.{w} ((stages F j).obj m) := fun j m => inferInstance
  have hN : ∀ j m, Small.{w} ((cylinderShape F j).obj m) := fun j m =>
    inferInstanceAs (Small.{w} ((F.obj j.down).obj m × (Δ[1] : SSet.{u}).obj m))
  have hM : ∀ j m, Small.{w} ((endsShape F j).obj m) := fun j m =>
    small_of_surjective (f := fun x => Sum.elim ((coprod.inl : stages F j ⟶ endsShape F j).app m)
      ((coprod.inr : stages F j ⟶ endsShape F j).app m) x) fun y => by
      rcases Types.eq_or_eq_of_isPushout ((IsPushout.of_hasBinaryCoproduct' (stages F j)
        (stages F j)).map ((evaluation _ _).obj m)) y with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨.inl x, hx⟩
      · exact ⟨.inr x, hx⟩
  have : ∀ m, Small.{w} ((∐ stages F).obj m) := small_sigma.{w} _
  have : ∀ m, Small.{w} ((∐ cylinderShape F).obj m) := small_sigma.{w} _
  have : ∀ m, Small.{w} ((pushout (attachEnds F) (Limits.Sigma.map (endsIncl F))).obj m) :=
    fun m => small_of_surjective (f := fun x => Sum.elim (r.app m) (b.app m) x) fun y => by
      rcases Types.eq_or_eq_of_isPushout (sq.map ((evaluation _ _).obj m)) y with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨.inl x, hx⟩
      · exact ⟨.inr x, hx⟩
  obtain ⟨cT, hcT⟩ := hcolim _ (P ≫ q)
  obtain ⟨cA, hcA⟩ := hcolim _ (r ≫ P ≫ q)
  obtain ⟨t₀, ht₀, -⟩ := exists_cls_eq (leftFibrations_forget q) hc (z := o) 0
  obtain ⟨σ, hσ, -⟩ := exists_section (leftFibrations_forget q) ho ht₀
  have hσz : ∀ z : C _⦋0⦌, (altSlice.forget q).app _ (σ.app _ z) = z := fun z =>
    congrArg (fun φ : C ⟶ C => φ.app _ z) hσ
  let RT := restrictTo P (rfl : P ≫ q = _)
  let RA := RT ≫ restrictTo r (rfl : r ≫ P ≫ q = _)
  have hS : ∀ n, RA ≫ restrictTo (Limits.Sigma.ι (stages F) ⟨n⟩) (hrq n) =
      restrictTo (cF.ι.app n) (rfl : cF.ι.app n ≫ q = _) := fun n =>
    (Category.assoc _ _ _).trans ((congrArg (RT ≫ ·) (restrictTo_comp r _ rfl (hrq n))).trans
      ((restrictTo_comp _ _ _ _).trans
        (restrictTo_congr ((Category.assoc _ _ _).trans (hr ⟨n⟩)) _)))
  have hRA : RA ≫ altSlice.forget (r ≫ P ≫ q) = altSlice.forget q := by
    rw [Category.assoc, restrictTo_forget, restrictTo_forget]
  have hσA : (σ ≫ RA) ≫ altSlice.forget (r ≫ P ≫ q) = 𝟙 C := by rw [Category.assoc, hRA, hσ]
  have hσT : (σ ≫ RT) ≫ altSlice.forget (P ≫ q) = 𝟙 C := by
    rw [Category.assoc, restrictTo_forget, hσ]
  -- the colimit over the telescope
  obtain ⟨α', hα'⟩ := exists_lift_of_cls (leftFibrations_forget q) hc hX'
    (cls hcT (app_map RT (restrictTo_forget _ _) c)) α fun z τ hτ hf => by
      have hτT := (app_map RT (restrictTo_forget _ _) τ).trans hτ
      have hσzT := (app_map RT (restrictTo_forget _ _) (σ.app _ z)).trans (hσz z)
      obtain ⟨D, hD⟩ := exists_edge_of_cls_eq (leftFibrations_forget (P ≫ q)) hcT hτT hσzT
        (((cls_map (leftFibrations_forget _) hc hcT RT (restrictTo_forget _ _) hτ
          (app_map RT (restrictTo_forget _ _) c) hτT).trans hf).trans
            (cls_section (leftFibrations_forget (P ≫ q)) hcT _ hσT ho ho' z hσzT).symm)
      obtain ⟨e, he⟩ := exists_edge_of_telescope hF hmono q P
        (fun n => Limits.Sigma.ι (stages F) ⟨n⟩ ≫ r)
        (fun n => Limits.Sigma.ι (cylinderShape F) ⟨n⟩ ≫ b)
        (fun n => (Category.assoc _ _ _).trans (hr ⟨n⟩)) (fun n => hb ⟨n⟩) hb₀ hb₁ hτ (hσz z) D hD
      rw [cls_eq_of_edge (leftFibrations_forget q) hc hτ (hσz z) e he,
        cls_section (leftFibrations_forget q) hc σ hσ ho ho' z (hσz z), comp_zero]
  obtain ⟨s, hs⟩ := exists_finset_comp_cls_eq_zero_of_pieces ho hpush (endsIncl F)
    (fun j q' => hcolim _ q') (fun j q' => hcolim _ q') sq (P ≫ q) hcT (σ ≫ RA) hσA hX α'
  let n₀ := (s.sup fun j => j.down) + 1
  -- the coproduct of the stages
  obtain ⟨β, hβ⟩ := exists_lift_of_cls (leftFibrations_forget q) hc hX'
    (cls hcA (app_map RA hRA c)) α fun z τ₁ hτ₁ hf => by
      have key : ∀ (τ : (altSlice q) _⦋0⦌) (hτ : (altSlice.forget q).app _ τ = z),
          cls hc hτ = cls hc hτ₁ → ∃ D : Edge (RA.app _ τ) ((σ ≫ RA).app _ z),
            (altSlice.forget (r ≫ P ≫ q)).app _ D.edge = (Edge.id z).edge := fun τ hτ h => by
        have hτA := (app_map RA hRA τ).trans hτ
        have hσzA := (app_map RA hRA (σ.app _ z)).trans (hσz z)
        exact exists_edge_of_cls_eq (leftFibrations_forget _) hcA hτA hσzA
          (((cls_map (leftFibrations_forget _) hc hcA RA hRA hτ (app_map RA hRA c) hτA).trans
            ((congrArg (_ ≫ ·) h).trans hf)).trans
              (cls_section (leftFibrations_forget _) hcA _ hσA ho ho' z hσzA).symm)
      obtain ⟨D₁, hD₁⟩ := key τ₁ hτ₁ rfl
      obtain ⟨D₂, hD₂⟩ := exists_edge_of_comp_eq (hS n₀) (restrictTo_forget _ _) D₁ hD₁
      obtain ⟨τ, hτ, hf₂, hlow⟩ := exists_rigid_stage q σ hσ n₀ hτ₁ D₂ hD₂ hc
      obtain ⟨D, hD⟩ := key τ hτ hf₂
      obtain ⟨E, hEv, hES⟩ := exists_edge_constant_on (stages F) (r ≫ P ≫ q) (σ ≫ RA) hσA
        ((app_map RA hRA τ).trans hτ) (fun j => j.down ≤ n₀)
        (fun ⟨n⟩ hn => ⟨_, hrq n, app_eq_of_comp_eq (hS n) (hlow n hn)⟩) D hD
      have h := comp_cls_eq_zero_of_rigid ho ho' q σ sq P hb hcT rfl hσA α' hs
        (n₀ := n₀) (fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => j.down) hj))
        hτ hlow E hEv hES
      rw [← hα', Category.assoc, ← hf₂,
        ← cls_map (leftFibrations_forget _) hc hcT RT (restrictTo_forget _ _) hτ
          (app_map RT (restrictTo_forget _ _) c) ((app_map RT (restrictTo_forget _ _) τ).trans hτ)]
      exact h
  -- finitely many stages
  obtain ⟨s₂, hs₂⟩ := exists_finset_lift_of_summands ho ho' (stages F) (r ≫ P ≫ q)
    (fun j => hrq j.down) (fun j => hcolim _ _) hcA (leftFibrations_forget q) hc RA hRA σ hσ hX
    hX' hβ
  exact ⟨s₂.sup fun j => j.down, fun cn hcn => hs₂ (leftFibrations_forget _) (restrictTo _ rfl)
    (restrictTo_forget _ rfl) (fun ⟨m⟩ hm =>
      have hm := homOfLE (Finset.le_sup (f := fun j => j.down) hm)
      ⟨restrictTo (F.map hm) (cF.w_assoc hm q), restrictTo_forget _ _,
        ((restrictTo_comp _ _ _ _).trans (restrictTo_congr (cF.w _) _)).trans (hS m).symm⟩) hcn⟩

end InfinityCat.LeftClass
