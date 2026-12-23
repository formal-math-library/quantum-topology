import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOverColimit
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Fat slices over equivalent vertices

An invertible edge `x ⟶ y` of a quasicategory `W` gives a homotopy equivalence over `W` between
the fat slices over `x` and over `y`.  It restricts to the objects over `x` and over `y` that
project to a simplicial subset of `W`.  Along such an equivalence colimit cocones correspond, so a
map out of `W` makes a colimit cocone on the objects of the subset over `x` exactly when it makes
one on those over `y` (Lurie, *Higher topos theory*, proof of Lemma 4.3.2.5).

## Main results

* `FurtherTheory.LeftKanExtension.isColimitCocone_whiskerRight_iff_of_inverse`: colimit cocones
  along homotopy equivalences over the values of a diagram.
* `FurtherTheory.LeftKanExtension.isColimitCocone_cocone_of_isInvertibleEdge`: slices over
  equivalent vertices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat InfinityCat.MapEdge

noncomputable section

namespace FurtherTheory.LeftKanExtension

/-! ### Restriction of cocones along homotopy equivalences over the diagram -/

section Restriction

variable {K N C : SSet.{u}} {π : K ⟶ C} {q : N ⟶ C}

/-- A family of cocones depends only on its cylinder and its indices. -/
theorem hom_congr {Z : SSet.{u}} {G G' : (N ⊗ Z) ⊗ Δ[1] ⟶ C} {c c' : Z ⟶ K} (hG : G = G')
    (hc : c = c') (h₀ : ι₀ ≫ G = fst N Z ≫ q) (h₁ : ι₁ ≫ G = snd N Z ≫ c ≫ π)
    (h₀' : ι₀ ≫ G' = fst N Z ≫ q) (h₁' : ι₁ ≫ G' = snd N Z ≫ c' ≫ π) :
    sliceOver.hom G c h₀ h₁ = sliceOver.hom G' c' h₀' h₁' := by
  subst hG hc
  rfl

/-- The two ends of a homotopy over the values of a diagram restrict cocones to homotopic maps. -/
theorem homotopyClass_restrict_eq (H : N ⊗ Δ[1] ⟶ N) (hH : H ≫ q = fst _ _ ≫ q)
    (h₀ : (ι₀ ≫ H) ≫ q = q) (h₁ : (ι₁ ≫ H) ≫ q = q) :
    HigherCat.HomotopyClass.mk (sliceOver.restrict π (ι₀ ≫ H) h₀) =
      HigherCat.HomotopyClass.mk (sliceOver.restrict π (ι₁ ≫ H) h₁) := by
  let Z := sliceOver π q
  obtain ⟨G, g₀, g₁, hG⟩ := sliceOver.exists_hom_eq (𝟙 Z)
  let φ : N ⊗ (Z ⊗ Δ[1]) ⟶ N ⊗ Z :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _)
  have hφ : φ ≫ fst _ _ ≫ q = fst _ _ ≫ q := by
    rw [lift_fst_assoc, Category.assoc, hH, lift_fst_assoc]
  let F : Z ⊗ Δ[1] ⟶ Z := sliceOver.hom (φ ▷ Δ[1] ≫ G) (fst _ _ ≫ sliceOver.proj π q)
    (by rw [ι₀_comp_assoc, g₀, hφ])
    (by rw [ι₁_comp_assoc, g₁, lift_snd_assoc, Category.id_comp]; simp only [Category.assoc])
  have hend : ∀ (i : N ⟶ N) (hi : i ≫ q = q), sliceOver.restrict π i hi =
      sliceOver.hom ((i ▷ Z) ▷ Δ[1] ≫ G) (𝟙 Z ≫ sliceOver.proj π q)
        (by rw [ι₀_comp_assoc, g₀, whiskerRight_fst_assoc, hi])
        (by rw [ι₁_comp_assoc, g₁, whiskerRight_snd_assoc]) := fun i hi => by
    rw [← sliceOver.hom_restrict i hi G _ g₀ g₁, hG, Category.id_comp]
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyMk F ?_ ?_)
  · rw [sliceOver.comp_hom, hend]
    refine hom_congr ?_ (by rw [ι₀_fst_assoc, Category.id_comp]) _ _ _ _
    rw [← comp_whiskerRight_assoc]
    exact congrArg (· ▷ Δ[1] ≫ G) (by ext d ⟨n, z⟩ <;> rfl)
  · rw [sliceOver.comp_hom, hend]
    refine hom_congr ?_ (by rw [ι₁_fst_assoc, Category.id_comp]) _ _ _ _
    rw [← comp_whiskerRight_assoc]
    exact congrArg (· ▷ Δ[1] ≫ G) (by ext d ⟨n, z⟩ <;> rfl)

/-- Restriction of cocones along a homotopy equivalence over the values of a diagram is a weak
equivalence. -/
theorem isWeakEquivalence_restrict_of_inverse {A B : SSet.{u}} {p : B ⟶ C} (i : A ⟶ B) (j : B ⟶ A)
    (H : A ⊗ Δ[1] ⟶ A) (h₀ : ι₀ ≫ H = i ≫ j) (h₁ : ι₁ ≫ H = 𝟙 A)
    (hH : H ≫ i ≫ p = fst _ _ ≫ i ≫ p) (H' : B ⊗ Δ[1] ⟶ B) (h₀' : ι₀ ≫ H' = j ≫ i)
    (h₁' : ι₁ ≫ H' = 𝟙 B) (hH' : H' ≫ p = fst _ _ ≫ p) :
    HigherCat.IsWeakEquivalence (sliceOver.restrict π i (q := p) (q' := i ≫ p) rfl) := by
  have hj : j ≫ i ≫ p = p := by
    rw [← Category.assoc, ← h₀', Category.assoc, hH', ι₀_fst_assoc]
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (sliceOver.restrict π j hj) ?_ ?_
  · rw [sliceOver.restrict_comp, ← sliceOver.restrict_id (Category.id_comp p),
      sliceOver.restrict_congr h₀'.symm, sliceOver.restrict_congr h₁'.symm]
    exact homotopyClass_restrict_eq H' hH' _ _
  · rw [sliceOver.restrict_comp, ← sliceOver.restrict_id (Category.id_comp (i ≫ p)),
      sliceOver.restrict_congr h₀.symm, sliceOver.restrict_congr h₁.symm]
    exact homotopyClass_restrict_eq H hH _ _

/-- A cocone is a colimit cocone exactly when its restriction along a homotopy equivalence over
the values of the diagram is one. -/
theorem isColimitCocone_whiskerRight_iff_of_inverse [Quasicategory C] {A B : SSet.{u}}
    (i : A ⟶ B) (j : B ⟶ A) {h : B ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (H : A ⊗ Δ[1] ⟶ A) (h₀ : ι₀ ≫ H = i ≫ j) (h₁ : ι₁ ≫ H = 𝟙 A)
    (hH : H ≫ i ≫ ι₀ ≫ h = fst _ _ ≫ i ≫ ι₀ ≫ h) (H' : B ⊗ Δ[1] ⟶ B) (h₀' : ι₀ ≫ H' = j ≫ i)
    (h₁' : ι₁ ≫ H' = 𝟙 B) (hH' : H' ≫ ι₀ ≫ h = fst _ _ ≫ ι₀ ≫ h) :
    IsColimitCocone (i ▷ Δ[1] ≫ h) x ↔ IsColimitCocone h x := by
  have hp : ι₀ ≫ i ▷ Δ[1] ≫ h = i ≫ ι₀ ≫ h := ι₀_comp_assoc i h
  have hx' : ι₁ ≫ i ▷ Δ[1] ≫ h = SSet.const x := by rw [ι₁_comp_assoc, hx, comp_const]
  have key : altSlice.coconeVertexOf (i ▷ Δ[1] ≫ h) x hp hx' =
      (altSlice.restrict i (ι₀ ≫ h)).app _ (altSlice.coconeVertex h x hx) :=
    Subtype.ext (Prod.ext (by
      change fst A Δ[0] ▷ Δ[1] ≫ i ▷ Δ[1] ≫ h = (i ▷ _) ▷ Δ[1] ≫ fst B Δ[0] ▷ Δ[1] ≫ h
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]) rfl)
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ hp hx', key,
    leftFibrations.isStronglyInitial_app_iff (altSlice.leftFibrations_forget (ι₀ ≫ h))
      (altSlice.leftFibrations_forget (i ≫ ι₀ ≫ h)) _ (altSlice.restrict_forget i _) fun b => ?_]
  · exact ⟨fun h' => ⟨hx, h'⟩, fun ⟨_, h'⟩ => h'⟩
  · have e : leftFibrations.onFibre (altSlice.restrict i (ι₀ ≫ h))
        (altSlice.restrict_forget i _) b = sliceOver.restrict b i rfl := by
      apply pullback.hom_ext
      · exact (leftFibrations.onFibre_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · exact (leftFibrations.onFibre_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    exact e ▸ isWeakEquivalence_restrict_of_inverse i j H h₀ h₁ hH H' h₀' h₁' hH'

end Restriction

/-! ### Slices over equivalent vertices -/

section Slices

variable {W : SSet.{u}} [Quasicategory W] {x y : W _⦋0⦌}

/-- Maps to the fat slice over a vertex with one projection, whose cocones have one class, are
homotopic over the base. -/
theorem exists_homotopy_over {Z : SSet.{u}} {r : Z ⟶ W}
    {f f' : Z ⟶ altSliceOver (SSet.yonedaEquiv.symm x)}
    {c₀ : ι₀ ≫ f ▷ Δ[1] ≫ altSliceOver.cocone x = r}
    {c₁ : ι₁ ≫ f ▷ Δ[1] ≫ altSliceOver.cocone x = SSet.const x}
    {c₀' : ι₀ ≫ f' ▷ Δ[1] ≫ altSliceOver.cocone x = r}
    {c₁' : ι₁ ≫ f' ▷ Δ[1] ≫ altSliceOver.cocone x = SSet.const x}
    (e : cls (f ▷ Δ[1] ≫ altSliceOver.cocone x) c₀ c₁ =
      cls (f' ▷ Δ[1] ≫ altSliceOver.cocone x) c₀' c₁') :
    ∃ H : Z ⊗ Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm x), ι₀ ≫ H = f ∧ ι₁ ≫ H = f' ∧
      H ≫ altSliceOver.forget _ = fst _ _ ≫ r := by
  obtain ⟨S, hS₀, hS₁, hS, hS'⟩ := exists_square_of_cls_eq e
  obtain ⟨H, hH, hHf⟩ := exists_lift_of_cocone (z := x) (fst Z Δ[1] ≫ r) S hS₀
    (by rw [hS₁, comp_const])
  exact ⟨H, altSliceOver.hom_ext_cocone (by rw [comp_whiskerRight_assoc, hH, hS]),
    altSliceOver.hom_ext_cocone (by rw [comp_whiskerRight_assoc, hH, hS']), hHf⟩

/-- The map `ψ` of fat slices over the base composes the arrows to `x` with the edge `e`. -/
def IsAlongEdge (e : Edge x y)
    (ψ : altSliceOver (SSet.yonedaEquiv.symm x) ⟶ altSliceOver (SSet.yonedaEquiv.symm y)) : Prop :=
  ∃ (h₀ : ι₀ ≫ ψ ▷ Δ[1] ≫ altSliceOver.cocone y = altSliceOver.forget (SSet.yonedaEquiv.symm x))
    (h₁ : ι₁ ≫ ψ ▷ Δ[1] ≫ altSliceOver.cocone y = SSet.const y),
    cls (altSliceOver.cocone x) (altSliceOver.ι₀_cocone x) (altSliceOver.ι₁_cocone x) ≫
      constCls _ e = cls (ψ ▷ Δ[1] ≫ altSliceOver.cocone y) h₀ h₁

/-- Composition with an edge exists. -/
theorem exists_isAlongEdge (e : Edge x y) : ∃ ψ, IsAlongEdge e ψ := by
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cls_eq
    (cls (altSliceOver.cocone x) (altSliceOver.ι₀_cocone x) (altSliceOver.ι₁_cocone x) ≫
      constCls _ e)
  obtain ⟨ψ, rfl, -⟩ := exists_lift_of_cocone _ c c₀ c₁
  exact ⟨ψ, c₀, c₁, hc.symm⟩

omit [Quasicategory W] in
/-- Composition with an edge lies over the base. -/
theorem IsAlongEdge.comp_forget {e : Edge x y} {ψ} (h : IsAlongEdge e ψ) :
    ψ ≫ altSliceOver.forget _ = altSliceOver.forget (SSet.yonedaEquiv.symm x) := by
  obtain ⟨h₀, -, -⟩ := h
  rw [← h₀, ι₀_comp_assoc, altSliceOver.ι₀_cocone]

/-- Composition with an edge followed by composition with a right inverse of it is homotopic to
the identity over the base. -/
theorem IsAlongEdge.exists_homotopy {e : Edge x y} {e' : Edge y x}
    (s : Edge.CompStruct e e' (Edge.id x)) {ψ ψ'} (h : IsAlongEdge e ψ) (h' : IsAlongEdge e' ψ') :
    ∃ H : altSliceOver (SSet.yonedaEquiv.symm x) ⊗ Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm x),
      ι₀ ≫ H = ψ ≫ ψ' ∧ ι₁ ≫ H = 𝟙 _ ∧
        H ≫ altSliceOver.forget _ = fst _ _ ≫ altSliceOver.forget _ := by
  have hψ := h.comp_forget
  obtain ⟨h₀, h₁, hc⟩ := h
  obtain ⟨h₀', h₁', hc'⟩ := h'
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hc'
  have c₀ : ι₀ ≫ (ψ ≫ ψ') ▷ Δ[1] ≫ altSliceOver.cocone x = altSliceOver.forget _ := by
    rw [comp_whiskerRight_assoc, ι₀_comp_assoc, h₀', hψ]
  have c₁ : ι₁ ≫ (ψ ≫ ψ') ▷ Δ[1] ≫ altSliceOver.cocone x = SSet.const x := by
    rw [comp_whiskerRight_assoc, ι₁_comp_assoc, h₁', comp_const]
  have key : cls (ψ ▷ Δ[1] ≫ altSliceOver.cocone y) h₀ h₁ ≫ constCls _ e' =
      cls ((ψ ≫ ψ') ▷ Δ[1] ≫ altSliceOver.cocone x) c₀ c₁ := by
    refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨ψ ▷ Δ[2] ≫ σ, ?_, ?_, ?_⟩
    all_goals rw [← Category.assoc, whisker_exchange, Category.assoc]
    · rw [s₂]
    · rw [s₀]
      rfl
    · rw [s₁, comp_whiskerRight_assoc]
  refine exists_homotopy_over (c₀ := c₀) (c₁ := c₁)
    (c₀' := by rw [id_whiskerRight, Category.id_comp, altSliceOver.ι₀_cocone])
    (c₁' := by rw [id_whiskerRight, Category.id_comp, altSliceOver.ι₁_cocone]) ?_
  rw [← key, ← hc, Category.assoc, constCls_comp s, constCls_id, Category.comp_id]
  exact cls_congr (by rw [id_whiskerRight, Category.id_comp])

omit [Quasicategory W] in
/-- A map over the base from the part that projects to a simplicial subset goes to such a part. -/
theorem exists_restrict_over (D : W.Subcomplex) {A B Z : SSet.{u}} {α : A ⟶ W} {β : B ⟶ W}
    (a : Z ⟶ (D.preimage α : SSet.{u})) (g : Z ⟶ B) (hg : g ≫ β = a ≫ (D.preimage α).ι ≫ α) :
    ∃ g' : Z ⟶ (D.preimage β : SSet.{u}), g' ≫ (D.preimage β).ι = g := by
  refine ⟨Subcomplex.lift g ?_, Subcomplex.lift_ι _ _⟩
  rintro m _ ⟨z, rfl⟩
  have e : β.app m (g.app m z) = α.app m (a.app m z).1 :=
    congrArg (fun k : Z ⟶ W => k.app m z) hg
  change β.app m (g.app m z) ∈ D.obj m
  exact e ▸ (a.app m z).2

/-- **Slices over equivalent vertices.**  If a map makes a colimit cocone on the objects over `x`
that project to a simplicial subset, it does so for every `y` equivalent to `x`. -/
theorem isColimitCocone_cocone_of_isInvertibleEdge {C : SSet.{u}} [Quasicategory C]
    (D : W.Subcomplex) (U : W ⟶ C) {e : Edge x y} (he : IsInvertibleEdge e)
    (h : IsColimitCocone ((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm x))).ι ▷ Δ[1] ≫
      altSliceOver.cocone x ≫ U) (U.app _ x)) :
    IsColimitCocone ((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm y))).ι ▷ Δ[1] ≫
      altSliceOver.cocone y ≫ U) (U.app _ y) := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨ψ, hψ⟩ := exists_isAlongEdge e
  obtain ⟨ψ', hψ'⟩ := exists_isAlongEdge I.inv
  obtain ⟨H, h₀, h₁, hH⟩ := hψ.exists_homotopy I.homInvId hψ'
  obtain ⟨H', h₀', h₁', hH'⟩ := hψ'.exists_homotopy I.invHomId hψ
  let S := D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm x))
  let T := D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm y))
  have hψf := hψ.comp_forget
  have hψf' := hψ'.comp_forget
  obtain ⟨i, hi⟩ := exists_restrict_over D (β := altSliceOver.forget (SSet.yonedaEquiv.symm y))
    (𝟙 (S : SSet.{u})) (S.ι ≫ ψ) (by rw [Category.assoc, hψf, Category.id_comp])
  obtain ⟨j, hj⟩ := exists_restrict_over D (β := altSliceOver.forget (SSet.yonedaEquiv.symm x))
    (𝟙 (T : SSet.{u})) (T.ι ≫ ψ') (by rw [Category.assoc, hψf', Category.id_comp])
  obtain ⟨K, hK⟩ := exists_restrict_over D (β := altSliceOver.forget (SSet.yonedaEquiv.symm x))
    (fst (S : SSet.{u}) Δ[1]) (S.ι ▷ Δ[1] ≫ H) (by rw [Category.assoc, hH, whiskerRight_fst_assoc])
  obtain ⟨K', hK'⟩ := exists_restrict_over D (β := altSliceOver.forget (SSet.yonedaEquiv.symm y))
    (fst (T : SSet.{u}) Δ[1]) (T.ι ▷ Δ[1] ≫ H') (by
      rw [Category.assoc, hH', whiskerRight_fst_assoc])
  have hd : ∀ z : W _⦋0⦌,
      ι₀ ≫ (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm z))).ι ▷ Δ[1] ≫
        altSliceOver.cocone z ≫ U = (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm z))).ι ≫
          altSliceOver.forget _ ≫ U := fun z => by
    rw [ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone]
  refine (isColimitCocone_whiskerRight_iff_of_inverse i j ?_ K ?_ ?_ ?_ K' ?_ ?_ ?_).1 ?_
  · rw [ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, SSet.const_comp, SSet.comp_const]
  · rw [← cancel_mono S.ι, Category.assoc, hK, ι₀_comp_assoc, h₀, Category.assoc, hj,
      reassoc_of% hi]
  · rw [← cancel_mono S.ι, Category.assoc, hK, ι₁_comp_assoc, h₁, Category.comp_id,
      Category.id_comp]
  · rw [hd, reassoc_of% hi, reassoc_of% hψf, reassoc_of% hK, reassoc_of% hH,
      whiskerRight_fst_assoc]
  · rw [← cancel_mono T.ι, Category.assoc, hK', ι₀_comp_assoc, h₀', Category.assoc, hi,
      reassoc_of% hj]
  · rw [← cancel_mono T.ι, Category.assoc, hK', ι₁_comp_assoc, h₁', Category.comp_id,
      Category.id_comp]
  · rw [hd, reassoc_of% hK', reassoc_of% hH', whiskerRight_fst_assoc]
  obtain ⟨c₀, c₁, hc⟩ := hψ
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hc
  have hk : i ▷ Δ[1] ≫ T.ι ▷ Δ[1] ≫ altSliceOver.cocone y ≫ U =
      S.ι ▷ Δ[1] ≫ (ψ ▷ Δ[1] ≫ altSliceOver.cocone y) ≫ U := by
    rw [← comp_whiskerRight_assoc, hi, comp_whiskerRight_assoc, Category.assoc]
  rw [hk]
  refine h.of_cls_comp_constCls_eq (hd x) ?_ ?_ ?_ (e.map U) (he.map U)
    ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨S.ι ▷ Δ[2] ≫ σ ≫ U, ?_, ?_, ?_⟩)
  · rw [ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, SSet.const_comp, SSet.comp_const]
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, c₀]
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, c₁, SSet.const_comp, SSet.comp_const]
  all_goals rw [← Category.assoc, whisker_exchange, Category.assoc]
  · rw [reassoc_of% s₂]
  · rw [reassoc_of% s₀]
    exact congrArg (fun k => snd (S : SSet.{u}) Δ[1] ≫ k)
      (SSet.yonedaEquiv_symm_comp _ _)
  · rw [reassoc_of% s₁]
    simp only [Category.assoc]

end Slices

end FurtherTheory.LeftKanExtension
