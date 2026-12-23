import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.RelativeLeftAdjoint
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.ColimitTransformation

/-!
# Composites of transformations of families of cocones

A cocone that has the class of a colimit cocone is one.  For transformations of maps out of
`S ⊗ D` a family of colimit cocones composed with an invertible transformation of its diagrams is
again one.  This removes the functor out of the colimit from the round trips of a localisation
by pull-push: what remains is the composite of the two counits.

## Main results

* `LanglandsSpectral.isColimitCocone_of_cls_eq`: invariance under homotopy.
* `LanglandsSpectral.exists_colimitCocones_comp_invertible`: composition with equivalences.
* `LanglandsSpectral.exists_colimitCocones_roundTrip`: the round trips of pull-push.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

open InfinityCat InfinityCat.MapEdge

variable {K S C : SSet.{u}}

/-- A cocone with the class of a colimit cocone is a colimit cocone. -/
theorem isColimitCocone_of_cls_eq [Quasicategory C] {p : K ⟶ C} {x : C _⦋0⦌}
    {h c : K ⊗ Δ[1] ⟶ C} (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const x) (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = SSet.const x)
    (e : cls h h₀ h₁ = cls c c₀ c₁) : IsColimitCocone c x :=
  hh.of_cls_comp_constCls_eq h₀ h₁ c₀ c₁ (Edge.id x) (isInvertibleEdge_id x)
    (by rw [constCls_id, Category.comp_id, e])

/-- A colimit cocone composed with an invertible transformation of its diagram is a colimit
cocone. -/
theorem isColimitCocone_of_invertible_comp [Quasicategory C] {p q : K ⟶ C} {x : C _⦋0⦌}
    {W h c : K ⊗ Δ[1] ⟶ C} (hW : InfinityCat.IsInvertibleTransformation W) (W₀ : ι₀ ≫ W = p)
    (W₁ : ι₁ ≫ W = q) (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = q)
    (h₁ : ι₁ ≫ h = SSet.const x) (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = SSet.const x)
    (e : cls W W₀ W₁ ≫ cls h h₀ h₁ = cls c c₀ c₁) : IsColimitCocone c x := by
  obtain ⟨H, H₀, H₁, Hh, Hc⟩ := hh.exists_of_isInvertibleTransformation hW (h₀.trans W₁.symm)
  have a₀ : ι₀ ≫ (ι₀ ▷ Δ[1]) ≫ H = p := by rw [ι₀_comp_assoc, H₀, W₀]
  have a₁ : ι₁ ≫ (ι₀ ▷ Δ[1]) ≫ H = SSet.const x := by rw [ι₁_comp_assoc, H₁, comp_const]
  have b₀ : ι₀ ≫ fst K Δ[1] ≫ SSet.const x = (SSet.const x : K ⟶ C) := ι₀_fst_assoc _ _
  have b₁ : ι₁ ≫ fst K Δ[1] ≫ SSet.const x = (SSet.const x : K ⟶ C) := ι₁_fst_assoc _ _
  have key := cls_square H W h ((ι₀ ▷ Δ[1]) ≫ H) (fst K Δ[1] ≫ SSet.const x) W₀ W₁ h₀ h₁
    a₀ a₁ b₀ b₁ H₀ Hh rfl (H₁.trans (comp_const _ _).symm)
  rw [cls_fst, Category.comp_id, e] at key
  exact isColimitCocone_of_cls_eq Hc a₀ a₁ c₀ c₁ key.symm

variable [Quasicategory C]

omit S [Quasicategory C] in
/-- An identity between composites of classes survives rewriting the homotopies and their
ends. -/
theorem cls_comp_congr_eq {f f' g g' k k' : K ⟶ C} (hf : f = f') (hg : g = g') (hk : k = k')
    {a b c a' b' c' : K ⊗ Δ[1] ⟶ C} (ha : a = a') (hb : b = b') (hc : c = c')
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = k}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = k}
    {a₀' : ι₀ ≫ a' = f'} {a₁' : ι₁ ≫ a' = g'} {b₀' : ι₀ ≫ b' = g'} {b₁' : ι₁ ≫ b' = k'}
    {c₀' : ι₀ ≫ c' = f'} {c₁' : ι₁ ≫ c' = k'}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) :
    cls a' a₀' a₁' ≫ cls b' b₀' b₁' = cls c' c₀' c₁' := by
  subst hf hg hk ha hb hc
  exact h

/-- **Families of colimit cocones along invertible transformations.** -/
theorem exists_colimitCocones_comp_invertible (W b₀ : (S ⊗ C) ⊗ Δ[1] ⟶ C)
    (hW : InfinityCat.IsInvertibleTransformation W) (hm : ι₁ ≫ W = ι₀ ≫ b₀)
    (h₁ : ι₁ ≫ b₀ = snd S C)
    (hc : ∀ d : C _⦋0⦌, IsColimitCocone (lift (𝟙 S) (SSet.const d) ▷ Δ[1] ≫ b₀) d) :
    ∃ b : (S ⊗ C) ⊗ Δ[1] ⟶ C, ι₀ ≫ b = ι₀ ≫ W ∧ ι₁ ≫ b = snd S C ∧
      ∀ d : C _⦋0⦌, IsColimitCocone (lift (𝟙 S) (SSet.const d) ▷ Δ[1] ≫ b) d := by
  obtain ⟨b, b₀', b₁', hb⟩ := exists_cls_eq (cls W rfl hm ≫ cls b₀ rfl h₁)
  refine ⟨b, b₀', b₁', fun d => ?_⟩
  let φ : S ⟶ S ⊗ C := lift (𝟙 S) (SSet.const d)
  have hd : φ ≫ snd S C = SSet.const d := lift_snd _ _
  have hW' : InfinityCat.IsInvertibleTransformation ((φ ▷ Δ[1]) ≫ W) := fun k => by
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv ?_)
      (hW (φ.app _ k))
    rw [← Category.assoc, lift_whiskerRight, const_comp]
  exact isColimitCocone_of_invertible_comp hW' (W₀ := ι₀_comp_assoc _ _)
    (W₁ := by rw [ι₁_comp_assoc, hm]) (hc d) (ι₀_comp_assoc _ _)
    (by rw [ι₁_comp_assoc, h₁, hd]) (by rw [ι₀_comp_assoc, b₀'])
    (by rw [ι₁_comp_assoc, b₁', hd])
    (cls_comp_congr_eq rfl rfl hd rfl rfl rfl (cls_comp_precomp φ hb.symm))

omit [Quasicategory C]

variable {R M D E : SSet.{u}} [Quasicategory D]

/-- **Round trips of pull-push.**  If `F` is `e` followed by `push` up to an equivalence over
`E`, colimit cocones on the round trips `pull`, `e'`, `e`, `push` give colimit cocones on the
round trips `pull`, `e'`, `F`. -/
theorem exists_colimitCocones_roundTrip {e : R ⟶ M} {e' : M ⟶ R} {pull : D ⊗ E ⟶ M}
    {push : M ⟶ D ⊗ E} {F : R ⟶ D ⊗ E}
    (hF : AreNaturallyEquivalentOver (snd D E) F (e ≫ push)) {b₀ : (E ⊗ D) ⊗ Δ[1] ⟶ D}
    (h₀ : ι₀ ≫ b₀ = lift (snd E D) (fst E D) ≫ pull ≫ e' ≫ e ≫ push ≫ fst D E)
    (h₁ : ι₁ ≫ b₀ = snd E D)
    (hc : ∀ d : D _⦋0⦌, IsColimitCocone (lift (𝟙 E) (SSet.const d) ▷ Δ[1] ≫ b₀) d) :
    ∃ b : (E ⊗ D) ⊗ Δ[1] ⟶ D,
      ι₀ ≫ b = lift (snd E D) (fst E D) ≫ pull ≫ e' ≫ F ≫ fst D E ∧ ι₁ ≫ b = snd E D ∧
        ∀ d : D _⦋0⦌, IsColimitCocone (lift (𝟙 E) (SSet.const d) ▷ Δ[1] ≫ b) d := by
  obtain ⟨-, h, H₀, H₁, -, hh⟩ := hF
  let φ : E ⊗ D ⟶ R := lift (snd E D) (fst E D) ≫ pull ≫ e'
  have hW : InfinityCat.IsInvertibleTransformation ((φ ▷ Δ[1]) ≫ h ≫ fst D E) := fun x => by
    obtain ⟨a, ha, hi⟩ := hh (φ.app _ x)
    refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' a).map
      ((fibre (snd D E) ((F ≫ snd D E).app _ (φ.app _ x))).ι ≫ fst D E)) ?_ (hi.map _)
    change (fst D E).app _ a.1 = _
    rw [ha, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc (lift (SSet.const x) (𝟙 Δ[1])), lift_whiskerRight, const_comp,
      Category.assoc]
  obtain ⟨b, hb₀, hb₁, hb⟩ := exists_colimitCocones_comp_invertible
    ((φ ▷ Δ[1]) ≫ h ≫ fst D E) b₀ hW
    (by rw [h₀, ι₁_comp_assoc, reassoc_of% H₁]; simp [φ]) h₁ hc
  refine ⟨b, ?_, hb₁, hb⟩
  rw [hb₀, ι₀_comp_assoc, reassoc_of% H₀]
  simp [φ]

/-- **Round trips from their counits.**  The counit of `e ⊣ e'` followed by that of
`push ⊣ pull` is a family of colimit cocones as soon as, at each object, every cocone in the
composite class is a colimit cocone. -/
theorem exists_colimitCocones_counits {e : R ⟶ M} {e' : M ⟶ R} {pull : D ⊗ E ⟶ M}
    {push : M ⟶ D ⊗ E} (ε : M ⊗ Δ[1] ⟶ M) (ε₀ : ι₀ ≫ ε = e' ≫ e) (ε₁ : ι₁ ≫ ε = 𝟙 M)
    (δ : (D ⊗ E) ⊗ Δ[1] ⟶ D ⊗ E) (δ₀ : ι₀ ≫ δ = pull ≫ push) (δ₁ : ι₁ ≫ δ = 𝟙 _)
    (hc : ∀ (d : D _⦋0⦌) (c : E ⊗ Δ[1] ⟶ D)
      (c₀ : ι₀ ≫ c = lift (SSet.const d) (𝟙 E) ≫ pull ≫ e' ≫ e ≫ push ≫ fst D E)
      (c₁ : ι₁ ≫ c = SSet.const d),
      cls (f := lift (SSet.const d) (𝟙 E) ≫ pull ≫ e' ≫ e ≫ push ≫ fst D E)
          (g := lift (SSet.const d) (𝟙 E) ≫ pull ≫ push ≫ fst D E)
          ((lift (SSet.const d) (𝟙 E) ≫ pull) ▷ Δ[1] ≫ ε ≫ push ≫ fst D E)
          (by simp [ι₀_comp_assoc, reassoc_of% ε₀]) (by simp [ι₁_comp_assoc, reassoc_of% ε₁]) ≫
        cls (g := SSet.const d) (lift (SSet.const d) (𝟙 E) ▷ Δ[1] ≫ δ ≫ fst D E)
          (by simp [ι₀_comp_assoc, reassoc_of% δ₀]) (by simp [ι₁_comp_assoc, reassoc_of% δ₁]) =
        cls c c₀ c₁ → IsColimitCocone c d) :
    ∃ b₀ : (E ⊗ D) ⊗ Δ[1] ⟶ D,
      ι₀ ≫ b₀ = lift (snd E D) (fst E D) ≫ pull ≫ e' ≫ e ≫ push ≫ fst D E ∧
        ι₁ ≫ b₀ = snd E D ∧
        ∀ d : D _⦋0⦌, IsColimitCocone (lift (𝟙 E) (SSet.const d) ▷ Δ[1] ≫ b₀) d := by
  let σ : E ⊗ D ⟶ D ⊗ E := lift (snd E D) (fst E D)
  obtain ⟨b, b₀, b₁, hb⟩ := exists_cls_eq
    (cls (f := σ ≫ pull ≫ e' ≫ e ≫ push ≫ fst D E) (g := σ ≫ pull ≫ push ≫ fst D E)
        ((σ ≫ pull) ▷ Δ[1] ≫ ε ≫ push ≫ fst D E)
        (by simp [ι₀_comp_assoc, reassoc_of% ε₀]) (by simp [ι₁_comp_assoc, reassoc_of% ε₁]) ≫
      cls (g := snd E D) (σ ▷ Δ[1] ≫ δ ≫ fst D E)
        (by simp [ι₀_comp_assoc, reassoc_of% δ₀]) (by simp [σ, ι₁_comp_assoc, reassoc_of% δ₁]))
  refine ⟨b, b₀, b₁, fun d => ?_⟩
  let φ : E ⟶ E ⊗ D := lift (𝟙 E) (SSet.const d)
  have hσ : φ ≫ σ = lift (SSet.const d) (𝟙 E) := by simp [φ, σ]
  have hσ' : φ ▷ Δ[1] ≫ σ ▷ Δ[1] = lift (SSet.const d) (𝟙 E) ▷ Δ[1] := by
    rw [← comp_whiskerRight, hσ]
  exact hc d _ (by rw [ι₀_comp_assoc, b₀, reassoc_of% hσ])
    (by rw [ι₁_comp_assoc, b₁]; exact lift_snd _ _)
    (cls_comp_congr_eq ((reassoc_of% hσ) _) ((reassoc_of% hσ) _) (lift_snd _ _)
      (by rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        reassoc_of% hσ'])
      ((reassoc_of% hσ') _) rfl (cls_comp_precomp φ hb.symm))

end LanglandsSpectral
