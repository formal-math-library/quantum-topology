/-
The monoidal structure of the Bar-Natan category of the annulus.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.EmptyCurve
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Nested
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The Bar-Natan category of the annulus is monoidal

The tensor product of two curves, or two dotted surfaces, of the annulus is the first one inside the
second; the unit is the empty curve.  The associator and the unitors change only the radii, and the
coherence laws are identities between functions of the radius.

## Main results

* `FurtherNotions.AnnularCobordism.nestMor_stretchMor`: changes of the radii of nested curves.
* `FurtherNotions.AnnularCobordism.nestMor_comp_assoc`, `FurtherNotions.AnnularCobordism.pentagon`,
  `FurtherNotions.AnnularCobordism.triangle`: naturality and coherence of the associator.

The monoidal category is an instance on `FurtherNotions.AnnularCobordism.BarNatan k annulus`.
-/

open Set TopologicalSpace Function CategoryTheory
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {A A' B B' C C' : Curve annulus} {k : Type*} [CommRing k] {φ ψ : ℝ → ℝ}
  {f g : ℝ → ℝ → ℝ} {U U' : Set (ℝ × ℝ)}

/-- Changes of the radii of two surfaces, for the one inside the other. -/
theorem DottedSurface.IsStretch.nest {W : DottedSurface A A'} {V : DottedSurface B B'}
    {D D' E E' : Curve annulus} {W' : DottedSurface D D'} {V' : DottedSurface E E'}
    (h : W.IsStretch f W') (h' : V.IsStretch g V') :
    (W.nest V).IsStretch (fun t => copair (fun r => inward (f t r)) fun r => outward (g t r))
      (W'.nest V') := by
  obtain ⟨U, hU, hW⟩ := h.exists_isLevelMap
  obtain ⟨U', hU', hV⟩ := h'.exists_isLevelMap
  refine isStretch_copair (isLevelMap_inward.comp hU fun t r hr => ⟨mem_univ _, hU.pos t r hr⟩) hW
    (isLevelMap_outward.comp hU' fun t r hr => ⟨mem_univ _, hU'.pos t r hr⟩) hV
    (fun t r s hr hs => (inward_lt_one (hU.pos t r hr)).trans
      (lt_add_of_pos_right 1 (hU'.pos t s hs))) ?_ ?_
  · rw [← hU.image_image hW, ← hU'.image_image hV, h.carrier_eq, h'.carrier_eq]
    rfl
  · rw [← hU.image_image fun q hq => hW (W.dots_subset hq).1,
      ← hU'.image_image fun q hq => hV (V.dots_subset hq).1, h.dots_eq, h'.dots_eq]
    rfl

/-- The change of the radii that moves a curve `A`, which lies inside a curve `B` inside a curve
`C`, away from `B` to lie inside the pair of `B` and `C`. -/
def assocRadii : ℝ → ℝ :=
  copair (copair inward fun r => outward (inward r)) fun r => outward (outward r)

/-- The associator, for surfaces. -/
theorem isStretch_assoc (W : DottedSurface A A') (V : DottedSurface B B')
    (X : DottedSurface C C') :
    ((W.nest V).nest X).IsStretch (fun _ => assocRadii) (W.nest (V.nest X)) := by
  have h1 : IsLevelMap allRadii fun _ r => outward (inward r) :=
    isLevelMap_outward.comp isLevelMap_inward fun t r hr => ⟨mem_univ _, inward_pos hr.2⟩
  have h2 : IsLevelMap allRadii fun _ r => outward (outward r) :=
    isLevelMap_outward.comp isLevelMap_outward fun t r hr => ⟨mem_univ _, outward_pos hr.2⟩
  have h3 := isLevelMap_inward.copair h1 fun t r s hr hs =>
    (inward_lt_one hr.2).trans (lt_add_of_pos_right 1 (inward_pos hs.2))
  have h4 : ∀ {X : Set (ℂ × ℝ)}, X ⊆ space allRadii → stretch (fun _ => outward) ''
      (stretch (fun _ => inward) '' X) = stretch (fun _ r => outward (inward r)) '' X := fun h =>
    isLevelMap_inward.image_image h
  have h5 : ∀ {X : Set (ℂ × ℝ)}, X ⊆ space allRadii → stretch (fun _ => outward) ''
      (stretch (fun _ => outward) '' X) = stretch (fun _ r => outward (outward r)) '' X := fun h =>
    isLevelMap_outward.image_image h
  have hW' := W.dots_subset.trans (inter_subset_left.trans W.subset_allRadii)
  have hV' := V.dots_subset.trans (inter_subset_left.trans V.subset_allRadii)
  have hX' := X.dots_subset.trans (inter_subset_left.trans X.subset_allRadii)
  refine isStretch_copair h3 (nestSet_subset_space W.subset_allRadii V.subset_allRadii
    W.subset_allRadii V.subset_allRadii) h2 X.subset_allRadii (fun t r s hr hs => ?_) ?_ ?_
  · have hs : 0 < s := hs.2
    rcases hr with ⟨hr, hr'⟩ | ⟨hr, hr'⟩
    · have h6 : copair inward (fun r => outward (inward r)) r = inward (r / (1 - r)) := if_pos hr
      have h7 := inward_lt_one hr'.2
      rw [h6, outward, outward]
      linarith
    · have h6 : copair inward (fun r => outward (inward r)) r = outward (inward (r - 1)) :=
        if_neg hr.not_gt
      have h7 := inward_lt_one hr'.2
      rw [h6, outward, outward, outward]
      linarith
  · show stretch _ '' nestSet _ _ ∪ _ = _ ∪ stretch _ '' (_ ∪ _)
    rw [image_nestSet W.subset_allRadii V.subset_allRadii, image_union, h4 V.subset_allRadii,
      h5 X.subset_allRadii, union_assoc]
  · show stretch _ '' nestSet _ _ ∪ _ = _ ∪ stretch _ '' (_ ∪ _)
    rw [image_nestSet hW' hV', image_union, h4 hV', h5 hX', union_assoc]

/-- The left unitor, for surfaces. -/
theorem isStretch_leftUnitor (W : DottedSurface A A') :
    ((cylinder (∅ : Curve annulus)).nest W).IsStretch (fun _ => copair (fun r => r) fun r => r)
      W := by
  have h := IsLevelMap.id isOpen_allRadii fun t r hr => hr.2
  have h1 : ∀ X : Set (ℂ × ℝ), stretch (fun _ r => r) '' X = X := fun X =>
    (image_congr fun q _ => stretch_eq_self rfl).trans (image_id' X)
  refine isStretch_copair (h.mono isOpen_empty (empty_subset _)) (fun q hq => hq.1.elim) h
    W.subset_allRadii (fun t r s hr => hr.elim) ?_ ?_
  · rw [h1, h1]
    exact (congrArg (· ∪ W.carrier) empty_prod).trans (empty_union _)
  · rw [h1, h1]
    exact empty_union _

/-- The right unitor, for surfaces. -/
theorem isStretch_rightUnitor (W : DottedSurface A A') :
    (W.nest (cylinder (∅ : Curve annulus))).IsStretch (fun _ => copair (fun r => r) fun r => r)
      W := by
  have h := IsLevelMap.id isOpen_allRadii fun t r hr => hr.2
  have h1 : ∀ X : Set (ℂ × ℝ), stretch (fun _ r => r) '' X = X := fun X =>
    (image_congr fun q _ => stretch_eq_self rfl).trans (image_id' X)
  refine isStretch_copair h W.subset_allRadii (h.mono isOpen_empty (empty_subset _))
    (fun q hq => hq.1.elim) (fun t r s _ hs => hs.elim) ?_ ?_
  · rw [h1, h1]
    exact (congrArg (W.carrier ∪ ·) empty_prod).trans (union_empty _)
  · rw [h1, h1]
    exact union_empty _

/-! ### Curves -/

/-- The radii of nested curves. -/
theorem Curve.norm_of_mem_nest {z : ℂ} (hz : z ∈ (A.nest B).carrier) :
    (∃ w ∈ A.carrier, 0 < ‖w‖ ∧ ‖z‖ = inward ‖w‖) ∨
      ∃ w ∈ B.carrier, 0 < ‖w‖ ∧ ‖z‖ = outward ‖w‖ := by
  rcases hz with ⟨q, hq, hqz⟩ | ⟨q, hq, hqz⟩
  · have hq' := (cylinder A).subset_allRadii hq
    refine Or.inl ⟨_, hq.1, hq'.2, ?_⟩
    rw [← show (stretch (fun _ => inward) q).1 = z from congrArg Prod.fst hqz,
      isLevelMap_inward.norm_stretch hq']
  · have hq' := (cylinder B).subset_allRadii hq
    refine Or.inr ⟨_, hq.1, hq'.2, ?_⟩
    rw [← show (stretch (fun _ => outward) q).1 = z from congrArg Prod.fst hqz,
      isLevelMap_outward.norm_stretch hq']

/-- Changes of the radii of two curves, for the one inside the other. -/
theorem Curve.IsStretch.nest (h : A.IsStretch φ A') (h' : B.IsStretch ψ B') :
    (A.nest B).IsStretch (copair (fun r => inward (φ r)) fun r => outward (ψ r)) (A'.nest B') := by
  rw [Curve.IsStretch, ← cylinder_nest, ← cylinder_nest]
  exact DottedSurface.IsStretch.nest h h'

/-- The isomorphisms of two curves, for the one inside the other. -/
theorem nestMor_stretchMor (h : A.IsStretch φ A') (h' : B.IsStretch ψ B') :
    nestMor _ _ _ _ (stretchMor k h) (stretchMor k h') =
      stretchMor k (Curve.IsStretch.nest h h') := by
  have h1 := (exists_isStretch_ramp h).choose_spec.nest (exists_isStretch_ramp h').choose_spec
  rw [cylinder_nest] at h1
  refine (nestMor_cls _ _).trans (stretchMor_eq _ h1 (ε := 1 / 3) (by norm_num)
    (fun z hz t ht => ?_) fun z hz t ht => ?_).symm
  · have e : ∀ χ : ℝ → ℝ, ramp χ t = fun r => r := fun χ => funext fun r => by
      rw [ramp, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    simp only [e]
    rcases Curve.norm_of_mem_nest hz with ⟨w, -, hw, hzw⟩ | ⟨w, -, hw, hzw⟩
    · rw [hzw, copair_inward _ _ hw]
    · rw [hzw, copair_outward _ _ hw]
  · have e : ∀ χ : ℝ → ℝ, ramp χ t = χ := fun χ => funext fun r => by
      rw [ramp, Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    simp only [e]

/-- The associator, for curves. -/
theorem Curve.isStretch_assoc (A B C : Curve annulus) :
    ((A.nest B).nest C).IsStretch assocRadii (A.nest (B.nest C)) := by
  have h := AnnularCobordism.isStretch_assoc (cylinder A) (cylinder B) (cylinder C)
  rwa [cylinder_nest, cylinder_nest, cylinder_nest, cylinder_nest] at h

/-- The left unitor, for curves. -/
theorem Curve.isStretch_leftUnitor (A : Curve annulus) :
    ((∅ : Curve annulus).nest A).IsStretch (copair (fun r => r) fun r => r) A := by
  have h := AnnularCobordism.isStretch_leftUnitor (cylinder A)
  rwa [cylinder_nest] at h

/-- The right unitor, for curves. -/
theorem Curve.isStretch_rightUnitor (A : Curve annulus) :
    (A.nest ∅).IsStretch (copair (fun r => r) fun r => r) A := by
  have h := AnnularCobordism.isStretch_rightUnitor (cylinder A)
  rwa [cylinder_nest] at h

/-- The associator is natural. -/
theorem nestMor_comp_assoc (f : Mor k A A') (g : Mor k B B') (h : Mor k C C') :
    comp _ _ _ (nestMor _ _ _ _ (nestMor _ _ _ _ f g) h)
        (stretchMor k (A'.isStretch_assoc B' C')) =
      comp _ _ _ (stretchMor k (A.isStretch_assoc B C))
        (nestMor _ _ _ _ f (nestMor _ _ _ _ g h)) := by
  induction f using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | smul a f h => simp [h]
  | cls W =>
  induction g using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | smul a f h => simp [h]
  | cls V =>
  induction h using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul a f h => simp only [map_smul, LinearMap.smul_apply, h]
  | cls X =>
  simp only [nestMor_cls]
  exact (stretchMor_comp_cls (isStretch_assoc W V X) _ _ one_pos (fun _ _ _ => rfl)
    fun _ _ _ => rfl).symm

/-- The left unitor is natural. -/
theorem nestMor_comp_leftUnitor (f : Mor k A A') :
    comp _ _ _ (nestMor _ _ _ _ (cls k (cylinder ∅)) f) (stretchMor k A'.isStretch_leftUnitor) =
      comp _ _ _ (stretchMor k A.isStretch_leftUnitor) f := by
  induction f using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | smul a f h => simp [h]
  | cls W =>
  rw [nestMor_cls]
  exact (stretchMor_comp_cls (isStretch_leftUnitor W) _ _ one_pos (fun _ _ _ => rfl)
    fun _ _ _ => rfl).symm

/-- The right unitor is natural. -/
theorem nestMor_comp_rightUnitor (f : Mor k A A') :
    comp _ _ _ (nestMor _ _ _ _ f (cls k (cylinder ∅))) (stretchMor k A'.isStretch_rightUnitor) =
      comp _ _ _ (stretchMor k A.isStretch_rightUnitor) f := by
  induction f using mor_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | smul a f h => simp [h]
  | cls W =>
  rw [nestMor_cls]
  exact (stretchMor_comp_cls (isStretch_rightUnitor W) _ _ one_pos (fun _ _ _ => rfl)
    fun _ _ _ => rfl).symm

/-- The isomorphism of a curve given by the identity of the radii. -/
theorem stretchMor_id (A : Curve annulus) : stretchMor k A.isStretch_id = cls k (cylinder A) :=
  stretchMor_eq_cylinder _ fun _ _ => rfl

/-- The pentagon. -/
theorem pentagon (A B C D : Curve annulus) :
    comp _ _ _ (nestMor _ _ _ _ (stretchMor k (A.isStretch_assoc B C)) (cls k (cylinder D)))
        (comp _ _ _ (stretchMor k (A.isStretch_assoc (B.nest C) D))
          (nestMor _ _ _ _ (cls k (cylinder A)) (stretchMor k (B.isStretch_assoc C D)))) =
      comp _ _ _ (stretchMor k ((A.nest B).isStretch_assoc C D))
        (stretchMor k (A.isStretch_assoc B (C.nest D))) := by
  rw [← stretchMor_id, ← stretchMor_id, nestMor_stretchMor, nestMor_stretchMor, stretchMor_comp,
    stretchMor_comp, stretchMor_comp]
  refine stretchMor_congr _ _ fun z hz => ?_
  rcases Curve.norm_of_mem_nest hz with ⟨w, hw, -, h⟩ | ⟨w, hw, hw0, h⟩
  · rcases Curve.norm_of_mem_nest hw with ⟨v, hv, -, h'⟩ | ⟨v, hv, hv0, h'⟩
    · rcases Curve.norm_of_mem_nest hv with ⟨u, hu, hu0, h''⟩ | ⟨u, hu, hu0, h''⟩
      · simp (maxDischargeDepth := 4) [h, h', h'', assocRadii, copair_inward, inward_pos, hu0]
      · simp (maxDischargeDepth := 4) [h, h', h'', assocRadii, copair_inward, copair_outward,
          inward_pos, outward_pos, hu0]
    · simp (maxDischargeDepth := 4) [h, h', assocRadii, copair_inward, copair_outward, inward_pos,
        outward_pos, hv0]
  · simp [h, assocRadii, copair_outward, outward_pos, hw0]

/-- The triangle. -/
theorem triangle (A B : Curve annulus) :
    comp _ _ _ (stretchMor k (A.isStretch_assoc ∅ B))
        (nestMor _ _ _ _ (cls k (cylinder A)) (stretchMor k B.isStretch_leftUnitor)) =
      nestMor _ _ _ _ (stretchMor k A.isStretch_rightUnitor) (cls k (cylinder B)) := by
  rw [← stretchMor_id, ← stretchMor_id, nestMor_stretchMor, nestMor_stretchMor, stretchMor_comp]
  refine stretchMor_congr _ _ fun z hz => ?_
  rcases Curve.norm_of_mem_nest hz with ⟨w, hw, -, h⟩ | ⟨w, hw, hw0, h⟩
  · rcases Curve.norm_of_mem_nest hw with ⟨v, hv, hv0, h'⟩ | ⟨v, hv, -⟩
    · simp [h, h', assocRadii, copair_inward, inward_pos, hv0]
    · exact hv.elim
  · simp [h, assocRadii, copair_outward, outward_pos, hw0]

/-! ### The monoidal category -/

/-- The tensor product of two curves of the annulus is the first one inside the second. -/
instance : MonoidalCategoryStruct (BarNatan k annulus) where
  tensorObj X Y := ⟨X.curve.nest Y.curve⟩
  whiskerLeft X _ _ f := nestMor _ _ _ _ (cls k (cylinder X.curve)) f
  whiskerRight f Y := nestMor _ _ _ _ f (cls k (cylinder Y.curve))
  tensorHom f g := nestMor _ _ _ _ f g
  tensorUnit := ⟨∅⟩
  associator X Y Z := stretchIso k (X.curve.isStretch_assoc Y.curve Z.curve)
  leftUnitor X := stretchIso k X.curve.isStretch_leftUnitor
  rightUnitor X := stretchIso k X.curve.isStretch_rightUnitor

/-- **The Bar-Natan category of the annulus is monoidal**, with `A` inside `B` as the tensor product
of `A` and `B`. -/
instance : MonoidalCategory (BarNatan k annulus) := .ofTensorHom
  (id_tensorHom_id := fun _ _ => (nestMor_cls _ _).trans (congrArg _ (cylinder_nest _ _)))
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (nestMor_comp f₁ g₁ f₂ g₂).symm)
  (associator_naturality := nestMor_comp_assoc)
  (leftUnitor_naturality := nestMor_comp_leftUnitor)
  (rightUnitor_naturality := nestMor_comp_rightUnitor)
  (pentagon := fun _ _ _ _ => pentagon _ _ _ _)
  (triangle := fun _ _ => triangle _ _)

/-- The tensor product is additive. -/
instance : MonoidalPreadditive (BarNatan k annulus) where
  whiskerLeft_zero := map_zero (nestMor (k := k) _ _ _ _ _)
  zero_whiskerRight := LinearMap.map_zero₂ (nestMor (k := k) _ _ _ _) _
  whiskerLeft_add f g := map_add (nestMor (k := k) _ _ _ _ _) f g
  add_whiskerRight f g := LinearMap.map_add₂ (nestMor (k := k) _ _ _ _) f g _

/-- The tensor product is linear. -/
instance : MonoidalLinear k (BarNatan k annulus) where
  whiskerLeft_smul _ _ _ r f := map_smul (nestMor (k := k) _ _ _ _ _) r f
  smul_whiskerRight r _ _ f _ := LinearMap.map_smul₂ (nestMor (k := k) _ _ _ _) r f _

end FurtherNotions.AnnularCobordism
