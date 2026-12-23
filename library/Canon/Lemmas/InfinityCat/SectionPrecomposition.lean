import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.HigherCat.DeltaPowerPush

/-!
# Restriction of sections along maps over the base

Let `π : E ⟶ B` be a map.  The maps into `E` over `B` with a given property depend
contravariantly on their source over `B`: a map over `B` restricts them, a transformation over `B`
gives a transformation of restrictions, and an adjunction over `B` gives an adjunction of the
infinity-categories of such maps, with restriction along the left adjoint as right adjoint.  In
particular the unit gives, for every map with the property, a universal arrow to restriction along
the left adjoint (compare Lurie, *Higher algebra*, Definition 7.3.2.2 and Proposition 7.3.2.5).

## Main definitions and results

* `InfinityCat.sectionsWith`: sections with a property, a full subcategory.
* `InfinityCat.sectionsPrecomposition`: restriction along a map over the base.
* `InfinityCat.sectionsPrecompTransformation`: that of a transformation over the base.
* `InfinityCat.Adjunction.IsOver`: an adjunction over a base.
* `InfinityCat.Adjunction.IsOver.restriction`: the adjunction of restrictions.
* `InfinityCat.Adjunction.IsOver.exists_isUniversalArrow_restriction`: its universal arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {M N E B S : SSet.{u}} {π : E ⟶ B} {m : M ⟶ B} {n : N ⟶ B}
  {P : (M ⟶ E) → Prop} {Q : (N ⟶ E) → Prop}

variable (π m) in
/-- The sections of `π` over `m` with the property `P`: a full subcategory of the sections. -/
noncomputable abbrev sectionsWith (P : (M ⟶ E) → Prop) : ((ihom M).obj E).Subcomplex :=
  fullSections π m {x | P ((homVertexEquiv M E).symm x)}

/-- The sections of an inner fibration with a property form an infinity-category. -/
instance quasicategory_sectionsWith [InnerFibration π] (P : (M ⟶ E) → Prop) :
    Quasicategory (sectionsWith π m P : SSet.{u}) :=
  quasicategory_inf_fullSubcomplex (fibre ((ihom M).map π) (homVertexEquiv M B m)) _

variable (π m) in
/-- The infinity-category of sections of an inner fibration with a property, bundled. -/
noncomputable abbrev sectionsWithQCat [InnerFibration π] (P : (M ⟶ E) → Prop) : SSet.QCat.{u} :=
  ⟨sectionsWith π m P, inferInstanceAs (Quasicategory (sectionsWith π m P : SSet.{u}))⟩

/-- A vertex of the sections with a property is a map over the base with that property. -/
theorem sectionsWith_vertex (x : (sectionsWith π m P : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv M E).symm x.1 ≫ π = m ∧ P ((homVertexEquiv M E).symm x.1) := by
  refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).1 x.2.2⟩
  rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1 x.2.1,
    Equiv.symm_apply_apply]

/-- A map of two variables over the base whose values at the vertices have the property is a
family of sections with the property. -/
theorem exists_hom_sectionsWith (G : M ⊗ S ⟶ E) (hG : G ≫ π = fst M S ≫ m)
    (hv : ∀ v : S _⦋0⦌, P (lift (𝟙 M) (SSet.const v) ≫ G)) :
    ∃ g : S ⟶ (sectionsWith π m P : SSet.{u}),
      MonoidalClosed.uncurry (g ≫ (sectionsWith π m P).ι) = G := by
  obtain ⟨g₀, hg₀⟩ := exists_hom_sections G hG
  have hle : Subcomplex.range (g₀ ≫ (sections π m).ι) ≤ sectionsWith π m P := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun v => ?_)
    · rintro Δ _ ⟨v, rfl⟩
      exact (g₀.app Δ v).2
    · change P ((homVertexEquiv M E).symm _)
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, hg₀]
      exact hv v
  exact ⟨Subcomplex.lift _ hle, by rw [Subcomplex.lift_ι, hg₀]⟩

/-- A transformation over the base whose values respect the properties carries sections with
the one to sections with the other. -/
theorem range_sectionsPrecompTransformation_le {h : M ⊗ S ⟶ N} (hh : h ≫ n = fst M S ≫ m)
    (hPQ : ∀ (v : S _⦋0⦌) (G : N ⟶ E), G ≫ π = n → Q G →
      P ((lift (𝟙 M) (SSet.const v) ≫ h) ≫ G)) :
    Subcomplex.range (((sectionsWith π n Q).ι ▷ S) ≫ precompTransformation E h) ≤
      sectionsWith π m P := by
  have hι : MonoidalClosed.uncurry (sectionsWith π n Q).ι ≫ π = fst _ _ ≫ n :=
    uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left : sectionsWith π n Q ≤ sections π n))
  have e : MonoidalClosed.uncurry
      (((sectionsWith π n Q).ι ▷ S) ≫ precompTransformation E h) =
      shuffle M _ S ≫ (h ▷ _) ≫ MonoidalClosed.uncurry (sectionsWith π n Q).ι := by
    rw [precompTransformation, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_eq, ← whisker_exchange_assoc]
    rfl
  have hvert : ∀ y : ((sectionsWith π n Q : SSet.{u}) ⊗ S) _⦋0⦌, P ((homVertexEquiv M E).symm
      ((((sectionsWith π n Q).ι ▷ S) ≫ precompTransformation E h).app _ y)) := by
    rintro ⟨x, v⟩
    have e' : (((sectionsWith π n Q).ι ▷ S) ≫ precompTransformation E h).app _ (x, v) =
        homVertexEquiv M E
          ((lift (𝟙 M) (SSet.const v) ≫ h) ≫ (homVertexEquiv N E).symm x.1) := by
      rw [← HigherCat.pre_app_homVertexEquiv, Equiv.apply_symm_apply,
        ← lift_const_precompTransformation]
      have hc : (SSet.const v : (ihom N).obj E ⟶ S).app _ x.1 = v := by simp
      exact congrArg (fun w => (precompTransformation E h).app _ (x.1, w)) hc.symm
    rw [e', Equiv.symm_apply_apply]
    exact hPQ v _ (sectionsWith_vertex x).1 (sectionsWith_vertex x).2
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (P := P)
    (MonoidalClosed.uncurry (((sectionsWith π n Q).ι ▷ S) ≫ precompTransformation E h))
    (by rw [e, Category.assoc, Category.assoc, hι, whiskerRight_fst_assoc, hh, shuffle,
      lift_fst_assoc, lift_fst_assoc])
    (fun y => (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (((sectionsWith π n Q).ι ▷ S) ≫ precompTransformation E h) y) ▸ hvert y)
  rw [← MonoidalClosed.uncurry_injective hg]
  rintro d _ ⟨y, rfl⟩
  exact (g.app d y).2

/-- A transformation over the base gives a transformation of restrictions. -/
noncomputable def sectionsPrecompTransformation (h : M ⊗ S ⟶ N) (hh : h ≫ n = fst M S ≫ m)
    (hPQ : ∀ (v : S _⦋0⦌) (G : N ⟶ E), G ≫ π = n → Q G →
      P ((lift (𝟙 M) (SSet.const v) ≫ h) ≫ G)) :
    (sectionsWith π n Q : SSet.{u}) ⊗ S ⟶ (sectionsWith π m P : SSet.{u}) :=
  Subcomplex.lift _ (range_sectionsPrecompTransformation_le hh hPQ)

/-- The transformation of restrictions is precomposition. -/
@[reassoc]
theorem sectionsPrecompTransformation_ι (h : M ⊗ S ⟶ N) (hh : h ≫ n = fst M S ≫ m)
    (hPQ : ∀ (v : S _⦋0⦌) (G : N ⟶ E), G ≫ π = n → Q G →
      P ((lift (𝟙 M) (SSet.const v) ≫ h) ≫ G)) :
    sectionsPrecompTransformation h hh hPQ ≫ (sectionsWith π m P).ι =
      ((sectionsWith π n Q).ι ▷ S) ≫ precompTransformation E h :=
  rfl

/-- Restriction along a map over the base carries sections to sections. -/
theorem range_sectionsPrecomposition_le {F : M ⟶ N} (hF : F ≫ n = m)
    (hPQ : ∀ G : N ⟶ E, G ≫ π = n → Q G → P (F ≫ G)) :
    Subcomplex.range ((sectionsWith π n Q).ι ≫ (MonoidalClosed.pre F).app E) ≤
      sectionsWith π m P := by
  have h := range_sectionsPrecompTransformation_le (S := Δ[0]) (π := π) (m := m) (P := P)
    (Q := Q) (h := fst M Δ[0] ≫ F) (by rw [Category.assoc, hF])
    (fun v G hG hQ => by simpa using hPQ G hG hQ)
  rw [precompTransformation_fst_comp, whiskerRight_fst_assoc] at h
  rintro d _ ⟨y, rfl⟩
  exact h d ⟨(y, (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
    (sectionsWith π n Q : SSet.{u}) ⟶ Δ[0]).app d y), rfl⟩

/-- Restriction of sections along a map over the base. -/
noncomputable def sectionsPrecomposition {F : M ⟶ N} (hF : F ≫ n = m)
    (hPQ : ∀ G : N ⟶ E, G ≫ π = n → Q G → P (F ≫ G)) :
    (sectionsWith π n Q : SSet.{u}) ⟶ (sectionsWith π m P : SSet.{u}) :=
  Subcomplex.lift _ (range_sectionsPrecomposition_le hF hPQ)

/-- Restriction of sections is precomposition. -/
@[reassoc]
theorem sectionsPrecomposition_ι {F : M ⟶ N} (hF : F ≫ n = m)
    (hPQ : ∀ G : N ⟶ E, G ≫ π = n → Q G → P (F ≫ G)) :
    sectionsPrecomposition hF hPQ ≫ (sectionsWith π m P).ι =
      (sectionsWith π n Q).ι ≫ (MonoidalClosed.pre F).app E :=
  rfl

/-- Restriction of sections, followed by the inclusion, beside another factor. -/
theorem whiskerRight_sectionsPrecomposition_ι_assoc {F : M ⟶ N} (hF : F ≫ n = m)
    (hPQ : ∀ G : N ⟶ E, G ≫ π = n → Q G → P (F ≫ G))
    {Z : SSet.{u}} (g : (ihom M).obj E ⊗ S ⟶ Z) :
    (sectionsPrecomposition hF hPQ ▷ S) ≫ ((sectionsWith π m P).ι ▷ S) ≫ g =
      ((sectionsWith π n Q).ι ▷ S) ≫ ((MonoidalClosed.pre F).app E ▷ S) ≫ g := by
  rw [← comp_whiskerRight_assoc, sectionsPrecomposition_ι, comp_whiskerRight_assoc]

section Adjunction

/-- The three values of a prism are ends of its faces opposite to the vertices `1` and `2`. -/
theorem forall_lift_const_two {X Y : SSet.{u}} {R : (X ⟶ Y) → Prop} (σ : X ⊗ Δ[2] ⟶ Y)
    (h₀ : R (ι₀ ≫ (X ◁ stdSimplex.δ 1) ≫ σ)) (h₁ : R (ι₁ ≫ (X ◁ stdSimplex.δ 2) ≫ σ))
    (h₂ : R (ι₁ ≫ (X ◁ stdSimplex.δ 1) ≫ σ)) (v : (Δ[2] : SSet.{u}) _⦋0⦌) :
    R (lift (𝟙 X) (SSet.const v) ≫ σ) := by
  have key : ∀ (i : Fin 3) (j : Fin 2) (v : (Δ[2] : SSet.{u}) _⦋0⦌),
      v = (stdSimplex.δ i).app _ (stdSimplex.obj₀Equiv.symm j) →
      lift (𝟙 X) (SSet.const v) ≫ σ =
        lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ (X ◁ stdSimplex.δ i) ≫ σ :=
    fun i j v hv => by rw [lift_whiskerLeft_assoc, const_comp, hv]
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · exact (congrArg R (key 1 0 _ rfl)).mpr h₀
  · exact (congrArg R (key 2 1 _ rfl)).mpr h₁
  · exact (congrArg R (key 1 1 _ rfl)).mpr h₂

/-- The values of a homotopy are its two ends. -/
theorem forall_lift_const_one {X Y : SSet.{u}} {R : (X ⟶ Y) → Prop} (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : R (ι₀ ≫ h)) (h₁ : R (ι₁ ≫ h)) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    R (lift (𝟙 X) (SSet.const v) ≫ h) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  exacts [h₀, h₁]

variable {M₀ N₀ : SSet.QCat.{u}} {m₀ : M₀.obj ⟶ B} {n₀ : N₀.obj ⟶ B} {F : M₀ ⟶ N₀}
  {G : N₀ ⟶ M₀} {adj : Adjunction F G}

/-- An adjunction is *over* the base of `m₀` and `n₀` if both functors, the unit, the counit and
witnesses of both triangle equalities lie over it. -/
def Adjunction.IsOver (adj : Adjunction F G) (m₀ : M₀.obj ⟶ B) (n₀ : N₀.obj ⟶ B) : Prop :=
  F.hom ≫ n₀ = m₀ ∧ G.hom ≫ m₀ = n₀ ∧
    adj.unit ≫ m₀ = fst M₀.obj Δ[1] ≫ m₀ ∧ adj.counit ≫ n₀ = fst N₀.obj Δ[1] ≫ n₀ ∧
    (∃ σ : M₀.obj ⊗ Δ[2] ⟶ N₀.obj, σ ≫ n₀ = fst M₀.obj Δ[2] ≫ m₀ ∧
      (M₀.obj ◁ stdSimplex.δ 2) ≫ σ = adj.unit ≫ F.hom ∧
        (M₀.obj ◁ stdSimplex.δ 0) ≫ σ = (F.hom ▷ Δ[1]) ≫ adj.counit ∧
        (M₀.obj ◁ stdSimplex.δ 1) ≫ σ = fst M₀.obj Δ[1] ≫ F.hom) ∧
    ∃ τ : N₀.obj ⊗ Δ[2] ⟶ M₀.obj, τ ≫ m₀ = fst N₀.obj Δ[2] ≫ n₀ ∧
      (N₀.obj ◁ stdSimplex.δ 2) ≫ τ = (G.hom ▷ Δ[1]) ≫ adj.unit ∧
        (N₀.obj ◁ stdSimplex.δ 0) ≫ τ = adj.counit ≫ G.hom ∧
        (N₀.obj ◁ stdSimplex.δ 1) ≫ τ = fst N₀.obj Δ[1] ≫ G.hom

variable [InnerFibration π] {P : (M₀.obj ⟶ E) → Prop} {Q : (N₀.obj ⟶ E) → Prop}

namespace Adjunction.IsOver

/-- An adjunction over the base gives an adjunction of the infinity-categories of sections with
properties that both restrictions respect: restriction along the right adjoint is left adjoint
to restriction along the left adjoint. -/
noncomputable def restriction (hadj : adj.IsOver m₀ n₀)
    (hF : ∀ H, H ≫ π = n₀ → Q H → P (F.hom ≫ H))
    (hG : ∀ H, H ≫ π = m₀ → P H → Q (G.hom ≫ H)) :
    Adjunction (C := sectionsWithQCat π m₀ P) (D := sectionsWithQCat π n₀ Q)
      (ObjectProperty.homMk (sectionsPrecomposition hadj.2.1 hG))
      (ObjectProperty.homMk (sectionsPrecomposition hadj.1 hF)) where
  unit := sectionsPrecompTransformation adj.unit hadj.2.2.1
    (fun v H hH hP => forall_lift_const_one (R := fun φ => P (φ ≫ H)) _
      (by rw [adj.ι₀_unit, Category.id_comp]; exact hP)
      (by rw [adj.ι₁_unit, Category.assoc]
          exact hF _ (by rw [Category.assoc, hH, hadj.2.1]) (hG H hH hP)) v)
  counit := sectionsPrecompTransformation adj.counit hadj.2.2.2.1
    (fun v H hH hQ => forall_lift_const_one (R := fun φ => Q (φ ≫ H)) _
      (by rw [adj.ι₀_counit, Category.assoc]
          exact hG _ (by rw [Category.assoc, hH, hadj.1]) (hF H hH hQ))
      (by rw [adj.ι₁_counit, Category.id_comp]; exact hQ) v)
  ι₀_unit := by
    rw [← cancel_mono (sectionsWith π m₀ P).ι, Category.assoc,
      sectionsPrecompTransformation_ι, ι₀_comp_assoc,
      show (ι₀ : (ihom M₀.obj).obj E ⟶ _) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl,
      lift_const_precompTransformation,
      show lift (𝟙 M₀.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ adj.unit = 𝟙 M₀.obj from
        adj.ι₀_unit, MonoidalClosed.pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  ι₁_unit := by
    rw [← cancel_mono (sectionsWith π m₀ P).ι, Category.assoc,
      sectionsPrecompTransformation_ι, ι₁_comp_assoc,
      show (ι₁ : (ihom M₀.obj).obj E ⟶ _) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl,
      lift_const_precompTransformation,
      show lift (𝟙 M₀.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ adj.unit =
        F.hom ≫ G.hom from adj.ι₁_unit, MonoidalClosed.pre_map]
    rfl
  ι₀_counit := by
    rw [← cancel_mono (sectionsWith π n₀ Q).ι, Category.assoc,
      sectionsPrecompTransformation_ι, ι₀_comp_assoc,
      show (ι₀ : (ihom N₀.obj).obj E ⟶ _) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from rfl,
      lift_const_precompTransformation,
      show lift (𝟙 N₀.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ adj.counit =
        G.hom ≫ F.hom from adj.ι₀_counit, MonoidalClosed.pre_map]
    rfl
  ι₁_counit := by
    rw [← cancel_mono (sectionsWith π n₀ Q).ι, Category.assoc,
      sectionsPrecompTransformation_ι, ι₁_comp_assoc,
      show (ι₁ : (ihom N₀.obj).obj E ⟶ _) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from rfl,
      lift_const_precompTransformation,
      show lift (𝟙 N₀.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ adj.counit = 𝟙 N₀.obj from
        adj.ι₁_counit, MonoidalClosed.pre_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  left_triangle := by
    obtain ⟨τ, hτ, h₂, h₀, h₁⟩ := hadj.2.2.2.2.2
    have e : ι₁ ≫ (G.hom ▷ Δ[1]) ≫ adj.unit = G.hom ≫ F.hom ≫ G.hom := by
      rw [ι₁_comp_assoc, adj.ι₁_unit]
    refine ⟨sectionsPrecompTransformation τ hτ
      (fun v H hH hP => forall_lift_const_two (R := fun φ => Q (φ ≫ H)) _ ?_ ?_ ?_ v), ?_, ?_, ?_⟩
    · rw [h₁, ι₀_fst_assoc]
      exact hG H hH hP
    · rw [h₂, e, Category.assoc, Category.assoc]
      exact hG _ (by rw [Category.assoc, Category.assoc, hH, hadj.2.1, hadj.1])
        (hF _ (by rw [Category.assoc, hH, hadj.2.1]) (hG H hH hP))
    · rw [h₁, ι₁_fst_assoc]
      exact hG H hH hP
    all_goals rw [← cancel_mono (sectionsWith π n₀ Q).ι]
    · simp only [Category.assoc]
      rw [sectionsPrecompTransformation_ι, whisker_exchange_assoc,
        whiskerLeft_precompTransformation, h₂, ← precompTransformation_comp]
      change _ = sectionsPrecompTransformation _ _ _ ≫ sectionsPrecomposition hadj.2.1 hG ≫ _
      rw [sectionsPrecomposition_ι, sectionsPrecompTransformation_ι_assoc]
    · simp only [Category.assoc]
      rw [sectionsPrecompTransformation_ι, whisker_exchange_assoc,
        whiskerLeft_precompTransformation, h₀, ← whiskerRight_precompTransformation]
      change _ = (sectionsPrecomposition hadj.2.1 hG ▷ Δ[1]) ≫
        sectionsPrecompTransformation _ _ _ ≫ _
      rw [sectionsPrecompTransformation_ι]
      exact (whiskerRight_sectionsPrecomposition_ι_assoc _ _ _).symm
    · simp only [Category.assoc]
      rw [sectionsPrecompTransformation_ι, whisker_exchange_assoc,
        whiskerLeft_precompTransformation, h₁, precompTransformation_fst_comp,
        whiskerRight_fst_assoc]
      rfl
  right_triangle := by
    obtain ⟨σ, hσ, h₂, h₀, h₁⟩ := hadj.2.2.2.2.1
    have e : ι₁ ≫ adj.unit ≫ F.hom = F.hom ≫ G.hom ≫ F.hom := by
      rw [← Category.assoc, adj.ι₁_unit, Category.assoc]
    refine ⟨sectionsPrecompTransformation σ hσ
      (fun v H hH hQ => forall_lift_const_two (R := fun φ => P (φ ≫ H)) _ ?_ ?_ ?_ v), ?_, ?_, ?_⟩
    · rw [h₁, ι₀_fst_assoc]
      exact hF H hH hQ
    · rw [h₂, e, Category.assoc, Category.assoc]
      exact hF _ (by rw [Category.assoc, Category.assoc, hH, hadj.1, hadj.2.1])
        (hG _ (by rw [Category.assoc, hH, hadj.1]) (hF H hH hQ))
    · rw [h₁, ι₁_fst_assoc]
      exact hF H hH hQ
    all_goals rw [← cancel_mono (sectionsWith π m₀ P).ι]
    · simp only [Category.assoc]
      rw [sectionsPrecompTransformation_ι, whisker_exchange_assoc,
        whiskerLeft_precompTransformation, h₂, ← whiskerRight_precompTransformation]
      change _ = (sectionsPrecomposition hadj.1 hF ▷ Δ[1]) ≫
        sectionsPrecompTransformation _ _ _ ≫ _
      rw [sectionsPrecompTransformation_ι]
      exact (whiskerRight_sectionsPrecomposition_ι_assoc _ _ _).symm
    · simp only [Category.assoc]
      rw [sectionsPrecompTransformation_ι, whisker_exchange_assoc,
        whiskerLeft_precompTransformation, h₀, ← precompTransformation_comp]
      change _ = sectionsPrecompTransformation _ _ _ ≫ sectionsPrecomposition hadj.1 hF ≫ _
      rw [sectionsPrecomposition_ι, sectionsPrecompTransformation_ι_assoc]
    · simp only [Category.assoc]
      rw [sectionsPrecompTransformation_ι, whisker_exchange_assoc,
        whiskerLeft_precompTransformation, h₁, precompTransformation_fst_comp,
        whiskerRight_fst_assoc]
      rfl

/-- The adjunction of restrictions, between subcomplexes known to consist of the sections with
the properties. -/
noncomputable def restrictionOfEq (hadj : adj.IsOver m₀ n₀)
    (hF : ∀ H, H ≫ π = n₀ → Q H → P (F.hom ≫ H))
    (hG : ∀ H, H ≫ π = m₀ → P H → Q (G.hom ≫ H))
    {U : ((ihom M₀.obj).obj E).Subcomplex} {V : ((ihom N₀.obj).obj E).Subcomplex}
    [hU' : Quasicategory (U : SSet.{u})] [hV' : Quasicategory (V : SSet.{u})]
    (hU : U = sectionsWith π m₀ P) (hV : V = sectionsWith π n₀ Q)
    (a : Subcomplex.range (V.ι ≫ (MonoidalClosed.pre F.hom).app E) ≤ U)
    (b : Subcomplex.range (U.ι ≫ (MonoidalClosed.pre G.hom).app E) ≤ V) :
    Adjunction (C := ⟨(U : SSet.{u}), hU'⟩) (D := ⟨(V : SSet.{u}), hV'⟩)
      (ObjectProperty.homMk (Subcomplex.lift _ b)) (ObjectProperty.homMk (Subcomplex.lift _ a)) := by
  subst hU hV
  exact hadj.restriction hF hG

/-- The components of the unit of restrictions are the composites with the unit. -/
theorem uncurry_component_restriction_unit (hadj : adj.IsOver m₀ n₀)
    (hF : ∀ H, H ≫ π = n₀ → Q H → P (F.hom ≫ H))
    (hG : ∀ H, H ≫ π = m₀ → P H → Q (G.hom ≫ H))
    (x : (sectionsWith π m₀ P : SSet.{u}) _⦋0⦌) :
    MonoidalClosed.uncurry ((lift (SSet.const x) (𝟙 Δ[1]) ≫ (hadj.restriction hF hG).unit) ≫
        (sectionsWith π m₀ P).ι) = adj.unit ≫ (homVertexEquiv M₀.obj E).symm x.1 := by
  have hu : (hadj.restriction hF hG).unit ≫ (sectionsWith π m₀ P).ι =
      ((sectionsWith π m₀ P).ι ▷ Δ[1]) ≫ precompTransformation E adj.unit := rfl
  rw [Category.assoc, hu, lift_whiskerRight_assoc, const_comp,
    precompTransformation, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext d ⟨a, t⟩
  rfl

/-- **Universal arrows to restriction along a left adjoint over the base.**  For every section
`x` with the property, composition with the unit is a universal arrow from `x` to restriction
along the left adjoint, at the restriction of `x` along the right adjoint. -/
theorem exists_isUniversalArrow_restriction (hadj : adj.IsOver m₀ n₀)
    (hF : ∀ H, H ≫ π = n₀ → Q H → P (F.hom ≫ H))
    (hG : ∀ H, H ≫ π = m₀ → P H → Q (G.hom ≫ H))
    (x : (sectionsWith π m₀ P : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge x ((sectionsPrecomposition hadj.1 hF).app _
        ((sectionsPrecomposition hadj.2.1 hG).app _ x)),
      IsUniversalArrow (sectionsPrecomposition hadj.1 hF) e ∧
        MonoidalClosed.uncurry (yonedaEquiv.symm e.edge ≫ (sectionsWith π m₀ P).ι) =
          adj.unit ≫ (homVertexEquiv M₀.obj E).symm x.1 := by
  obtain ⟨e, he, hu⟩ := (hadj.restriction hF hG).isUnitTransformation.2.2 x
  refine ⟨e, hu, ?_⟩
  rw [he, Equiv.symm_apply_apply]
  exact hadj.uncurry_component_restriction_unit hF hG x

end Adjunction.IsOver

end Adjunction

end InfinityCat
