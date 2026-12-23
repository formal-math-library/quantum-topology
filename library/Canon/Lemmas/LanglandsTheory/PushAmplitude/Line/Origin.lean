import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.ActsInvertibly
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Presentation
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingEquivalence

/-!
# The coordinate is invertible away from the origin

Let `G` be polynomial at `s` on the morphisms out of `U` and let `σ` be an exact functor splitting
`G` that kills `s`, the restriction to the origin.  The morphisms out of the cone of `s` into any
object are then those out of `σ (G U)⟦1⟧` into its restriction, because this holds for the
generator.  So `s` acts invertibly on the objects with zero restriction to the origin.

## Main results

* `LanglandsTheory.LineStep.bijective_section_comp_obj₂`: the five lemma.
* `LanglandsTheory.LineStep.actsInvertibly_of_isZero_map`: the criterion.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated CompactThick
open scoped ZeroObject

variable {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
  [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasShift E ℤ] [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  (σ : E ⥤ D) [σ.CommShift ℤ] [σ.IsTriangulated] {K : E} {V : D} (u : V ⟶ σ.obj K)

/-- The five lemma for restricting morphisms out of `K` along a morphism into its image. -/
theorem bijective_section_comp_obj₂ {T : Triangle E} (hT : T ∈ distTriang E)
    (h₁ : Function.Bijective fun c : K ⟶ T.obj₁ => u ≫ σ.map c)
    (h₁' : Function.Injective fun c : K ⟶ T.obj₁⟦(1 : ℤ)⟧ => u ≫ σ.map c)
    (h₃ : Function.Bijective fun c : K ⟶ T.obj₃ => u ≫ σ.map c)
    (h₃' : Function.Surjective fun c : K ⟶ T.obj₃⟦(-1 : ℤ)⟧ => u ≫ σ.map c) :
    Function.Bijective fun c : K ⟶ T.obj₂ => u ≫ σ.map c := by
  have hT' := inv_rot_of_distTriang _ hT
  let d : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
  have hd : d ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
  refine ⟨fun x y hxy => sub_eq_zero.1 ?_, fun x => ?_⟩
  · have hz : u ≫ σ.map (x - y) = 0 := by
      rw [σ.map_sub, Preadditive.comp_sub]
      exact sub_eq_zero.2 hxy
    generalize x - y = c at hz ⊢
    have hc : c ≫ T.mor₂ = 0 := h₃.1 (by
      change u ≫ σ.map (c ≫ T.mor₂) = u ≫ σ.map 0
      rw [σ.map_comp, reassoc_of% hz, zero_comp, σ.map_zero, comp_zero])
    obtain ⟨b, rfl⟩ := T.coyoneda_exact₂ hT c hc
    obtain ⟨z, hz'⟩ := (σ.mapTriangle.obj T.invRotate).coyoneda_exact₂
      (σ.map_distinguished _ hT') (u ≫ σ.map b) (by
        change (u ≫ σ.map b) ≫ σ.map T.mor₁ = 0
        rw [assoc, ← σ.map_comp, hz])
    obtain ⟨z, rfl⟩ := h₃' z
    have hb : b = z ≫ d := h₁.1 (by
      change u ≫ σ.map b = u ≫ σ.map (z ≫ d)
      rw [σ.map_comp, ← assoc]
      exact hz')
    rw [hb, assoc, hd, comp_zero]
  · obtain ⟨y, hy⟩ := h₃.2 (x ≫ σ.map T.mor₂)
    replace hy : u ≫ σ.map y = x ≫ σ.map T.mor₂ := hy
    obtain ⟨y, rfl⟩ := T.coyoneda_exact₃ hT y (h₁' (by
      change u ≫ σ.map (y ≫ T.mor₃) = u ≫ σ.map 0
      rw [σ.map_comp, ← assoc, hy, assoc, ← σ.map_comp, comp_distTriang_mor_zero₂₃ _ hT,
        σ.map_zero, comp_zero, σ.map_zero, comp_zero]))
    obtain ⟨z, hz⟩ := (σ.mapTriangle.obj T).coyoneda_exact₂ (σ.map_distinguished _ hT)
      (x - u ≫ σ.map y) (by
        change (x - u ≫ σ.map y) ≫ σ.map T.mor₂ = 0
        rw [Preadditive.sub_comp, assoc, ← σ.map_comp, hy, sub_self])
    obtain ⟨z, rfl⟩ := h₁.2 z
    replace hz : x - u ≫ σ.map y = (u ≫ σ.map z) ≫ σ.map T.mor₁ := hz
    refine ⟨y + z ≫ T.mor₁, ?_⟩
    change u ≫ σ.map (y + z ≫ T.mor₁) = x
    rw [σ.map_add, σ.map_comp, Preadditive.comp_add, ← assoc, ← hz, add_sub_cancel]

/-- The objects at every translate of which restriction along `u` is bijective. -/
abbrev sectionBijective : ObjectProperty E :=
  fun N => ∀ m : ℤ, Function.Bijective fun c : K ⟶ N⟦m⟧ => u ≫ σ.map c

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasShift E ℤ] [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  [σ.CommShift ℤ] [σ.IsTriangulated] [Preadditive D] [Preadditive E] in
/-- Restriction along `u` respects isomorphisms. -/
theorem bijective_section_comp_of_iso {Y Z : E} (e : Y ≅ Z)
    (h : Function.Bijective fun c : K ⟶ Y => u ≫ σ.map c) :
    Function.Bijective fun c : K ⟶ Z => u ≫ σ.map c := by
  refine ⟨fun x y hxy => (cancel_mono e.inv).1 (h.1 ?_), fun z => ?_⟩
  · simpa using congrArg (· ≫ σ.map e.inv) hxy
  · obtain ⟨x, hx⟩ := h.2 (z ≫ σ.map e.inv)
    refine ⟨x ≫ e.hom, ?_⟩
    change u ≫ σ.map (x ≫ e.hom) = z
    rw [σ.map_comp, ← assoc, show u ≫ σ.map x = z ≫ σ.map e.inv from hx, assoc, ← σ.map_comp,
      e.inv_hom_id, σ.map_id, comp_id]

instance : (sectionBijective σ u).IsClosedUnderIsomorphisms where
  of_iso e h m := bijective_section_comp_of_iso σ u ((shiftFunctor E m).mapIso e) (h m)

instance : (sectionBijective σ u).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n =>
    have hz : IsZero ((0 : E)⟦n⟧) := (shiftFunctor E n).map_isZero (isZero_zero E)
    ⟨fun _ _ _ => hz.eq_of_tgt _ _, fun _ => ⟨0, (σ.map_isZero hz).eq_of_tgt _ _⟩⟩⟩
  isStableUnderShiftBy m :=
    ⟨fun Y h n => bijective_section_comp_of_iso σ u ((shiftFunctorAdd E m n).app Y) (h (m + n))⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    bijective_section_comp_obj₂ σ u (Triangle.shift_distinguished T hT n) (h₁ n)
      (bijective_section_comp_of_iso σ u ((shiftFunctorAdd E n 1).app T.obj₁) (h₁ (n + 1))).1
      (h₃ n)
      (bijective_section_comp_of_iso σ u ((shiftFunctorAdd E n (-1)).app T.obj₃) (h₃ (n + -1))).2

variable [HasCoproducts.{w} E] [HasCoproducts.{w} D]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) σ]

/-- Between compact objects the property passes to coproducts. -/
theorem isClosedUnderColimitsOfShape_sectionBijective (hK : factorsFiniteSums.{w} E K)
    (hV : factorsFiniteSums.{w} D V) (J : Type w) :
    (sectionBijective σ u).IsClosedUnderColimitsOfShape (Discrete J) :=
  ⟨fun Z ⟨p⟩ n => by
    classical
    let Y : J → E := fun j => (p.diag.obj ⟨j⟩)⟦n⟧
    let e : ∐ Y ≅ Z⟦n⟧ := IsColimit.coconePointsIsoOfNatIso
      (colimit.isColimit (Discrete.functor Y))
      (isColimitOfPreserves (shiftFunctor E n) p.isColimit) (Discrete.natIso fun _ => Iso.refl _)
    refine bijective_section_comp_of_iso σ u e ⟨fun f g hfg => sub_eq_zero.1 ?_, fun k => ?_⟩
    · obtain ⟨s, hs⟩ := hK Y (f - g)
      rw [← hs, sigmaRestrict, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h₀ : (f - g) ≫ sigmaProj Y j = 0 := (p.prop_diag_obj ⟨j⟩ n).1 (by
        change u ≫ σ.map ((f - g) ≫ sigmaProj Y j) = u ≫ σ.map 0
        rw [σ.map_comp, ← assoc, σ.map_sub, Preadditive.comp_sub,
          show u ≫ σ.map f = u ≫ σ.map g from hfg, sub_self, zero_comp, σ.map_zero, comp_zero])
      rw [← assoc, h₀, zero_comp]
    · let c := PreservesCoproduct.iso σ Y
      obtain ⟨s, hs⟩ := hV (fun j => σ.obj (Y j)) (k ≫ c.hom)
      choose x hx using fun j =>
        (p.prop_diag_obj ⟨j⟩ n).2 ((k ≫ c.hom) ≫ sigmaProj (fun j => σ.obj (Y j)) j)
      refine ⟨∑ j ∈ s, x j ≫ Sigma.ι Y j, (cancel_mono c.hom).1 (Eq.trans ?_ hs)⟩
      change (u ≫ σ.map _) ≫ c.hom = _
      rw [sigmaRestrict, Preadditive.comp_sum, σ.map_sum, Preadditive.comp_sum,
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [σ.map_comp, ← assoc u, assoc, ← assoc (k ≫ c.hom)]
      refine congr_arg₂ (· ≫ ·) (hx j) ?_
      rw [← Iso.eq_comp_inv]
      exact (ι_comp_sigmaComparison σ Y j).symm⟩

variable {G : D ⥤ E} [G.Additive] {U : D} {s : End (G.obj U)}

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasShift E ℤ] [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  [HasCoproducts.{w} E] [HasCoproducts.{w} D] in
/-- The coordinate is injective on polynomial values. -/
theorem eq_zero_of_comp_eq_zero (hG : G.PolynomialAt s) {W : D} {x : G.obj U ⟶ G.obj W}
    (hx : (s : _ ⟶ _) ≫ x = 0) : x = 0 := by
  obtain ⟨p, rfl⟩ := (hG.bijective W).2 x
  have e : G.polynomialHom s W (p.mapDomain (· + 1)) = 0 := by
    rw [G.polynomialHom_mapDomain_add, pow_one, hx]
  rw [Finsupp.mapDomain_injective (add_left_injective 1) (((hG.bijective W).1
    (e.trans (map_zero _).symm)).trans Finsupp.mapDomain_zero.symm), map_zero]

omit [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasShift E ℤ] [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  [HasCoproducts.{w} E] [HasCoproducts.{w} D] in
/-- A polynomial is its constant term plus a multiple of the coordinate. -/
theorem exists_eq_map_add (hG : G.PolynomialAt s) {W : D} (y : G.obj U ⟶ G.obj W) :
    ∃ (a : U ⟶ W) (y' : G.obj U ⟶ G.obj W), y = G.map a + (s : _ ⟶ _) ≫ y' := by
  obtain ⟨p, rfl⟩ := (hG.bijective W).2 y
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨v, z, e⟩ := ha
    obtain ⟨v', z', e'⟩ := hb
    refine ⟨v + v', z + z', ?_⟩
    rw [map_add, e, e', G.map_add, Preadditive.comp_add]
    abel
  | single n f =>
    rw [G.polynomialHom_single]
    cases n with
    | zero => exact ⟨f, 0, by simp [End.one_def]⟩
    | succ n => exact ⟨0, (s ^ n : End (G.obj U)) ≫ G.map f, by
        rw [G.map_zero, zero_add, pow_succ, End.mul_def, assoc]⟩

variable [CategoryTheory.IsTriangulated E] [LocallySmall.{w} E]

/-- **The coordinate acts invertibly on the objects with zero restriction to the origin.** -/
theorem actsInvertibly_of_isZero_map (hG : G.PolynomialAt s)
    (hO : factorsFiniteSums.{w} E (G.obj U))
    (hdet : ∀ Z : E, (∀ (n : ℤ) (x : G.obj U ⟶ Z⟦n⟧), x = 0) → IsZero Z)
    (hv : ∀ m : ℤ, m ≠ 0 → ∀ x : G.obj U ⟶ (G.obj U)⟦m⟧, x = 0)
    (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ U⟦m⟧, f = 0) (hUc : factorsFiniteSums.{w} D U)
    (e : G ⋙ σ ≅ 𝟭 D) (hs : σ.map s = 0) {N : E} (hN : IsZero (σ.obj N)) :
    actsInvertibly s N := by
  obtain ⟨Co, q, δ, hT⟩ := distinguished_cocone_triangle (s : G.obj U ⟶ G.obj U)
  let O := G.obj U
  have hσT := σ.map_distinguished _ hT
  obtain ⟨u₀, hu₀⟩ := Triangle.coyoneda_exact₁ _ hσT (𝟙 ((σ.obj O)⟦(1 : ℤ)⟧)) (by
    change 𝟙 _ ≫ (σ.map s)⟦(1 : ℤ)⟧' = 0
    rw [hs, Functor.map_zero, comp_zero])
  let u : σ.obj (O⟦(1 : ℤ)⟧) ⟶ σ.obj Co := (σ.commShiftIso (1 : ℤ)).hom.app O ≫ u₀
  have hu : u ≫ σ.map δ = 𝟙 _ := by
    rw [← cancel_mono ((σ.commShiftIso (1 : ℤ)).hom.app O), id_comp, assoc]
    exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) hu₀.symm).trans (comp_id _))
  have hCo : factorsFiniteSums.{w} E Co :=
    (factorsFiniteSums.{w} E).ext_of_isTriangulatedClosed₃ _ hT hO hO
  have hV : factorsFiniteSums.{w} D (σ.obj (O⟦(1 : ℤ)⟧)) :=
    (factorsFiniteSums.{w} D).prop_of_iso (((σ.commShiftIso (1 : ℤ)).app O).trans
      ((shiftFunctor D (1 : ℤ)).mapIso (e.app U))).symm
      ((factorsFiniteSums.{w} D).le_shift (1 : ℤ) _ hUc)
  have hσ : ∀ a : U ⟶ U, σ.map (G.map a) = e.hom.app U ≫ a ≫ e.inv.app U := fun a => by
    rw [← assoc]
    exact ((congrArg (· ≫ _) (e.hom.naturality a).symm).trans ((assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (e.hom_inv_id_app U)).trans (comp_id _)))).symm
  have hqs : ∀ (m : ℤ) (x : O ⟶ O⟦m⟧), (s : O ⟶ O) ≫ x = 0 → x = 0 := fun m x hx => by
    rcases eq_or_ne m 0 with rfl | hm
    · rw [← cancel_mono ((shiftFunctorZero E ℤ).hom.app O), zero_comp]
      refine eq_zero_of_comp_eq_zero hG ?_
      rw [← assoc]
      exact (congrArg (· ≫ _) hx).trans zero_comp
    · exact hv m hm x
  have gen : sectionBijective σ u O := fun m => by
    have hfac : ∀ c : Co ⟶ O⟦m⟧, ∃ w : O⟦(1 : ℤ)⟧ ⟶ O⟦m⟧, c = δ ≫ w := fun c =>
      Triangle.yoneda_exact₃ _ hT c (hqs m _ ((assoc _ _ _).symm.trans
        ((congrArg (· ≫ c) (comp_distTriang_mor_zero₁₂ _ hT)).trans zero_comp)))
    rcases eq_or_ne m 1 with rfl | hm
    · refine ⟨fun c c' h => sub_eq_zero.1 ?_, fun k => ?_⟩
      · have h₀ : u ≫ σ.map (c - c') = 0 := by
          rw [σ.map_sub, Preadditive.comp_sub]
          exact sub_eq_zero.2 h
        obtain ⟨w, hw⟩ := hfac (c - c')
        rw [hw, σ.map_comp, reassoc_of% hu] at h₀
        obtain ⟨y, rfl⟩ := (shiftFunctor E (1 : ℤ)).map_surjective w
        have hy : σ.map y = 0 := (shiftFunctor D (1 : ℤ)).map_injective (by
          rw [Functor.map_zero, ← cancel_epi ((σ.commShiftIso (1 : ℤ)).hom.app O), comp_zero]
          exact ((σ.commShiftIso (1 : ℤ)).hom.naturality y).symm.trans
            ((congrArg (· ≫ _) h₀).trans zero_comp))
        obtain ⟨a, y', rfl⟩ : ∃ (a : U ⟶ U) (y' : O ⟶ O), y = G.map a + (s : O ⟶ O) ≫ y' :=
          exists_eq_map_add hG y
        have ha : a = 0 := by
          rw [σ.map_add, σ.map_comp, hs, zero_comp, add_zero, hσ] at hy
          exact (cancel_mono (e.inv.app U)).1 ((cancel_epi (e.hom.app U)).1
            (hy.trans (by simp)))
        have hds : δ ≫ (s : O ⟶ O)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
        rw [hw, ha, G.map_zero, zero_add, Functor.map_comp, reassoc_of% hds, zero_comp]
      · obtain ⟨a, rfl⟩ : ∃ a : U ⟶ U, σ.map ((shiftFunctor E (1 : ℤ)).map (G.map a)) = k := by
          obtain ⟨z, hz⟩ := (shiftFunctor D (1 : ℤ)).map_surjective
            ((σ.commShiftIso (1 : ℤ)).inv.app O ≫ k ≫ (σ.commShiftIso (1 : ℤ)).hom.app O)
          refine ⟨e.inv.app U ≫ z ≫ e.hom.app U,
            (cancel_mono ((σ.commShiftIso (1 : ℤ)).hom.app O)).1 ?_⟩
          refine ((σ.commShiftIso (1 : ℤ)).hom.naturality _).trans ?_
          change _ ≫ (σ.map (G.map _))⟦(1 : ℤ)⟧' = _
          rw [show σ.map (G.map (e.inv.app U ≫ z ≫ e.hom.app U)) = z from
              (hσ _).trans (by simp; exact comp_id z),
            hz, Iso.hom_inv_id_app_assoc]
        exact ⟨δ ≫ (shiftFunctor E (1 : ℤ)).map (G.map a), by
          change u ≫ σ.map (δ ≫ (shiftFunctor E (1 : ℤ)).map (G.map a)) = _
          rw [σ.map_comp, reassoc_of% hu]⟩
    · have hr : ∀ k : σ.obj (O⟦(1 : ℤ)⟧) ⟶ σ.obj (O⟦m⟧), k = 0 := fun k => by
        rw [← cancel_epi ((σ.commShiftIso (1 : ℤ)).inv.app O),
          ← cancel_mono ((σ.commShiftIso m).hom.app O), comp_zero, zero_comp]
        let i := (shiftFunctor D (1 : ℤ)).mapIso (e.app U)
        let j := (shiftFunctor D m).mapIso (e.app U)
        let w := (shiftFunctorAdd' D (m - 1) 1 m (by omega)).app U
        rw [← cancel_epi i.inv, ← cancel_mono j.hom, comp_zero, zero_comp, ← cancel_mono w.hom,
          zero_comp]
        obtain ⟨g, hg⟩ := (shiftFunctor D (1 : ℤ)).map_surjective
          ((i.inv ≫ ((σ.commShiftIso (1 : ℤ)).inv.app O ≫ k) ≫ (σ.commShiftIso m).hom.app O ≫
            j.hom) ≫ w.hom)
        simp only [assoc] at hg ⊢
        rw [← hg, hU (m - 1) (by omega) g, Functor.map_zero]
      refine ⟨fun c c' _ => ?_, fun k => ⟨0, (hr _).trans (hr k).symm⟩⟩
      have hc : ∀ c : Co ⟶ O⟦m⟧, c = 0 := fun c => by
        obtain ⟨w, rfl⟩ := hfac c
        let i := (shiftFunctorAdd' E (m - 1) 1 m (by omega)).app O
        obtain ⟨y, hy⟩ := (shiftFunctor E (1 : ℤ)).map_surjective (w ≫ i.hom)
        rw [hv (m - 1) (by omega) y, Functor.map_zero] at hy
        have hw : w = 0 := (cancel_mono i.hom).1 (hy.symm.trans zero_comp.symm)
        rw [hw, comp_zero]
      exact (hc c).trans (hc c').symm
  have hcl := isClosedUnderColimitsOfShape_sectionBijective σ u hCo hV
  have hall : sectionBijective σ u N := by
    refine CompactLocalizing.prop_of_compact_generators (sectionBijective σ u)
      (fun _ : PUnit.{w + 1} => O) (fun _ n => ?_) (fun _ => gen) (fun Z hZ => ?_) N
    · exact CompactLocalizing.finitelySupported_of_factorsFiniteSums
        ((factorsFiniteSums.{w} E).le_shift n _ hO)
    · exact hdet Z fun n x => by
        let a := (shiftEquiv' E (-n) n (neg_add_cancel n)).toAdjunction
        exact (a.homEquiv O Z).symm.injective
          ((hZ ⟨⟩ (-n) _).trans (hZ ⟨⟩ (-n) _).symm)
  intro n
  have hK : ∀ (m : ℤ) (c : Co ⟶ N⟦m⟧), c = 0 := fun m c => (hall m).1
    ((IsZero.of_iso ((shiftFunctor D m).map_isZero hN) ((σ.commShiftIso m).app N)).eq_of_tgt _ _)
  refine ⟨fun x x' hxx => sub_eq_zero.1 ?_, fun x => ?_⟩
  · obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hT (x - x') (by
      change (s : O ⟶ O) ≫ (x - x') = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.2 hxx)
    rw [hc, hK n c]
    exact comp_zero
  · obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) x (by
      let i := (shiftFunctorAdd' E n 1 (n + 1) rfl).app N
      let v : Co⟦(-1 : ℤ)⟧ ⟶ O := (Triangle.mk (s : O ⟶ O) q δ).invRotate.mor₁
      change v ≫ x = 0
      refine (shiftFunctor E (1 : ℤ)).map_injective ?_
      rw [Functor.map_zero, ← cancel_epi ((shiftFunctorCompIsoId E (-1 : ℤ) 1
        (neg_add_cancel 1)).inv.app Co), comp_zero, ← cancel_mono i.inv, zero_comp]
      exact hK (n + 1) _)
    exact ⟨y, hy.symm⟩

end LanglandsTheory.LineStep
