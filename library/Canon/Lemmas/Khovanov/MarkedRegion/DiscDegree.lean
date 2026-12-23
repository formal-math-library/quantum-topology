/-
Decorated cobordisms of degree zero over the disc, without the embedding.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DegreeRecord
import Canon.Lemmas.Khovanov.MarkedRegion.DiscFunctor

/-!
# Forgetting the embedding over the disc in degree zero

If the region is the closed unit disc, Wehrli's category with quantum gradings over the region is
equivalent to the one of abstract decorated cobordisms.

## Main results

* `Supplements.MarkedRegion.IsDisc.exists_isEquivalence_shiftedEll`
-/

open Set CategoryTheory BarNatan ComparisonTheorems KhovanovB
open ComparisonTheorems.WehrliEmbedded (Records RecordsCurve exists_isSmoothing_nonempty_iso
  injective_exp_angles map_eq_of_iSupIndep shiftedIso smoothing)

noncomputable section

namespace Supplements.MarkedRegion.IsDisc

variable {R : MarkedRegion} {k : ℕ} {p : Fin k → ℂ} {O O' : R.Curve}

/-- The degree of a record is the degree of the decorated cobordism. -/
theorem deg_eq (h : R.IsDisc (range p)) (hp : Function.Injective p) {X Y : Smoothing k}
    {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ} (hX : RecordsCurve p O.carrier X γ)
    (hY : RecordsCurve p O'.carrier Y γ') {S : DecoratedCobordism O O'} {C : DottedCobordism X Y}
    (hC : Records p γ γ' S.surface S.dots C) (m n : ℤ) : S.degree m n = C.deg + n - m := by
  have h1 : R.marked.card = k := by
    rw [← ncard_coe_finset, h.marked_eq, ← image_univ, ncard_image_of_injective _ hp, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 : ((k / 2 : ℕ) : ℚ) = k / 2 := Nat.cast_div_charZero (even_iff_two_dvd.1 X.even)
  rw [hC.deg_eq hp hX hY (h.toEmbedded S).isCobordism S.finite_dots
    (h.toEmbedded S).dots_subset_surface, DecoratedCobordism.degree_eq, h1]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, h2]

variable {F : CobEll R ⥤ Wehrli.CobEll k} {γ : ∀ O, (smoothing (F.obj O)).Loop → Set ℂ}

/-- A decorated cobordism of degree zero is a morphism of degree zero. -/
theorem mk_mem_hom {X Y : R.ShiftedCurve} {S : DecoratedCobordism X.curve Y.curve}
    (hS : S.degree X.shift Y.shift = 0) : Hom.mk S ∈ X.Hom Y :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- Every morphism is a sum of morphisms of the various degrees. -/
theorem iSup_hom (h : R.IsDisc (range p)) (hp : Function.Injective p) (hF : TakesRecords p F γ)
    (X Y : R.ShiftedCurve) :
    ⨆ m : ℤ, ShiftedCurve.Hom ⟨(X.curve, m)⟩ Y = (⊤ : Submodule (ZMod 2) (X.curve ⟶ Y.curve)) := by
  refine top_unique fun f _ => ?_
  induction f using Hom.induction with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | mk S =>
    obtain ⟨C, hC, -⟩ := hF.2 _ _ S
    refine Submodule.mem_iSup_of_mem (C.deg + Y.shift)
      (mk_mem_hom (X := ⟨(X.curve, C.deg + Y.shift)⟩)
        ((h.deg_eq hp (hF.1 _) (hF.1 _) hC _ _).trans ?_))
    push_cast [ShiftedCurve.shift]
    ring

variable [F.Additive] [F.Linear (ZMod 2)]

/-- A functor that takes decorated cobordisms to their records keeps the degree. -/
theorem map_mem_homogeneous (h : R.IsDisc (range p)) (hp : Function.Injective p)
    (hF : TakesRecords p F γ) {X Y : R.ShiftedCurve} {f : X.curve ⟶ Y.curve} (hf : f ∈ X.Hom Y) :
    F.map f ∈ Wehrli.CobEll.homogeneous (smoothing (F.obj X.curve)) (smoothing (F.obj Y.curve))
      (X.shift - Y.shift) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    obtain ⟨C, hC, e⟩ := hF.2 _ _ S
    refine Submodule.subset_span ⟨C, ?_, e⟩
    rw [h.deg_eq hp (hF.1 _) (hF.1 _) hC] at hS
    have : (C.deg : ℚ) = ((X.shift - Y.shift : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  | zero => rw [F.map_zero]; exact zero_mem _
  | add f g _ _ hf hg => rw [F.map_add]; exact add_mem hf hg
  | smul c f _ hf => rw [F.map_smul]; exact Submodule.smul_mem _ c hf

/-- The restriction to the morphisms of degree zero. -/
def restrict (h : R.IsDisc (range p)) (hp : Function.Injective p) (hF : TakesRecords p F γ) :
    Wehrli.ShiftedEll (.inr R) ⥤ Wehrli.ShiftedEll k where
  obj X := (smoothing (F.obj X.curve), X.shift)
  map f := ⟨F.map f.1, h.map_mem_homogeneous hp hF f.2⟩
  map_id X := Subtype.ext (F.map_id X.curve)
  map_comp f g := Subtype.ext (F.map_comp f.1 g.1)

/-- The restriction is full if the functor is full. -/
theorem full_restrict [F.Full] (h : R.IsDisc (range p)) (hp : Function.Injective p)
    (hF : TakesRecords p F γ) : (h.restrict hp hF).Full where
  map_surjective {X Y} := by
    rintro ⟨g, hg⟩
    have key := map_eq_of_iSupIndep (h.iSup_hom hp hF X Y)
      ((StatementNotions.WehrliGrading.iSupIndep_homogeneous (smoothing (F.obj X.curve))
        (smoothing (F.obj Y.curve))).comp (sub_left_injective (b := Y.shift)))
      (f := F.mapLinearMap (ZMod 2)) F.map_surjective
      (fun m f hf => h.map_mem_homogeneous hp hF (X := ⟨(X.curve, m)⟩) (Y := Y) hf) X.shift
    obtain ⟨f, hf, e⟩ := key.ge hg
    exact ⟨⟨f, hf⟩, Subtype.ext e⟩

/-- The functor that forgets the integers. -/
def forget (R : MarkedRegion) : Wehrli.ShiftedEll (.inr R) ⥤ CobEll R where
  obj X := X.curve
  map f := f.1

/-- **Over the disc the embedding can be forgotten, with quantum gradings.**  The equivalence that
takes every decorated cobordism to its record has a restriction to the morphisms of degree zero,
which is an equivalence. -/
theorem exists_isEquivalence_shiftedEll {θ : Fin k → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) (hp : p = fun i => Complex.exp (θ i * Complex.I))
    (h : R.IsDisc (range p)) :
    ∃ (F : CobEll R ⥤ Wehrli.CobEll k)
      (G : Wehrli.ShiftedEll (.inr R) ⥤ Wehrli.ShiftedEll k),
      F.Additive ∧ F.Linear (ZMod 2) ∧ F.IsEquivalence ∧ (∃ γ, TakesRecords p F γ) ∧
        G ⋙ Wehrli.ShiftedEll.forget k = forget R ⋙ F ∧
        (∀ X : R.ShiftedCurve, (G.obj X).shift = X.shift) ∧
        (∀ (X Y : R.ShiftedCurve) (f g : X.Hom Y),
          @G.map X Y (f + g) = @G.map X Y f + @G.map X Y g) ∧
        G.IsEquivalence := by
  obtain ⟨F, hA, hL, hE, γ, hF⟩ := h.exists_isEquivalence hθ hθ' hp
  subst hp
  obtain ⟨hp, hinj, hside⟩ := injective_exp_angles hθ hθ'
  have := h.full_restrict hinj hF
  have : (h.restrict hinj hF).Faithful :=
    ⟨fun e => Subtype.ext (F.map_injective (congrArg Subtype.val e))⟩
  have : (h.restrict hinj hF).EssSurj := ⟨fun Y => by
    obtain ⟨T, hT, hTX⟩ := exists_isSmoothing_nonempty_iso hp hinj hside Y.smoothing
    obtain ⟨a⟩ := hTX _ _ (hF.1 (h.curve hT))
    exact ⟨⟨(h.curve hT, Y.shift)⟩, ⟨shiftedIso a Y.shift⟩⟩⟩
  exact ⟨F, h.restrict hinj hF, hA, hL, hE, ⟨γ, hF⟩, rfl, fun _ => rfl,
    fun _ _ _ _ => Subtype.ext F.map_add, { }⟩

end Supplements.MarkedRegion.IsDisc

end
