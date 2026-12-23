import Canon.Lemmas.InfinityCat.CoreflectionSectionsFinal
import Canon.Lemmas.InfinityCat.KanExtension.PullbackFibreColimit
import Canon.Lemmas.InfinityCat.SectionKan.LowFilling
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Sections on the low part of a pointed stage

Let `p` be a coCartesian fibration, `v` a map to its base of the nerve of the low part over `o`
and `z`, such that the vertices over the zero object are final over the base and coproducts of
two objects exist in the fibre over the object `o` at time `1`.  Then a section on the object at
time `0` extends to a section on the low part whose value on the cospan is a coproduct with the
unit, and such a section is initial over restriction to time `0` (compare Lurie,
*Higher algebra*, Section 3.1.3, and *Higher topos theory*, Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.SectionKan.IsPointedPair.IsFreeOnCospan`: the colimit property.
* `InfinityCat.SectionKan.IsPointedPair.exists_freeOnCospan`: existence.
* `InfinityCat.SectionKan.IsPointedPair.isInitialOver_restrict`: universality.
* `InfinityCat.SectionKan.IsPointedPair.exists_isInitialOver_restrict`: both together.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.SectionKan

variable {X S : SSet.{u}} {B : Type u} [Category.{0} B] {W : MorphismProperty B}
  [W.IsMultiplicative] {o z : B}

/-- The restriction of a section is known from the map it gives. -/
theorem pre_app_eq_of_comp_eq {K K' : SSet.{u}} (a : K ⟶ K') {w : ((ihom K').obj X) _⦋0⦌}
    {w' : ((ihom K).obj X) _⦋0⦌} {s : K' ⟶ X} (hs : (homVertexEquiv K' X).symm w = s)
    (h : a ≫ s = (homVertexEquiv K X).symm w') :
    ((MonoidalClosed.pre a).app X).app _ w = w' :=
  (homVertexEquiv K X).symm.injective
    ((homVertexEquiv_symm_pre_app a w).trans ((congrArg (a ≫ ·) hs).trans h))

namespace IsPointedPair

variable (hP : IsPointedPair W o z) {p : X ⟶ S} {v : nerve (Low W o z) ⟶ S}

/-- A map on the low part over `v` is free on the cospan when its value there is a colimit cone
over the pullback of `p` to the cospan. -/
def IsFreeOnCospan (p : X ⟶ S) (v : nerve (Low W o z) ⟶ S) (s : nerve (Low W o z) ⟶ X) : Prop :=
  ∀ h, NerveCone.IsColimitOver (pullback.snd p (nerveMap hP.cospan ≫ v))
    (pullback.lift (nerveMap hP.cospan ≫ s) (𝟙 _) h)

/-- The point of the standard `0`-simplex. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- **A section at time `0` extends to one that is free on the cospan.** -/
theorem exists_freeOnCospan (hp : IsCoCartesianFibration p)
    (hfin : ∀ (a : Low W o z), IsLowZero W a →
      ∀ x : X _⦋0⦌, p.app _ x = v.app (op ⦋0⦌) (nerveEquiv.symm a) → IsFinalOver p x)
    (hzero : ∃ x : X _⦋0⦌,
      p.app _ x = v.app (op ⦋0⦌) (nerveEquiv.symm (hP.cospan.obj (.left .unit))))
    (hcol : ∀ d : nerve LowEnd.{u} ⟶ (fibre p ((nerveMap hP.cospan ≫ v).app (op ⦋0⦌)
        (nerveEquiv.symm (Join.right 0))) : SSet.{u}),
      ∃ F, nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F = d ∧
        NerveCone.IsColimitOver (terminal.from _) F)
    (a : nerve (Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W))) ⟶ X)
    (ha : a ≫ p = nerveMap (lowBottom W o z) ≫ v) :
    ∃ s : nerve (Low W o z) ⟶ X, s ≫ p = v ∧ nerveMap (lowBottom W o z) ≫ s = a ∧
      hP.IsFreeOnCospan p v s := by
  obtain ⟨z₀, hz₀⟩ := hzero
  have := hp.1
  let c : nerve (Join LowEnd.{u} (Fin 1)) ⟶ nerve (Low W o z) := nerveMap hP.cospan
  let L : nerve LowEnd.{u} ⟶ nerve (Join LowEnd.{u} (Fin 1)) := nerveMap (Join.inclLeft _ _)
  let b₀ := (nerveEquiv.symm hP.bottomObj :
    (nerve (Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W)))) _⦋0⦌)
  -- the diagram
  let F : LowEnd.{u} → ((Δ[0] : SSet.{u}) ⟶ X) := fun e ↦
    match e with
    | .atZero => const (a.app _ b₀)
    | .unit => const z₀
  let d : nerve LowEnd.{u} ⟶ pullback p (c ≫ v) :=
    pullback.lift (lift (𝟙 _) (const pt) ≫ endsDesc F) L (by
      have e : endsDesc F ≫ p = fst _ _ ≫ L ≫ c ≫ v := ends_hom_ext fun e ↦ by
        rw [reassoc_of% lift_endsDesc F e, lift_fst_assoc]
        refine Eq.trans ?_ (const_comp _ _).symm
        cases e
        · refine (const_comp _ _).trans (congrArg SSet.const ?_)
          exact (congrArg (fun φ ↦ φ.app (op ⦋0⦌) b₀) ha).trans
            (congrArg (v.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
        · exact (const_comp _ _).trans (congrArg SSet.const
            (hz₀.trans (congrArg (v.app _) (ComposableArrows.ext₀ rfl))))
      rw [Category.assoc, e, lift_fst_assoc, Category.id_comp])
  have hq : IsCoCartesianFibration (pullback.snd p (c ≫ v)) :=
    IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hp
  -- its colimit cone
  obtain ⟨G, hGd, hGq, hG⟩ := NerveCone.exists_isColimitOver.{0, u} hq (𝟭 _) d
    (pullback.lift_snd _ _ _) fun d₁ hd₁ ↦ by
      let r : (nerve (Join LowEnd.{u} (Fin 1))) _⦋0⦌ := nerveEquiv.symm (Join.right 0)
      obtain ⟨F₁, hF₁, hcolim⟩ := hcol (Subcomplex.lift (d₁ ≫ pullback.fst p (c ≫ v))
        (range_le_fibre _ _ _ (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, hd₁]
          exact const_comp _ _)))
      refine ⟨pullback.lift (F₁ ≫ (fibre p _).ι) (const r)
        (by rw [Category.assoc, fibre_ι_comp, comp_const]; exact (const_comp _ _).symm),
        pullback.lift_snd _ _ _, ?_,
        NerveCone.isColimitOver_pullback_snd (c ≫ v) hp (fun t φ ↦ ?_) hcolim⟩
      · refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hF₁, Subcomplex.lift_ι]
        · rw [Category.assoc, pullback.lift_snd, comp_const]
          exact hd₁.symm
      · rcases t with t | t
        · exact (Join.false_of_right_to_left φ).elim
        · obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact congrArg Arrow.mk (Subsingleton.elim _ _)
  let G₁ := G ≫ pullback.fst p (c ≫ v)
  have hG₁p : G₁ ≫ p = c ≫ v := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hGq]
    rfl
  -- the extension to the low part
  have hcinj := fun d ↦ nerveMap_app_injective hP.cospan hP.cospan_obj_injective d
  have : Mono c :=
    have := fun d ↦ (mono_iff_injective (c.app d)).2 (hcinj d)
    NatTrans.mono_of_mono_app _
  let C : (Δ[0] : SSet.{u}).Subcomplex := ⊥
  let A₀ := (NullSplit.leading (IsLowZero W (o := o) (z := z))).unionProd C
  let f : (A₀ : SSet.{u}) ⟶ X := Subcomplex.lift (A₀.ι ≫ fst _ _) (by
      rintro n _ ⟨y, rfl⟩
      rcases (Subcomplex.mem_unionProd_iff _ C y.1).1 y.2 with h | h
      · exact h.elim
      · exact hP.range_cospan.ge n h) ≫ inv (Subcomplex.toRange c) ≫ G₁
  obtain ⟨E, hE, hEp⟩ := NullSplit.exists_extension hP.splits C (fst _ _ ≫ v) f
    (by
      change (_ ≫ inv _ ≫ G₁) ≫ p = _
      rw [Category.assoc, Category.assoc, hG₁p, ← Subcomplex.toRange_ι_assoc c,
        IsIso.inv_hom_id_assoc]
      rfl)
    fun b hb x hx ↦ hfin _ hb x (hx.trans (congrArg (v.app _) (ComposableArrows.ext₀ rfl)))
  let s : nerve (Low W o z) ⟶ X := lift (𝟙 _) (const pt) ≫ E
  have hs : c ≫ s = G₁ := by
    ext n y
    have hy : ((c.app n y, (const pt : nerve (Low W o z) ⟶ _).app n (c.app n y)) :
        (nerve (Low W o z) ⊗ Δ[0] : SSet.{u}).obj n) ∈ A₀.obj n :=
      (Subcomplex.mem_unionProd_iff _ C _).2 (Or.inr (hP.range_cospan.le n ⟨y, rfl⟩))
    refine (congrArg (fun φ ↦ φ.app n ⟨_, hy⟩) hE).trans ?_
    exact congrArg (fun φ : _ ⟶ X ↦ φ.app n y) (IsIso.hom_inv_id_assoc (Subcomplex.toRange c) G₁)
  refine ⟨s, by rw [Category.assoc, hEp, lift_fst_assoc, Category.id_comp], ?_, fun h ↦ ?_⟩
  · ext ⟨⟨m⟩⟩ y
    obtain rfl := hP.bottom_chain y
    let e : ComposableArrows LowEnd.{u} m := (Functor.const _).obj LowEnd.atZero
    refine (congrArg (s.app (op ⦋m⦌)) (hP.const_lowBottom m)).trans ?_
    refine (congrArg (fun φ ↦ φ.app (op ⦋m⦌) (e ⋙ Join.inclLeft _ _ : ComposableArrows _ m))
      hs).trans ?_
    refine (congrArg (fun φ : _ ⟶ X ↦ φ.app (op ⦋m⦌) e)
      (((reassoc_of% hGd) (pullback.fst p (c ≫ v))).trans (pullback.lift_fst _ _ _))).trans ?_
    change X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op (a.app (op ⦋0⦌) b₀) = _
    refine Eq.trans ?_ (congrArg (a.app (op ⦋m⦌)) (CategoryTheory.Functor.ext (fun _ ↦ rfl)
      fun _ _ _ ↦ Subsingleton.elim _ _ :
        (nerve _).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op b₀ =
          ((Functor.const (Fin (m + 1))).obj hP.bottomObj : ComposableArrows _ m)))
    exact (NatTrans.naturality_apply (Y := op ⦋m⦌) (X := op ⦋0⦌) a _ b₀).symm
  · refine (congrArg (NerveCone.IsColimitOver _) ?_).mpr hG
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, hs]
    · rw [pullback.lift_snd, hGq]
      rfl

variable {D : Type u} [Category.{0} D] {p : X ⟶ nerve D} {v : nerve (Low W o z) ⟶ nerve D}

variable {Q : Set (((ihom
    (nerve (Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W))))).obj X)
      _⦋0⦌)}
  {P : Set (((ihom (nerve (Low W o z))).obj X) _⦋0⦌)}

/-- Restriction of sections on the low part to time `0`. -/
abbrev restrictLow (hPQ : ∀ s ∈ P, (sections p v).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre (nerveMap (lowBottom W o z))).app X).app _ s ∈ Q) :
    (fullSections p v P : SSet.{u}) ⟶
      (fullSections p (nerveMap (lowBottom W o z) ≫ v) Q : SSet.{u}) :=
  restrict (nerveMap (lowBottom W o z)) rfl hPQ

/-- **A section that is free on the cospan is initial over restriction to time `0`.** -/
theorem isInitialOver_restrict [InnerFibration p]
    (hfin : ∀ (a : Low W o z), IsLowZero W a →
      ∀ x : X _⦋0⦌, p.app _ x = v.app (op ⦋0⦌) (nerveEquiv.symm a) → IsFinalOver p x)
    (hPQ : ∀ s ∈ P, (sections p v).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre (nerveMap (lowBottom W o z))).app X).app _ s ∈ Q)
    (s : (fullSections p v P : SSet.{u}) _⦋0⦌)
    (hs : hP.IsFreeOnCospan p v ((homVertexEquiv _ X).symm s.1)) :
    IsInitialOver (restrictLow hPQ) s := by
  intro n σ τ hστ hσ
  let a := nerveMap (lowBottom W o z)
  let σ' := σ ≫ (fullSections p v P).ι
  let τ' := τ ≫ (fullSections p (a ≫ v) Q).ι
  have hσ' : MonoidalClosed.uncurry σ' ≫ p = fst _ _ ≫ v := by
    have e := uncurry_sections_comp (π := p) (u := v)
      (σ ≫ Subcomplex.homOfLE (inf_le_left : fullSections p v P ≤ sections p v))
    rwa [Category.assoc, Subcomplex.homOfLE_ι] at e
  have hτ' : MonoidalClosed.uncurry τ' ≫ p = fst _ _ ≫ a ≫ v := by
    have e := uncurry_sections_comp (π := p) (u := a ≫ v)
      (τ ≫ Subcomplex.homOfLE (inf_le_left : fullSections p (a ≫ v) Q ≤ sections p (a ≫ v)))
    rwa [Category.assoc, Subcomplex.homOfLE_ι] at e
  have hc : a ▷ _ ≫ MonoidalClosed.uncurry σ' = _ ◁ ∂Δ[n + 1].ι ≫ MonoidalClosed.uncurry τ' := by
    rw [← uncurry_pre, ← MonoidalClosed.uncurry_natural_left]
    refine congrArg MonoidalClosed.uncurry ?_
    simp only [σ', τ', a, Category.assoc]
    rw [← restrict_ι (nerveMap (lowBottom W o z)) rfl hPQ, reassoc_of% hστ]
  have hv₀ : lift (𝟙 _) (const (boundaryVertex n 0)) ≫ MonoidalClosed.uncurry σ' =
      (homVertexEquiv _ X).symm s.1 :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry σ' _).symm.trans
      (congrArg (fun m : (fullSections p v P : SSet.{u}) _⦋0⦌ ↦ (homVertexEquiv _ X).symm m.1) hσ)
  obtain ⟨G, hGP, hGQ, hGp⟩ := hP.exists_filling v hfin _ _ hσ' hτ' hc (fun h ↦
    (congrArg (NerveCone.IsColimitOver _) (pullback.hom_ext
      (by rw [pullback.lift_fst, pullback.lift_fst, hv₀])
      (by rw [pullback.lift_snd, pullback.lift_snd]))).mpr
        (hs (by rwa [← hv₀])))
  obtain ⟨g, hg⟩ := exists_hom_sections G hGp
  let g' := g ≫ (sections p v).ι
  have hgσ : ∂Δ[n + 1].ι ≫ g' = σ' := MonoidalClosed.uncurry_injective (by
    rw [MonoidalClosed.uncurry_natural_left, hg, hGP])
  let l : (Δ[n + 1] : SSet.{u}) ⟶ (fullSections p v P : SSet.{u}) :=
    Subcomplex.lift g' (le_inf (by rintro d _ ⟨x, rfl⟩; exact (g.app d x).2)
      (range_le_fullSubcomplex _ fun y ↦ by
        have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
          rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
          exact Set.mem_univ _
        rw [show g'.app _ y = σ'.app _ ⟨y, hy⟩ from congrArg (fun φ ↦ φ.app _ ⟨y, hy⟩) hgσ]
        exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2.2))
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono (fullSections p v P).ι, Category.assoc, Subcomplex.lift_ι]
    exact hgσ
  · rw [← cancel_mono (fullSections p (a ≫ v) Q).ι, Category.assoc, restrict_ι,
      Subcomplex.lift_ι_assoc]
    refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_pre, hg, hGQ]

/-- **Sections at time `0` have extensions to the low part that are initial over restriction.** -/
theorem exists_isInitialOver_restrict (hp : IsCoCartesianFibration p)
    (hfin : ∀ (a : Low W o z), IsLowZero W a →
      ∀ x : X _⦋0⦌, p.app _ x = v.app (op ⦋0⦌) (nerveEquiv.symm a) → IsFinalOver p x)
    (hzero : ∃ x : X _⦋0⦌,
      p.app _ x = v.app (op ⦋0⦌) (nerveEquiv.symm (hP.cospan.obj (.left .unit))))
    (hcol : ∀ d : nerve LowEnd.{u} ⟶ (fibre p ((nerveMap hP.cospan ≫ v).app (op ⦋0⦌)
        (nerveEquiv.symm (Join.right 0))) : SSet.{u}),
      ∃ F, nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F = d ∧
        NerveCone.IsColimitOver (terminal.from _) F)
    (hsec : ∀ s : nerve (Low W o z) ⟶ X, s ≫ p = v → homVertexEquiv _ X s ∈ P)
    (hPQ : ∀ s ∈ P, (sections p v).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre (nerveMap (lowBottom W o z))).app X).app _ s ∈ Q)
    (a : (fullSections p (nerveMap (lowBottom W o z) ≫ v) Q : SSet.{u}) _⦋0⦌) :
    ∃ m, (restrictLow hPQ).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictLow hPQ) m ∧
        hP.IsFreeOnCospan p v ((homVertexEquiv _ X).symm m.1) := by
  have := hp.1
  let i := Subcomplex.homOfLE (inf_le_left : fullSections p (nerveMap (lowBottom W o z) ≫ v) Q ≤
    sections p (nerveMap (lowBottom W o z) ≫ v))
  have ha := sections_vertex_comp (i.app _ a)
  obtain ⟨s, hsp, hsa, hsc⟩ := hP.exists_freeOnCospan hp hfin hzero hcol _ ha
  obtain ⟨g, hg⟩ := exists_hom_sections (T := Δ[0]) (fst _ _ ≫ s)
    (by rw [Category.assoc, hsp])
  have hgs : (homVertexEquiv _ X).symm (g.app _ pt).1 = s := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ (sections p v).ι) pt).trans ?_
    rw [hg, lift_fst_assoc, Category.id_comp]
  have hmem : (g.app _ pt).1 ∈ P := by
    rw [← Equiv.apply_symm_apply (homVertexEquiv _ X) (g.app _ pt).1, hgs]
    exact hsec s hsp
  let m : (fullSections p v P : SSet.{u}) _⦋0⦌ :=
    ⟨(g.app _ pt).1, (g.app _ pt).2, (vertex_mem_fullSubcomplex_iff _).2 hmem⟩
  have hfree : hP.IsFreeOnCospan p v ((homVertexEquiv _ X).symm m.1) :=
    (congrArg (hP.IsFreeOnCospan p v) hgs).mpr hsc
  refine ⟨m, Subtype.ext ?_, hP.isInitialOver_restrict hfin hPQ m hfree, hfree⟩
  refine (congrArg (fun φ : (fullSections p v P : SSet.{u}) ⟶ _ ↦ φ.app (op ⦋0⦌) m)
    (restrict_ι (u := nerveMap (lowBottom W o z) ≫ v) _ rfl hPQ)).trans ?_
  exact pre_app_eq_of_comp_eq (nerveMap (lowBottom W o z)) hgs hsa

end IsPointedPair

end InfinityCat.SectionKan
