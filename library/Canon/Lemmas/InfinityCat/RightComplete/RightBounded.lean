import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.InfinityCat.RightComplete.CoverFunctor
import Canon.Lemmas.InfinityCat.Stable.Powers
import Canon.Lemmas.InfinityCat.TStructureRestrict

/-!
# Right bounded objects

An object of a stable infinity-category with a t-structure is right bounded when it has degree at
least `n` for some `n`.  The right bounded objects span a stable full subcategory, which inherits
the t-structure.  It is right complete only if every object of the whole category has covers with a
common bound.

See more: Lurie, *Higher algebra*, Section 1.2.1.

## Main results

* `InfinityCat.isTStructure_rightBounded`: the t-structure on the right bounded objects.
* `InfinityCat.exists_forall_mem_connectiveFrom`: the common bound.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Pretriangulated InfinityFoundations

namespace InfinityCat

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)

variable (C P) in
/-- The right bounded objects for a connective part `P`: those of degree at least `n` for some
`n`. -/
def rightBounded : Set (C _⦋0⦌) :=
  {x | ∃ n, x ∈ connectiveFrom C P n}

include h

/-- The right bounded objects contain the zero objects and are closed under isomorphisms, cofibres
and fibres. -/
theorem rightBounded_closed : (∃ v ∈ rightBounded C P, IsZeroVertex C v) ∧
    (∀ {x y : C _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ rightBounded C P → y ∈ rightBounded C P) ∧
    (∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ rightBounded C P →
      z.app _ (unitSquareVertex 1 0) ∈ rightBounded C P →
      z.app _ (unitSquareVertex 1 1) ∈ rightBounded C P) ∧
    ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ rightBounded C P →
      z.app _ (unitSquareVertex 1 1) ∈ rightBounded C P →
      z.app _ (unitSquareVertex 0 0) ∈ rightBounded C P := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have hadd := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨t, hP, -⟩ := h.exists_homotopy_tStructure (φ := suspensionShiftIso hC) fun T => Iff.rfl
  obtain rfl : {x | t.le 0 (hoObj x)} = P := Set.ext hP
  have key (x : C _⦋0⦌) : x ∈ rightBounded C {x | t.le 0 (hoObj x)} ↔ t.minus (hoObj x) := by
    refine ⟨fun ⟨n, hn⟩ => ⟨-n, ⟨?_⟩⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩
    · rwa [← neg_neg n, connectiveFrom_neg_le_eq (suspensionShiftIso hC) hC t (-n)] at hn
    · rw [connectiveFrom_neg_le_eq (suspensionShiftIso hC) hC t n]
      exact hn.le
  have tri (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (h₁ : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
      (h₂ : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
      ∃ T ∈ distTriang (hoFunctor.obj C), T.obj₁ = hoObj (z.app _ (unitSquareVertex 0 0)) ∧
        T.obj₂ = hoObj (z.app _ (unitSquareVertex 1 0)) ∧
        T.obj₃ = hoObj (z.app _ (unitSquareVertex 1 1)) := by
    obtain ⟨a, b, c, hT⟩ := exists_distTriang_of_isCoexactTriangle (F := diagramVertex z)
      (fun T => Iff.rfl) hC (by
        unfold IsCoexactTriangle squareCorner
        rw [homOfVertex_diagramVertex_eq]
        exact ⟨h₁, h₂⟩)
    exact ⟨_, hT, by simp only [squareCorner, homOfVertex_diagramVertex_eq, Triangle.mk, and_self]⟩
  refine ⟨?_, fun e hx => (key _).2 (t.minus.prop_of_iso e ((key _).1 hx)),
    fun z h₁ h₂ hx hy => ?_, fun z h₁ h₂ hx hy => ?_⟩
  · obtain ⟨v, hv⟩ := hC.exists_zero
    exact ⟨v, (key v).2 (t.minus.prop_of_isZero (isZero_hoObj hv)), hv⟩
  · obtain ⟨T, hT, e₁, e₂, e₃⟩ := tri z h₁ h₂
    exact (key _).2 (e₃ ▸ t.minus.ext_of_isTriangulatedClosed₃ T hT (e₁ ▸ (key _).1 hx)
      (e₂ ▸ (key _).1 hy))
  · obtain ⟨T, hT, e₁, e₂, e₃⟩ := tri z h₁ ((hC.pullback_iff_pushout _ _ h₁).1 h₂)
    exact (key _).2 (e₁ ▸ t.minus.ext_of_isTriangulatedClosed₁ T hT (e₂ ▸ (key _).1 hx)
      (e₃ ▸ (key _).1 hy))

/-- **The right bounded objects inherit the t-structure.** -/
theorem isTStructure_rightBounded :
    IsTStructure (fullSubcomplex C (rightBounded C P) : SSet.{u}) {v | v.1 ∈ P} {v | v.1 ∈ Q} := by
  obtain ⟨h₀, hiso, hcof, hfib⟩ := rightBounded_closed h
  exact isTStructure_fullSubcomplex h.isStableCategory h₀ hiso hcof hfib h fun x hx =>
    ⟨0, x, hx, ⟨Iso.refl _⟩⟩

/-- The degrees of a right bounded object are those in the whole category. -/
theorem mem_connectiveFrom_rightBounded_iff (n : ℤ)
    {v : (fullSubcomplex C (rightBounded C P) : SSet.{u}) _⦋0⦌} :
    v ∈ connectiveFrom (fullSubcomplex C (rightBounded C P) : SSet.{u}) {v | v.1 ∈ P} n ↔
      v.1 ∈ connectiveFrom C P n := by
  obtain ⟨h₀, hiso, hcof, -⟩ := rightBounded_closed h
  have hs {y : (fullSubcomplex C (rightBounded C P) : SSet.{u}) _⦋0⦌} :=
    isShift_fullSubcomplex_iff h.isStableCategory h₀ hiso hcof n (x := y) (y := v)
  exact ⟨fun ⟨y, hy, hyv⟩ => ⟨y.1, hy, hs.1 hyv⟩, fun ⟨y, hy, hyv⟩ =>
    ⟨⟨y, (vertex_mem_fullSubcomplex_iff y).2 ⟨0, y, hy, ⟨Iso.refl _⟩⟩⟩, hy, hs.2 hyv⟩⟩

/-- The covers of a right bounded object are those in the whole category. -/
theorem isTruncationEdge_rightBounded_iff (k : ℤ)
    {x y : (fullSubcomplex C (rightBounded C P) : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    IsTruncationEdge (fullSubcomplex C (rightBounded C P) : SSet.{u}) {v | v.1 ∈ P} {v | v.1 ∈ Q} k
        (yonedaEquiv.symm e.edge) ↔
      IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge.1) := by
  have := h.isStableCategory.quasicategory
  let ι := (fullSubcomplex C (rightBounded C P)).ι
  have key {w : (fullSubcomplex C (rightBounded C P) : SSet.{u}) _⦋0⦌} :
      (Function.Bijective fun g : hoObj w ⟶ hoObj x =>
        g ≫ (Truncated.HomotopyCategory.homMk e.toTruncated : hoObj x ⟶ hoObj y)) ↔
      Function.Bijective fun g : hoObj w.1 ⟶ hoObj x.1 =>
        g ≫ (Truncated.HomotopyCategory.homMk (e.map ι).toTruncated : hoObj x.1 ⟶ hoObj y.1) :=
    ((bijective_map_ι_fullSubcomplex w y).of_comp_iff' _).symm.trans
      ((iff_of_eq (congrArg Function.Bijective (funext fun g =>
        (hoFunctor.map ι).toFunctor.map_comp g _))).trans
          (Function.Bijective.of_comp_iff _ (bijective_map_ι_fullSubcomplex w x)))
  refine (isTruncationEdge_iff_bijective (isTStructure_rightBounded h) k e).trans
    (Iff.trans ?_ (isTruncationEdge_iff_bijective h k (e.map ι)).symm)
  refine and_congr (mem_connectiveFrom_rightBounded_iff h _) ⟨fun H w hw => ?_, fun H w hw => ?_⟩
  · exact key.1 (H ⟨w, (vertex_mem_fullSubcomplex_iff w).2 ⟨_, hw⟩⟩
      ((mem_connectiveFrom_rightBounded_iff h _).2 hw))
  · exact key.2 (H w.1 ((mem_connectiveFrom_rightBounded_iff h _).1 hw))

/-- A right bounded object of arbitrarily low degree is zero. -/
theorem isZeroVertex_rightBounded {x : (fullSubcomplex C (rightBounded C P) : SSet.{u}) _⦋0⦌}
    (hx : ∀ n, x ∈ coconnectiveUpTo (fullSubcomplex C (rightBounded C P) : SSet.{u})
      {v | v.1 ∈ Q} n) : IsZeroVertex _ x := by
  have hD := isTStructure_rightBounded h
  obtain ⟨n, hn⟩ := (vertex_mem_fullSubcomplex_iff _).1 x.2
  refine isZeroVertex_of_subsingleton hD.isStableCategory
    ((SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff hD (n - 1) x).1 (hx _) x ?_)
  rwa [sub_add_cancel, mem_connectiveFrom_rightBounded_iff h]

/-- Every object has a tower of covers. -/
theorem exists_tower (x : C _⦋0⦌) : ∃ T : nerve (ULift.{u} ℤ) ⟶ C,
    diagramVertex T ∈ (rightCompletion C P Q).obj (op ⦋0⦌) ∧ ∀ k : ℤ,
      ∃ e : Edge (T.app _ (nerveEquiv.symm (ULift.up k))) x,
        IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge) := by
  obtain ⟨F, hF⟩ := exists_isCoverFunctor h
  refine ⟨homOfVertex (F.app _ x).1, ?_, fun k => ?_⟩
  · rw [diagramVertex_homOfVertex_eq]
    exact (F.app _ x).2
  · obtain ⟨e, he⟩ := hF.exists_edge x (nerveEquiv.symm (ULift.up k))
    exact ⟨e.ofEq (evalAt_app_eq_homOfVertex_app _ _) rfl, he⟩

/-- Any two covers of an object in the same degree are isomorphic. -/
theorem IsTruncationEdge.nonempty_iso {k : ℤ} {x y y' : C _⦋0⦌} {e : Edge y x} {e' : Edge y' x}
    (he : IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge))
    (he' : IsTruncationEdge C P Q k (yonedaEquiv.symm e'.edge)) :
    Nonempty (hoObj y ≅ hoObj y') := by
  rw [isTruncationEdge_iff_bijective h] at he he'
  obtain ⟨f, hf⟩ := (he.2 _ he'.1).2 (Truncated.HomotopyCategory.homMk e'.toTruncated)
  obtain ⟨g, hg⟩ := (he'.2 _ he.1).2 (Truncated.HomotopyCategory.homMk e.toTruncated)
  exact ⟨g, f, (he.2 _ he.1).1 (((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) hf).trans hg)).trans (Category.id_comp _).symm),
    (he'.2 _ he'.1).1 (((Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) hg).trans hf)).trans (Category.id_comp _).symm)⟩

/-- The identity of an object of degree at least `-k` is a cover. -/
theorem isTruncationEdge_id {k : ℤ} {x : C _⦋0⦌} (hx : x ∈ connectiveFrom C P (-k)) :
    IsTruncationEdge C P Q k (yonedaEquiv.symm (Edge.id x).edge) := by
  refine (isTruncationEdge_iff_bijective h k _).2 ⟨hx, fun w _ => ?_⟩
  convert Function.bijective_id with g
  exact (congrArg (g ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- **The right bounded objects are seldom right complete**: if every tower of right bounded
objects consists of the covers of one, then the covers of each object of the whole category have a
common bound. -/
theorem exists_forall_mem_connectiveFrom
    (H : ∀ T : nerve (ULift.{u} ℤ) ⟶ (fullSubcomplex C (rightBounded C P) : SSet.{u}),
      diagramVertex T ∈ (rightCompletion (fullSubcomplex C (rightBounded C P) : SSet.{u})
        {v | v.1 ∈ P} {v | v.1 ∈ Q}).obj (op ⦋0⦌) →
      ∃ x, ∀ k : ℤ, ∃ e : Edge (T.app _ (nerveEquiv.symm (ULift.up k))) x,
        IsTruncationEdge (fullSubcomplex C (rightBounded C P) : SSet.{u})
          {v | v.1 ∈ P} {v | v.1 ∈ Q} k (yonedaEquiv.symm e.edge)) (x : C _⦋0⦌) :
    ∃ n : ℤ, ∀ (k : ℤ) (y : C _⦋0⦌) (e : Edge y x),
      IsTruncationEdge C P Q k (yonedaEquiv.symm e.edge) → y ∈ connectiveFrom C P n := by
  obtain ⟨T, hT, hTx⟩ := exists_tower h x
  have hi := isFullInclusion_infinityCat_fullSubcomplex (rightBounded C P)
  obtain ⟨T', rfl⟩ := hi.exists_lift T fun k => by
    obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨e, he⟩ := hTx k.down
    exact ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2
      ⟨_, ((isTruncationEdge_iff_bijective h _ e).1 he).1⟩⟩, rfl⟩
  obtain ⟨x', hx'⟩ := H T' ((vertex_mem_fullSubcomplex_iff _).2 fun k l hkl => by
    have hkl' := (vertex_mem_fullSubcomplex_iff _).1 hT k l hkl
    rw [homOfVertex_diagramVertex_eq, orderEdge_comp] at hkl' ⊢
    exact (isTruncationEdge_rightBounded_iff h k ((nerve.edgeMk (homOfLE _)).map T')).2 hkl')
  obtain ⟨n, hn⟩ := (vertex_mem_fullSubcomplex_iff _).1 x'.2
  have ht (m : ℤ) := FurtherTheory.isTStructure_degree h m
  refine ⟨n, fun k y e he => ?_⟩
  obtain ⟨e₁, he₁⟩ := hTx k
  obtain ⟨e₂, he₂⟩ := hx' k
  refine (ht n).connective_of_iso (he₁.nonempty_iso h he) ?_
  obtain hk | hk := le_total n (-k)
  · exact SatakeTheory.DerivedFoundations.connectiveFrom_antitone h hk
      ((isTruncationEdge_iff_bijective h _ e₁).1 he₁).1
  · exact (ht n).connective_of_iso ((isTruncationEdge_id h
      (SatakeTheory.DerivedFoundations.connectiveFrom_antitone h hk hn)).nonempty_iso h
        (e' := e₂.map (fullSubcomplex C (rightBounded C P)).ι)
          ((isTruncationEdge_rightBounded_iff h k e₂).1 he₂)) hn

end InfinityCat
