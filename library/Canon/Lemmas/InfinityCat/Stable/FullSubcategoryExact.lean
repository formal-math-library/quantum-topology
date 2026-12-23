import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Exactness of stable full subcategories

A full subcategory of a stable ∞-category that contains the zero objects and is closed under
cofibres and fibres is closed under pushouts: beside a pushout square paste the fibre square of
its left edge, and the outer square is a null pushout square.  So its inclusion is left and right
exact (Lurie, *Higher algebra*, 1.1.3.3 and 1.1.4.1).

## Main results

* `SSet.IsFullInclusion.mem_range_of_isPushoutSquare`: closure under pushouts.
* `SSet.IsFullInclusion.isRightExact`, `SSet.IsFullInclusion.isLeftExact`
* `InfinityCat.isExact_fullSubcomplex_ι`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace SSet.IsFullInclusion

variable {S X : SSet.{u}} [Quasicategory X] {i : S ⟶ X}

/-- The image of a full inclusion closed under cofibres and fibres is closed under pushouts. -/
theorem mem_range_of_isPushoutSquare (hX : IsStableCategory X)
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (m00 : z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (m01 : z.app _ (unitSquareVertex 0 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (m10 : z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌))) :
    z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) := by
  -- the fibre square of the left edge
  obtain ⟨r, hr, hr₀, hrpb⟩ : ∃ r : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      r.app _ (unitSquareEdge 1 0 1 1).edge = z.app _ (unitSquareEdge 0 0 0 1).edge ∧
      IsZeroVertex X (r.app _ (unitSquareVertex 0 1)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map r) ((unitSquareTriangle 1 0).map r) := by
    obtain ⟨x', y'', g', f', g'', h, τ₁, τ₂, hy, hpb⟩ :=
      hX.exists_fiber ((unitSquareEdge 0 0 0 1).map z)
    obtain ⟨w, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hw, -⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂
    refine ⟨w, ?_, hw.symm ▸ hy, (NerveSquare.isPullbackSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map w) (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂).2 hpb⟩
    change _ = ((unitSquareEdge 0 0 0 1).map z).edge
    rw [← τ₂.d₀, ← h₂]
    exact ((unitSquareTriangle 1 0).map w).d₀.symm
  have r10 : r.app _ (unitSquareVertex 1 0) = z.app _ (unitSquareVertex 0 0) :=
    ((unitSquareEdge 1 0 1 1).map r).src_eq.symm.trans ((congrArg (X.δ 1) hr).trans
      ((unitSquareEdge 0 0 0 1).map z).src_eq)
  have r11 : r.app _ (unitSquareVertex 1 1) = z.app _ (unitSquareVertex 0 1) :=
    ((unitSquareEdge 1 0 1 1).map r).tgt_eq.symm.trans ((congrArg (X.δ 0) hr).trans
      ((unitSquareEdge 0 0 0 1).map z).tgt_eq)
  obtain ⟨D, hD₂, hD₀⟩ := exists_rectangle r z (by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (hr.trans ?_))
    · exact congrArg (r.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)))
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := stdSimplex.δ 1 ▷ Δ[1] ≫ D
  have h₂ : ∀ b : Fin 2, s.app _ (unitSquareVertex 0 b) = r.app _ (unitSquareVertex 0 b) :=
    fun b => by
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X =>
        φ.app _ (unitSquareVertex 0 b)) hD₂)
      exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have h₀ : ∀ b : Fin 2, s.app _ (unitSquareVertex 1 b) = z.app _ (unitSquareVertex 1 b) :=
    fun b => by
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X =>
        φ.app _ (unitSquareVertex 1 b)) hD₀)
      exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have hfib' := hfib r hr₀ hrpb (r10.symm ▸ m00) (r11.symm ▸ m01)
  rw [← h₀ 1]
  refine hcof s (by rw [h₂]; exact hr₀) ?_ (by rw [h₂]; exact hfib') (by rw [h₀]; exact m10)
  exact isPushoutSquare_outer
    (hD₂.symm ▸ (isPullbackSquare_iff_isPushoutSquare hX r hr₀).1 hrpb) (hD₀.symm ▸ hpo)

/-- **The inclusion of a stable full subcategory closed under cofibres and fibres is right
exact.** -/
theorem isRightExact [Quasicategory S] (hi : IsFullInclusion i) (hX : IsStableCategory X)
    (hzero : ∀ v, IsZeroVertex X v → v ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌))) :
    SSet.IsRightExact i := by
  have hS := hi.isStableCategory hX hzero hcof hfib
  obtain ⟨v, hv⟩ := hS.exists_zero
  refine isRightExact_of_map_pushoutSquares i (isStronglyInitial_of_isHomInitial hv.1)
    (isStronglyInitial_of_isHomInitial ((hi.isZeroVertex_app_iff hX.exists_zero hzero).2 hv).1)
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hS) _) fun w hw => ?_
  obtain ⟨z, hz, hpo⟩ := exists_pushoutSquare_of_stable hX (squareSpan.ι ≫ w ≫ i)
  have hv' : ∀ a b : Fin 2, (a = 0 ∨ b = 0) →
      z.app _ (unitSquareVertex a b) = i.app _ (w.app _ (unitSquareVertex a b)) := fun a b h => by
    refine congrArg (fun φ : (squareSpan : SSet.{u}) ⟶ X => φ.app _ ⟨unitSquareVertex a b, ?_⟩) hz
    exact h.imp
      (fun e l => by subst e; exact rfl) (fun e l => by subst e; exact rfl)
  obtain ⟨w₀, rfl⟩ := hi.exists_square_lift z fun a b => by
    fin_cases a <;> fin_cases b
    exacts [⟨_, (hv' 0 0 (Or.inl rfl)).symm⟩, ⟨_, (hv' 0 1 (Or.inl rfl)).symm⟩,
      ⟨_, (hv' 1 0 (Or.inr rfl)).symm⟩, mem_range_of_isPushoutSquare hX hcof hfib z hpo
        ⟨_, (hv' 0 0 (Or.inl rfl)).symm⟩ ⟨_, (hv' 0 1 (Or.inl rfl)).symm⟩
        ⟨_, (hv' 1 0 (Or.inr rfl)).symm⟩]
  have hspan : squareSpan.ι ≫ w₀ = squareSpan.ι ≫ w := by
    ext d x
    exact hi.app_injective (congrArg (fun φ : (squareSpan : SSet.{u}) ⟶ X => φ.app d x) hz)
  obtain ⟨E, -, ⟨J⟩⟩ := IsInitialOver.exists_invertible_lift
    (isInitialExtension_squareSpan_of_isPushoutSquare w hw)
    (isInitialExtension_squareSpan_of_isPushoutSquare w₀ (hi.isPushoutSquare_of_comp hpo))
    ((Edge.id (homVertexEquiv _ S (squareSpan.ι ≫ w))).ofEq (pre_app_homVertexEquiv _ _).symm
      ((congrArg _ hspan).symm.trans (pre_app_homVertexEquiv _ _).symm))
    ((Edge.InvStruct.invStructId _).ofEq rfl)
  have hvert : ∀ t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S,
      ((CategoryTheory.ihom _).map i).app _ (homVertexEquiv _ S t) =
        homVertexEquiv _ X (t ≫ i) := fun t => by
    apply Functor.functorHom_ext
    intro Y f
    rfl
  exact isPushoutSquare_of_invertible
    ((E.map ((CategoryTheory.ihom _).map i)).ofEq (hvert w) (hvert w₀))
    ⟨(J.map ((CategoryTheory.ihom _).map i)).ofEq rfl⟩ hpo

/-- **The inclusion of a stable full subcategory closed under cofibres and fibres is left
exact.** -/
theorem isLeftExact [Quasicategory S] (hi : IsFullInclusion i) (hX : IsStableCategory X)
    (hzero : ∀ v, IsZeroVertex X v → v ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)))
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 1 1) ∈ Set.range (i.app (Opposite.op ⦋0⦌)) →
      z.app _ (unitSquareVertex 0 0) ∈ Set.range (i.app (Opposite.op ⦋0⦌))) :
    SSet.IsLeftExact i := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  refine hi.op.isRightExact (isStableCategory_op hX)
    (fun v => mem_range_op_of_isZeroVertex hzero) (mem_range_op_of_isPushoutSquare hfib) ?_
  intro z hz hpb m10 m11
  obtain ⟨u, rfl⟩ : ∃ u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, opSquare u = z :=
    ⟨opSquare z ≫ opFunctorCompOpFunctorIso.hom.app X, by
      ext d ⟨s, t⟩
      refine congrArg (z.app d) (Prod.ext ?_ ?_) <;>
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))⟩
  rw [opSquare_app_vertex] at m10 m11 ⊢
  obtain ⟨s10, e10⟩ := m10
  obtain ⟨s11, e11⟩ := m11
  have hu := isZeroVertex_opSquare.1 hz
  obtain ⟨s, hs⟩ := hcof u hu ((isPushoutSquare_iff_opSquare u).2 hpb)
    ⟨opObjEquiv s11, congrArg opObjEquiv e11⟩ ⟨opObjEquiv s10, congrArg opObjEquiv e10⟩
  exact ⟨opObjEquiv.symm s, congrArg opObjEquiv.symm hs⟩

end SSet.IsFullInclusion

namespace InfinityCat

variable {X : SSet.{u}}

/-- **The inclusion of a set of objects closed under isomorphisms, cofibres and fibres, with a
zero object, in a stable ∞-category is right and left exact.** -/
theorem isExact_fullSubcomplex_ι (hX : IsStableCategory X) {P : Set (X _⦋0⦌)}
    (h₀ : ∃ v ∈ P, IsZeroVertex X v)
    (hiso : ∀ {x y : X _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ P → y ∈ P)
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ P → z.app _ (unitSquareVertex 1 0) ∈ P →
      z.app _ (unitSquareVertex 1 1) ∈ P)
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ P → z.app _ (unitSquareVertex 1 1) ∈ P →
      z.app _ (unitSquareVertex 0 0) ∈ P) :
    SSet.IsRightExact (fullSubcomplex X P).ι ∧ SSet.IsLeftExact (fullSubcomplex X P).ι := by
  have := hX.quasicategory
  have : Quasicategory (fullSubcomplex X P : SSet.{u}) :=
    (isStableCategory_fullSubcomplex hX h₀ hiso hcof hfib).quasicategory
  have hmem : ∀ {v}, v ∈ Set.range ((fullSubcomplex X P).ι.app (Opposite.op ⦋0⦌)) ↔ v ∈ P := by
    refine fun {v} => ⟨?_, fun hv => ⟨⟨v, (vertex_mem_fullSubcomplex_iff v).2 hv⟩, rfl⟩⟩
    rintro ⟨⟨x, hx⟩, rfl⟩
    exact (vertex_mem_fullSubcomplex_iff x).1 hx
  have hi := isFullInclusion_infinityCat_fullSubcomplex P (X := X)
  obtain ⟨v, hvP, hv⟩ := h₀
  have hz := fun w hw => hmem.2 (hiso (nonempty_iso_of_isZeroVertex hv (w := w) hw).some hvP)
  exact ⟨hi.isRightExact hX hz (fun z hz h h0 h1 => hmem.2 (hcof z hz h (hmem.1 h0) (hmem.1 h1)))
      fun z hz h h0 h1 => hmem.2 (hfib z hz h (hmem.1 h0) (hmem.1 h1)),
    hi.isLeftExact hX hz (fun z hz h h0 h1 => hmem.2 (hcof z hz h (hmem.1 h0) (hmem.1 h1)))
      fun z hz h h0 h1 => hmem.2 (hfib z hz h (hmem.1 h0) (hmem.1 h1))⟩

end InfinityCat

end
