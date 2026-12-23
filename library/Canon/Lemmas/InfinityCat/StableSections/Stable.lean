import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.Lemmas.InfinityCat.Stable.CofibreExistence
import Canon.Lemmas.InfinityCat.Stable.JointlyConservative
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.InfinityCat.StableSections.CospanLimit
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Simplicial sets of coCartesian sections with stable fibres are stable

Let `q` be a coCartesian fibration over a quasicategory with stable fibres that have pullbacks
and pushouts, and with associated functors that keep zero objects and pushouts.  Then the
sections over any map to the base that send all edges to coCartesian edges form a stable
infinity-category: limits of stable infinity-categories along exact functors are stable (Lurie,
*Higher algebra*, Theorem 1.1.4.4).

## Main results

* `InfinityCat.hasColimitsOfShape_fullSections`
* `InfinityCat.isColimitCocone_fullSections_iff`
* `InfinityCat.isStableCategory_fullSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K L : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {u : K ⟶ S}
  {P : Set (((ihom K).obj X) _⦋0⦌)} {E : Set (K _⦋1⦌)}

/-- Colimits of coCartesian sections exist, with values colimit cocones. -/
theorem exists_isColimitCocone_coCartesianValues (hq : IsCoCartesianFibration q)
    (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)))
    (d : L ⟶ (fullSections q u P : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u}))
      (x : (fullSections q u P : SSet.{u}) _⦋0⦌), ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        ∀ k, IsColimitCocone (h ≫ fullSectionsValue q u P k)
          ((fullSectionsValue q u P k).app _ x) :=
  exists_isColimitCocone_fullSections (E := E) hq
    (relativeCones.isColimitInFibre_of_isCoCartesianPath hq hF)
    (relativeCones.exists_isColimitInFibre hcol) hP d

/-- **Colimits of coCartesian sections exist.** -/
theorem hasColimitsOfShape_fullSections (hq : IsCoCartesianFibration q)
    (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e))) :
    HasColimitsOfShape L (fullSections q u P : SSet.{u}) := fun d =>
  let ⟨h, x, hd, hh, _⟩ := exists_isColimitCocone_coCartesianValues hq hcol hF hP d
  ⟨h, x, hd, hh⟩

/-- **Colimit cocones of coCartesian sections are detected by the values.** -/
theorem isColimitCocone_fullSections_iff (hq : IsCoCartesianFibration q)
    (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape L F)
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)))
    {h : L ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u})}
    {x : (fullSections q u P : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = const x) :
    IsColimitCocone h x ↔ ∀ k, IsColimitCocone (h ≫ fullSectionsValue q u P k)
      ((fullSectionsValue q u P k).app _ x) := by
  have := hq.1
  have := quasicategory_fullSections_of_quasicategory (q := q) (u := u) (P := P)
  obtain ⟨c, a, hc, hca, hk⟩ := exists_isColimitCocone_coCartesianValues hq hcol hF hP (ι₀ ≫ h)
  exact IsColimitCocone.iff_forall_comp (fun e => isInvertibleEdge_fullSections e) hca hk
    hc.symm hx

/-- **CoCartesian sections of a fibration with stable fibres form a stable
infinity-category.** -/
theorem isStableCategory_fullSections (hq : IsCoCartesianFibration q)
    (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
    (hlim : ∀ s (d : (Λ[2, 2] : SSet.{u}) ⟶ (fibre q s : SSet.{u})),
      ∃ (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
        (x : (fibre q s : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x)
    (hcol : ∀ s, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (fibre q s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧
      ∀ v, IsZeroVertex (fibre q s : SSet.{u}) v → IsZeroVertex (fibre q t : SSet.{u}) (F.app _ v))
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e))) :
    IsStableCategory (fullSections q u P : SSet.{u}) := by
  have := hq.1
  have hC := quasicategory_fullSections_of_quasicategory (q := q) (u := u) (P := P)
  have hzero := isFibreZero_of_isCoCartesianEdge hq fun f => by
    obtain ⟨F, hFa, -, hF0⟩ := hF f
    exact ⟨F, hFa, hF0⟩
  have hF' : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F := fun f => by
    obtain ⟨F, hFa, hFc, -⟩ := hF f
    exact ⟨F, hFa, hFc⟩
  obtain ⟨o, ho, hok⟩ := exists_isZeroVertex_fullSections hq (fun s => (hst s).exists_zero) hzero u
    P fun x hxu hx => (hP _ ((vertex_mem_fibre_iff _ _ _).2
      (congrArg (homVertexEquiv K S) hxu))).2 fun e _ => by
        rw [Equiv.symm_apply_apply]
        exact hx e
  have hval : ∀ v, IsZeroVertex (fullSections q u P : SSet.{u}) v → ∀ k,
      IsZeroVertex (fibre q (u.app _ k) : SSet.{u}) ((fullSectionsValue q u P k).app _ v) :=
    fun v hv k => isZeroVertex_fullSectionsValue ho
      (fun j => IsFibreZero.isZeroVertex (by rw [fullSectionsValue_app_val]; exact hok j)) hv k
  refine ⟨hC, ⟨o, ho⟩, fun x y f => ?_, fun x'' x g'' =>
    exists_cofiber_of_hasColimitsOfShape (hasColimitsOfShape_fullSections hq hcol hF' hP)
      ⟨o, ho⟩ g'', fun x'' x y'' y f'' g g'' f h τ₁ τ₂ hy => ?_⟩
  · obtain ⟨a⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge y
    obtain ⟨h, v, hd, hv, hh, -⟩ := exists_isFinalCone_fullSections hq hst hlim hF hP
      (hornCospan f a) fun k => by
        refine hval _ ?_ k
        convert ho using 1
        rw [hornCospan, horn₂₂.isPushout.inr_desc]
        exact (yonedaEquiv_symm_app_zero a.edge).trans a.src_eq
    obtain ⟨z, hz, hpb⟩ := exists_pullbackSquare hv hh
    rw [hd, ι₁_cospanCollapse_comp] at hz
    have hf : z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge := by
      have e := congrArg (fun φ => SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ φ)) hz
      simp only [hornCospan, horn₂₂.isPushout.inl_desc, Equiv.apply_symm_apply] at e
      exact e
    have ha : z.app _ (unitSquareEdge 0 1 1 1).edge = a.edge := by
      have e := congrArg (fun φ => SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ φ)) hz
      simp only [hornCospan, horn₂₂.isPushout.inr_desc, Equiv.apply_symm_apply] at e
      exact e
    have hc : z.app _ (unitSquareVertex 0 1) = o :=
      ((unitSquareEdge 0 1 1 1).map z).src_eq.symm.trans
        ((congrArg ((fullSections q u P : SSet.{u}).δ 1) ha).trans a.src_eq)
    obtain rfl : z.app _ (unitSquareVertex 1 0) = x :=
      ((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans
        ((congrArg ((fullSections q u P : SSet.{u}).δ 1) hf).trans f.src_eq)
    obtain rfl : z.app _ (unitSquareVertex 1 1) = y :=
      ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans
        ((congrArg ((fullSections q u P : SSet.{u}).δ 0) hf).trans f.tgt_eq)
    obtain rfl : (unitSquareEdge 1 0 1 1).map z = f := Edge.ext hf
    exact ⟨_, _, _, _, _, _, _, _, hc.symm ▸ ho, hpb⟩
  · obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    obtain ⟨-, hv, hiff⟩ := NerveSquare.isPushoutSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
    rw [← hiff, ← NerveSquare.isPullbackSquare_congr
      (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂,
      isPushoutSquare_iff_isColimitCocone, isPullbackSquare_iff_isFinalCone,
      isColimitCocone_fullSections_iff hq hcol hF' hP (ι₁_spanCollapse_comp z)]
    have hz : ∀ k, IsZeroVertex (fibre q (u.app _ k) : SSet.{u})
        ((z ≫ fullSectionsValue q u P k).app _ (unitSquareVertex 0 1)) := fun k =>
      hval _ ((congrArg (IsZeroVertex _) hv).mpr hy) k
    obtain ⟨c, b, hcd, hb, hcb, hck⟩ := exists_isFinalCone_fullSections hq hst hlim hF hP
      (ι₁ ≫ cospanCollapse ≫ z) fun k => by
        convert hz k using 1
        rw [ι₁_cospanCollapse_comp, hornCospan, horn₂₂.isPushout.inr_desc]
        exact congrArg ((fullSectionsValue q u P k).app _) ((yonedaEquiv_symm_app_zero _).trans
          ((unitSquareEdge 0 1 1 1).map z).src_eq)
    rw [IsFinalCone.iff_forall_comp (fun e => isInvertibleEdge_fullSections e) hb hcb hck
      hcd.symm (ι₀_cospanCollapse_comp z)]
    refine forall_congr' fun k => ?_
    rw [Category.assoc, Category.assoc]
    exact (isPullbackSquare_iff_isFinalCone (z ≫ fullSectionsValue q u P k)).symm.trans
      (((hst _).pullback_iff_pushout _ _ (hz k)).trans
        (isPushoutSquare_iff_isColimitCocone (z ≫ fullSectionsValue q u P k)))

end InfinityCat
