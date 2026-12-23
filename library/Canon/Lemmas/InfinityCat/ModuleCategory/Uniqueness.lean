import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.ModuleCategory.TransportArrows

/-!
# Uniqueness of the map that a coCartesian fibration over a cylinder amounts to

A map `r : X ⟶ Y` over `K` associated to a coCartesian fibration `P` over `K × Δ¹` is a map of
coCartesian fibrations that preserves coCartesian edges.  Any two such maps are equivalent over
`K`, and so are the left-tensored infinity-categories that one left module gives.

## Main results

* `InfinityCat.IsAssociatedMap.isCoCartesianEdge_app`
* `InfinityCat.IsAssociatedMap.iff_exists_isEquivalenceOver`
* `InfinityCat.IsAssociatedMap.of_isEquivalenceOver`
* `InfinityCat.IsModuleCategory.exists_isEquivalenceOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {K E X Y X' Y' : SSet.{u}} [Quasicategory K] {P : E ⟶ K ⊗ Δ[1]} {q : Y ⟶ K} {r : X ⟶ Y}
  {q' : Y' ⟶ K} {r' : X' ⟶ Y'}

/-- The target of an associated map is a coCartesian fibration. -/
theorem IsAssociatedMap.isCoCartesianFibration (h : IsAssociatedMap P q r)
    (hP : IsCoCartesianFibration P) : IsCoCartesianFibration q := by
  obtain ⟨m, t, -, ht, -⟩ := h
  exact ht.isCoCartesianFibration (isCoCartesianFibration_lastPart hP)

/-- The source of an associated map is a coCartesian fibration. -/
theorem IsAssociatedMap.isCoCartesianFibration_comp (h : IsAssociatedMap P q r)
    (hP : IsCoCartesianFibration P) : IsCoCartesianFibration (r ≫ q) := by
  obtain ⟨m, t, hm, -⟩ := h
  exact hm.isCoCartesianFibration (coCartesianArrowsOver.isCoCartesianFibration_proj hP)

/-- An associated map sends an object to the end of a coCartesian edge that starts at it. -/
theorem IsAssociatedMap.exists_factor (h : IsAssociatedMap P q r) (hP : IsCoCartesianFibration P) :
    ∃ (n : X ⟶ transportArrows P) (t : (lastPart P : SSet.{u}) ⟶ Y),
      IsEquivalenceOver (r ≫ q) (transportArrows.proj P) n ∧
        IsEquivalenceOver (lastPart.proj P) q t ∧
          AreNaturallyEquivalentOver q r (n ≫ transportArrows.target P ≫ t) := by
  have hq := h.isCoCartesianFibration hP
  have := hq.1
  obtain ⟨m, t, hm, ht, hmt⟩ := h
  obtain ⟨n, hn, -, hnm⟩ :=
    hm.exists_inverse (coCartesianArrowsOver.isCoCartesianFibration_proj hP)
  exact ⟨n, t, hn, ht, CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_comp_right r rfl hnm)
    ((Category.assoc n m r).symm ▸ CatTransfer.areNaturallyEquivalentOver_comp_left n hmt)⟩

/-- An associated map preserves coCartesian edges. -/
theorem IsAssociatedMap.isCoCartesianEdge_app (h : IsAssociatedMap P q r)
    (hP : IsCoCartesianFibration P) {x : X _⦋1⦌} (hx : IsCoCartesianEdge (r ≫ q) x) :
    IsCoCartesianEdge q (r.app _ x) := by
  have hq := h.isCoCartesianFibration hP
  obtain ⟨n, t, hn, ht, hr⟩ := h.exists_factor hP
  refine (CatTransfer.isCoCartesianEdge_app_iff hq hr x).2 ?_
  exact (CatTransfer.exists_inverse_preserving (isCoCartesianFibration_lastPart hP) hq ht).2.1 _
    (transportArrows.isCoCartesianEdge_target hP ((CatTransfer.exists_inverse_preserving
      (h.isCoCartesianFibration_comp hP)
      (coCartesianArrowsOver.isCoCartesianFibration_proj hP) hn).2.1 x hx))

/-- **Uniqueness of the associated map**: the maps associated to one fibration are those that are
equivalent over the base to one of them. -/
theorem IsAssociatedMap.iff_exists_isEquivalenceOver (h : IsAssociatedMap P q r)
    (hP : IsCoCartesianFibration P) :
    IsAssociatedMap P q' r' ↔ ∃ (a : X ⟶ X') (b : Y ⟶ Y'), IsEquivalenceOver (r ≫ q) (r' ≫ q') a ∧
      IsEquivalenceOver q q' b ∧ AreNaturallyEquivalentOver q' (a ≫ r') (r ≫ b) := by
  have hL := isCoCartesianFibration_lastPart hP
  have hT := coCartesianArrowsOver.isCoCartesianFibration_proj (g := cylinderArrows K) hP
  have hq := h.isCoCartesianFibration hP
  have := hL.1
  constructor
  · intro h'
    have hq' := h'.isCoCartesianFibration hP
    have := hq'.1
    obtain ⟨n, t, hn, ht, hr⟩ := h.exists_factor hP
    obtain ⟨m', t', hm', ht', hmt'⟩ := h'
    obtain ⟨v, hv, hvt, -⟩ := ht.exists_inverse hL
    refine ⟨n ≫ m', v ≫ t', hn.comp hm' (h.isCoCartesianFibration_comp hP), hv.comp ht' hq, ?_⟩
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right v hv.1 hr
    have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (n ≫ transportArrows.target P) hvt
    have h₄ := CatTransfer.areNaturallyEquivalentOver_comp_left n hmt'
    simp only [Category.assoc, Category.comp_id] at h₂ h₃ h₄
    have h₅ := CatTransfer.areNaturallyEquivalentOver_comp_right t' ht'.1
      (CatTransfer.areNaturallyEquivalentOver_trans hL h₂
        (CatTransfer.areNaturallyEquivalentOver_symm hL h₃))
    simp only [Category.assoc] at h₅ ⊢
    exact CatTransfer.areNaturallyEquivalentOver_trans hq' h₄
      (CatTransfer.areNaturallyEquivalentOver_symm hq' h₅)
  · rintro ⟨a, b, ha, hb, hab⟩
    have hq' := hb.isCoCartesianFibration hq
    have := hq'.1
    obtain ⟨m, t, hm, ht, hmt⟩ := h
    refine ⟨m ≫ a, t ≫ b, hm.comp ha hT, ht.comp hb hL, ?_⟩
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left m hab
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right b hb.1 hmt
    simp only [Category.assoc] at h₁ h₂ ⊢
    exact CatTransfer.areNaturallyEquivalentOver_trans hq' h₁ h₂

variable {E' : SSet.{u}} {P' : E' ⟶ K ⊗ Δ[1]} {e : E ⟶ E'}

/-- An equivalence over the cylinder is one on the coCartesian edges over `{k} × Δ¹`. -/
theorem transportArrows.exists_isEquivalenceOver (he : IsEquivalenceOver P P' e)
    (hP : IsCoCartesianFibration P) (hP' : IsCoCartesianFibration P') :
    ∃ φ : transportArrows P ⟶ transportArrows P',
      IsEquivalenceOver (transportArrows.proj P) (transportArrows.proj P') φ ∧
        φ ≫ coCartesianArrowsOver.finish _ _ = coCartesianArrowsOver.finish _ _ ≫ e := by
  obtain ⟨hep, hec, -⟩ := CatTransfer.exists_inverse_preserving hP hP' he
  subst hep
  have hT := coCartesianArrowsOver.isCoCartesianFibration_proj (g := cylinderArrows K) hP
  have hT' := coCartesianArrowsOver.isCoCartesianFibration_proj (g := cylinderArrows K) hP'
  have := hP.1
  have := hP'.1
  let φ := coCartesianArrowsOver.map e P' (cylinderArrows K) hec
  have hφ : φ ≫ transportArrows.proj P' = transportArrows.proj (e ≫ P') :=
    coCartesianArrowsOver.map_proj _ _ _ _
  refine ⟨φ, ?_, coCartesianArrowsOver.map_finish _ _ _ _⟩
  refine (isEquivalence_of_fibrewise hT' (hφ ▸ hT) (fun a ha => ?_) fun k => ?_).isEquivalenceOver
    hT hT' hφ
  · have := quasicategory_cylinder K
    rw [hφ] at ha
    refine coCartesianArrowsOver.isCoCartesianEdge_proj_of_start hP' ?_
    rw [← NatTrans.comp_app_apply, coCartesianArrowsOver.map_start, NatTrans.comp_app_apply]
    exact hec _ ((coCartesianArrowsOver.isCoCartesianEdge_proj_iff hP a).1 ha)
  · suffices key : ∀ (π : transportArrows (e ≫ P') ⟶ K) (h : φ ≫ transportArrows.proj P' = π),
        IsEquivalence (fibreMap φ h k) from key _ rfl
    intro π h
    obtain rfl : π = transportArrows.proj (e ≫ P') := h.symm.trans hφ
    refine (coCartesianArrowsOver.isEquivalence_startFibre (f := cylinderArrows K) hP'
      k).of_comp_right ?_
    refine (congrArg IsEquivalence ((cancel_mono (fibre P' _).ι).1 ?_)).mp
      ((coCartesianArrowsOver.isEquivalence_startFibre (f := cylinderArrows K) hP k).comp
        (he.isEquivalence_fibreMap ((cylinderArrows K ≫ arrowEnd _ 0).app _ k)))
    have hs := congrArg ((fibre (transportArrows.proj (e ≫ P')) k).ι ≫ ·)
      (coCartesianArrowsOver.map_start e P' (cylinderArrows K) hec)
    simp only [fibreMap, fibreMapOver, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc] at hs ⊢
    exact hs.symm

/-- **Associated maps depend on the fibration over the cylinder up to equivalence only.** -/
theorem IsAssociatedMap.of_isEquivalenceOver (h : IsAssociatedMap P' q r)
    (he : IsEquivalenceOver P P' e) (hP : IsCoCartesianFibration P) : IsAssociatedMap P q r := by
  have := quasicategory_cylinder K
  have hP' := he.isCoCartesianFibration hP
  have hq := h.isCoCartesianFibration hP'
  have hL := isCoCartesianFibration_lastPart hP'
  have := hq.1
  obtain ⟨φ, hφ, hφe⟩ := transportArrows.exists_isEquivalenceOver he hP hP'
  obtain ⟨ψ, hψe, hψ⟩ := he.exists_baseChange hP hP' (isPullback_lastPart P)
    (isPullback_lastPart P')
  obtain ⟨m, t, hm, ht, hmt⟩ := h
  refine ⟨φ ≫ m, ψ ≫ t, hφ.comp hm (coCartesianArrowsOver.isCoCartesianFibration_proj hP),
    hψ.comp ht (isCoCartesianFibration_lastPart hP), ?_⟩
  have hφψ : φ ≫ transportArrows.target P' = transportArrows.target P ≫ ψ := by
    rw [← cancel_mono (lastPart P').ι, Category.assoc, transportArrows.target_ι, hφe,
      ← transportArrows.target_ι, Category.assoc, Category.assoc, hψe]
  have := CatTransfer.areNaturallyEquivalentOver_comp_left φ hmt
  rwa [← Category.assoc, ← Category.assoc φ, hφψ, Category.assoc (transportArrows.target P)] at this

/-- **A left module is one left-tensored infinity-category**, up to equivalence. -/
theorem IsModuleCategory.exists_isEquivalenceOver
    {χ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1 ⊗ Δ[1]) ⟶ CatInfty.{u}}
    {T T' M M' : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T} {p' : T' ⟶ NDelta.{u} 1}
    {r' : M' ⟶ T'} (h : IsModuleCategory χ p r) (h' : IsModuleCategory χ p' r') :
    ∃ (m : M ⟶ M') (t : T ⟶ T'), IsEquivalenceOver (r ≫ p) (r' ≫ p') m ∧
      IsEquivalenceOver p p' t ∧ AreNaturallyEquivalentOver p' (m ≫ r') (r ≫ t) :=
  have := quasicategory_nDelta_one.{u}
  (h.2.iff_exists_isEquivalenceOver (isCoCartesianFibration_catElementsProj _)).1 h'.2

end InfinityCat
