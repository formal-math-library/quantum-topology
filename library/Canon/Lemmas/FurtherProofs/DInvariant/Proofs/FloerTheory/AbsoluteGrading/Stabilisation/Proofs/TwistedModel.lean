import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Gap
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.StabilisedTorsion

/-!
# The twisted model

A twist of the sewn surface that fixes the old piece, keeps the new lower circle and carries the
new upper one to a third circle of the handle carries the model to the diagram with that circle.
So this diagram has torsion over a generator with torsion and there the degree is higher by the
gap.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.HasStabilisationGap.twisted_sub`: torsion
  and degree on the diagram. -/

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab

open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower withCircles)

open SymmetricProductSpace (points)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- **On the twisted model** a generator over one with torsion has torsion and the degree higher by
the gap. -/
theorem HasStabilisationGap.twisted_sub {δ : PointedDegree}
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    {τ : Circle → AngleTorus} (hτ : IsHandleTriple ![torusLower, torusUpper, τ])
    {E : PointedDiagram} (hk : E.k = 1) {C : BoundaryCoordinates E.Surface 1}
    (hct : (C.coord 0).target = ball 0 4)
    (hdis : Disjoint (C.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w))
    (hreg : ∃ m, C.point 0 ∈
      connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m))
    (e : ModelSurface C ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface C)
    (hpos : ∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e q : ℂ →L[ℝ] ℂ).det)
    (hfix : ∀ q ∈ (oldMap C).source, e (oldMap C q) = oldMap C q)
    (heL : e '' range (newMap C ∘ torusLower) = range (newMap C ∘ torusLower))
    (heU : e '' range (newMap C ∘ torusUpper) = range (newMap C ∘ τ))
    {x : E.Generator} (ht : IsTorsionAt E x) {g : ℚ} (hg : HasStabilisationGap δ E x g)
    (hup : IsDiagramFamily (modelDiagram E C hct hdis) (modelCircles E C E.upper τ))
    (hcr : Crosses (modelDiagram E C hct hdis).lower (modelCircles E C E.upper τ))
    (y : (withCircles (isDiagramFamily_lower (modelDiagram E C hct hdis)) hup hcr).Generator)
    (hy : ∀ p ∈ points x.1, oldMap C p ∈ points y.1) :
    IsTorsionAt (withCircles (isDiagramFamily_lower (modelDiagram E C hct hdis)) hup hcr) y ∧
      δ (withCircles (isDiagramFamily_lower (modelDiagram E C hct hdis)) hup hcr) y - δ E x =
        g := by
  set M := modelDiagram E C hct hdis
  obtain ⟨hnl, hnu, hnw⟩ := notMem_coord_source E C hdis
  have hso : ∀ {q}, q ∉ (C.coord 0).source → q ∈ (oldMap C).source := fun h =>
    mem_oldMap_source h
  have hτs : ∀ t, τ t ∉ (torusCoordinates.coord 0).source := fun t => hτ.notMem 2 t
  have hLs := fun t : Circle => (mk_notMem_torusCoord_source t).1
  -- the tuples
  obtain ⟨p, hp, hxp⟩ := x.2.1
  obtain ⟨p', hp', hxp'⟩ := x.2.2
  have hps : ∀ k, p k ∈ (oldMap C).source := fun k => by
    obtain ⟨t, ht⟩ := hp k
    exact ht ▸ hso (hnl k t)
  set q₀ : ModelSurface C := newMap C (AngleTorus.mk 1 1)
  set P : Fin (E.d + 1) → ModelSurface C := Fin.snoc (fun k => oldMap C (p k)) q₀
  set P' : Fin (E.d + 1) → ModelSurface C := Fin.snoc (fun k => oldMap C (p' k)) q₀
  have hPP : SymmetricProductSpace.mk P' = SymmetricProductSpace.mk P := by
    have h' := congrArg (fun w => (points w).map (oldMap C)) (hxp'.trans hxp.symm)
    simp only [SymmetricProductSpace.points_mk, Multiset.map_coe, List.map_ofFn] at h'
    refine SymmetricProductSpace.ext ?_
    simp only [SymmetricProductSpace.points_mk, P, P', List.ofFn_succ', List.concat_eq_append,
      ← Multiset.coe_add, Fin.snoc_castSucc, Fin.snoc_last]
    exact congrArg (· + _) h'
  have hPl : ∀ k, P k ∈ range (modelCircles E C E.lower torusLower k) := fun k => by
    induction k using Fin.lastCases with
    | last => exact ⟨1, by simp [P, q₀, modelCircles, torusLower]⟩
    | cast k =>
      obtain ⟨t, ht⟩ := hp k
      exact ⟨t, by simp [P, modelCircles, ht]⟩
  have hPu : ∀ k, P' k ∈ range (modelCircles E C E.upper torusUpper k) := fun k => by
    induction k using Fin.lastCases with
    | last => exact ⟨1, by simp [P', q₀, modelCircles, torusUpper]⟩
    | cast k =>
      obtain ⟨t, ht⟩ := hp' k
      exact ⟨t, by simp [P', modelCircles, ht]⟩
  let x' : M.Generator := ⟨SymmetricProductSpace.mk P, ⟨P, hPl, rfl⟩, ⟨P', hPu, hPP⟩⟩
  -- it lies over `x`
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram E C hct hdis
  have hw : f '' range E.w = range M.w := by
    show f '' range E.w = range (oldMap C ∘ E.w)
    rw [range_comp (oldMap C) E.w]
    exact EqOn.image_eq fun _ ⟨j, hj⟩ => hj ▸ hold (hnw j)
  have hover : ∀ a ∈ points x.1, f a ∈ points x'.1 := fun a ha => by
    rw [← hxp, SymmetricProductSpace.mem_points_mk] at ha
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨t, ht⟩ := hp k
    refine SymmetricProductSpace.mem_points_mk.2 ⟨k.castSucc, ?_⟩
    rw [show f (p k) = oldMap C (p k) from hold (ht ▸ hnl k t)]
    exact Fin.snoc_castSucc (α := fun _ => ModelSurface C) _ _ _
  have ht' := isTorsionAt_of_isStabilisationMap hk hf hw hreg hover ht
  have hval := hg M (C.point 0) f hf hw hreg x' hover
  -- the twist carries it to `y`
  have hL' : ∀ i, e '' range (M.lower i) = range (M.lower i) := fun i => by
    show e '' range (modelCircles E C E.lower torusLower i) =
      range (modelCircles E C E.lower torusLower i)
    induction i using Fin.lastCases with
    | last => simpa [modelCircles] using heL
    | cast i =>
      simp only [modelCircles, Fin.snoc_castSucc]
      rw [← range_comp]
      exact congrArg range (funext fun t => hfix _ (hso (hnl i t)))
  have hU' : ∀ i, e '' range (M.upper i) = range (modelCircles E C E.upper τ i) := fun i => by
    show e '' range (modelCircles E C E.upper torusUpper i) = _
    induction i using Fin.lastCases with
    | last => simpa [modelCircles] using heU
    | cast i =>
      simp only [modelCircles, Fin.snoc_castSucc]
      rw [← range_comp]
      exact congrArg range (funext fun t => hfix _ (hso (hnu i t)))
  let N : PointedDiagram := withCircles (isDiagramFamily_lower M) hup hcr
  have hΦ : M.IsPointedDiffeomorphism N e := by
    refine ⟨fun q _ => hpos q, ?_, ?_, ?_⟩
    · exact congrArg range (funext fun i => (range_comp _ _).trans (hL' i))
    · exact congrArg range (funext fun i => (range_comp _ _).trans (hU' i))
    · show e '' range (oldMap C ∘ E.w) = range (oldMap C ∘ E.w)
      rw [← range_comp]
      exact congrArg range (funext fun j => hfix _ (hso (hnw j)))
  have hy' : y.1 = SymmetricProductSpace.mk fun k => e (P k) := by
    obtain ⟨r, hr, hyr⟩ := y.2.1
    obtain ⟨r', hr', hyr'⟩ := y.2.2
    have hr : ∀ k, r k ∈ range (modelCircles E C E.lower torusLower k) := hr
    have hr' : ∀ k, r' k ∈ range (modelCircles E C E.upper τ k) := hr'
    have hd := disjoint_modelCircles (δ := torusLower) hct (fun i t => hso (hnl i t))
      E.lower_disjoint hLs
    rw [← hyr]
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    induction k using Fin.lastCases with
    | cast k =>
      obtain ⟨j, hj⟩ : ∃ j, r j = oldMap C (p k) := by
        have := hy (p k) (hxp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
        rw [← hyr] at this
        exact SymmetricProductSpace.mem_points_mk.1 this
      obtain rfl : j = k.castSucc := by
        by_contra hne
        obtain ⟨t, ht⟩ := hp k
        exact disjoint_left.1 (hd hne) (hr j) ⟨t, by simp [modelCircles, ht, hj]⟩
      rw [hj, show P k.castSucc = oldMap C (p k) by simp [P], hfix _ (hps k)]
    | last =>
      obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r' r).1 (hyr'.trans hyr.symm)
      have hl : r (Fin.last E.d) ∈ range (newMap C ∘ torusLower) := by
        simpa [modelCircles] using hr (Fin.last E.d)
      have hu : r (Fin.last E.d) ∈ range (newMap C ∘ τ) := by
        have h := hr' (σ (Fin.last E.d))
        rw [show r' (σ (Fin.last E.d)) = r (Fin.last E.d) from (congrFun hσ _).symm] at h
        revert h
        generalize σ (Fin.last E.d) = j
        induction j using Fin.lastCases with
        | last => simp [modelCircles]
        | cast j =>
          intro h
          simp only [modelCircles, Fin.snoc_castSucc] at h
          exact absurd hl (disjoint_left.1
            (disjoint_range_oldMap_newMap hct (fun t => hso (hnu j t)) hLs) h)
      have hq₀ : e (P (Fin.last E.d)) ∈ range (newMap C ∘ torusLower) ∩ range (newMap C ∘ τ) := by
        rw [show P (Fin.last E.d) = q₀ by simp [P], ← heL, ← heU]
        exact ⟨mem_image_of_mem e ⟨1, rfl⟩, mem_image_of_mem e ⟨1, rfl⟩⟩
      obtain ⟨o, ho⟩ := hτ.meet_once 0 2 (by decide)
      have hone : ∀ q ∈ range (newMap C ∘ torusLower) ∩ range (newMap C ∘ τ), q = newMap C o := by
        rintro q ⟨⟨t, rfl⟩, s, hs⟩
        have he := (newMap C).injOn (mem_newMap_source hct (hτs s))
          (mem_newMap_source hct (hLs t)) hs
        exact congrArg (newMap C) (ho.subset ⟨⟨t, rfl⟩, s, he⟩)
      rw [hone _ ⟨hl, hu⟩, hone _ hq₀]
  refine ⟨fun m hm => ht' m ((hasDegreeDifference_iff_of_isPointedDiffeomorphism hΦ rfl
    (x := x') (x' := x') (q := P) (q' := P) rfl hy' rfl hy' m).1 hm), ?_⟩
  show δ N y - δ E x = g
  linarith [hdiffeo M N e hk hΦ rfl x' y P rfl hy' ht']

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
