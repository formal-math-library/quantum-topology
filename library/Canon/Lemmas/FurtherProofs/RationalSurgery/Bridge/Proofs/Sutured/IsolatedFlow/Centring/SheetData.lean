/-
The loops of a sheet and their maps on the diagram of a completed flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetFoot
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Reciprocity
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.CircleSwap
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.PairedCurves.Proofs.DualLoops

/-!
# The loops of a sheet in the diagram

Let the open sheet of a flow along it be carried to a section of a side flow, with the separatrices
out of the saddles on lower circles and the arcs into them on upper ones.  The paired curves of the
sheet go to circles of the diagram, and copies of them transverse to the circles of the diagram
have dual maps that are one off a compact part of the sheet.  These loops and maps have an
antisymmetric matrix of degrees of non-zero determinant, meet no other circles of the diagram
algebraically, and reciprocity on the sheet reads their degrees off the crossings at the saddles in
the two ways that the bound on the centre asks for.

## Main results

* `Canon.Sutured.FilledFlow.Reading.injective_mfderiv_back_sheet`
* `Canon.Sutured.FilledFlow.Reading.exists_sheetLoops`
* `Canon.Sutured.FilledFlow.Reading.exists_sheetData`
-/

noncomputable section

open Set Filter Function Module Topology
open HeegaardFloer (velocity)
open HeegaardFloer.ClassMaslov (lineSign)
open FurtherProofs.RationalSurgery.HeegaardFloer.ClassMaslov (lineSign_swap)
open FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection (IsDualMap)
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.RationalSurgery.Canon.Sutured.FilledFlow.Reading

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)
  {P : Piece M.carrier} {φ : M.carrier → ℂ}
  (Θ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)

/-- The carried open sheet is an open piece of the diagram. -/
theorem isOpenEmbedding_back_sheet (hh : Continuous h)
    (hS : F.IsSection (Θ '' {x | 0 < P.height x ∧ φ x = 1})) :
    IsOpenEmbedding fun x : {x | 0 < P.height x ∧ φ x = 1} => R.back (Θ x) :=
  (R.isOpenEmbedding_sheetFoot hh hS).comp
    (Θ.toHomeomorph.image {x | 0 < P.height x ∧ φ x = 1}).isOpenEmbedding

/-- Where the field crosses the carried sheet, the sheet goes immersively to the diagram. -/
theorem injective_mfderiv_back_sheet [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)]
    (hsurf : P.IsSheetSurface φ) (hφ : P.IsSheet φ) {x : P.sheet φ}
    (hx : Θ x ∈ range G.middle.collar) (h0 : 0 ≤ h (Θ x))
    (hrise : rateAlong F.field ((fun y => (φ y).im) ∘ Θ.symm) (Θ x) ≠ 0) :
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun y : P.sheet φ => R.back (Θ y)) x) := by
  set J : E3 →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) R.back (Θ x) with hJ
  set L : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) Θ (x : M.carrier) with hL
  set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 :=
    mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → M.carrier) x with hA
  set V : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((fun y => (φ y).im) ∘ Θ.symm) (Θ x) with hV
  have hval := ((hsurf.contMDiff_val x).mdifferentiableAt (by simp))
  have hΘ : MDifferentiableAt (𝓡 3) (𝓡 3) Θ (x : M.carrier) :=
    (Θ.contMDiff _).mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun y : P.sheet φ => R.back (Θ y)) x =
      J.comp (L.comp A) := by
    refine (mfderiv_comp x (g := R.back) ((R.contMDiffAt_back hx).mdifferentiableAt (by simp))
      (f := fun y : P.sheet φ => Θ y) (hΘ.comp x hval)).trans ?_
    rw [show mfderiv (𝓡∂ 2) (𝓡 3) (fun y : P.sheet φ => Θ y) x = L.comp A from
      mfderiv_comp x hΘ hval]
    rfl
  have hVL : ∀ u, V (L (A u)) = 0 := fun u => by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) ((fun y => (φ y).im) ∘ Θ.symm) (Θ x) :=
      ((hφ.contMDiff_im.comp Θ.symm.contMDiff) _).mdifferentiableAt (by simp)
    have h2 := (mfderiv_comp x (g := (fun y => (φ y).im) ∘ Θ.symm)
      (f := fun y : P.sheet φ => Θ y) h1 (hΘ.comp x hval))
    rw [show ((fun y => (φ y).im) ∘ Θ.symm) ∘ (fun y : P.sheet φ => Θ y) = fun _ => (0 : ℝ) from
      funext fun y => by simp [y.2.2], mfderiv_const,
      show mfderiv (𝓡∂ 2) (𝓡 3) (fun y : P.sheet φ => Θ y) x = L.comp A from
      mfderiv_comp x hΘ hval] at h2
    exact (DFunLike.congr_fun h2 u).symm
  have hLinj : Injective L := (Θ.mfderivToContinuousLinearEquiv (by simp) (x : M.carrier)).injective
  rw [hcomp]
  refine (injective_iff_map_eq_zero (J.comp (L.comp A))).2 fun u hu => ?_
  -- a vector that goes to zero is along the field
  obtain ⟨r, hr⟩ : ∃ r : ℝ, L (A u) = r • G.flow.field (Θ x) := by
    set q := R.back (Θ x)
    set τ := (G.middle.coords (Θ (x : M.carrier))).2
    have hcx : G.middle.collar (R.foot q, τ) = Θ x := R.collar_back hx
    obtain ⟨⟨w', r⟩, hw⟩ := ((G.middle.isLocalDiffeomorph (R.foot q, τ)
      ).mfderivToContinuousLinearEquiv (by simp)).surjective (L (A u))
    obtain ⟨v', rfl⟩ := (R.foot.mfderivToContinuousLinearEquiv (by simp) q).surjective w'
    have e : differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (R.foot q, τ)
        (differential 𝓘(ℝ, ℂ) (𝓡 2) R.foot q v', r) = L (A u) := hw
    have hv : J (L (A u)) = v' := e ▸ R.mfderiv_back hx v' r
    have hv0 : v' = (0 : ℂ) := hv.symm.trans hu
    refine ⟨r, ?_⟩
    rw [← e, hv0, map_zero]
    have h2 : (((0 : EuclideanSpace ℝ (Fin 2)), r) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        r • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by simp
    rw [h2]
    refine ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (R.foot q, τ)).map_smul r
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).trans ?_
    exact congrArg (r • ·) ((G.middle.differential_collar_vertical _).trans
      (congrArg G.flow.field hcx))
  have hr0 : r = 0 := by
    have h1 := hVL u
    rw [hr, map_smul, smul_eq_mul, G.field_eq _ h0] at h1
    exact (mul_eq_zero.1 h1).resolve_right hrise
  have hAu : A u = 0 := hLinj ((hr.trans (by rw [hr0, zero_smul])).trans (map_zero L).symm)
  exact hsurf.injective_mfderiv x (hAu.trans (map_zero A).symm)

/-- **The paired curves of the sheet in the diagram**, inside the carried open sheet. -/
theorem exists_sheetLoops [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)]
    [IsManifold (𝓡∂ 2) ∞ (P.sheet φ)] (hsurf : P.IsSheetSurface φ) (hφ : P.IsSheet φ)
    (o₂ : Manifold.Orientation (𝓡∂ 2) (P.sheet φ)) {g : ℕ}
    (hg : _root_.Surface.IsOfType (P.sheet φ) g 1 0) (hh : Continuous h)
    (hS : F.IsSection (Θ '' {x | 0 < P.height x ∧ φ x = 1}))
    (hrise : ∀ x, 0 < P.height x → φ x = 1 →
      rateAlong F.field ((fun y => (φ y).im) ∘ Θ.symm) (Θ x) ≠ 0) :
    ∃ c : Fin g ⊕ Fin g → C(Circle, D.Surface), _root_.Surface.IsPairedCurves 𝓘(ℝ, ℂ) c ∧
      ∀ i, range (c i) ⊆ (R.back ∘ Θ) '' {x | 0 < P.height x ∧ φ x = 1} := by
  obtain ⟨c, hc, hoff⟩ := Surface.exists_pairedLoops o₂ hg
  have hpos : ∀ i z, 0 < P.height (c i z) := fun i z =>
    lt_of_le_of_ne (c i z).2.1 fun h => hoff i z ((hsurf.mem_boundary _).2 h.symm)
  have hmem : ∀ x : P.sheet φ, 0 < P.height x → Θ x ∈ range G.middle.collar := fun x hx =>
    G.mem_range_of_section hh hS (mem_image_of_mem Θ ⟨hx, x.2.2⟩)
  have hsm : ∀ x : P.sheet φ, 0 < P.height x →
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun y : P.sheet φ => R.back (Θ y)) x := fun x hx =>
    ContMDiffAt.comp (g := R.back) (f := fun y : P.sheet φ => Θ (y : M.carrier)) x
      (R.contMDiffAt_back (hmem x hx)) ((Θ.contMDiff.comp hsurf.contMDiff_val) x)
  refine ⟨fun i => ⟨fun z => R.back (Θ (c i z)), continuous_iff_continuousAt.2 fun z =>
      (hsm _ (hpos i z)).continuousAt.comp (c i).continuous.continuousAt⟩, ?_, ?_⟩
  · refine hc.mapOn (U := {x : P.sheet φ | 0 < P.height x}) hpos hsm (fun x hx y hy e => ?_)
      (fun x hx => R.injective_mfderiv_back_sheet Θ hsurf hφ (hmem x hx)
        (hS.pos _ (mem_image_of_mem Θ ⟨hx, x.2.2⟩)).le (hrise x hx x.2.2)) fun _ _ => rfl
    exact Subtype.ext (congrArg (fun a : {x | 0 < P.height x ∧ φ x = 1} => (a : M.carrier))
      ((R.isOpenEmbedding_back_sheet Θ hh hS).injective
        (a₁ := ⟨x, hx, x.2.2⟩) (a₂ := ⟨y, hy, y.2.2⟩) e))
  · rintro i _ ⟨w, rfl⟩
    exact ⟨c i w, ⟨hpos i w, (c i w).2.2⟩, rfl⟩

/-- **The data of the sheet for the bound on the centre.**  The carried paired curves of the sheet
give loops in it and maps, one off compact parts of it, whose degrees form an antisymmetric matrix
of non-zero determinant and are read off the saddles. -/
theorem exists_sheetData [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)]
    [IsManifold (𝓡∂ 2) ∞ (P.sheet φ)] (hsurf : P.IsSheetSurface φ) (hφ : P.IsSheet φ)
    (o₂ : Manifold.Orientation (𝓡∂ 2) (P.sheet φ)) {g : ℕ}
    (hg : _root_.Surface.IsOfType (P.sheet φ) g 1 0) (hh : Continuous h)
    (hS : F.IsSection (Θ '' {x | 0 < P.height x ∧ φ x = 1}))
    (hrise : ∀ x, 0 < P.height x → φ x = 1 →
      rateAlong F.field ((fun y => (φ y).im) ∘ Θ.symm) (Θ x) ≠ 0)
    {o : Manifold.Orientation (𝓡 3) M.carrier} {σ : M.carrier → ℝ}
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ) (S : SheetFlow o P.height σ φ)
    {rA rB : Fin S.size → Fin D.d}
    (hlowS : ∀ p ∈ Θ '' {x | 0 < P.height x ∧ φ x = 1}, ∀ a, R.back p ∈ range (D.lower a) →
      a ∈ range rA)
    (hupS : ∀ p ∈ Θ '' {x | 0 < P.height x ∧ φ x = 1}, ∀ b, R.back p ∈ range (D.upper b) →
      b ∈ range rB)
    (hlow : ∀ {x}, 0 < P.height x → φ x = 1 → ∀ k,
      (R.back (Θ x) ∈ range (D.lower (rA k)) ↔ x ∈ unstableIn P.height S.field (S.saddle k)))
    (hup : ∀ {x}, 0 < P.height x → φ x = 1 → ∀ k,
      (R.back (Θ x) ∈ range (D.upper (rB k)) ↔ x ∈ stableIn P.height S.field (S.saddle k)))
    {ν : D.Surface → ℤˣ}
    (hν : ∀ a b s t, D.lower a s = D.upper b t →
      ν (D.lower a s) = lineSign (velocity (D.lower a) s) (velocity (D.upper b) t))
    {u v : Fin D.d → C(D.Surface, Circle)} (hu : ∀ a, IsDualMap (D.lower a) (u a))
    (hv : ∀ b, IsDualMap (D.upper b) (v b)) :
    ∃ (p : Fin g ⊕ Fin g → C(Circle, D.Surface)) (W : Fin g ⊕ Fin g → C(D.Surface, Circle)),
      (∀ i, range (p i) ⊆ (R.back ∘ Θ) '' {x | 0 < P.height x ∧ φ x = 1}) ∧
      (∀ i, ∃ C, IsCompact C ∧ C ⊆ {x | 0 < P.height x ∧ φ x = 1} ∧
        ∀ y ∉ (R.back ∘ Θ) '' C, W i y = 1) ∧
      (∀ i a, a ∉ range rA → Circle.degree ((u a).comp (p i)) = 0) ∧
      (∀ i b, b ∉ range rB → Circle.degree ((v b).comp (p i)) = 0) ∧
      (∀ i a, a ∉ range rA → Circle.degree
        ((W i).comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) = 0) ∧
      (∀ i b, b ∉ range rB → Circle.degree
        ((W i).comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) = 0) ∧
      (Matrix.of fun i j => Circle.degree ((W i).comp (p j))).det ≠ 0 ∧
      (∀ i j, Circle.degree ((W i).comp (p j)) =
        ∑ k, Circle.degree
          ((W i).comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) *
            ((ν (R.back (Θ (S.saddle k))) : ℤ) * Circle.degree ((u (rA k)).comp (p j)))) ∧
      (∀ i j, Circle.degree ((W i).comp (p j)) =
        -∑ k, Circle.degree
          ((W i).comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩) *
            ((ν (R.back (Θ (S.saddle k))) : ℤ) * Circle.degree ((v (rB k)).comp (p j)))) ∧
      (∀ i i', ∑ k, (ν (R.back (Θ (S.saddle k))) : ℤ) *
        (Circle.degree ((W i).comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) *
            Circle.degree
              ((W i').comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩) +
          Circle.degree ((W i').comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) *
            Circle.degree
              ((W i).comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩)) = 0) ∧
      ∀ l : Fin S.size → ℤ,
        (∀ j, ∑ k, l k * ((ν (R.back (Θ (S.saddle k))) : ℤ) *
          Circle.degree ((u (rA k)).comp (p j))) = 0) →
        ∀ i, ∑ k, l k * ((ν (R.back (Θ (S.saddle k))) : ℤ) * Circle.degree
          ((W i).comp ⟨D.lower (rA k), D.isCurveFamily_lower.continuous (rA k)⟩)) = 0 := by
  classical
  set e : M.carrier → D.Surface := R.back ∘ Θ with he_def
  set O : Set M.carrier := {x | 0 < P.height x ∧ φ x = 1} with hO
  have he : IsOpenEmbedding fun x : O => e x := R.isOpenEmbedding_back_sheet Θ hh hS
  have heO : IsOpen (e '' O) := by simpa [range_comp, image_eq_range] using he.isOpen_range
  have hL := D.isCurveFamily_lower
  have hU := D.isCurveFamily_upper
  obtain ⟨c, hc, hcO⟩ := R.exists_sheetLoops Θ hsurf hφ o₂ hg hh hS hrise
  obtain ⟨p, W, hp, hW, hanti, hdet, hdual⟩ :=
    FloerAnalysis.GenusDetection.exists_transverse_dualLoops hc heO hcO
      (b := Sum.elim D.lower D.upper) fun j =>
        j.rec D.lower_isSmoothEmbedding D.upper_isSmoothEmbedding
  have hWlow : ∀ i a, Circle.degree ((W i).comp ⟨D.lower a, hL.continuous a⟩) =
      -Circle.degree ((u a).comp (p i)) := fun i a => hdual i (.inl a) (u a) (hu a)
  have hWup : ∀ i b, Circle.degree ((W i).comp ⟨D.upper b, hU.continuous b⟩) =
      -Circle.degree ((v b).comp (p i)) := fun i b => hdual i (.inr b) (v b) (hv b)
  -- the compact parts of the sheet
  have hWC : ∀ i, ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ y ∉ e '' C, W i y = 1 := fun i => by
    obtain ⟨C', hC', hC'U, hW1⟩ := hW i
    refine ⟨Subtype.val '' ((fun x : O => e x) ⁻¹' C'),
      (he.isInducing.isCompact_preimage' hC' fun y hy => ?_).image continuous_subtype_val,
      by rintro _ ⟨x, -, rfl⟩; exact x.2, fun y hy => hW1 y fun hyC => ?_⟩
    · obtain ⟨x, hx, hxy⟩ := hC'U hy
      exact ⟨⟨x, hx⟩, hxy⟩
    · obtain ⟨x, hx, hxy⟩ := hC'U hyC
      exact hy ⟨x, ⟨⟨x, hx⟩, (show e x ∈ C' from hxy.symm ▸ hyC), rfl⟩, hxy⟩
  -- the circles off the saddles
  have hpA : ∀ i a, a ∉ range rA → Circle.degree ((u a).comp (p i)) = 0 := fun i a ha => by
    refine (hu a).degree_of_disjoint (p i).continuous (disjoint_left.2 ?_)
    intro y hy hya
    obtain ⟨x, hx, rfl⟩ := hp i hy
    exact ha (hlowS _ (mem_image_of_mem Θ hx) a hya)
  have hpB : ∀ i b, b ∉ range rB → Circle.degree ((v b).comp (p i)) = 0 := fun i b hb => by
    refine (hv b).degree_of_disjoint (p i).continuous (disjoint_left.2 ?_)
    intro y hy hyb
    obtain ⟨x, hx, rfl⟩ := hp i hy
    exact hb (hupS _ (mem_image_of_mem Θ hx) b hyb)
  -- reciprocity on the sheet
  have hαl : ∀ k x, 0 < P.height x → φ x = 1 →
      (e x ∈ range (D.lower (rA k)) ↔ x ∈ unstableIn P.height S.field (S.saddle k)) :=
    fun k x h0 h1 => hlow h0 h1 k
  have hαu : ∀ k x, 0 < P.height x → φ x = 1 →
      (e x ∈ range (D.upper (rB k)) ↔ x ∈ stableIn P.height S.field (S.saddle k)) :=
    fun k x h0 h1 => hup h0 h1 k
  obtain ⟨θ, hθ⟩ := exists_isFlowOf S.contMDiff_field
  have hfix : ∀ k t, θ t (S.saddle k) = S.saddle k := fun k =>
    hθ.eq_self_of_field_eq_zero S.contMDiff_field (S.saddle_mem k).2.2
  have hqA : ∀ k, e (S.saddle k) ∈ range (D.lower (rA k)) := fun k =>
    (hαl k _ (S.saddle_mem k).1 (S.saddle_mem k).2.1).2
      (mem_unstableIn_of_flow hθ (fun t _ => (hfix k t).symm ▸ (S.saddle_mem k).1)
        (tendsto_const_nhds.congr fun t => (hfix k t).symm))
  have hqB : ∀ k, e (S.saddle k) ∈ range (D.upper (rB k)) := fun k =>
    (hαu k _ (S.saddle_mem k).1 (S.saddle_mem k).2.1).2
      (mem_stableIn_of_flow hθ (fun t _ => (hfix k t).symm ▸ (S.saddle_mem k).1)
        (tendsto_const_nhds.congr fun t => (hfix k t).symm))
  have hupper : ∀ i j, Circle.degree ((W i).comp (p j)) =
      -∑ k, Circle.degree ((W i).comp ⟨D.lower (rA k), hL.continuous (rA k)⟩) *
        ((ν (e (S.saddle k)) : ℤ) * Circle.degree ((v (rB k)).comp (p j))) := fun i j => by
    obtain ⟨C, hC, hCO, hW1⟩ := hWC i
    refine S.degree_comp_eq_neg_sum hφ hσ he
      (α := fun k => ⟨D.lower (rA k), hL.continuous _⟩) (fun k => hL.injective _) hαl
      (fun k x h0 h1 => ((hv _).eq_neg_one_iff _).trans (hαu k x h0 h1))
      (fun k t ht => ?_) hC hCO hW1 (p j) (hp j)
    obtain ⟨a, ha⟩ := hqB k
    have hm : D.lower (rA k) (Circle.exp t) = D.upper (rB k) a := ht.trans ha.symm
    have hne : (conj (velocity (D.upper (rB k)) a) *
        velocity (D.lower (rA k)) (Circle.exp t)).im ≠ 0 := fun h0 => D.transverse _ _ _ _ hm <| by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
      linarith
    have hsign : ν (e (S.saddle k)) =
        lineSign (velocity (D.lower (rA k)) (Circle.exp t)) (velocity (D.upper (rB k)) a) := by
      rw [← ht]
      exact hν _ _ _ _ hm
    filter_upwards [(hv (rB k)).sign_change ⟨D.lower (rA k), hL.continuous _⟩
      (hL.contMDiff _) a _ hm.symm hne t rfl] with r hr
    rw [ContinuousMap.coe_mk, lineSign_swap (D.transverse _ _ _ _ hm), ← hsign] at hr
    push_cast at hr
    show 0 < ((ν (e (S.saddle k)) : ℤ) : ℝ) * (r - t) *
      (v (rB k) (D.lower (rA k) (Circle.exp r)) : ℂ).im
    nlinarith
  have hlower : ∀ i j, Circle.degree ((W i).comp (p j)) =
      ∑ k, Circle.degree ((W i).comp ⟨D.upper (rB k), hU.continuous (rB k)⟩) *
        ((ν (e (S.saddle k)) : ℤ) * Circle.degree ((u (rA k)).comp (p j))) := fun i j => by
    obtain ⟨C, hC, hCO, hW1⟩ := hWC i
    have hsd : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) σ := hσ.mdifferentiable (by simp)
    refine ((S.reverse hsd).degree_comp_eq_neg_sum hφ hσ.neg he
      (α := fun k => ⟨D.upper (rB k), hU.continuous _⟩)
      (w := fun k => u (rA k)) (ν := fun k => -ν (e (S.saddle k)))
      (fun k => hU.injective _) (fun k x h0 h1 => ?_) (fun k x h0 h1 => ?_)
      (fun k t ht => ?_) hC hCO hW1 (p j) (hp j)).trans ?_
    · show _ ↔ x ∈ unstableIn P.height (fun y => -S.field y) (S.saddle k)
      rw [unstableIn_neg]
      exact hαu k x h0 h1
    · show _ ↔ x ∈ stableIn P.height (fun y => -S.field y) (S.saddle k)
      rw [stableIn_neg]
      exact ((hu _).eq_neg_one_iff _).trans (hαl k x h0 h1)
    · obtain ⟨a, ha⟩ := hqA k
      have hm : D.lower (rA k) a = D.upper (rB k) (Circle.exp t) := ha.trans ht.symm
      filter_upwards [(hu (rA k)).sign_change ⟨D.upper (rB k), hU.continuous _⟩
        (hU.contMDiff _) a _ hm (D.transverse _ _ _ _ hm) t rfl] with r hr
      rw [ContinuousMap.coe_mk, ← hν _ _ _ _ hm, ha] at hr
      show 0 < (((-ν (e (S.saddle k)) : ℤˣ) : ℤ) : ℝ) * (r - t) *
        (u (rA k) (D.upper (rB k) (Circle.exp r)) : ℂ).im
      push_cast
      linarith
    · simp only [Units.val_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]
      rfl
  refine ⟨p, W, hp, hWC, hpA, hpB, fun i a ha => by rw [hWlow, hpA i a ha, neg_zero],
    fun i b hb => by rw [hWup, hpB i b hb, neg_zero], hdet, hlower, hupper, fun i i' => ?_,
    fun l hl i => ?_⟩
  · have h1 := hanti i i'
    rw [hlower, hlower] at h1
    simp only [hWlow, mul_neg, ← neg_add, Finset.sum_neg_distrib, neg_eq_zero]
    refine Eq.trans ?_ (add_eq_zero_iff_eq_neg.2 h1)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [he_def, comp_apply]
      ring
  · simp only [hWlow, mul_neg, Finset.sum_neg_distrib, hl i, neg_zero]

end FurtherProofs.RationalSurgery.Canon.Sutured.FilledFlow.Reading

end
