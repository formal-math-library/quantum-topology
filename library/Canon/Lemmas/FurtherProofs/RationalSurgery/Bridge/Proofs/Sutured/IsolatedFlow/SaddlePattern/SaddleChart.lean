/-
The surface of a sheet at a saddle of a field along it and the extension of fields along it.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Compressor
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface

/-!
# From the surface of a sheet to the manifold

A field or a function on the sheet that is smooth in the surface, and agrees next to the rim with
one of the manifold, is the restriction of one of the manifold.  Linear coordinates at a saddle
inside the sheet extend to a positive chart of the manifold in which the sheet is the plane of
the first two coordinates and `Im φ` has the sign of the last.

## Main results

* `Canon.Sutured.Piece.IsSheetSurface.exists_extension_function`
* `Canon.Sutured.Piece.IsSheetSurface.exists_extension_field`
* `Canon.Sutured.Piece.IsSheetSurface.exists_saddleChart`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured.Piece.IsSheetSurface

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}
  [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)] [IsManifold (𝓡∂ 2) ∞ (P.sheet φ)]

@[reducible] private def E2 := EuclideanSpace ℝ (Fin 2)

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

section Extension

variable [T2Space N] [SigmaCompactSpace N] (hS : P.IsSheetSurface φ) (hsheet : IsClosed (P.sheet φ))
  {W : Set N} (hW : IsOpen W) (hrW : P.rim φ ⊆ W)

include hS hsheet hW hrW in
/-- A function on the sheet that is ambient next to the rim is ambient. -/
theorem exists_extension_function {g : P.sheet φ → ℝ} (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    {g₀ : N → ℝ} (hg₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₀)
    (heq : ∀ x : P.sheet φ, (x : N) ∈ W → g x = g₀ x) :
    ∃ G : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ x : P.sheet φ, G x = g x := by
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (t := fun y => {v : ℝ | ∀ h : y ∈ P.sheet φ, v = g ⟨y, h⟩})
    (fun y u hu v hv a b _ _ hab h => by
      rw [hu h, hv h, ← add_smul, hab, one_smul])
    fun y => by
      by_cases hy : y ∈ P.sheet φ
      · rcases hy.1.eq_or_lt with h0 | hpos
        · exact ⟨W, hW.mem_nhds (hrW ⟨h0.symm, hy.2⟩), g₀, hg₀.contMDiffOn,
            fun z hz h => (heq ⟨z, h⟩ hz).symm⟩
        · obtain ⟨U, r, hU, hyU, -, hr, hrr⟩ := hS.exists_retraction ⟨y, hy⟩ hpos
          exact ⟨U, hU.mem_nhds hyU, g ∘ r, hg.comp_contMDiffOn hr,
            fun z hz h => congrArg g (Subtype.ext (hrr z hz h))⟩
      · exact ⟨(P.sheet φ)ᶜ, hsheet.isOpen_compl.mem_nhds hy, fun _ => 0, contMDiffOn_const,
          fun z hz h => absurd h hz⟩
  exact ⟨G, G.contMDiff, fun x => hG x x.2⟩

include hS hsheet hW hrW in
/-- A field on the sheet that is ambient next to the rim is ambient. -/
theorem exists_extension_field {Z : ∀ x : P.sheet φ, TangentSpace (𝓡∂ 2) x}
    (hZ : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      fun x => (⟨x, Z x⟩ : TangentBundle (𝓡∂ 2) (P.sheet φ)))
    {Y : N → E3}
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 3) N))
    (heq : ∀ x : P.sheet φ, (x : N) ∈ W →
      mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x (Z x) = Y x) :
    ∃ F : N → E3,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, F y⟩ : TangentBundle (𝓡 3) N)) ∧
      ∀ x : P.sheet φ, F x = mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x (Z x) := by
  classical
  let w : P.sheet φ → E3 := fun x =>
    mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x (Z x)
  have hw : ContMDiff (𝓡∂ 2) (𝓡 3).tangent ∞
      fun x : P.sheet φ => (⟨(x : N), w x⟩ : TangentBundle (𝓡 3) N) :=
    (hS.contMDiff_val.contMDiff_tangentMap le_rfl).comp hZ
  obtain ⟨F, hF⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (TangentSpace (𝓡 3) : N → Type _)
    (fun y => {v : TangentSpace (𝓡 3) y | ∀ h : y ∈ P.sheet φ, v = w ⟨y, h⟩})
    (fun y u hu v hv a b _ _ hab h => by
      rw [hu h, hv h, ← add_smul, hab, one_smul])
    fun y => by
      by_cases hy : y ∈ P.sheet φ
      · rcases hy.1.eq_or_lt with h0 | hpos
        · exact ⟨W, hW.mem_nhds (hrW ⟨h0.symm, hy.2⟩), fun z => Y z, hY.contMDiffOn,
            fun z hz h => (heq ⟨z, h⟩ hz).symm⟩
        · obtain ⟨U, r, hU, hyU, -, hr, hrr⟩ := hS.exists_retraction ⟨y, hy⟩ hpos
          set τ := trivializationAt E3 (TangentSpace (𝓡 3) : N → Type _) y with hτ
          set U' : Set N := (U ∩ (fun z => (r z : N)) ⁻¹' τ.baseSet) ∩ τ.baseSet with hU'
          have hU'o : IsOpen U' :=
            ((continuous_subtype_val.comp_continuousOn hr.continuousOn).isOpen_inter_preimage hU
              τ.open_baseSet).inter τ.open_baseSet
          have hyb : y ∈ τ.baseSet := mem_baseSet_trivializationAt E3 _ y
          have hc : ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞
              (fun z => (τ (⟨(r z : N), w (r z)⟩ : TangentBundle (𝓡 3) N)).2) U' := by
            intro z hz
            have h1 := ((τ.contMDiffAt_iff (f := fun x : P.sheet φ =>
              (⟨(x : N), w x⟩ : TangentBundle (𝓡 3) N)) (x₀ := r z)
              (τ.mem_source.2 hz.1.2)).1 (hw (r z))).2
            exact h1.comp_contMDiffWithinAt z ((hr z hz.1.1).mono fun u hu => hu.1.1)
          refine ⟨U', hU'o.mem_nhds
            ⟨⟨hyU, show (r y : N) ∈ τ.baseSet by rw [hrr y hyU hy]; exact hyb⟩, hyb⟩,
            fun z => τ.symm z (τ (⟨(r z : N), w (r z)⟩ : TangentBundle (𝓡 3) N)).2, ?_, ?_⟩
          · refine (τ.contMDiffOn_section_iff hU'o inter_subset_right).2 (hc.congr fun z hz => ?_)
            rw [τ.apply_mk_symm hz.2]
          · intro z hz h
            have he : r z = ⟨z, h⟩ := Subtype.ext (hrr z hz.1.1 h)
            show τ.symm z (τ (⟨(r z : N), w (r z)⟩ : TangentBundle (𝓡 3) N)).2 = w ⟨z, h⟩
            rw [he]
            exact τ.symm_apply_apply_mk hz.2 _
      · exact ⟨(P.sheet φ)ᶜ, hsheet.isOpen_compl.mem_nhds hy, fun z => (0 : E3),
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : N → Type _)).contMDiffOn,
          fun z hz h => absurd h hz⟩
  exact ⟨fun y => F y, F.contMDiff, fun x => hF x x.2⟩

end Extension

/-- The plane as the first two coordinates, with the two exchanged. -/
private def planeUp : E2 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 ![z 1, z 0, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp }

private theorem planeUp_injective : Injective planeUp := fun a b h => by
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  simp [planeUp] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

/-- The change of the sign of the first coordinate. -/
private def flipFirst : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![-EuclideanSpace.proj 0, EuclideanSpace.proj 1,
        EuclideanSpace.proj 2]))
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![-EuclideanSpace.proj 0, EuclideanSpace.proj 1,
        EuclideanSpace.proj 2]))
    (fun y => by ext l; fin_cases l <;> simp)
    (fun y => by ext l; fin_cases l <;> simp)

private theorem flipFirst_apply (y : E3) : flipFirst y = WithLp.toLp 2 ![-(y 0), y 1, y 2] := by
  ext l; fin_cases l <;> simp [flipFirst]

variable (hS : P.IsSheetSurface φ) (hφ : P.IsSheet φ)

include hS hφ in
omit [IsManifold (𝓡∂ 2) ∞ (P.sheet φ)] in
/-- **The chart at a saddle.**  Coordinates of the sheet in which a field is linear at an interior
zero of index one extend to a positive chart of the manifold inside any given neighbourhood. -/
theorem exists_saddleChart (o : Manifold.Orientation (𝓡 3) N)
    {X : ∀ x : P.sheet φ, TangentSpace (𝓡∂ 2) x} {z : P.sheet φ}
    {ec : OpenPartialHomeomorph (P.sheet φ) (EuclideanHalfSpace 2)}
    (hec : ec ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (P.sheet φ)) (hz : z ∈ ec.source)
    (hint : ec.source ⊆ (𝓡∂ 2).interior (P.sheet φ))
    (hlin : ∀ q ∈ ec.source,
      (show E2 from mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (fun r => (ec r).1) q (X q)) =
        WithLp.toLp 2 fun i : Fin 2 =>
          (if (i : ℕ) < 1 then -1 else 1) * ((ec q).1 i - (ec z).1 i))
    {O : Set N} (hO : IsOpen O) (hzO : (z : N) ∈ O) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, (z : N) ∈ e.source ∧ e z = 0 ∧ e.source ⊆ O ∧
      (∃ b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) (z : N)),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e (z : N) (b k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b.orientation = o.toFun (z : N)) ∧
      (∀ q ∈ e.source, 0 < P.height q ∧ (φ q = 1 ↔ e q 2 = 0) ∧
        (0 < (φ q).im ↔ 0 < e q 2)) ∧
      ∀ q : P.sheet φ, (q : N) ∈ e.source →
        mfderiv (𝓡 3) (𝓡 3) e (q : N)
            (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) q (X q)) =
          WithLp.toLp 2 ![e q 0, -(e q 1), 0] := by
  have hzint : (z : N) ∈ {y | 0 < P.height y} :=
    lt_of_le_of_ne z.2.1 fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint z).1 (hint hz)
      ((hS.mem_boundary z).2 h.symm)
  obtain ⟨U, r, hU, hzU, hUpos, hr, hrr⟩ := hS.exists_retraction z hzint
  have hrz : r (z : N) = z := Subtype.ext (hrr _ hzU z.2)
  set ecv : P.sheet φ → E2 := fun q => (ec q).1
  have hecv : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E2) ∞ ecv ec.source :=
    (𝓡∂ 2).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hec)
  set c : E2 := ecv z
  -- the coordinates
  set ψ : N → E3 := fun y =>
    planeUp (ecv (r y) - c) + (φ y).im • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  set V : Set N := (U ∩ r ⁻¹' ec.source) ∩ O
  have hV : IsOpen V := (hr.continuousOn.isOpen_inter_preimage hU ec.open_source).inter hO
  have hzV : (z : N) ∈ V := ⟨⟨hzU, show r (z : N) ∈ ec.source by rw [hrz]; exact hz⟩, hzO⟩
  have hψ : ContMDiffOn (𝓡 3) 𝓘(ℝ, E3) ∞ ψ V := by
    have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, E2) ∞ (fun y => ecv (r y)) V :=
      hecv.comp (hr.mono fun y hy => hy.1.1) fun y hy => hy.1.2
    exact ((planeUp.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      h1).add (hφ.contMDiff_im.contMDiffOn.smul contMDiffOn_const)
  have hψ2 : ∀ y, ψ y 2 = (φ y).im := fun y => by simp [ψ, planeUp]
  have hψ01 : ∀ y, ψ y 0 = (ecv (r y)) 1 - c 1 ∧ ψ y 1 = (ecv (r y)) 0 - c 0 := fun y => by
    simp [ψ, planeUp]
  have hψS : ∀ q : P.sheet φ, (q : N) ∈ V → r (q : N) = q := fun q hq =>
    Subtype.ext (hrr _ hq.1.1 q.2)
  -- the differential along the sheet
  have hdψ : ∀ q : P.sheet φ, (q : N) ∈ V → ∀ v : E2,
      (show E3 from mfderiv (𝓡 3) 𝓘(ℝ, E3) ψ (q : N)
        (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) q v)) =
      planeUp (show E2 from mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) ecv q v) := by
    intro q hq v
    have hqs : q ∈ ec.source := by
      have := hq.1.2
      rwa [mem_preimage, hψS q hq] at this
    have hev : (ψ ∘ (Subtype.val : P.sheet φ → N)) =ᶠ[𝓝 q]
        (fun u => planeUp (u - c)) ∘ ecv := by
      filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds hq] with p hp
      simp [ψ, Function.comp_apply, hψS p hp, p.2.2]
    refine ((mfderiv_comp_apply q ((hψ.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp))
      ((hS.contMDiff_val q).mdifferentiableAt (by simp)) v).symm.trans ?_)
    rw [hev.mfderiv_eq]
    have hl : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun u => planeUp (u - c)) (ecv q) planeUp :=
      (planeUp.hasFDerivAt.comp (ecv q) ((hasFDerivAt_id (ecv q)).sub_const c)).hasMFDerivAt
    exact DFunLike.congr_fun (hl.comp q ((hecv.contMDiffAt
      (ec.open_source.mem_nhds hqs)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  -- it is a chart
  set D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) 𝓘(ℝ, E3) ψ (z : N)
  have hψd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E3) ψ (z : N) :=
    (hψ.contMDiffAt (hV.mem_nhds hzV)).mdifferentiableAt (by simp)
  have hinjD : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have him : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) (z : N) v) = 0 := by
      have h := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasMFDerivAt.comp (z : N)
        hψd.hasMFDerivAt
      have heq : ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) : E3 → ℝ) ∘ ψ =
          fun y => (φ y).im := funext fun y => by simp [hψ2]
      rw [heq] at h
      refine (DFunLike.congr_fun h.mfderiv v).trans ?_
      show (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) (D v) = 0
      rw [hv, map_zero]
    obtain ⟨u, hu⟩ : ∃ u : E2,
        mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) z u = v := by
      let A : E2 →L[ℝ] E3 := mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) z
      let B : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) (z : N)
      have hBA : ∀ u, B (A u) = 0 := fun u => by
        refine (mfderiv_comp_apply z ((hφ.contMDiff_im _).mdifferentiableAt (by simp))
          ((hS.contMDiff_val z).mdifferentiableAt (by simp)) u).symm.trans ?_
        rw [show ((fun y => (φ y).im) ∘ (Subtype.val : P.sheet φ → N)) = fun _ => (0 : ℝ) from
          funext fun p => by simp [p.2.2], mfderiv_const]
        rfl
      have hB0 : B.toLinearMap ≠ 0 := fun h =>
        hφ.regular _ z.2.1 z.2.2 (ContinuousLinearMap.coe_injective h)
      have hle : LinearMap.range A.toLinearMap ≤ LinearMap.ker B.toLinearMap := by
        rintro _ ⟨u, rfl⟩
        exact hBA u
      have hrk : finrank ℝ (LinearMap.range A.toLinearMap) = 2 :=
        (LinearMap.finrank_range_of_inj (f := A.toLinearMap) (hS.injective_mfderiv z)).trans
          finrank_euclideanSpace_fin
      have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := B.toLinearMap) hB0
      rw [finrank_euclideanSpace_fin] at hker
      have hmem : v ∈ LinearMap.ker B.toLinearMap := him
      rwa [← Submodule.eq_of_le_of_finrank_eq hle (by omega)] at hmem
    have h0 : planeUp (show E2 from mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) ecv z u) = 0 := by
      rw [← hdψ z hzV u, hu]
      exact hv
    have h1 : (show E2 from mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) ecv z u) = 0 :=
      planeUp_injective (h0.trans (map_zero _).symm)
    have hmd : ec.MDifferentiable (𝓡∂ 2) (𝓡∂ 2) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hec).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hec).mdifferentiableOn (by simp)⟩
    have h2 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) ecv z u =
        (show E2 from mfderiv (𝓡∂ 2) (𝓡∂ 2) ec z u) :=
      DFunLike.congr_fun ((ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2)).comp z
        (hmd.mdifferentiableAt hz).hasMFDerivAt).mfderiv u
    have h3 : mfderiv (𝓡∂ 2) (𝓡∂ 2) ec z u = mfderiv (𝓡∂ 2) (𝓡∂ 2) ec z 0 := by
      rw [map_zero]
      exact h2.symm.trans h1
    have hu0 : u = 0 := hmd.mfderiv_injective hz h3
    rw [← hu, hu0]
    exact (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) z).map_zero
  have hbij : Bijective D :=
    ⟨hinjD, (LinearMap.injective_iff_surjective (f := (D : E3 →ₗ[ℝ] E3))).1 hinjD⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hV hψ hzV hbij
  set e₀ : OpenPartialHomeomorph N E3 := Φ.toOpenPartialHomeomorph.restrOpen V hV
  have he₀ : ∀ y ∈ e₀.source, e₀ y = ψ y := fun y hy => (hΦ hy.1).symm
  have he₀a : e₀ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N :=
    e₀.mem_maximalAtlas_of_contMDiffOn (Φ.contMDiffOn_toFun.mono fun y hy => hy.1)
      (Φ.contMDiffOn_invFun.mono fun y hy => hy.1)
  have hze₀ : (z : N) ∈ e₀.source := ⟨hzΦ, hzV⟩
  have hd₀ : ∀ y ∈ e₀.source, mfderiv (𝓡 3) (𝓡 3) e₀ y = mfderiv (𝓡 3) 𝓘(ℝ, E3) ψ y :=
    fun y hy => (eventuallyEq_of_mem (e₀.open_source.mem_nhds hy) he₀).mfderiv_eq
  -- the frame of the coordinates
  let A : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofBijective (D : E3 →ₗ[ℝ] E3) hbij
  let std : Basis (Fin (finrank ℝ E3)) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)
  have hstd : ∀ k, std k =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := fun k => by
    simp [std]
  let b₀ : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) (z : N)) := std.map A.symm
  have hb₀ : ∀ k, mfderiv (𝓡 3) (𝓡 3) e₀ (z : N) (b₀ k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := fun k => by
    rw [hd₀ _ hze₀, ← hstd]
    exact A.apply_symm_apply (std k)
  have hfield : ∀ q : P.sheet φ, (q : N) ∈ e₀.source →
      mfderiv (𝓡 3) (𝓡 3) e₀ (q : N)
          (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) q (X q)) =
        WithLp.toLp 2 ![e₀ q 0, -(e₀ q 1), 0] := by
    intro q hq
    rw [hd₀ _ hq, he₀ _ hq]
    refine (hdψ q hq.2 (X q)).trans ?_
    have hqs : q ∈ ec.source := by
      have := hq.2.1.2
      rwa [mem_preimage, hψS q hq.2] at this
    rw [hlin q hqs, (hψ01 _).1, (hψ01 _).2, hψS q hq.2]
    ext i; fin_cases i <;> simp [planeUp, ecv, c]
  have hbase : ∀ q ∈ e₀.source, 0 < P.height q ∧ (φ q = 1 ↔ e₀ q 2 = 0) ∧
      (0 < (φ q).im ↔ 0 < e₀ q 2) := fun q hq => by
    obtain ⟨h1, h2⟩ := hUpos q hq.2.1.1
    rw [he₀ q hq, hψ2]
    exact ⟨h1, ⟨fun h => by simp [h], fun h => hφ.eq_one_of_im_eq_zero h1.le h h2.le⟩, Iff.rfl⟩
  have he₀z : e₀ z = 0 := by
    rw [he₀ _ hze₀]
    ext i; fin_cases i <;> simp [ψ, planeUp, hrz, z.2.2, c]
  by_cases hor : b₀.orientation = o.toFun (z : N)
  · exact ⟨e₀, he₀a, hze₀, he₀z, fun y hy => hy.2.2, ⟨b₀, hb₀, hor⟩, hbase, hfield⟩
  -- otherwise the first coordinate changes its sign
  set e := e₀.transHomeomorph flipFirst.toHomeomorph
  have hea : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N :=
    e.mem_maximalAtlas_of_contMDiffOn
      (flipFirst.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he₀a))
      ((contMDiffOn_symm_of_mem_maximalAtlas he₀a).comp
        flipFirst.symm.contDiff.contMDiff.contMDiffOn fun _ h => h)
  have hde : ∀ y ∈ e₀.source, ∀ v, mfderiv (𝓡 3) (𝓡 3) e y v =
      flipFirst (show E3 from mfderiv (𝓡 3) (𝓡 3) e₀ y v) := fun y hy v => by
    have hm : MDifferentiableAt (𝓡 3) (𝓡 3) e₀ y :=
      ((contMDiffOn_of_mem_maximalAtlas he₀a).contMDiffAt
        (e₀.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    exact DFunLike.congr_fun
      ((flipFirst.hasFDerivAt.hasMFDerivAt).comp y hm.hasMFDerivAt).mfderiv v
  let i₀ : Fin (finrank ℝ E3) := Fin.cast finrank_euclideanSpace_fin.symm 0
  refine ⟨e, hea, hze₀, ?_, fun y hy => hy.2.2,
    ⟨b₀.unitsSMul (Function.update 1 i₀ (-1)), fun k => ?_, ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
  · show flipFirst (e₀ z) = 0
    rw [he₀z, map_zero]
  · rw [hde _ hze₀, Basis.unitsSMul_apply]
    have hk : (show E3 from mfderiv (𝓡 3) (𝓡 3) e₀ (z : N)
        ((Function.update (1 : Fin (finrank ℝ E3) → ℝˣ) i₀ (-1) k) • b₀ k)) =
        ((Function.update (1 : Fin (finrank ℝ E3) → ℝˣ) i₀ (-1) k : ℝˣ) : ℝ) •
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := by
      rw [← hb₀ k]
      exact map_smul (mfderiv (𝓡 3) (𝓡 3) e₀ (z : N)) _ _
    rw [hk, map_smul, flipFirst_apply]
    by_cases hk0 : k = i₀
    · subst hk0
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp [i₀]
    · have hk1 : Fin.cast finrank_euclideanSpace_fin k ≠ 0 := fun h => hk0 (by
        simp [i₀, ← h])
      rw [Function.update_of_ne hk0]
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp [hk1.symm]
  · rw [Basis.orientation_neg_single]
    exact ((b₀.orientation_eq_or_eq_neg (o.toFun (z : N))).resolve_left (Ne.symm hor)).symm
  · obtain ⟨h1, h2, h3⟩ := hbase q hq
    have h : e q 2 = e₀ q 2 := by
      show flipFirst (e₀ q) 2 = _
      rw [flipFirst_apply]
      rfl
    rw [h]
    exact ⟨h1, h2, h3⟩
  · rw [hde _ hq, hfield q hq]
    show flipFirst _ = WithLp.toLp 2 ![flipFirst (e₀ q) 0, -(flipFirst (e₀ q) 1), 0]
    rw [flipFirst_apply, flipFirst_apply]
    ext l; fin_cases l <;> simp

end FurtherProofs.RationalSurgery.Canon.Sutured.Piece.IsSheetSurface

end
