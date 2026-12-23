/-
The Chern class of a 2-handlebody on the closed cores of its handles.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Dictionary.Value
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Parallel
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.BoundaryFrame
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.DiscField
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.DiscPairs
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.OuterReading
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.RadialField
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.SliceTurn

/-!
# The Chern class on the closed cores

The 2-handlebody of a framed link has an almost complex structure off some points, with a positive
normal on the boundary.  The value of its Chern class on the core of a handle, closed in the ball, is
the charge of the normal less one, up to odd multiples of the linking numbers.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_odd_capValue_eq`
-/

open scoped Manifold ContDiff Topology Real
open Metric Set Function Module FloerAnalysis FloerAnalysis.LoopSurgery FurtherNotions.SpinSurface
  AlgebraicTopology FloerTheory.NegativeDefinite Canon Canon.SphereThree Knot.Tube

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
  {η : Fin m → ℂ × ℂ → W}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The frame along a longitude, in the manifold. -/
theorem differential_longFrame {L : Canon.Link} {oM : ManifoldOrientation (𝓡 3) M}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (G : L.IsSurgeryGluing oM τ ψ σ)
    (l : Fin L.numComponents) {r : ℝ} (hr : 0 < r) (a : Circle) (v : E3) :
    (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (G.longPoint l r a)
      (G.longFrame l hr (a, v)) : E3) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ l) (0, (r : ℂ) * a) (UnknotTube.splitEquiv v) := by
  have h := bijective_differential (G.isLocalDiffeomorphAt_exterior (G.longPoint_notMem l hr a))
    (by simp)
  show differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (G.longPoint l r a)
    (Canon.Link.IsSurgeryGluing.solidReadMap ψ (σ l) (G.longPoint l r a) (1, (r : ℂ) * a) v) = _
  simp only [Canon.Link.IsSurgeryGluing.solidReadMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rw [← Canon.Link.tubeCover_zero, Canon.Link.onSolidTorus_tubeCover
    (G.isTubeSystem_solid.differential_add_one l)]
  exact ContinuousLinearMap.IsInvertible.self_apply_inverse
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2),
      rfl⟩ _

/-- **The Chern class on the closed cores.** -/
theorem exists_odd_capValue_eq (hW : Kirby.IsTwoHandlebodyData oW T φ b η) {j : C(M, W)}
    (hj : IsBoundaryPiece j) {g : sphere (0 : E4) 1 → M}
    (hgj : ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 / 2 → T i p ≠ x) → j (g x) = b x)
    (R : T.SpaceReading) {σ : Fin R.link.numComponents → ℝ × ℂ → M}
    (G : R.link.toLink.IsSurgeryGluing o.toOther R.tube (g ∘ R.toDiffeo.symm) σ)
    (hs : ∀ i, tubeSign (R.tube i) = 1) {S : AlmostComplexPair oW}
    {c : relativeCocycles ℤ W ℤ (∅ : Set W) 2} (hc : S.IsChernClass (Submodule.Quotient.mk c))
    {u : ∀ y : M, TangentSpace (𝓡 3) y}
    (huc : Continuous fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))
    (hu : IsPositiveNormal o j S.J u) {v : NonsingularVectorField 3 M}
    {w : ∀ y : M, TangentSpace (𝓡 3) y} {C : Canon.Link}
    (hcf : R.link.toLink.IsChargeField R.tube (g ∘ R.toDiffeo.symm) σ v w C)
    (hk : ∀ i l, AreDisjointLoops (C.curve l) (R.link.curve i))
    (huv : AreHomotopicOn {(g ∘ R.toDiffeo.symm) northPole}ᶜ u fun x => v x) :
    ∃ d : Fin R.link.numComponents → ℤ, (∀ i, Odd (d i)) ∧ ∀ i, capValue φ c.1 i =
      R.link.toLink.locusCharge C hk (R.index i) +
        ∑ l, R.link.linkingMatrix (R.index i) l * d l - 1 := by
  have := Kirby.Trace.t2Space (Kirby.attachingMap T) (Kirby.continuous_attachingMap T)
  have : T2Space W := φ.t2Space
  have : CompactSpace W := φ.compactSpace
  obtain ⟨ζ, hζ⟩ := exists_isPairPrimitive S hc c rfl
  have hψ := mem_singularCocycles_iff.1 (SpinC.rat_mem_relativeCocycles c).2
  set ψ : singularCochain W ℚ 2 := fun s => (c.1 s : ℚ)
  -- outside the tubes
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hr1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hF := R.contMDiff_spaceMap
  have hFo := R.preserves_spaceMap
  set F := R.spaceMap
  have hout : ∀ x : outerSpace R.tube (1 / 4), ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 3 / 2 → T i p ≠ F x :=
    fun x i p hp => R.apply_ne_spaceMap hr x.2 i (hp.trans_lt lt_compressRadius_quarter)
  have hgF : ∀ x : outerSpace R.tube (1 / 4), j (g (F x)) = b ((1 : ℝ) • (F x : E4)) := fun x => by
    rw [one_smul]
    exact hgj _ fun i p hp => hout x i p hp.le
  have hjS : ∀ y, j y ∉ S.punctures := fun y hy =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (S.isInterior _ hy) (hj.2.2.2 y)
  have hclosed : ∀ x : outerSpace R.tube (1 / 4), F x ∉ T.closedTube := fun x h => by
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
    exact hout x i p ((mem_closedBall_zero_iff.1 hp).trans (by norm_num)) e
  let top : C(↥(outerSpace R.tube (1 / 4)), RadialPoint T b F S) :=
    ⟨fun x => ⟨(1, x), smul_mem_smoothBall (hclosed x) ⟨zero_le_one, le_rfl⟩,
      hgF x ▸ hjS _⟩, by fun_prop⟩
  have hld : ∀ x : outerSpace R.tube (1 / 4), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g ∘ F) x :=
    fun x => G.isLocalDiffeomorphAt_exterior (outerSpace_subset_complement G.tubes hr x.2)
  let V : C(↥(outerSpace R.tube (1 / 4)), E3) := ⟨fun x => pullVector (g ∘ F) u x,
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_pullVector (hld x) huc).comp continuous_subtype_val.continuousAt⟩
  have hgo : ∀ x : outerSpace R.tube (1 / 4),
      (Manifold.Orientation.euclidean 3).PreservesAt o (g ∘ F) x := fun x => by
    have h := G.preservesOrientationAt (outerSpace_subset_complement G.tubes hr x.2)
    rw [← Manifold.Orientation.toOther_euclidean] at h
    exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 h
  obtain ⟨g₀, f, hgf, hf⟩ := exists_radialPairs S hW hF hFo ⟨Subtype.val, continuous_subtype_val⟩
    hclosed top (fun x => rfl) V fun x =>
      upwards_ballFrame_pos hW hF hFo hj.1 hgj (hout x) (hld x) (hgo x) (top x).2.2 hu
  let pr : C(RadialPair T b F S, SpacePair) := ⟨fun q => ⟨q.1.2, q.2.2⟩, by fun_prop⟩
  obtain ⟨d, hd, hdisc⟩ := exists_odd_discField G R.hasTubeFramings hs hcf hk hr hr1 huv
    (P := pr.comp g₀) (Q := pr.comp f) ((ContinuousMap.Homotopic.refl pr).comp hgf) fun x => (hf x).2
  refine ⟨d, hd, fun i => ?_⟩
  obtain ⟨e, he, hwind⟩ := hdisc (R.index i)
  obtain ⟨s, hsi, hs1⟩ := exists_discPairs G hj.1 hj.2.2.1 hjS huc hu (R.index i) (1 / 4) e he
  let Γ := outerLongitude G (R.index i) hr
  have hFΓ : ∀ z : Circle, F (Γ z) = T i (Complex.arg z, (compressRadius (1 / 4) : ℂ)) :=
    R.spaceMap_outerLongitude G i hr
  -- the cone
  have hcone : discValue ψ ((ballMap φ).comp (coneDisc T i (compressRadius (1 / 4)))) =
      loopValue ζ ((radialSection S hW hF hFo).comp (f.comp Γ)) := by
    obtain ⟨D, hD, -⟩ := exists_coneFamily
      (⟨fun q => Γ q.2, by fun_prop⟩ : C(Unit × Circle, E3))
    refine discValue_eq_of_homotopic hW hF hFo hψ hζ
      (G := g₀.comp (D.comp ⟨fun z => ((), z), by fun_prop⟩)) ?_ fun z => ?_
    · have e : (g₀.comp (D.comp ⟨fun z => ((), z), by fun_prop⟩)).comp discRim =
          (g₀.comp ⟨Subtype.val, continuous_subtype_val⟩).comp Γ :=
        ContinuousMap.ext fun z => congrArg g₀ (hD () z)
      rw [e]
      exact hgf.comp (ContinuousMap.Homotopic.refl Γ)
    · have e : ((f (Γ z)).1.1.1 : ℝ × E3) = (1, (Γ z : E3)) := congrArg Subtype.val (hf (Γ z)).1
      show ‖(z : ℂ)‖ • (T i (Complex.arg z, (compressRadius (1 / 4) : ℂ)) : E4) =
        ((f (Γ z)).1.1.1 : ℝ × E3).1 • (F ((f (Γ z)).1.1.1 : ℝ × E3).2 : E4)
      rw [e, Circle.norm_coe, hFΓ]
  -- the disc of the boundary
  have hdisc1 : discValue ψ ((pairPoint S).comp s) = loopValue ζ (s.comp discRim) :=
    discValue_eq_loopValue hζ hsi
  have hpt : ∀ z, pairPoint S (s z) = j (σ (R.index i) (0, ((1 / 4 : ℝ) : ℂ) * z)) := fun z =>
    congrArg Bundle.TotalSpace.proj (hs1 z)
  have hσΓ : ∀ z : Circle, σ (R.index i) (0, ((1 / 4 : ℝ) : ℂ) * z) = g (F (Γ z)) :=
    G.longPoint_eq (R.index i) hr
  have hcap : capValue φ ψ i = discValue ψ ((ballMap φ).comp (coneDisc T i (compressRadius (1 / 4)))) -
      discValue ψ ((pairPoint S).comp s) := by
    refine capValue_eq_sub_discValue (R := ℚ) hW hψ i
      (by linarith [lt_compressRadius_quarter]) (fun z => ?_) (fun z => ?_) fun z p hp h => ?_
    · refine (hpt _).trans ((congrArg j (hσΓ z)).trans ?_)
      rw [hgF, one_smul, hFΓ]
    · rw [ContinuousMap.comp_apply, hpt]
      exact hj.2.2.2 _
    · rw [ContinuousMap.comp_apply, hpt, ← hgj p fun k q hq => hp k q.1 q.2
        (hq.le.trans lt_compressRadius_quarter.le)] at h
      refine R.solid_ne G hp (R.index i) 0 ?_ (hj.2.1.injective h)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 z.2)
  -- the pairs along the rim
  let h : C(Circle, RadialPair T b F S) := f.comp Γ
  have hA := (isTubeReading_radialPair S hW hF hFo).comp h.continuous
  let x : C(Circle, E3) := ⟨fun z => (h z).1.2.1, by fun_prop⟩
  let y : C(Circle, E3) := ⟨fun z => (h z).1.2.2, by fun_prop⟩
  let y' : C(Circle, E3) := ⟨fun z => G.longFrame (R.index i) hr (z, e (discRim z)), by fun_prop⟩
  have hturn := loopValue_slicePair_sub hζ hA (fun z => (h z).1.1.2.2) (x := x) (y := y) (y' := y')
    (fun z => (h z).2.1) (fun z => (h z).2.2) hwind
  have hs2 : s.comp discRim = slicePair S hA (fun z => (h z).1.1.2.2) x y' :=
    ContinuousMap.ext fun z => Subtype.ext <| (hs1 (discRim z)).trans <| by
      have e1 : ((h z).1.1.1 : ℝ × E3) = (1, (Γ z : E3)) := congrArg Subtype.val (hf (Γ z)).1
      have e2 : x z = pullVector (g ∘ F) u (Γ z) := (hf (Γ z)).2
      have hb : ∀ w : E3, (ballFrame T b F (h z).1.1.1 (w, 0) : E4) =
          mfderiv (𝓡 3) (𝓡∂ 4) j (g (F (Γ z))) (mfderiv (𝓡 3) (𝓡 3) (g ∘ F) (Γ z) w) := fun w =>
        (congrArg (fun p : ℝ × E3 => (ballFrame T b F p (w, 0) : E4)) e1).trans
          (ballFrame_one_apply hW hF hj.1 hgj (hout (Γ z))
            ((hld (Γ z)).contMDiffAt.mdifferentiableAt (by simp)) w)
      have hp : j (σ (R.index i) (0, ((1 / 4 : ℝ) : ℂ) * z)) =
          b ((h z).1.1.1.1 • (F (h z).1.1.1.2 : E4)) := by
        rw [hσΓ, hgF]
        exact congrArg (fun p : ℝ × E3 => b (p.1 • (F p.2 : E4))) e1.symm
      refine congrArg₂ (fun (p : W) (V : E4 × E4) => (⟨p, V⟩ : Bundle.TotalSpace (E4 × E4)
        ((TangentSpace (𝓡∂ 4) : W → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : W → Type)))) hp
        (Prod.ext ?_ ?_)
      · refine (congrArg (fun q => (mfderiv (𝓡 3) (𝓡∂ 4) j q (u q) : E4)) (hσΓ z)).trans
          (Eq.trans ?_ (hb (x z)).symm)
        rw [e2]
        exact congrArg (fun w : E3 => (mfderiv (𝓡 3) (𝓡∂ 4) j (g (F (Γ z))) w : E4))
          (differential_pullVector (hld (Γ z))).symm
      · exact (congrArg₂ (fun q (w : E3) => (mfderiv (𝓡 3) (𝓡∂ 4) j q w : E4)) (hσΓ z)
          (differential_longFrame G (R.index i) hr z _).symm).trans (hb (y' z)).symm
  have hval : capValue φ ψ i = ((capValue φ c.1 i : ℤ) : ℚ) :=
    (congrArg₂ (· - ·) (discValue_comp (Int.castAddHom ℚ) c.1 _)
      (discValue_comp (Int.castAddHom ℚ) c.1 _)).trans (map_sub (Int.castAddHom ℚ) _ _).symm
  have hrad : (radialSection S hW hF hFo).comp h = slicePair S hA (fun z => (h z).1.1.2.2) x y := rfl
  refine Int.cast_injective (α := ℚ) ?_
  rw [← hval, hcap, hcone, hdisc1, hs2, hrad, ← neg_sub, hturn, neg_neg]

end FurtherNotions.QuadraticCorrection

end
