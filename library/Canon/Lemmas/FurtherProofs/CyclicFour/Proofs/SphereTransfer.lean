/-
Framed spheres of a covering, moved into a piece of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.SheetTransfer

/-!
# Framed spheres of a piece

Let `j : K → M` be an injective immersion of four-manifolds and `E` a manifold over `M` with an
action of a group.  A framed sphere of `E` whose image in `M` lies in the piece `K` is a framed
sphere of `K`, and its numbers with translates in `E` are sheet numbers in `K`.

## Main results

* `FurtherProofs.CyclicFour.exists_framedSphere_piece`: the sphere in the piece.
* `FurtherProofs.CyclicFour.eventually_sheetNumber_piece`: its sheet numbers.
* `FurtherProofs.CyclicFour.finsum_doublePoints_piece`: the double points of its lift.
* `FurtherProofs.CyclicFour.intersectionNumber_squeeze`: the part of a disc in a smaller disc.
-/

open Set Function Filter Topology Metric Manifold DiscEmbedding
open OpenPartialHomeomorph (univUnitBall)
open scoped Manifold ContDiff
open private bijOn_squeeze preservesAt_squeeze contMDiff_squeeze from
  Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Transfer

noncomputable section

namespace FurtherProofs.CyclicFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {M K : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] {j : K → M}
  {E E' Γ : Type*} [TopologicalSpace E] [ChartedSpace (EuclideanHalfSpace 4) E]
  [IsManifold (𝓡∂ 4) ∞ E] [Group Γ] [MulAction Γ E] [MulAction Γ E'] {P : E → M} {i : E' → E}
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {oA : Manifold.Orientation IA A} {oM : Manifold.Orientation (𝓡∂ 4) M}
  (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 j) (hjb : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x))
  (hP : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 P) (hPb : ∀ e, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) P e))

omit [IsManifold (𝓡∂ 4) ∞ M] in
include hj hjb hP hPb in
/-- **A framed sphere of a piece.** A framed sphere of a manifold over `M` whose image in `M` has
transverse double points and lies in the piece `K` is a framed sphere of the piece. -/
theorem exists_framedSphere_piece (g : FramedImmersedSphere E)
    {H : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → K}
    (hH : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ H) (hjH : j ∘ H = P ∘ g.toFun)
    (hint : ∀ p, H p ∈ (𝓡∂ 4).interior K)
    (hd : HasTransverseDoublePointsOn (𝓡 2) (fun x => P (g.core x)) univ) :
    ∃ g' : FramedImmersedSphere K, g'.toFun = H := by
  have hHd : ∀ x, MDifferentiableAt (𝓡 2) (𝓡∂ 4) (fun y => H (y, 0)) x := fun x =>
    (hH.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  refine ⟨⟨H, hH, fun p => ?_, hint, fun p => le_trans (encard_le_encard ?_) (hd.1 (j p)),
    fun x _ y _ hxy he => ?_⟩, rfl⟩
  · have h : Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (P ∘ g.toFun) p) := by
      rw [mfderiv_comp p ((hP _).mdifferentiableAt one_ne_zero)
        ((g.contMDiff p).mdifferentiableAt (by simp))]
      exact (hPb _).comp (g.bijective_mfderiv p)
    rw [← hjH, mfderiv_comp p ((hj _).mdifferentiableAt one_ne_zero)
      ((hH p).mdifferentiableAt (by simp))] at h
    exact ((hjb (H p)).of_comp_iff' _).1 h
  · exact fun x hx => ⟨hx.1, (congrFun hjH (x, 0)).symm.trans (congrArg j hx.2)⟩
  · refine (surjective_sumDeriv_lift_iff (fl := fun y => H (y, 0)) (gl := fun y => H (y, 0)) hj hjb
      he (hHd x) (hHd y)).1 ?_
    have h := hd.2 x (mem_univ x) y (mem_univ y) hxy
      ((congrFun hjH (x, 0)).symm.trans ((congrArg j he).trans (congrFun hjH (y, 0))))
    rwa [show (fun x => P (g.core x)) = j ∘ fun y => H (y, 0) from
      funext fun x => (congrFun hjH (x, 0)).symm] at h

variable {g : FramedImmersedSphere E} {g' : FramedImmersedSphere K}
  {gl : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → E'}

/-- **Sheet numbers of a framed sphere of the piece** are numbers with translates above. -/
theorem eventually_sheetNumber_piece (hji : Injective j) (hi : Injective i)
    (hiG : ∀ (x : Γ) e, i (x • e) = x • i e) (horb : ∀ a b : E, P a = P b → ∃ x : Γ, x • a = b)
    (hgl : ∀ p, i (gl p) = g.toFun p) (hg' : ∀ p, P (g.toFun p) = j (g'.toFun p))
    {f : A → K} {fl : A → E'} (hf : MDifferentiable IA (𝓡∂ 4) f)
    (hfl : ∀ x : Γ, MDifferentiable IA (𝓡∂ 4) fun a => x • i (fl a))
    (hPf : ∀ (x : Γ) a, P (x • i (fl a)) = j (f a)) {n : Γ → ℤ}
    (h : ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ∀ x : Γ,
      Transverse IA (𝓡 2) (𝓡∂ 4) (fun a => x • i (fl a)) (g.pushoff v) ∧
      intersectionNumber oA (sphereOrientation 2) (oM.comap P hP hPb)
        (fun a => x • i (fl a)) (g.pushoff v) = n x) :
    ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), Transverse IA (𝓡 2) (𝓡∂ 4) f (g'.pushoff v) ∧
      ∀ x : Γ, sheetNumber oA (sphereOrientation 2) (oM.comap j hj hjb) f (g'.pushoff v) fl
        (fun u => gl (u, v)) x = n x⁻¹ := by
  filter_upwards [h] with v hv
  have hgd : MDifferentiable (𝓡 2) (𝓡∂ 4) (g.pushoff v) :=
    (contMDiff_pushoff g v).mdifferentiable one_ne_zero
  have hgd' : MDifferentiable (𝓡 2) (𝓡∂ 4) (g'.pushoff v) :=
    (contMDiff_pushoff g' v).mdifferentiable one_ne_zero
  have hgv : (fun u => i (gl (u, v))) = g.pushoff v := funext fun u => hgl (u, v)
  refine ⟨transverse_piece hj hjb hP hPb hf hgd' hfl hgd hPf (fun u => hg' (u, v))
    (fun a b he => ?_) fun x => (hv x).1, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := horb (i (fl a)) (g.toFun (b, v)) (by
      rw [hg', ← one_smul Γ (i (fl a)), hPf]
      exact congrArg j he)
    exact ⟨x, hx⟩
  · rw [sheetNumber_piece hj hjb hji hP hPb hi hiG hf hgd' (hfl x⁻¹) (hgv ▸ hgd) (hPf x⁻¹)
      fun u => (congrArg P (hgl (u, v))).trans (hg' (u, v)), hgv]
    exact (hv x⁻¹).2

open scoped Classical in
/-- **The double points of the lift** of a framed sphere of the piece are those above. -/
theorem finsum_doublePoints_piece (hji : Injective j) (hi : Injective i)
    (hgl : ∀ p, i (gl p) = g.toFun p) (hg' : ∀ p, P (g.toFun p) = j (g'.toFun p)) :
    (∑ᶠ p : S2 × S2, if p.1 ≠ p.2 ∧ gl (p.1, 0) = gl (p.2, 0) then
      intersectionSign (sphereOrientation 2) (sphereOrientation 2) (oM.comap j hj hjb)
        g'.core g'.core p.1 p.2 else 0) =
      ∑ᶠ p ∈ {p : S2 × S2 | p.1 ≠ p.2}, intersectionSign (sphereOrientation 2)
        (sphereOrientation 2) (oM.comap P hP hPb) g.core g.core p.1 p.2 := by
  rw [finsum_mem_def]
  refine finsum_congr fun p => ?_
  have hd : ∀ x, MDifferentiableAt (𝓡 2) (𝓡∂ 4) g.core x :=
    (contMDiff_pushoff g 0).mdifferentiable one_ne_zero
  have hd' : ∀ x, MDifferentiableAt (𝓡 2) (𝓡∂ 4) g'.core x :=
    (contMDiff_pushoff g' 0).mdifferentiable one_ne_zero
  by_cases hp : p.1 = p.2
  · rw [if_neg fun h => h.1 hp,
      indicator_of_notMem (show p ∉ {p : S2 × S2 | p.1 ≠ p.2} from fun h => h hp)]
  rw [indicator_of_mem (show p ∈ {p : S2 × S2 | p.1 ≠ p.2} from hp)]
  by_cases he : gl (p.1, 0) = gl (p.2, 0)
  · have hc : P ∘ g.core = j ∘ g'.core := funext fun x => hg' (x, 0)
    rw [if_pos ⟨hp, he⟩]
    exact intersectionSign_piece_lift hj hjb hji hP hPb (hd' _) (hd' _) (hd _) (hd _) hc hc
      ((hgl _).symm.trans ((congrArg i he).trans (hgl _)))
  · have hne : g.core p.1 ≠ g.core p.2 := fun h =>
      he (hi ((hgl _).trans (Eq.trans h (hgl _).symm)))
    rw [if_neg fun h => he h.2, intersectionSign_of_ne hne]

omit [IsManifold (𝓡∂ 4) ∞ E] in
/-- **The part of a disc in a smaller disc.** A surface which meets a disc only over the open disc
of radius `R` has with that part the number it has with the disc. -/
theorem intersectionNumber_squeeze {o : Manifold.Orientation (𝓡∂ 4) M}
    {m : EuclideanSpace ℝ (Fin 2) → M} {h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    (hm : MDifferentiable (𝓡 2) (𝓡∂ 4) m) (hh : MDifferentiable (𝓡 2) (𝓡∂ 4) h) {R : ℝ}
    (hR : 0 < R) (hout : ∀ w, R ≤ ‖w‖ → ∀ b, m w ≠ h b)
    (ht : Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) m h) :
    Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun w => m (R • univUnitBall w)) h ∧
      intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
        (fun w => m (R • univUnitBall w)) h =
      intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o m h := by
  set σ : P₂ → P₂ := fun w => R • univUnitBall w
  have hσ : MDifferentiable (𝓡 2) (𝓡 2) σ := (contMDiff_squeeze R).mdifferentiable (by simp)
  rw [show (fun w => m (σ w)) = m ∘ σ from rfl]
  refine ⟨fun a b hab z => ?_, ?_⟩
  · obtain ⟨⟨u, w⟩, hu⟩ := ht (σ a) b hab z
    obtain ⟨Q, hQ, -⟩ := preservesAt_squeeze hR a
    let Q' : P₂ ≃ₗ[ℝ] P₂ := Q
    refine ⟨(Q'.symm u, w), ?_⟩
    rw [Manifold.sumDeriv_apply, mfderiv_comp a (hm _) (hσ a), ← hu, Manifold.sumDeriv_apply]
    refine congrArg (· + _) ?_
    show mfderiv (𝓡 2) (𝓡∂ 4) m (σ a) (mfderiv (𝓡 2) (𝓡 2) σ a (Q'.symm u)) = _
    exact congrArg _ ((hQ _).symm.trans (Q'.apply_symm_apply u))
  · rw [← pairSum_univ, pairSum_rename (f := m) (g := h) 1 (bijOn_squeeze hR) (fun a _ b _ =>
        (intersectionSign_comp (g := h) (τ := id) o (preservesAt_squeeze hR a)
          ((sphereOrientation 2).preservesAt_id b) (hσ a) mdifferentiableAt_id (hm _)
          (hh b)).trans (one_mul _).symm), one_mul,
      pairSum_congr (X' := univ) (fun a b _ hne => ?_), pairSum_univ]
    refine iff_of_true (mem_ball_zero_iff.2 (not_le.1 fun hle => hne ?_)) (mem_univ a)
    exact intersectionSign_of_ne (hout a hle b)

end FurtherProofs.CyclicFour
