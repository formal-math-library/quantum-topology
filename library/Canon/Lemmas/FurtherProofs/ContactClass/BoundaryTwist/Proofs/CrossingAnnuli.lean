/-
The sign at which the circles of a twisted open book of the sphere cross.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.MeridianInSpace
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SharedSurgery
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.TorusLinking
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Side

/-!
# The sign of a crossing from two annuli

Let `X` come from a manifold `N` in space by one more twist along a knot.  Two circles on the
surface of a diagram of `X` cross once, and off the new knot annuli join one of them to the meridian
of its tube and the other one to the parallel.  The sign of the crossing is then the product of the
directions of the two annuli.

## Main result

* `FurtherProofs.ContactClass.crossingSign_eq_mul`
-/

open Set Filter Function Topology Knot FloerAnalysis HeegaardFloer
open Canon (differential)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold Real unitInterval ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {N X : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}

/-- **The sign of a crossing from two annuli.** -/
theorem crossingSign_eq_mul (hN : ∀ p, ∃ φ, IsSpaceChart N p φ)
    (hTo : T.PreservesOrientation N.orientation) (D : DualTube N X (backTurn T))
    (AD : AnalyticDiagram (-X.orientation))
    (hD : D.tube.closedTube ⊆ AD.upperBody \ AD.lowerBody) {P : PointedDiagram}
    {ι : P.Surface → X.carrier}
    (hp : MOV.IsPlaced (M := (reversed X).toClosed) P ∅ (interior AD.lowerBody) ι)
    {b g : C(Circle, P.Surface)} (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ g) (hbg : ∀ s t, b s = g t ↔ s = 1 ∧ t = 1)
    (hne : crossingSign b g 1 1 ≠ 0) {ε δ : ℤ}
    {B G : C(Circle × I, ↥(AD.upperBody \ range (D.knot 0)))}
    (hB0 : ∀ u, (B (u, 0) : X.carrier) = ι (b u))
    (hB1 : ∀ t : ℝ, (B (Circle.exp t, 1) : X.carrier) = D.tube 0 (0, Circle.exp (ε * t)))
    (hG0 : ∀ u, (G (u, 0) : X.carrier) = ι (g u))
    (hG1 : ∀ t : ℝ, (G (Circle.exp t, 1) : X.carrier) = D.tube 0 (δ * t, 1)) :
    crossingSign b g 1 1 = ε * δ := by
  obtain ⟨h, w, hh, -, hup, hlow, hreg, -⟩ := exists_side AD
  have hV : ∀ y, y ∈ interior AD.lowerBody ↔ h y < 0 := fun y => by
    rw [MOV.interior_fst_eq AD.isDiagram.complexStructure.isHeegaardSplitting, mem_compl_iff, hup,
      not_le]
  have hι0 : ∀ x, h (ι x) = 0 := fun x => by
    have h1 := hp.range_eq.subset (mem_range_self x)
    rw [show interior AD.lowerBody = {y | h y < 0} from Set.ext hV] at h1
    exact frontier_lt_subset_eq hh.continuous continuous_const h1
  obtain ⟨p, hp0⟩ : ∃ p, h p < 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hp.range_eq.subset (mem_range_self (b 1))
    rw [show interior AD.lowerBody = ∅ from eq_empty_of_forall_notMem fun y hy =>
      (hcon y).not_gt ((hV y).1 hy), frontier_empty] at h1
    exact h1
  obtain ⟨φ, hφ⟩ := hN (D.toBase p)
  have hcore : ∀ x ∈ range (D.knot 0), 0 < h x := by
    rintro _ ⟨t, rfl⟩
    exact not_le.1 fun h1 => (hD (D.tube.mem_closedTube_iff_one.2
      ⟨(t, 0), by simp, D.tube.core 0 t⟩)).2 ((hlow _).2 h1)
  -- the picture of the manifold in space
  set Ψ : X.carrier → EuclideanSpace ℝ (Fin 3) := φ ∘ D.toBase
  set U : Set X.carrier := {p}ᶜ ∩ (range (D.knot 0))ᶜ
  have hinj : InjOn Ψ {p}ᶜ := fun x hx y hy hxy =>
    D.toBase.injective (hφ.injOn (D.toBase.injective.ne hx) (D.toBase.injective.ne hy) hxy)
  have hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x := fun x hx =>
    IsLocalDiffeomorphAt.comp (𝓡 3) _ (D.isLocalDiffeomorphAt_toBase hx.2)
      (hφ.isLocalDiffeomorphAt _ (D.toBase.injective.ne hx.1))
  have hpre : ∀ x ∈ U, X.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Ψ x :=
    fun x hx => (hφ.preservesAt _ (D.toBase.injective.ne hx.1)).comp (D.preservesAt_toBase x hx.2)
      ((hφ.isLocalDiffeomorphAt _ (D.toBase.injective.ne hx.1)).contMDiffAt.mdifferentiableAt
        (by simp)) ((D.contMDiffAt_toBase x hx.2).mdifferentiableAt (by simp))
  have hUo : IsOpen U := isOpen_compl_singleton.inter
    ((D.knot.isCompact_range_component 0).isClosed.isOpen_compl)
  obtain ⟨f, hf, hO, hfO⟩ := exists_carried hinj hUo inter_subset_left hloc hh
  have hιU : ∀ x, ι x ∈ U := fun x => ⟨fun h1 => hp0.ne (h1 ▸ hι0 x), fun h1 =>
    (hcore _ h1).ne' (hι0 x)⟩
  have hdf : ∀ y ∈ U, ∀ v, fderiv ℝ f (Ψ y) (differential (𝓡 3) (𝓡 3) Ψ y v) =
      differential (𝓡 3) 𝓘(ℝ, ℝ) h y v := fun y hy v => by
    have h1 : f ∘ Ψ =ᶠ[𝓝 y] h := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy.1] with x hx using hf x hx
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ y) := mdifferentiableAt_iff_differentiableAt.2
      ((hfO.contDiffAt (hO.mem_nhds (mem_image_of_mem _ hy))).differentiableAt (by simp))
    have h3 := mfderiv_comp y h2 ((hloc y hy).contMDiffAt.mdifferentiableAt (by simp))
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv] at h3
    exact (DFunLike.congr_fun h3 v).symm
  -- the tube of the old knot
  have htube : ∀ t w, ‖w‖ ≤ 1 → ∃ y, D.toBase y = T 0 (t, w) ∧ 0 < h y := fun t w hw => by
    obtain ⟨y, hy⟩ := D.toBase.surjective (T 0 (t, w))
    have h1 : y ∈ D.tube.closedTube := by
      rw [← D.toBase_mem_closedTube_iff, hy, closedTube_backTurn]
      exact T.mem_closedTube_iff_one.2 ⟨(t, w), hw, rfl⟩
    exact ⟨y, hy, not_le.1 fun h2 => (hD h1).2 ((hlow y).2 h2)⟩
  have hTp : ∀ t w, ‖w‖ ≤ 1 → T 0 (t, w) ≠ D.toBase p := fun t w hw h1 => by
    obtain ⟨y, hy, hy0⟩ := htube t w hw
    exact hp0.not_gt (D.toBase.injective (hy.trans h1) ▸ hy0)
  have hfT : ∀ t w, ‖w‖ ≤ 1 → 0 < f (φ (T 0 (t, w))) := fun t w hw => by
    obtain ⟨y, hy, hy0⟩ := htube t w hw
    rw [← hy]
    exact hy0.trans_eq (hf y fun h1 => hp0.not_gt (h1 ▸ hy0)).symm
  have hκ : ContDiff ℝ 1 fun t => φ (K 0 t) := contDiff_iff_contDiffAt.2 fun t => by
    have h1 : K 0 t ≠ D.toBase p := T.core 0 t ▸ hTp t 0 (by simp)
    exact (contMDiffAt_iff_contDiffAt.1 ((hφ.isLocalDiffeomorphAt _ h1).contMDiffAt.comp t
      (K.contMDiff 0 t))).of_le (by simp)
  have hpκ : Periodic (fun t => φ (K 0 t)) (2 * π) := fun t => congrArg φ (K.periodic 0 t)
  have hfκ : ∀ t, 0 < f (φ (K 0 t)) := fun t => T.core 0 t ▸ hfT t 0 (by simp)
  -- the two circles in space
  have hpic : ∀ c : C(Circle, P.Surface), ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContDiff ℝ ∞ fun s : ℝ => Ψ (ι (c (Circle.exp s))) := fun c hc =>
    contMDiff_iff_contDiff.1 fun s => ContMDiffAt.comp s (g := Ψ)
      (f := fun s : ℝ => ι (c (Circle.exp s))) (hloc _ (hιU _)).contMDiffAt
      ((hp.contMDiff.comp (hc.comp contMDiff_circleExp)) s)
  have hper : ∀ c : C(Circle, P.Surface),
      Periodic (fun s : ℝ => Ψ (ι (c (Circle.exp s)))) (2 * π) := fun c s => by
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hf0 : ∀ x, f (Ψ (ι x)) = 0 := fun x => (hf _ (hιU x).1).trans (hι0 x)
  have hf1 : ∀ x, fderiv ℝ f (Ψ (ι x)) ≠ 0 := fun x h0 => by
    obtain ⟨v, hv, -⟩ := hreg _ (hι0 x)
    rw [← hdf _ (hιU x), h0] at hv
    exact lt_irrefl _ hv
  have hone : b 1 = g 1 := (hbg 1 1).2 ⟨rfl, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h (ι (b 1)) v := by
    obtain ⟨v, hv, -⟩ := hreg _ (hι0 (b 1))
    exact ⟨-v, by rw [map_neg]; exact neg_pos.2 hv⟩
  -- the annuli in space
  have hann : ∀ (A : C(Circle × I, ↥(AD.upperBody \ range (D.knot 0)))) (c : C(Circle, P.Surface))
      (m q : ℤ), (∀ u, (A (u, 0) : X.carrier) = ι (c u)) →
      (∀ s : ℝ, D.toBase (A (Circle.exp s, 1)) = T 0 (m * s, Circle.exp (q * s))) →
      ∃ ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)),
        (∀ z, ℓ z = spaceTube T φ (z ^ m, (z ^ q : Circle))) ∧
          IsWound f (fun t => φ (K 0 t)) (fun s : ℝ => Ψ (ι (c (Circle.exp s)))) ℓ m := by
    intro A c m q h0 h1
    have hA : ∀ x, 0 ≤ h (A x) := fun x => (hup _).1 (A x).2.1
    have hAp : ∀ x, (A x : X.carrier) ≠ p := fun x h2 => hp0.not_ge (h2 ▸ hA x)
    refine exists_isWound hφ hTp (fun t w hw => (hfT t w hw).le)
      ⟨fun x => D.toBase (A x), continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (g := D.toBase) (f := fun x => (A x : X.carrier))
          (D.contMDiffAt_toBase _ (A x).2.2).continuousAt (by fun_prop)⟩
      (fun x => D.toBase.injective.ne (hAp x)) (fun x => ?_)
      (fun x => (hA x).trans_eq (hf _ (hAp x)).symm) (fun s => congrArg Ψ (h0 _)) h1
    show D.toBase (A x) ∉ _
    rw [← range_reverse, D.toBase_mem_core_iff]
    exact (A x).2.2
  obtain ⟨ℓb, hℓb, hwb⟩ := hann B b (-ε) ε hB0 fun s => by
    have h1 := toBase_tube_backTurn D 0 ((ε * s : ℝ) * Complex.I)
    rw [hB1, Circle.coe_exp, h1]
    congr 2
    simp
  obtain ⟨ℓg, hℓg, hwg⟩ := hann G g δ 0 hG0 fun s => by
    have h1 := toBase_tube_backTurn D (δ * s) 0
    rw [Complex.exp_zero] at h1
    rw [hG1, h1]
    simp
  -- their linking numbers with the core
  let τ : C(Circle × Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x : Circle × Circle => spaceTube T φ (x.1, (x.2 : ℂ)),
      continuous_spaceTube hφ hTp (by fun_prop) fun x => (Circle.norm_coe _).le⟩
  have hτ : ∀ x, τ x ∉ range fun t => φ (K 0 t) := by
    rintro x ⟨t, ht⟩
    exact T.apply_notMem_range 0 _ (Circle.coe_ne_zero x.2) ⟨t, hφ.injOn
      (T.core 0 t ▸ hTp t 0 (by simp)) (hTp _ _ (Circle.norm_coe _).le) ht⟩
  obtain ⟨a, ha⟩ := exists_linkingWith_eq hκ hpκ τ hτ
  have hmer := linkingWith_meridian hφ hTp hTo hκ hpκ (τ.comp Torus.loopSnd) (fun z => by
    show spaceTube T φ (1, (z : ℂ)) = φ (T 0 (0, (z : ℂ)))
    rw [← Circle.exp_zero, spaceTube_exp]) fun _ => hτ _
  have eb := ha (-ε) ε ℓb hwb.notMem hℓb
  have eg := ha δ 0 ℓg hwg.notMem hℓg
  rw [hmer] at eb eg
  have hsign := sign_tripleProduct_picture hp hV hb hg hone (hh.mdifferentiable (by simp) _)
    ((hloc _ (hιU _)).contMDiffAt.mdifferentiableAt (by simp)) (hpre _ (hιU _)) hv
  have key := sign_crossing_eq hO hfO hκ hpκ hfκ (hpic b hb) (hper b)
    (fun s => mem_image_of_mem _ (hιU _)) (fun s => hf0 _) (fun s => hf1 _) (hpic g hg) (hper g)
    (fun s => mem_image_of_mem _ (hιU _)) (fun s => hf0 _) (fun s => hf1 _) (s₀ := 0) (t₀ := 0)
    (by rw [Circle.exp_zero, hone]) (fun s t hst => by
      have h1 := (hbg _ _).1 (hp.isEmbedding.injective (hinj (hιU _).1 (hιU _).1 hst))
      rw [Circle.exp_eq_one, Circle.exp_eq_one] at h1
      simpa using h1) hwb hwg (v := differential (𝓡 3) (𝓡 3) Ψ (ι (b 1)) v) (by
        rw [Circle.exp_zero]
        exact hv.trans_eq (hdf _ (hιU _) v).symm) fun h0 => hne (by
          rw [h0, Real.sign_zero] at hsign
          exact_mod_cast (neg_eq_zero.1 hsign.symm))
  rw [hsign, eb, eg] at key
  have h2 : -ε * (δ * a + 0 * 1) - δ * (-ε * a + ε * 1) = -crossingSign b g 1 1 := by
    exact_mod_cast key
  linarith

end FurtherProofs.ContactClass

end
