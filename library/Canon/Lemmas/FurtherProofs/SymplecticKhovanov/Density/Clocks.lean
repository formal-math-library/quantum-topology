/-
Discs over a base in which a function increases with the time.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.LeavingDiscs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.PlaneLift
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearSpan
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.FixedShears
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.ProductBase

/-!
# Shears at discs that move in the base

Along a translate of the bigon a smooth function of the plane, the position, increases with the time
alone.  When the part of a disc of a product in the base has such a clock and is cut out, the shears
over any open set that the disc meets complete the range of the linearised equation.

## Main definitions

* `SymplecticKhovanov.HasClock v`: a smooth function of the base increases along the disc `v`.

## Main results

* `SymplecticKhovanov.HasClock.exists_isOpen_injective`: injective points over an open set.
* `SymplecticKhovanov.HasClock.hasSpanningDirections`: the shears complete the range.
* `SymplecticKhovanov.hasClock_plane`, `SymplecticKhovanov.hasClock_planes`: the discs of a plane
  and of a pair of planes between different corners have clocks.
-/

open Set Filter Metric HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatDeriv)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]

/-- A smooth function of the manifold `B` increases along the disc `v` of the strip, and depends on
the time alone. -/
def HasClock (n : ℕ) {B : Type*} [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
    (v : C(closedBall (0 : ℂ) 1, B)) : Prop :=
  ∃ (g : B → ℝ) (h : ℝ → ℝ), ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ t, 0 < deriv h t) ∧
    ∀ q ∈ HeegaardFloer.strip, g (stripForm v q) = h q.2

variable {Tα Tβ U : Set (M × B)} {x y : M × B} {u : C(closedBall (0 : ℂ) 1, M × B)}

/-- The part of a disc in the base. -/
def basePart (u : C(closedBall (0 : ℂ) 1, M × B)) : C(closedBall (0 : ℂ) 1, B) :=
  ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ u

omit [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin n → ℂ) B] in
theorem diskExtension_basePart (z : ℂ) : diskExtension (basePart u) z = (diskExtension u z).2 :=
  MaslovTransport.diskExtension_comp _ u z

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] in
/-- **Injective points.**  A disc with a clock in the base that meets an open set has an open set of
points there at which its part in the base is injective in time and moves. -/
theorem HasClock.exists_isOpen_injective (hc : HasClock n (basePart u))
    (hu : IsDiscBetween Tα Tβ A x y u) (hU : IsOpen U) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ HeegaardFloer.strip)
    (hmem : stripForm u q₀ ∈ U) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ openStrip ∧ ∀ q ∈ W, stripForm u q ∈ U ∧
      (stripForm u q).2 ≠ x.2 ∧ (stripForm u q).2 ≠ y.2 ∧
      (∀ t, (stripForm u (q.1, t)).2 = (stripForm u q).2 → t = q.2) ∧
      ((joinEquiv d n).symm (flatDeriv (stripForm u) q (0, 1))).2 ≠ 0 := by
  obtain ⟨g, h, hg, hh, hgh⟩ := hc
  have hgh (q : ℝ × ℝ) (hq : q ∈ HeegaardFloer.strip) : g (stripForm u q).2 = h q.2 :=
    (congrArg g (diskExtension_basePart _)).symm.trans (hgh q hq)
  have hmono : StrictMono h := strictMono_of_deriv_pos hh
  have hcont := StripDisc.continuousOn_stripForm u
  obtain ⟨hgy, hgx⟩ := GLUA.stripForm_limits hu.isWhitneyDisk
  -- the values at the ends are not taken
  have hend : ∀ q ∈ HeegaardFloer.strip, (stripForm u q).2 ≠ x.2 ∧ (stripForm u q).2 ≠ y.2 := by
    have hco : Continuous fun p : M × B => g p.2 := hg.continuous.comp continuous_snd
    refine fun q hq => ⟨fun he => ?_, fun he => ?_⟩
    · have h1 : h (q.2 - 1) < g x.2 := by
        rw [← he, hgh q hq]
        exact hmono (sub_one_lt _)
      obtain ⟨R, hR⟩ := hgx _ (hco.continuousAt.eventually (lt_mem_nhds h1))
      have h2 := hR (q.1, min (q.2 - 1) (-R)) ⟨hq.1, mem_univ _⟩ (min_le_right _ _)
      have h3 := hgh (q.1, min (q.2 - 1) (-R)) ⟨hq.1, mem_univ _⟩
      exact (h2.trans_eq h3).not_ge (hmono.monotone (min_le_left _ _))
    · have h1 : g y.2 < h (q.2 + 1) := by
        rw [← he, hgh q hq]
        exact hmono (lt_add_one _)
      obtain ⟨R, hR⟩ := hgy _ (hco.continuousAt.eventually (gt_mem_nhds h1))
      have h2 := hR (q.1, max (q.2 + 1) R) ⟨hq.1, mem_univ _⟩ (le_max_right _ _)
      have h3 := hgh (q.1, max (q.2 + 1) R) ⟨hq.1, mem_univ _⟩
      exact (h3.symm.trans_lt h2).not_ge (hmono.monotone (le_max_left _ _))
  have hsub : openStrip ⊆ HeegaardFloer.strip := TR.openStrip_subset_strip
  refine ⟨openStrip ∩ stripForm u ⁻¹' U,
    (hcont.mono hsub).isOpen_inter_preimage isOpen_openStrip hU, ?_, inter_subset_left,
    fun q hq => ⟨hq.2, (hend q (hsub hq.1)).1, (hend q (hsub hq.1)).2,
      fun t ht => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨O, hO, hOU⟩ := (continuousOn_iff'.1 hcont) U hU
    obtain ⟨q, hq, hqs⟩ := mem_closure_iff.1 (Orientation.strip_subset_closure_interior hq₀) O hO
      (hOU.subset ⟨hmem, hq₀⟩).1
    exact ⟨q, hqs, (hOU.symm.subset ⟨hq, hsub hqs⟩).1⟩
  · have h1 := congrArg g ht
    rw [hgh q (hsub hq.1), hgh (q.1, t) ⟨(hsub hq.1).1, mem_univ _⟩] at h1
    exact hmono.injective h1
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + n) → ℂ) (stripForm u) q :=
      ((StripDisc.contMDiffOn_stripForm hu.isHolomorphicDisk.1).contMDiffAt
        (isOpen_openStrip.mem_nhds hq.1)).mdifferentiableAt (by simp)
    have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (fun p => (stripForm u p).2) q :=
      (hasMFDerivAt_joinSnd (stripForm u q)).mdifferentiableAt.comp q hd
    have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin n → ℂ) (fun p => (stripForm u p).2) q
        ((0, 1) : ℝ × ℝ) : Fin n → ℂ) = 0 :=
      (congrArg Prod.snd (mfderiv_joined hd ((0, 1) : ℝ × ℝ))).symm.trans h0
    have h2 := ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp q hd'.hasMFDerivAt).hasFDerivAt
    have h3 := h2.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    have h4 : HasDerivAt h 0 q.2 := by
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun t => (hgh (q.1, t) ⟨(hsub hq.1).1, mem_univ _⟩).symm)
      refine (congrArg (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) g (stripForm u q).2) h1).trans ?_
      exact map_zero _
    exact (hh q.2).ne' h4.deriv

variable {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × B)} {L V : Set M}
  {L' V' : Set B}

/-- The part in the base of a disc between products of subsets is a disc. -/
theorem isDiscBetween_basePart (hA : IsSheared J O A)
    (hu : IsDiscBetween (L ×ˢ L') (V ×ˢ V') A x y u) :
    IsDiscBetween L' V' (complexStructurePath (d := n) B) x.2 y.2 (basePart u) := by
  let w : C(closedBall (0 : ℂ) 1, M) := ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ u
  obtain ⟨-, hsm, hol⟩ := (isHolomorphicDisk_joined_iff (w := w) (v := basePart u)).1
    hu.isHolomorphicDisk
  refine ⟨⟨hu.left_mem.1.2, hu.left_mem.2.2⟩, ⟨hu.right_mem.1.2, hu.right_mem.2.2⟩,
    (isWhitneyDisk_prodMk_iff (w := w) (v := basePart u)).1 hu.isWhitneyDisk |>.2, hsm,
    fun z hz => ?_⟩
  have h := hol z hz
  obtain ⟨b, hb⟩ := hA.exists_shear _ (MultiplicityPositive.stripCoordinate_mem_Icc hz)
    (diskExtension w z, diskExtension (basePart u) z)
  rw [hb] at h
  exact congrArg Prod.snd ((joinEquiv d n).injective (h.trans (shearedMap_joinEquiv _ _ _ _)))

/-- **Shears over an open set complete the range** of the linearised equation at every disc that
meets this set, if the part of the disc in the base has a clock and is cut out. -/
theorem HasClock.hasSpanningDirections [T2Space M] [T2Space B] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hc : HasClock n (basePart u)) (hT : IsStraightPair (d := d + n) (L ×ˢ L') (V ×ˢ V'))
    (hA : IsSheared J O A) (hAt : IsTamedPath (L ×ˢ L') (V ×ˢ V') A)
    (hfred : HasFredholmDiscs p (L ×ˢ L') (V ×ˢ V') A) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween (L ×ˢ L') (V ×ˢ V') A x y u)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (d := n) B))
    {φ' : WhitneyClass L' V' x.2 y.2} {k : ℕ}
    (hv : IsCutOutWithIndex (d := n) (complexStructurePath B) φ' (basePart u) k) (hU : IsOpen U)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ HeegaardFloer.strip) (hmem : stripForm u q₀ ∈ U) :
    HasSpanningDirections p (L ×ˢ L') (V ×ˢ V') (fun Z : {Z // IsShear J U Z} => fun _ => Z.1)
      A x y u := by
  obtain ⟨W, hW, hWne, hWs, hWi⟩ := hc.exists_isOpen_injective hu hU hq₀ hmem
  exact hT.hasSpanningDirections_of_shears hAt hfred hp hp' hu
    hA.isAlmostComplexPath_shearedPath hU
    (fun r hr hm hl => exists_isFibred_of_isCutOut hp' hA hI hv hr
      (fun q hq => by rw [hm q hq, diskExtension_basePart]) hl) hW hWne hWs
    (fun z hz => ⟨fun h => (hWi z hz).2.1 (congrArg Prod.snd h),
      fun h => (hWi z hz).2.2.1 (congrArg Prod.snd h),
      fun t h => (hWi z hz).2.2.2.1 t (congrArg Prod.snd h)⟩)
    fun z hz => ⟨(hWi z hz).1, (hWi z hz).2.2.2.2⟩

/-! ### Planes -/

/-- Along a disc of the plane from one corner to the other the position increases. -/
theorem hasClock_plane {x y : puncturedPlane} {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (h : IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane) x y v)
    (hne : x ≠ y) : HasClock 1 v := by
  obtain ⟨h1, -⟩ | ⟨-, -, h1⟩ :=
    strips_plane h.left_mem h.right_mem h.isWhitneyDisk h.isHolomorphicDisk
  · exact (hne h1).elim
  obtain ⟨c, hc⟩ := exists_position_eq h1
  refine ⟨position, fun t => Real.tanh (Real.pi / 2 * (t + c)) / 2, contMDiff_position,
    fun t => ?_, hc⟩
  rw [((Orientation.hasDerivAt_tanh_mul (t + c)).comp_add_const t c |>.div_const 2).deriv]
  have h2 := Real.tanh_sq_lt_one (Real.pi / 2 * (t + c))
  have h3 := Real.pi_pos
  have h4 : 0 < 1 - Real.tanh (Real.pi / 2 * (t + c)) ^ 2 := by linarith
  positivity

variable {x y : PlanePair} {v : C(closedBall (0 : ℂ) 1, PlanePair)}

/-- A disc of a pair of planes is a pair of discs. -/
theorem exists_prodMk_planes
    (h : IsDiscBetween (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle)
      (complexStructurePath (d := 1 + 1) PlanePair) x y v) :
    ∃ v₀ v₁ : C(closedBall (0 : ℂ) 1, puncturedPlane), v = v₀.prodMk v₁ ∧
      IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane) x.1 y.1 v₀ ∧
      IsDiscBetween realLine unitCircle (complexStructurePath (d := 1) puncturedPlane)
        x.2 y.2 v₁ :=
  ⟨_, _, rfl, isDiscBetween_prodMk_iff (d := 1) (n := 1) (w := ContinuousMap.fst.comp v)
    (v := ContinuousMap.snd.comp v) |>.1 h⟩

/-- Along a disc of a pair of planes from one corner to another a position increases. -/
theorem hasClock_planes
    (h : IsDiscBetween (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle)
      (complexStructurePath (d := 1 + 1) PlanePair) x y v) (hne : x ≠ y) :
    HasClock (1 + 1) v := by
  obtain ⟨v₀, v₁, rfl, h₀, h₁⟩ := exists_prodMk_planes h
  have key (q : ℝ × ℝ) : stripForm (v₀.prodMk v₁) q = (stripForm v₀ q, stripForm v₁ q) := by
    unfold stripForm diskExtension
    split <;> rfl
  by_cases h0 : x.1 = y.1
  · obtain ⟨g, f, hg, hf, hgf⟩ := hasClock_plane h₁ fun h1 => hne (Prod.ext h0 h1)
    have h2 : ContMDiff (𝓘(ℝ, Fin 1 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞
        fun ζ : PlanePair => g ζ.2 := hg.comp contMDiff_snd
    exact ⟨_, f, h2.comp contMDiff_ofJoined, hf, fun q hq => by rw [key]; exact hgf q hq⟩
  · obtain ⟨g, f, hg, hf, hgf⟩ := hasClock_plane h₀ h0
    have h2 : ContMDiff (𝓘(ℝ, Fin 1 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℝ) ∞
        fun ζ : PlanePair => g ζ.1 := hg.comp contMDiff_fst
    exact ⟨_, f, h2.comp contMDiff_ofJoined, hf, fun q hq => by rw [key]; exact hgf q hq⟩

/-- The discs of a pair of planes are cut out. -/
theorem exists_isCutOutWithIndex_planes
    (h : IsDiscBetween (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle)
      (complexStructurePath (d := 1 + 1) PlanePair) x y v) :
    ∃ (φ : WhitneyClass (realLine ×ˢ realLine) (unitCircle ×ˢ unitCircle) x y) (k : ℕ),
      IsCutOutWithIndex (complexStructurePath (d := 1 + 1) PlanePair) φ v k := by
  obtain ⟨v₀, v₁, rfl, h₀, h₁⟩ := exists_prodMk_planes h
  obtain ⟨k₀, hk₀⟩ := exists_isCutOutWithIndex_plane h₀
  obtain ⟨k₁, hk₁⟩ := exists_isCutOutWithIndex_plane h₁
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (d := 1) puncturedPlane) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  rw [complexStructurePath_prod]
  exact ⟨_, _, isCutOutWithIndex_prodMk hI hI hk₀ hk₁ h.isWhitneyDisk⟩

end SymplecticKhovanov
