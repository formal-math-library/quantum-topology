/-
The Lagrangian subspace of the double of a sheet cut along an interval.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces
import Canon.Lemmas.FurtherTheory.FRSGluing.DoublePieces
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Assembly
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.DoubleClasses
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Extension

/-!
# The Lagrangian subspace of the double of a sheet cut along an interval

The double of a world sheet that is cut along an interval, together with a round sphere, has the
Lagrangian subspace that is carried back from the old double through the two cobordisms of the cuts.

## Main results

* `FurtherTheory.FRSGluing.IsIntervalPieces.lagrangian`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open TensorCat
open DefectTQFT DefectTQFT.FRS DefectTQFT.FlatDisc
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint sqLength_spacePoint contMDiff_spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

/-- The point of the unit sphere over a point of the unit disc, in front. -/
def frontPoint (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, √(1 - (p.1 ^ 2 + p.2 ^ 2)), p.2)

theorem sqLength_frontPoint {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) :
    sqLength (frontPoint p) = 1 := by
  have h := Real.sq_sqrt (sub_nonneg.2 hp)
  simp only [sqLength, frontPoint]
  linarith

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ} {f : ℝ × ℝ → X.carrier} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f ε M N U U' ψ ψ'} {D : Double X} {D' : Double Y.sheet}
  {F : Unit → S2 → D.surface.surface.carrier}
  {K : CutPieces (M := D.surface.surface) F ε D'.surface.surface}

/-- What is left of the double lies over what is left of the sheet. -/
theorem IsIntervalPieces.notMem (hK : IsIntervalPieces Y D D' K) {s : D.surface.surface.carrier}
    (hs : s ∉ equators F) : (D.incl s).1 ∉ f '' chord := by
  rintro ⟨p, hp, e⟩
  refine hs (mem_equators_iff.2 ?_)
  have hp1 : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp.1
  have hp2 : p.2 = 0 := hp.2
  -- the point of the circle over `p` on the side of `s`
  obtain ⟨σ, hσ, h1, h2⟩ : ∃ σ : ℝ, sqLength (p.1, σ, p.2) = 1 ∧
      0 ≤ (D.incl s).2 * Real.sign σ ∧ (σ = 0 → (D.incl s).2 = 0) := by
    have hr := Real.sq_sqrt (sub_nonneg.2 hp1)
    have hr0 := Real.sqrt_nonneg (1 - (p.1 ^ 2 + p.2 ^ 2))
    have hb : √(1 - (p.1 ^ 2 + p.2 ^ 2)) = 0 → (D.incl s).2 = 0 := fun h0 => by
      have h3 : D.height (f p) = 0 := (D.isBoundaryDefining.eq_zero_iff _).2
        ((Y.collar.boundary p ⟨hp.1, by rw [hp2, abs_zero]; exact K.width.1⟩).2
          (by rw [h0] at hr; linarith))
      have h4 : (D.incl s).2 ^ 2 = D.height (D.incl s).1 :=
        show D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1} from
          D.range_incl ▸ mem_range_self s
      rw [← e, h3] at h4
      exact pow_eq_zero_iff two_ne_zero |>.1 h4
    rcases le_or_gt 0 (D.incl s).2 with h | h
    · refine ⟨√(1 - (p.1 ^ 2 + p.2 ^ 2)), sqLength_frontPoint hp1, ?_, hb⟩
      exact mul_nonneg h (by
        rcases hr0.eq_or_lt with h0 | h0
        · rw [← h0, Real.sign_zero]
        · rw [Real.sign_of_pos h0]; exact zero_le_one)
    · refine ⟨-√(1 - (p.1 ^ 2 + p.2 ^ 2)), ?_, ?_, fun h0 => hb (neg_eq_zero.1 h0)⟩
      · have := sqLength_frontPoint hp1
        simpa [sqLength, frontPoint] using this
      · refine mul_nonneg_of_nonpos_of_nonpos h.le ?_
        rcases hr0.eq_or_lt with h0 | h0
        · rw [← h0, neg_zero, Real.sign_zero]
        · rw [Real.sign_of_neg (neg_neg_of_pos h0)]; norm_num
  have hu : spacePoint (ofSpace (p.1, σ, p.2)) = (p.1, σ, p.2) := spacePoint_ofSpace_of_sqLength hσ
  have hh : height (ofSpace (p.1, σ, p.2)) = 0 := by rw [height, hu]; exact hp2
  refine ⟨(), ofSpace (p.1, σ, p.2), hh, D.injective_incl ?_⟩
  have h3 := hK.collar () (ofSpace (p.1, σ, p.2)) (by rw [hh, abs_zero]; exact K.width.1)
  rw [hu] at h3
  simp only [Prod.mk.eta] at h3
  rw [e] at h3
  exact h3.trans (incl_eq_sheetPoint_self D s h1 h2).symm

/-- A class of the double of the cut sheet which agrees off the circle with a class of the
Lagrangian subspace of the old double lies in its Lagrangian subspace. -/
theorem IsIntervalPieces.mem_lagrangian (hK : IsIntervalPieces Y D D' K) {y : _}
    (hy : y ∈ D.surface.lagrangian) {x : _}
    (hx : AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 K.restMap x =
      AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 (offCircles F) y) :
    x ∈ D'.surface.lagrangian := by
  rw [lagrangian_eq_range] at hy ⊢
  obtain ⟨ξ, rfl⟩ := hy
  have : Nonempty X.carrier := ⟨f 0⟩
  obtain ⟨P, hPs, hPt, hPe, -⟩ := DefectTQFT.exists_openPartialHomeomorph_of_injOn
    Y.collar.isClosed_interval.isOpen_compl (fun _ hx => Y.isLocalDiffeomorphAt_rest Y.collar hx)
    Y.rest_injOn
  choose Q hQs hQt hQe _ using fun b : Bool =>
    DefectTQFT.exists_openPartialHomeomorph_of_injOn (f := Y.cap b ∘ flatCoord)
      (s := flatCoord ⁻¹' discCap ε b)
      (isOpen_iff_mem_nhds.2 fun x hx => by
        have h := eventually_mem_discCap b hx
        rwa [flatPt_flatCoord] at h)
      (fun x hx => by
        have h := Y.isLocalDiffeomorphAt_cap b hx
        rwa [flatPt_flatCoord] at h)
      fun x hx y hy e => flatCoord_injective (Y.cap_injective b b _ _ hx hy e).2
  have hQ : ∀ b, ∀ y ∈ (Q b).target, flatCoord ((Q b).symm y) ∈ discCap ε b ∧
      Y.cap b (flatCoord ((Q b).symm y)) = y := fun b y hy =>
    ⟨(hQs b).le ((Q b).map_target hy), (congrFun (hQe b) _).symm.trans ((Q b).right_inv hy)⟩
  have hσ : ∀ b, ∀ y ∈ (Q b).target,
      spacePoint (ofSpace (frontPoint (flatCoord ((Q b).symm y)))) =
        frontPoint (flatCoord ((Q b).symm y)) := fun b y hy =>
    spacePoint_ofSpace_of_sqLength (sqLength_frontPoint (hQ b y hy).1.1)
  have hcap : ∀ b, ∀ y ∈ (Q b).target,
      ofSpace (frontPoint (flatCoord ((Q b).symm y))) ∈ polarCap ε b := fun b y hy => by
    show -ε < side b * height (ofSpace (frontPoint (flatCoord ((Q b).symm y))))
    rw [height, hσ b y hy]
    exact (hQ b y hy).1.2
  refine K.mem_range_map P (fun s hs => ⟨hPs ▸ hK.notMem hs, ?_⟩) () (fun b => (Q b).open_target)
    ?_ (fun y hy => ?_) (σ := fun b y => ofSpace (frontPoint (flatCoord ((Q b).symm y))))
    (fun b y hy => ?_) (fun b y hy => ⟨hcap b y hy, ?_⟩) (fun b y hy hyP => ?_) hx
  · rw [hPe]
    exact congrArg Prod.fst (hK.rest s hs)
  · refine disjoint_left.2 fun y h1 h2 => ?_
    have h := (Y.cap_injective true false _ _ (hQ true y h1).1 (hQ false y h2).1
      ((hQ true y h1).2.trans (hQ false y h2).2.symm)).1
    exact Bool.noConfusion h
  · rcases Y.cover y with ⟨x, hx, e⟩ | ⟨b, p, hp, e⟩
    · exact absurd (hPt.ge ⟨x, hx, e⟩) hy
    · have hp' : flatCoord (flatPt p) = p := flatCoord_flatPt hp.1
      exact ⟨b, (hQt b).ge ⟨flatPt p, (congrArg (· ∈ discCap ε b) hp').mpr hp,
        (congrArg (Y.cap b) hp').trans e⟩⟩
  · refine ((contMDiffAt_ofSpace (by
      rw [sqLength_frontPoint (hQ b y hy).1.1]; exact one_pos)).continuousAt.comp
      (f := fun y => frontPoint (flatCoord ((Q b).symm y))) ?_).continuousWithinAt
    have hc : Continuous frontPoint := by
      unfold frontPoint
      fun_prop
    exact (hc.comp contMDiff_flatCoord.continuous).continuousAt.comp
      ((Q b).continuousAt_symm hy)
  · have h := congrArg Prod.fst (hK.cap () b _ (hcap b y hy))
    rw [hσ b y hy] at h
    exact h.trans (hQ b y hy).2
  · rw [hPt] at hyP
    obtain ⟨x, hx, e⟩ := hyP
    rw [height, hσ b y hy]
    exact ((Y.overlap x hx b _ (hQ b y hy).1).1 (e.trans (hQ b y hy).2.symm)).1

/-- **The Lagrangian subspace of the double of a sheet cut along an interval is carried back from
that of the old double.** -/
theorem IsIntervalPieces.lagrangian [RightRigidCategory C] (hK : IsIntervalPieces Y D D' K)
    {H S' : DecoratedSurface C} {sphere : Unit → S2 → H.surface.carrier} {V V' : Unit → C}
    (hs : IsSpheres sphere V V')
    {K₁ : CutPieces (M := D.surface.surface) F ε S'.surface}
    {K₂ : CutPieces (M := S'.surface) (fun i u => K₁.cap i false (halfTurn u)) ε
        (D'.surface.sum H).surface} (h : IsTwicePieces (E := D.surface) K sphere K₁ K₂)
    {N₁ : DecoratedCobordism S' D.surface} {proj₁ : _}
    (h₁ : CutPieces.IsCobordism (E := D.surface) K₁ N₁ proj₁)
    {N₂ : DecoratedCobordism (D'.surface.sum H) S'} {proj₂ : _}
    (h₂ : CutPieces.IsCobordism (E := S') K₂ N₂ proj₂)
    (hL : S'.lagrangian = N₁.toBordismB.pullLagrangian D.surface.lagrangian) :
    (D'.surface.sum H).lagrangian = N₂.toBordismB.pullLagrangian S'.lagrangian :=
  h.lagrangian_eq hs h₁ h₂ hL fun _ hy _ hx => hK.mem_lagrangian hy hx

end FurtherTheory.FRSGluing
