import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.TestPoints
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.CoreMatch
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralLifts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.QuadrupleStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# The spiral triangles of a frame

At a pushed twisted frame with many negative turns every structure of the incoming end has a
bijection of its generators with those of one structure of the outgoing end and spiral triangles
to the partners.  They vanish at the basepoint, beside the marked angles of the lower circles,
beside the middle circle at one angle and at a point of each lens, and each is odd in number among
the triangles vanishing where it does (Section 9 of the paper of Ozsváth and Szabó on correction
terms).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eventually_spiralWidth`: what is needed of
  the width holds eventually.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eventually_lensPoints`: points of the
  lenses beside the phase `π`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_spiralData`: the triangles of a
  structure.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Surgery
  FloerAnalysis.Winding FarFloer.Signs

open FloerAnalysis.Isotopy (IsBand cutTriangle)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ}

section Width

variable {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

omit [Nonempty S] [CompactSpace S] in
/-- **What is needed of the width holds eventually.** -/
theorem eventually_spiralWidth [PreconnectedSpace S] {W₂ : ℝ} (hW₂ : 0 < W₂) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 3 * ε ≤ W₂ ∧ ∀ (hε : 0 < ε) (hε' : ε ≤ 1),
      F.IsSmall Q K circ lo hi ch q hε hε' → Disjoint (F.thinSet (3 * ε) (2 * ε)) K ∧
        ∃ Mu : S → S, ∀ (k : Fin (t + 1)) (i : Fin t),
          BijOn Mu (range (F.lower k) ∩ range (F.meridianSystem i.castSucc))
              (range (F.lower k) ∩ range (F.middleSystem hε hε' i.castSucc)) ∧
            ∀ p ∈ range (F.lower k) ∩ range (F.meridianSystem i.castSucc),
              F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k i.castSucc p
                (F.band i (0, 0)) (Mu p) := by
  by_cases hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q
  · obtain ⟨ε₀, hε₀, hMu⟩ := F.exists_coreMatch hfar
    obtain ⟨δ, hδ, -, -, hKδ⟩ := F.exists_disjoint_thin hfar.isCompact hfar.disjoint
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ (lt_min (by linarith : 0 < δ / 3)
      (by linarith : 0 < W₂ / 3)))] with ε ⟨h0, hlt⟩
    simp only [lt_min_iff] at hlt
    refine ⟨by linarith, fun hε hε' h => ⟨?_, hMu ε hε hε' hlt.1 h⟩⟩
    exact hKδ.symm.mono_left (F.thinSet_mono (by linarith) (by linarith))
  · filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < W₂ / 3)] with ε ⟨h0, hlt⟩
    exact ⟨by linarith, fun _ _ h => absurd h.isFarData hfar⟩

omit [CompactSpace S] [Nonempty S] in
/-- A point of a strip off the core and off the graph is off the two upper families. -/
private theorem band_notMem_upper {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} (hε1 : ε < 1)
    (hεr : ε ≤ F.radius) (i : Fin t) : ∀ u y : ℝ, |y| < 1 → y ≠ 0 → y ≠ ε * Real.sin u →
      F.band i (u, y) ∉ circleSet F.meridianSystem ∧
        F.band i (u, y) ∉ circleSet (F.middleSystem hε hε') := fun u y hy h0 hne => by
  constructor
  · rw [TriangleFrame.circleSet_meridianSystem]
    rintro (h | ⟨v, hv⟩)
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      obtain rfl := F.band_disjoint j i (s, 0) (u, y) (by simp) hy hs
      exact h0 ((F.isBand j).injective (s, 0) (u, y) (by simp) hy hs).1.symm
    · exact F.band_ne_torus i (u, y) hy _ (F.meridian_mem_cross v) hv.symm
  · rw [TriangleFrame.circleSet_middleSystem]
    rintro (h | ⟨v, hv⟩)
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      have hs' : |ε * Real.sin s| < 1 := TriangleFrame.abs_middleGraph_lt hε hε1 s
      obtain rfl := F.band_disjoint j i (s, ε * Real.sin s) (u, y) hs' hy hs
      obtain ⟨e, k, hk⟩ := (F.isBand j).injective (s, ε * Real.sin s) (u, y) hs' hy hs
      refine hne (e.symm.trans ?_)
      show ε * Real.sin s = ε * Real.sin u
      rw [show s = u + k * (2 * π) by simp only at hk; linarith, Real.sin_add_int_mul_two_pi]
    · exact F.band_ne_torus i (u, y) hy _ (diagonalHeight_mem_cross (η := 1 / 8) (c := 3 / 10)
        (by norm_num) (by norm_num) hε hε' (by norm_num) (by norm_num) hεr v) hv.symm

omit [CompactSpace S] [Nonempty S] in
/-- Every open part of a strip has points off the lower circles. -/
private theorem exists_notMem_lower (i : Fin t) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hne : O.Nonempty) (hO1 : ∀ p ∈ O, |p.2| ≤ 1 / 2) :
    ∃ p ∈ O, F.band i p ∉ circleSet F.lower := by
  have hband : Continuous (F.band i) := (F.isBand i).contMDiff.continuous
  have hγ : ∀ k, Continuous fun s : ℝ => F.lower k (Circle.exp s) := fun k =>
    (F.lower_isSmoothEmbedding k).isEmbedding.continuous.comp (map_continuous Circle.exp)
  have hint : ∀ (j : ℤ) (x : ℝ), |x| < 6 → x = j * (2 * π) → x = 0 := by
    intro j x hx hj
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    have h3 := Real.pi_gt_three
    rcases lt_trichotomy j 0 with h | h | h
    · have h' : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      exfalso
      nlinarith
    · rw [hj, h]
      simp
    · have h' : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      exfalso
      nlinarith
  have hstrip : IsClosed {p : ℝ × ℝ | |p.2| ≤ 1 / 2} :=
    isClosed_le continuous_snd.abs continuous_const
  -- the strip meets the lower circles in countably many closed sets, one for each short arc
  obtain ⟨A, hmem, hA⟩ : ∃ A : Fin (t + 1) × ℤ → Set (ℝ × ℝ),
      (∀ (k : Fin (t + 1) × ℤ) (p : ℝ × ℝ), p ∈ A k ↔ |p.2| ≤ 1 / 2 ∧
        ∃ s ∈ Icc (k.2 : ℝ) (k.2 + 1), F.lower k.1 (Circle.exp s) = F.band i p) ∧
      ∀ k, IsClosed (A k) :=
    ⟨fun k => {p : ℝ × ℝ | |p.2| ≤ 1 / 2} ∩ F.band i ⁻¹'
        ((fun s : ℝ => F.lower k.1 (Circle.exp s)) '' Icc (k.2 : ℝ) (k.2 + 1)),
      fun _ _ => Iff.rfl, fun k =>
        hstrip.inter ((isCompact_Icc.image (hγ k.1)).isClosed.preimage hband)⟩
  -- none of them has a small circle in it, as a circle does not embed in an interval
  have hd : ∀ k, Dense (A k)ᶜ := fun k => by
    rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
    obtain ⟨ρ, hρ, hρm⟩ := exists_between (lt_min hr (zero_lt_one : (0 : ℝ) < 1))
    obtain ⟨hρr, hρ1⟩ := lt_min_iff.1 hρm
    have hcir : ∀ u : ℝ, (p.1 + ρ * Real.cos u, p.2 + ρ * Real.sin u) ∈ A k := fun u => by
      refine interior_subset (hrA ?_)
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · show dist (p.1 + ρ * Real.cos u) p.1 < r
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
        exact (mul_le_of_le_one_right hρ.le (Real.abs_cos_le_one u)).trans_lt hρr
      · show dist (p.2 + ρ * Real.sin u) p.2 < r
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hρ]
        exact (mul_le_of_le_one_right hρ.le (Real.abs_sin_le_one u)).trans_lt hρr
    have hlt : ∀ u : ℝ, |p.2 + ρ * Real.sin u| < 1 := fun u =>
      lt_of_le_of_lt ((hmem k _).1 (hcir u)).1 (by norm_num)
    have hex : ∀ u : ℝ, ∃ s ∈ Icc (k.2 : ℝ) (k.2 + 1), F.lower k.1 (Circle.exp s) =
        F.band i (p.1 + ρ * Real.cos u, p.2 + ρ * Real.sin u) := fun u =>
      ((hmem k _).1 (hcir u)).2
    choose φ hφ hφe using hex
    have hinj : ∀ s ∈ Icc (k.2 : ℝ) (k.2 + 1), ∀ s' ∈ Icc (k.2 : ℝ) (k.2 + 1),
        F.lower k.1 (Circle.exp s) = F.lower k.1 (Circle.exp s') → s = s' := by
      intro s hs s' hs' he
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
        ((F.lower_isSmoothEmbedding k.1).isEmbedding.injective he)
      obtain ⟨h₁, h₂⟩ := hs
      obtain ⟨h₃, h₄⟩ := hs'
      have := hint m (s - s') (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
      linarith
    have hφc : Continuous φ := by
      have hemb : Topology.IsClosedEmbedding
          (fun s : Icc (k.2 : ℝ) (k.2 + 1) => F.lower k.1 (Circle.exp (s : ℝ))) :=
        ((hγ k.1).comp continuous_subtype_val).isClosedEmbedding
          fun s s' h => Subtype.ext (hinj s s.2 s' s'.2 h)
      have hcc : Continuous fun u : ℝ => (p.1 + ρ * Real.cos u, p.2 + ρ * Real.sin u) := by
        fun_prop
      have hsub : Continuous fun u => (⟨φ u, hφ u⟩ : Icc (k.2 : ℝ) (k.2 + 1)) :=
        hemb.toIsEmbedding.toIsInducing.continuous_iff.2
          ((hband.comp hcc).congr fun u => (hφe u).symm)
      exact continuous_subtype_val.comp hsub
    have hper : φ (π + π) = φ 0 := hinj _ (hφ _) _ (hφ _) (by
      rw [hφe, hφe, show π + π = 2 * π by ring, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
        Real.sin_zero])
    have hzero : (0 : ℝ) ∈ range fun u => φ u - φ (u + π) := by
      have hc : Continuous fun u => φ u - φ (u + π) := by fun_prop
      rcases le_total (φ 0) (φ π) with h | h
      · exact mem_range_of_exists_le_of_exists_ge hc
          ⟨0, by show φ 0 - φ (0 + π) ≤ 0; rw [zero_add]; linarith⟩
          ⟨π, by show 0 ≤ φ π - φ (π + π); rw [hper]; linarith⟩
      · exact mem_range_of_exists_le_of_exists_ge hc
          ⟨π, by show φ π - φ (π + π) ≤ 0; rw [hper]; linarith⟩
          ⟨0, by show 0 ≤ φ 0 - φ (0 + π); rw [zero_add]; linarith⟩
    obtain ⟨u, hu⟩ := hzero
    have hu' : φ u = φ (u + π) := sub_eq_zero.1 hu
    have hb : F.band i (p.1 + ρ * Real.cos u, p.2 + ρ * Real.sin u) =
        F.band i (p.1 + ρ * Real.cos (u + π), p.2 + ρ * Real.sin (u + π)) :=
      (hφe u).symm.trans
        ((congrArg (fun s : ℝ => F.lower k.1 (Circle.exp s)) hu').trans (hφe (u + π)))
    obtain ⟨e, j, hj⟩ := (F.isBand i).injective (p.1 + ρ * Real.cos u, p.2 + ρ * Real.sin u)
      (p.1 + ρ * Real.cos (u + π), p.2 + ρ * Real.sin (u + π)) (hlt u) (hlt (u + π)) hb
    have e' : p.2 + ρ * Real.sin u = p.2 + ρ * Real.sin (u + π) := e
    rw [Real.sin_add_pi] at e'
    simp only [Real.cos_add_pi] at hj
    have hcos := hint j (2 * (ρ * Real.cos u))
      (abs_lt.2 ⟨by nlinarith [Real.neg_one_le_cos u], by nlinarith [Real.cos_le_one u]⟩)
      (by linarith)
    have hc0 : Real.cos u = 0 :=
      (mul_eq_zero.1 (by linarith : ρ * Real.cos u = 0)).resolve_left hρ.ne'
    have hs0 : Real.sin u = 0 :=
      (mul_eq_zero.1 (by linarith : ρ * Real.sin u = 0)).resolve_left hρ.ne'
    have hone := Real.sin_sq_add_cos_sq u
    rw [hs0, hc0] at hone
    norm_num at hone
  have hD := dense_iInter_of_isOpen (fun k => (hA k).isOpen_compl) hd
  obtain ⟨p, hpO, hp⟩ := hD.inter_open_nonempty O hO hne
  refine ⟨p, hpO, fun hm => ?_⟩
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 hm
  refine mem_iInter.1 hp (k, ⌊Complex.arg z⌋) ((hmem _ _).2 ⟨hO1 p hpO, Complex.arg z,
    ⟨Int.floor_le (Complex.arg z), (Int.lt_floor_add_one (Complex.arg z)).le⟩, ?_⟩)
  rw [Circle.exp_arg]
  exact hz

omit [CompactSpace S] [Nonempty S] in
/-- **Points of the lenses beside the phase `π`** are off the three families. -/
theorem eventually_lensPoints {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} (hε1 : ε < 1)
    (hεr : ε ≤ F.radius) {z : S}
    (hT : IsPointedTriple F.lower F.meridianSystem (F.middleSystem hε hε') z) (i : Fin t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < ε * Real.sin δ / 2 ∧
      F.band i (π - δ, ε * Real.sin δ / 2) ∈
          offTriple F.lower F.meridianSystem (F.middleSystem hε hε') ∧
      F.band i (π + δ, -(ε * Real.sin δ / 2)) ∈
          offTriple F.lower F.meridianSystem (F.middleSystem hε hε') := by
  have hπ : F.band i (π, 0) ∉ circleSet F.lower := fun hm => by
    refine (eq_empty_iff_forall_notMem.1 hT.2.2.2.2.2.2.2) _ ⟨⟨hm, ?_⟩, ?_⟩
    · rw [TriangleFrame.circleSet_meridianSystem]
      exact Or.inl (mem_iUnion.2 ⟨i, π, rfl⟩)
    · rw [TriangleFrame.circleSet_middleSystem]
      exact Or.inl (mem_iUnion.2 ⟨i, π, by simp⟩)
  have hcl : IsClosed (circleSet F.lower) := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (F.lower_isSmoothEmbedding j).isEmbedding.continuous).isClosed
  have hupp := band_notMem_upper (F := F) (hε := hε) (hε' := hε') hε1 hεr i
  have hband : Continuous (F.band i) := (F.isBand i).contMDiff.continuous
  have hlow : ∀ g : ℝ → ℝ × ℝ, Continuous g → g 0 = (π, 0) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), F.band i (g δ) ∉ circleSet F.lower := fun g hg h0 =>
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((hcl.isOpen_compl.preimage (hband.comp hg)).mem_nhds (by
        show F.band i (g 0) ∈ (circleSet F.lower)ᶜ
        rw [h0]
        exact hπ))
  filter_upwards [hlow (fun δ => (π - δ, ε * Real.sin δ / 2)) (by fun_prop) (by simp),
    hlow (fun δ => (π + δ, -(ε * Real.sin δ / 2))) (by fun_prop) (by simp),
    Ioo_mem_nhdsGT Real.pi_pos] with δ h₁ h₂ hδ
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  have hp : 0 < ε * Real.sin δ / 2 := by positivity
  have hlt : |ε * Real.sin δ / 2| < 1 := by
    rw [abs_of_pos hp]
    nlinarith [Real.sin_le_one δ]
  obtain ⟨a₁, b₁⟩ := hupp (π - δ) _ hlt hp.ne' (by rw [Real.sin_pi_sub]; linarith)
  obtain ⟨a₂, b₂⟩ := hupp (π + δ) (-(ε * Real.sin δ / 2)) (by rwa [abs_neg])
    (neg_ne_zero.2 hp.ne') (by rw [add_comm π δ, Real.sin_add_pi]; linarith)
  exact ⟨hp, fun h => h.elim (fun h => h.elim h₁ a₁) b₁,
    fun h => h.elim (fun h => h.elim h₂ a₂) b₂⟩

end Width

variable {F G : TriangleFrame S t} {a m : ℕ} {w₀ : ℝ}
  {ι : Type*} [Finite ι] {cir : ι → Fin (t + 1)} {gam : ι → ℝ → ℝ} {W W₁ W₂ L c C w b : ℝ} {N μ : ℤ}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {M₀ M₁ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₀ : Manifold.Orientation (𝓡 3) M₀} {o₁ : Manifold.Orientation (𝓡 3) M₁}

/-- **The spiral triangles of a structure.** -/
theorem exists_spiralData (hP : IsPush G a w₀) (ha : 0 < a) (hm : m ≤ a)
    (h : (hP.frame ha hm).IsSmall Q K circ lo hi ch q hε hε')
    {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet ((hP.frame ha hm).families hε hε' i))ᶜ}
    (hε20 : ε < 1 / 20) (hεw : 4 * ε ≤ w₀) (hεW : 3 * ε ≤ W₂)
    (hK : Disjoint ((hP.frame ha hm).thinSet (3 * ε) (2 * ε)) K) {Mu : S → S}
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      BijOn Mu (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).meridianSystem i.castSucc))
        (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).middleSystem hε hε' i.castSucc)) ∧
        ∀ x ∈ range ((hP.frame ha hm).lower k) ∩
            range ((hP.frame ha hm).meridianSystem i.castSucc),
          (hP.frame ha hm).HasLocalTriangle (hP.frame ha hm).meridianSystem
            ((hP.frame ha hm).middleSystem hε hε') ε k i.castSucc x
            ((hP.frame ha hm).band i (0, 0)) (Mu x))
    (hadm : ((hP.frame ha hm).quadruple h hS hc).IsAdmissible)
    -- the twisted frame
    (hlow : G.lower = F.lower) (hband : G.band = F.band)
    (htor : G.torus = fun x =>
      F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1))
    (hGW : G.radius ≤ W / 4)
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    (hsq : ∀ x : ℝ × ℝ, |x.1| ≤ W₂ → |x.2| ≤ W₂ → F.torus (c + x.1, x.2) ∉ circleSet F.lower)
    {Wit : Fin (t + 1) → Finset ℝ}
    (hWit : ∀ k, ∀ r ∈ Wit k,
      (∀ i u y, |y| ≤ W₂ → F.lower k (Circle.exp r) ≠ F.band i (u, y)) ∧
      (∀ x : ℝ × ℝ, |x.1 - c| ≤ W₂ → F.lower k (Circle.exp r) ≠ F.torus x) ∧
      ∀ x : ℝ × ℝ, |x.2| ≤ W₂ → F.lower k (Circle.exp r) ≠ F.torus x)
    (hsep : ∀ k (s s' : ℝ), F.lower k (Circle.exp s) ∈ circleSet F.coreLongitude →
      F.lower k (Circle.exp s') ∈ circleSet F.coreLongitude →
      (∀ r ∈ Wit k, crossCount r s s' = 0) → Circle.exp s = Circle.exp s')
    -- the bounds
    (f : C(S, Circle)) (hμ : μ ≠ 0) {U V : ℝ × ℝ → ℝ}
    (hw : 0 < w) (hwb : w < b) (hbW : b < W) (hWW₂ : W < W₂) (hW₂ : W₂ < F.radius) (hWW : W ≤ W₁)
    (hW₁ : |c| + W₁ < F.radius)
    (hUc : ContinuousOn U {x | |x.2| ≤ W₁})
    (hUe : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → Circle.exp (U x) = f (F.torus x))
    (hUp : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → U (x.1 + 1, x.2) = U x + 2 * π * μ)
    (hUb : ∀ x : ℝ × ℝ, |x.2| ≤ W₁ → |U x - 2 * π * μ * x.1| ≤ C)
    (hVc : ContinuousOn V {x | |x.1 - c| ≤ W₁ ∧ |x.2| ≤ 1})
    (hVe : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → Circle.exp (V x) = f (F.torus x))
    (hVb : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ 1 → |V x| ≤ C)
    (hUV : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₁ → |x.2| ≤ W₁ → U x = V x)
    {La : Fin (t + 1) → C(ℝ, ℝ)} {Bl : Fin t → C(ℝ × ℝ, ℝ)}
    (hLa : ∀ k s, Circle.exp (La k s) = f (F.lower k (Circle.exp s)) ∧
      La k (s + 2 * π) = La k s ∧ |La k s| ≤ C)
    (hBl : ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → Circle.exp (Bl j p) = f (F.band j p) ∧
      Bl j (p.1 + 2 * π, p.2) = Bl j p ∧ |Bl j p| ≤ C)
    (hgam : ∀ p, ∀ y ∈ Icc 0 w, |gam p y| ≤ C)
    (hfall : ∀ p, AntitoneOn
      (fun u => c + N * Real.periodicStep 0 (2 * W) id u - gam p (-u)) (Icc (-b) b))
    {R : ℝ} (hR : R = (2 * t + 4) * C + 2 * π * |(μ : ℝ)| * (C + a + 3))
    (hN : (N : ℝ) < -(8 * R + 8))
    (hlev : ∀ j : ℤ, |(j : ℝ) - N / 4| ≤ 2 * R + C + 5 →
      (∀ p, (j : ℝ) ∈ Ioo (3 / 10 * ε + (c + N * Real.periodicStep 0 (2 * W) id 0 - gam p 0))
        (3 / 10 * ε + (c + N * Real.periodicStep 0 (2 * W) id (-w) - gam p w))) ∧
      (j : ℝ) ∈ Ioo (3 / 10 * ε + N * Real.periodicStep 0 (2 * W) id 0)
        (3 / 10 * ε + N * Real.periodicStep 0 (2 * W) id (-w)))
    -- the members
    {Good : ∀ x v : SymmetricProductSpace S (t + 1),
      TriangleClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).meridianSystem))
        (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) x
        ((hP.frame ha hm).topFirst ε) v → Prop}
    (hGood : ∀ (x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1)
      (v : ((hP.frame ha hm).quadruple h hS hc).Generator 0 2)
      (ψ : ((hP.frame ha hm).quadruple h hS hc).TriClass x (h.topFirst hS hc) v)
      (τ : Equiv.Perm (Fin (t + 1))) (P V : Fin (t + 1) → S) (p : ι) (B : ℝ × ℝ → S)
      (T : ℝ → ℝ) (θ : ℝ) (j : ℤ)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace
        ((hP.frame ha hm).quadruple h hS hc).Surface ((hP.frame ha hm).quadruple h hS hc).d))
      (Ψ : Fin (t + 1) → ℂ → S) (Φ : ℂ → ℝ × ℝ),
      x.1 = SymmetricProductSpace.mk P → v.1 = SymmetricProductSpace.mk V →
      (∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).meridianSystem (τ k))) →
      (∀ k, V k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).middleSystem hε hε' (τ k))) →
      cir p = τ.symm (Fin.last t) → P (cir p) = F.torus (gam p 0, 0) →
      V (cir p) = F.torus (gam p (w * θ), w * θ) → θ ∈ Ioo (0 : ℝ) 1 → IsBand B →
      (∀ x : ℝ × ℝ, |x.2| ≤ 1 → B x = F.torus (gam p (w * x.2) + x.1 / (2 * π), w * x.2)) →
      (∀ u, |u| ≤ w → T u = c + N * Real.periodicStep 0 (2 * W) id u - gam p (-u)) →
      spiralCurve hε hε' w T θ = 2 * π * j →
      (∀ k (i : Fin t), τ k = i.castSucc →
        (hP.frame ha hm).HasLocalTriangle (hP.frame ha hm).meridianSystem
          ((hP.frame ha hm).middleSystem hε hε') ε k i.castSucc (P k)
          ((hP.frame ha hm).band i (0, 0)) (V k)) →
      u ∈ triangleModuli 𝓘(ℝ, Fin ((hP.frame ha hm).quadruple h hS hc).d → ℂ)
        (fun _ => StandardDisk.smulI 0) ψ →
      (∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z) →
      Ψ (τ.symm (Fin.last t)) = B ∘ Φ →
      (∀ k, τ k ≠ Fin.last t → Ψ k '' closedBall 0 1 ⊆ (hP.frame ha hm).piece (τ k)) →
      ContinuousOn Φ (closedBall 0 1) →
      BijOn Φ (closedBall 0 1) (cutTriangle (spiralCurve hε hε' w T) (2 * π * j) θ) →
      HasCutSides (spiralCurve hε hε' w T) (2 * π * j) θ Φ →
      IsSpiralFactors (hP.frame ha hm) hε hε' τ Ψ →
      Good x.1 v.1 ψ)
    -- the diagrams of the two ends
    (Δ : MultiAnalyticData ((hP.frame ha hm).quadruple h hS hc))
    (hmarked : pushPoint G w₀ a m ∈ Δ.marked) {A₀ B₀ : Set M₀} {ι₀ : S → M₀}
    {A₁ B₁ : Set M₁} {ι₁ : S → M₁}
    (d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((hP.frame ha hm).quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((hP.frame ha hm).quadruple h hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint G w₀ a m)) ι₀)
    (hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((hP.frame ha hm).quadruple h hS hc).curve 0) ∩
        torus (range ∘ ((hP.frame ha hm).quadruple h hS hc).curve 1) → ∀ z, u z = u 0)
    (d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((hP.frame ha hm).quadruple h hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((hP.frame ha hm).quadruple h hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint G w₀ a m)) ι₁)
    (hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((hP.frame ha hm).quadruple h hS hc).curve 0) ∩
        torus (range ∘ ((hP.frame ha hm).quadruple h hS hc).curve 2) → ∀ z, u z = u 0)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    (s : Manifold.VectorFieldClass (𝓡 3) M₀) :
    ∃ (s' : Manifold.VectorFieldClass (𝓡 3) M₁)
      (e : (pairDiagramAt Δ 1 zero_ne_one hmarked d₀ hs₀).spinGenerators s ≃
        (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hmarked d₁ hs₁).spinGenerators s')
      (ψ₀ : ∀ x, TriangleClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).meridianSystem))
        (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) x.1.1
        ((hP.frame ha hm).topFirst ε) (e x).1.1)
      (Dsep : Set S) (V : Fin (t + 1) → Set ℝ) (s₁ : ℝ),
    (∀ x, Good x.1.1 (e x).1.1 (ψ₀ x)) ∧
    (∀ x, IsTriangleMultiplicity (pushPoint G w₀ a m) (ψ₀ x) 0 ∧
      Surgery.HasOddCountAt Δ 0 1 2 x.1.1 (h.topFirst hS hc).1 (e x).1.1
        {p | (∀ k, p ∉ circleSet (((hP.frame ha hm).quadruple h hS hc).curve k)) ∧
          IsTriangleMultiplicity (S := S) p (ψ₀ x) 0}) ∧
    (∀ p ∈ Dsep, p ∈ offTriple (hP.frame ha hm).lower (hP.frame ha hm).meridianSystem
        ((hP.frame ha hm).middleSystem hε hε') ∧
      (∀ i (p' : ℝ × ℝ), |p'.2| < ε → G.band i p' ≠ p) ∧
      ∀ x, IsTriangleMultiplicity p (ψ₀ x) 0) ∧
    (∀ k, ∀ u ∈ V k, (hP.frame ha hm).lower k (Circle.exp u) ∉
        circleSet (hP.frame ha hm).meridianSystem ∪
          circleSet ((hP.frame ha hm).middleSystem hε hε') ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, FloerAnalysis.sidePoint ((hP.frame ha hm).lower k) u r ∈ Dsep ∧
        FloerAnalysis.sidePoint ((hP.frame ha hm).lower k) u (-r) ∈ Dsep) ∧
    (∀ k u u', (hP.frame ha hm).lower k (Circle.exp u) ∈
        circleSet (hP.frame ha hm).meridianSystem →
      (hP.frame ha hm).lower k (Circle.exp u') ∈ circleSet (hP.frame ha hm).meridianSystem →
      (∀ v ∈ V k, crossCount v u u' = 0) → Circle.exp u = Circle.exp u') ∧
    ((hP.frame ha hm).middleSystem hε hε' (Fin.last t) (Circle.exp s₁) ∉
        circleSet (hP.frame ha hm).lower ∪ circleSet (hP.frame ha hm).meridianSystem ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        ∀ p ∈ ({FloerAnalysis.sidePoint
            ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) s₁ r,
          FloerAnalysis.sidePoint
            ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) s₁ (-r)} : Set S),
        (∀ k, p ∉ circleSet (((hP.frame ha hm).quadruple h hS hc).curve k)) ∧
          ∀ x, IsTriangleMultiplicity p (ψ₀ x) 0) ∧
    (∀ x x', ∃ χ : WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) (e x).1.1 (e x').1.1,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ k,
        IsClassMultiplicity (range ∘ (hP.frame ha hm).lower)
          (range ∘ (hP.frame ha hm).middleSystem hε hε')
          (FloerAnalysis.sidePoint
            ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) s₁ r) χ k ∧
        IsClassMultiplicity (range ∘ (hP.frame ha hm).lower)
          (range ∘ (hP.frame ha hm).middleSystem hε hε')
          (FloerAnalysis.sidePoint
            ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) s₁ (-r)) χ k) ∧
    (∀ i, ∃ u y, 0 < y ∧ y < ε * Real.sin u ∧
      G.band i (u, y) ∈ offTriple (hP.frame ha hm).lower (hP.frame ha hm).meridianSystem
        ((hP.frame ha hm).middleSystem hε hε') ∧
      ∀ x, IsTriangleMultiplicity (G.band i (u, y)) (ψ₀ x) 0) ∧
    ∀ i, ∃ u y, ε * Real.sin u < y ∧ y < 0 ∧
      G.band i (u, y) ∈ offTriple (hP.frame ha hm).lower (hP.frame ha hm).meridianSystem
        ((hP.frame ha hm).middleSystem hε hε') ∧
      ∀ x, IsTriangleMultiplicity (G.band i (u, y)) (ψ₀ x) 0 := by
  classical
  set D₀ := pairDiagramAt Δ 1 zero_ne_one hmarked d₀ hs₀
  set D₁ := pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hmarked d₁ hs₁
  have hW : 0 < W := hw.trans (hwb.trans hbW)
  have hr2 := F.radius_lt
  have hc2 : |c| ≤ 1 / 2 := by linarith [hW.trans_le hWW]
  have hεr : 2 * ε ≤ (hP.frame ha hm).radius := by
    show 2 * ε ≤ w₀
    linarith
  have hwr : ε ≤ (hP.frame ha hm).radius := by linarith
  have hε2 : ε < 1 / 2 := by linarith
  have hac : IsCurveFamily (hP.frame ha hm).lower := Diag.isCurveFamily_of_isSmoothEmbedding
    (hP.frame ha hm).lower_isSmoothEmbedding (hP.frame ha hm).lower_disjoint
  have hbc := (hP.frame ha hm).isCurveFamily_meridianSystem
  have hcc : IsCurveFamily ((hP.frame ha hm).middleSystem hε hε') :=
    Diag.isCurveFamily_of_isSmoothEmbedding
      ((hP.frame ha hm).isSmoothEmbedding_middleSystem hε (by linarith) hwr)
      ((hP.frame ha hm).disjoint_middleSystem hε (by linarith) hwr)
  obtain ⟨f', H, hLe, hLd, hHe, hHk, hbl, hQd, hHU, hHb⟩ :=
    exists_spiralLifts hlow hband htor hW hGW hP ha hm hε hε' (by linarith) hε2.le hbc hcc f hW₁
      hWW hUc hUe hUp hUb hVc hVe hVb hUV hLa hBl
  obtain ⟨hq, -, hqside⟩ := middlePoint_spec hP ha hm hlow hband htor hW hWW₂ hW₂ hGW hsq hε hε'
    hεW (by linarith)
  have hs₁π : 0 < 2 * π * W₂ ∧ 2 * π * W₂ < π :=
    ⟨by nlinarith [Real.pi_pos, hW.trans hWW₂], by nlinarith [Real.pi_pos]⟩
  obtain ⟨⟨x₀, hx₀⟩⟩ : Nonempty (D₀.spinGenerators s) :=
    (SpinClass.spinGenerators_nonempty D₀ hM₀ (Nat.succ_pos t) s).to_subtype
  obtain ⟨v₀, e₀, ψ, hψ, hχ⟩ := exists_spiralMatch hP ha hm h (by linarith) hεr hε2 hK hadm
    (hWW₂.trans hW₂).le hstrand hlines hlow htor hann hW hc2 hMu hμ hWW
    (by linarith [abs_nonneg c]) hUc hUe hUp hUb hLa hac hbc hcc hLe hLd hHe hHk hbl hQd hHU hHb
    hw hwb hbW hgam hfall hR hN hlev hs₁π (fun hq' => hq (Or.inl hq')) hGood x₀
  obtain ⟨s', hs', -⟩ := SpinClass.existsUnique_mem_spinGenerators D₁ v₀
  let e : D₀.spinGenerators s ≃ D₁.spinGenerators s' :=
    ((Equiv.subtypeEquivRight fun _ => SpinClass.mem_spinGenerators_iff_joined D₀ hx₀).trans
      e₀).trans
      (Equiv.subtypeEquivRight fun _ =>
        (SpinClass.mem_spinGenerators_iff_joined D₁ hs').symm)
  let tr : D₀.spinGenerators s → {x : ((hP.frame ha hm).quadruple h hS hc).Generator 0 1 //
      Nonempty (WhitneyClass (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).meridianSystem)) x₀.1 x.1)} := fun x =>
    ⟨x.1, (SpinClass.mem_spinGenerators_iff_joined D₀ hx₀).1 x.2⟩
  have := AnalyticBridge.finite_generator (D := D₀)
  have hzero : ∀ p, (∀ j u y, |y| ≤ 3 * ε → p ≠ F.band j (u, y)) →
      (∀ x : ℝ × ℝ, |x.2| < W → p ≠ F.torus x) → ∀ x : D₀.spinGenerators s,
      IsTriangleMultiplicity (show ((hP.frame ha hm).quadruple h hS hc).Surface from p)
        (ψ (tr x)) 0 := fun p hp hp' x =>
    (hψ (tr x)).2.2.1 p (fun i u y hy => by
      show p ≠ G.band i (u, y)
      rw [hband]
      exact hp i u y hy) hp'
  have hlens : ∀ i, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (x : D₀.spinGenerators s) (y : ℝ), |y| < 1 → ∀ u : ℝ, u = π - δ ∨ u = π + δ →
        IsTriangleMultiplicity
          (show ((hP.frame ha hm).quadruple h hS hc).Surface from G.band i (u, y))
          (ψ (tr x)) 0 := fun i => by
    have hev := eventually_all.2 fun x : D₀.spinGenerators s => (hψ (tr x)).2.2.2.1 i
    obtain ⟨δ₀, hδ₀, h₄⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    refine ⟨δ₀, hδ₀, fun δ h₁ h₂ => ?_⟩
    have hd : dist δ 0 < δ₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos h₁]
    exact h₄ hd h₁
  refine ⟨s', e, fun x => ψ (tr x), {p | p ∈ offTriple (hP.frame ha hm).lower
      (hP.frame ha hm).meridianSystem ((hP.frame ha hm).middleSystem hε hε') ∧
      (∀ i (p' : ℝ × ℝ), |p'.2| < ε → G.band i p' ≠ p) ∧
      ∀ x : D₀.spinGenerators s, IsTriangleMultiplicity
        (show ((hP.frame ha hm).quadruple h hS hc).Surface from p) (ψ (tr x)) 0},
    fun k => ↑(Wit k), 2 * π * W₂, fun x => (hψ (tr x)).1,
    fun x => ⟨(hψ (tr x)).2.1, (hψ (tr x)).2.2.2.2 Δ⟩, fun p hp => hp, fun k u hu => ?_,
    fun k u u' hu hu' hv => testPoint_separates hP ha hm hlow hband htor hsep k u u' hu hu'
      fun r hr => hv r hr,
    ⟨hq, ?_⟩, fun x x' => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨hbands, hvert, hhor⟩ := hWit k u hu
    obtain ⟨heq, hoff, -, hside⟩ := testPoint_spec hP ha hm hlow hband htor hW hWW₂.le hW₂ hGW hε
      hε' hεW (by linarith) hbands hvert hhor
    refine ⟨heq.symm ▸ hoff, hside.mono fun r hr => ?_⟩
    have key : ∀ p ∈ ({FloerAnalysis.sidePoint ((hP.frame ha hm).lower k) u r,
        FloerAnalysis.sidePoint ((hP.frame ha hm).lower k) u (-r)} : Set S),
        p ∈ offTriple (hP.frame ha hm).lower
          (hP.frame ha hm).meridianSystem ((hP.frame ha hm).middleSystem hε hε') ∧
        (∀ i (p' : ℝ × ℝ), |p'.2| < ε → G.band i p' ≠ p) ∧
        ∀ x : D₀.spinGenerators s, IsTriangleMultiplicity
          (show ((hP.frame ha hm).quadruple h hS hc).Surface from p) (ψ (tr x)) 0 := by
      intro p hp
      obtain ⟨h₁, h₂, h₃, -, h₅, h₆⟩ := hr p hp
      refine ⟨fun h => h.elim (fun h => h.elim h₁ h₂) h₃, fun i p' hp' e' => ?_, hzero p h₅ h₆⟩
      exact h₅ i p'.1 p'.2 (by linarith) (hband ▸ e'.symm)
    exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩
  · refine hqside.mono fun r hr p hp => ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr p hp
    refine ⟨fun k => ?_, hzero p h₅ h₆⟩
    fin_cases k
    exacts [h₁, h₂, h₃, h₄]
  · obtain ⟨χ⟩ := SpinClass.joined_of_mem_spinGenerators D₁ (e x).2 (e x').2
    exact ⟨χ, hχ (tr x) (tr x') χ⟩
  · obtain ⟨δ₀, hδ₀, h₄⟩ := hlens i
    obtain ⟨δ, hδ, hδm⟩ := exists_between (lt_min hδ₀ Real.pi_pos)
    obtain ⟨hδ₁, hδπ⟩ := lt_min_iff.1 hδm
    have hpos : 0 < ε * Real.sin δ := mul_pos hε (Real.sin_pos_of_pos_of_lt_pi hδ hδπ)
    have hO : IsOpen {p : ℝ × ℝ | π - δ₀ < p.1 ∧ p.1 < π ∧ 0 < p.2 ∧
        p.2 < ε * Real.sin p.1} := by
      refine IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
        exact isOpen_lt (by fun_prop) (by fun_prop)
    have hO1 : ∀ p ∈ {p : ℝ × ℝ | π - δ₀ < p.1 ∧ p.1 < π ∧ 0 < p.2 ∧
        p.2 < ε * Real.sin p.1}, |p.2| ≤ 1 / 2 := by
      rintro p ⟨-, -, h₁, h₂⟩
      rw [abs_of_pos h₁]
      nlinarith [Real.sin_le_one p.1]
    obtain ⟨p, hpO, hlo⟩ := exists_notMem_lower (F := hP.frame ha hm) i hO
      ⟨(π - δ, ε * Real.sin δ / 2), show π - δ₀ < π - δ by linarith, show π - δ < π by linarith,
        show 0 < ε * Real.sin δ / 2 by linarith,
        show ε * Real.sin δ / 2 < ε * Real.sin (π - δ) by rw [Real.sin_pi_sub]; linarith⟩ hO1
    have hlt : |p.2| < 1 := (hO1 p hpO).trans_lt (by norm_num)
    obtain ⟨hu, hu', hy, hy'⟩ := hpO
    obtain ⟨a₁, b₁⟩ := band_notMem_upper (F := hP.frame ha hm) (hε := hε) (hε' := hε')
      (by linarith) hwr i p.1 p.2 hlt hy.ne' hy'.ne
    exact ⟨p.1, p.2, hy, hy', fun h => h.elim (fun h => h.elim hlo a₁) b₁, fun x =>
      h₄ (π - p.1) (by linarith) (by linarith) x p.2 hlt p.1 (Or.inl (by ring))⟩
  · obtain ⟨δ₀, hδ₀, h₄⟩ := hlens i
    obtain ⟨δ, hδ, hδm⟩ := exists_between (lt_min hδ₀ Real.pi_pos)
    obtain ⟨hδ₁, hδπ⟩ := lt_min_iff.1 hδm
    have hpos : 0 < ε * Real.sin δ := mul_pos hε (Real.sin_pos_of_pos_of_lt_pi hδ hδπ)
    have hO : IsOpen {p : ℝ × ℝ | π < p.1 ∧ p.1 < π + δ₀ ∧ ε * Real.sin p.1 < p.2 ∧
        p.2 < 0} := by
      refine IsOpen.and ?_ (IsOpen.and ?_ (IsOpen.and ?_ ?_)) <;>
        exact isOpen_lt (by fun_prop) (by fun_prop)
    have hO1 : ∀ p ∈ {p : ℝ × ℝ | π < p.1 ∧ p.1 < π + δ₀ ∧ ε * Real.sin p.1 < p.2 ∧
        p.2 < 0}, |p.2| ≤ 1 / 2 := by
      rintro p ⟨-, -, h₁, h₂⟩
      rw [abs_of_neg h₂]
      nlinarith [Real.neg_one_le_sin p.1]
    obtain ⟨p, hpO, hlo⟩ := exists_notMem_lower (F := hP.frame ha hm) i hO
      ⟨(π + δ, -(ε * Real.sin δ / 2)), show π < π + δ by linarith,
        show π + δ < π + δ₀ by linarith,
        show ε * Real.sin (π + δ) < -(ε * Real.sin δ / 2) by
          rw [add_comm π δ, Real.sin_add_pi]; linarith,
        show -(ε * Real.sin δ / 2) < 0 by linarith⟩ hO1
    have hlt : |p.2| < 1 := (hO1 p hpO).trans_lt (by norm_num)
    obtain ⟨hu, hu', hy, hy'⟩ := hpO
    obtain ⟨a₁, b₁⟩ := band_notMem_upper (F := hP.frame ha hm) (hε := hε) (hε' := hε')
      (by linarith) hwr i p.1 p.2 hlt hy'.ne hy.ne'
    exact ⟨p.1, p.2, hy, hy', fun h => h.elim (fun h => h.elim hlo a₁) b₁, fun x =>
      h₄ (p.1 - π) (by linarith) (by linarith) x p.2 hlt p.1 (Or.inr (by ring))⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
