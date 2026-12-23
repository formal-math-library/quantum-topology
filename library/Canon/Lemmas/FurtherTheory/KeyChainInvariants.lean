/-
The Seifert invariants of the surgeries on the key chain.
-/
import Canon.Lemmas.FurtherTheory.KeyChainInvariants.BoundaryPair
import Canon.Lemmas.FurtherTheory.KeyChainInvariants.Fibration
import Canon.Lemmas.Manifold3.SeifertFibred.ExceptionalFibres
import Canon.Lemmas.Manifold3.SeifertInvariants.Neg

/-!
# The Seifert invariants of the surgeries on the key chain

Let `M` be the result of the surgery on the key chain with coefficient `-b` on the unknot and
`pᵢ / qᵢ`, `pᵢ ≥ 2`, on the keys.  It is Seifert fibred over the 2-sphere with the invariants
`(b; o, 0; (p₁, q₁), …, (pₙ, qₙ))`.  The section off the tubes consists of the points whose second
complex coordinate is a positive real number.

## Main results

* `FurtherTheory.KeyChainInvariants.exists_hasInvariants_roundChain`: the round key chain.
* `FurtherTheory.KeyChainInvariants.exists_hasInvariants_keyChain`: the key chain.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.KeyChainInvariants

open Manifold3 Manifold3.WeightedAction Knot.KeyChainRound
open Manifold3.KeyChainSurgery (proj)

/-- A positive multiple of a point of the circle is a positive number exactly for the point `1`. -/
theorem mul_coe_eq_norm_iff {c : ℝ} (hc : 0 < c) (z : Circle) :
    (c * z : ℂ) = ‖(c * z : ℂ)‖ ↔ z = 1 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le,
    mul_eq_left₀ (Complex.ofReal_ne_zero.2 hc.ne'), Circle.coe_eq_one]

/-- Two points of the circle agree when the difference of their angles gives the point `1`. -/
theorem exp_eq_one_iff {x y z : ℝ} (h : x = y - z) :
    Circle.exp x = 1 ↔ Circle.exp y = Circle.exp z := by
  rw [h, Circle.exp_sub, div_eq_one]

/-- A circle of the projection has one point whose second coordinate is a positive number. -/
theorem exists_unique_real {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : sndCoord y ≠ 0) :
    ∃ y', proj y = proj y' ∧ sndCoord y' = ‖sndCoord y'‖ ∧
      ∀ z, proj y = proj z → sndCoord z = ‖sndCoord z‖ → z = y' := by
  let y' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ofCoord (fstCoord y) (‖sndCoord y‖ : ℝ)
    (by simpa [add_comm] using norm_sq_add_norm_sq y)
  have hs : sndCoord y' = (‖sndCoord y‖ : ℝ) := Complex.ext rfl rfl
  have hf : fstCoord y' = fstCoord y := rfl
  refine ⟨y', (KeyChainSurgery.proj_eq_iff _ _).2 (Or.inr ⟨hy, by simpa [hs] using hy, hf.symm⟩),
    by simp [hs], fun z hz hzr => ?_⟩
  rcases (KeyChainSurgery.proj_eq_iff _ _).1 hz with ⟨h, -⟩ | ⟨-, -, h⟩
  · exact absurd h hy
  refine ext_coord (h.symm.trans hf.symm) ?_
  rw [hzr, hs]
  congr 1
  have h1 := norm_sq_add_norm_sq y
  have h2 := norm_sq_add_norm_sq z
  rw [← h] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {b : ℤ} {p : Fin n → ℕ} {q : Fin n → ℤ}

/-- **The Seifert invariants of a surgery on the round key chain.** -/
theorem exists_hasInvariants_roundChain {δ : ℝ} (hδ : IsRadius n δ) (hp : ∀ i, 2 ≤ p i)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube n hδ)
      (Fin.cons (-b) fun i => (p i : ℤ)) (Fin.cons 1 q) oM) :
    ∃ S : SeifertFibration M, S.HasInvariants oM
      ⟨b, true, 0, Finset.univ.val.map fun i => (p i, q i)⟩ := by
  -- it suffices to find the invariants of the reversed orientation
  suffices h : ∃ S : SeifertFibration M, S.HasInvariants (-oM)
      ⟨-b, true, 0, Finset.univ.val.map fun i => (p i, -q i)⟩ from
    h.imp fun S h => by simpa [oM.neg_neg, Function.comp_def] using h.neg
  obtain ⟨D⟩ := exists_solidTori hM
  obtain ⟨S, hS, ⟨B⟩⟩ := D.exists_seifertFibration hp
  have hT := D.isTubeOver_torus hp
  let V : Fin (n + 1) → S.FibredTube := fun a => ((hT a).isTube hS).toFibredTube one_pos
  have hVt : ∀ a x, (V a).toFun x = D.torus a ((x.1 : ℂ), x.2) := fun a x =>
    congrArg (D.torus a) (by simp)
  have hdisj : Pairwise fun a a' => Disjoint (range (V a).toFun) (range (V a').toFun) :=
    fun a a' haa => (hT a).disjoint_range hS one_pos (hT a') fun ζ ζ' h =>
      haa (KeyChainSurgery.value_inj hδ h).1
  -- the section
  let K : Set M := (⋃ a, (V a).openPart)ᶜ
  let R : Set (roundChain n).toSphere.complement :=
    {y | sndCoord (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ‖sndCoord (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)‖}
  let σ : Set M := K ∩ D.map '' R
  have hKe : K ⊆ range D.map := fun x hx => by
    rcases D.mem_or_core x with h | ⟨a, w, rfl⟩
    · exact h
    · have h0 : D.torus a (0, w) ∈ (V a).openPart :=
        ⟨(⟨0, mem_closedBall_self zero_le_one⟩, w), by simp, hVt _ _⟩
      exact absurd (mem_iUnion.2 ⟨a, h0⟩) hx
  have hσ : S.IsSectionOff V σ := by
    refine ⟨?_, inter_subset_left, fun x hx => ?_⟩
    · have hR : IsClosed R := isClosed_eq (continuous_sndCoord.comp continuous_subtype_val)
        (Complex.continuous_ofReal.comp (continuous_sndCoord.comp continuous_subtype_val).norm)
      obtain ⟨F, hF, hFR⟩ := D.isOpenEmbedding_map.isInducing.isClosed_iff.1 hR
      have hσF : σ = K ∩ F := by
        ext x
        refine and_congr_right fun hx => ?_
        obtain ⟨y, rfl⟩ := hKe hx
        rw [D.isOpenEmbedding_map.injective.mem_set_image, ← hFR, mem_preimage]
      rw [hσF]
      exact (isOpen_iUnion fun a => (V a).isOpen_openPart).isClosed_compl.inter hF
    · obtain ⟨⟨y, hy⟩, rfl⟩ := hKe hx
      obtain ⟨y', hyy, hr, huniq⟩ := exists_unique_real (sndCoord_ne_zero hδ hy)
      have hy' : y' ∈ (roundChain n).toSphere.complement :=
        (KeyChainSurgery.mem_complement_iff hδ _).2 fun a =>
          hyy ▸ (KeyChainSurgery.mem_complement_iff hδ _).1 hy a
      have hrel : ∀ z hz, S.fibres (D.map ⟨y, hy⟩) (D.map ⟨z, hz⟩) ↔ proj y = proj z :=
        fun z hz => by
          rw [hS, Setoid.ker_def, D.base_map, D.base_map]
      refine ⟨D.map ⟨y', hy'⟩, ⟨⟨fun h => hx ?_, mem_image_of_mem _ hr⟩, (hrel _ _).2 hyy⟩, ?_⟩
      · obtain ⟨a, ha⟩ := mem_iUnion.1 h
        rw [← (V a).range_openTube] at ha
        obtain ⟨c, hc⟩ := ha
        obtain ⟨θ, hθ⟩ := ((V a).isTube_openTube.rel_iff c _).1
          (hc ▸ S.fibres.symm' ((hrel _ _).2 hyy))
        exact mem_iUnion.2 ⟨a, (V a).range_openTube ▸ ⟨_, hθ.symm⟩⟩
      · rintro _ ⟨⟨-, ⟨z, hz⟩, hzR, rfl⟩, hz'⟩
        obtain rfl := huniq z ((hrel _ _).1 hz') hzR
        rfl
  have hbdry : ∀ a u w, (V a).boundaryPoint (u, w) ∈ K := fun a u w hx => by
    obtain ⟨a', x, hx1, hx'⟩ := mem_iUnion.1 hx
    rcases eq_or_ne a' a with rfl | haa
    · have h1 : ‖(x.1 : ℂ)‖ < 1 := hx1
      rw [(V a').isClosedEmbedding.injective hx'] at h1
      exact absurd h1 (Circle.norm_coe u).ge.not_gt
    · exact disjoint_left.1 (hdisj haa) (mem_range_self x) (hx' ▸ mem_range_self _)
  refine ⟨S, ?_, n, V, σ, fun a => -(Fin.cons b q : Fin (n + 1) → ℤ) a,
    FurtherNotions.isTubeSystem_of_forall_regular hdisj rfl hp fun x hx => ?_,
    fun a => (((hT a).isTube hS).isPositive_toFibredTube_iff one_pos).2 (D.isPositiveAt a),
    hσ, fun a => ?_, rfl, rfl⟩
  · exact (Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)).of_homeomorph B.symm
  · rcases D.mem_or_core x with ⟨y, rfl⟩ | ⟨a, w, rfl⟩
    · obtain ⟨φ, j, hφ, hy⟩ := D.exists_isTubeOver_map y
      exact ⟨(hφ.isTube hS).toFibredTube one_pos, (hφ.mem_core_iff hS one_pos _).2 hy, rfl⟩
    · have hcore : ∀ a w, D.torus a (0, w) ∈ (V a).core := fun a w =>
        ((hT a).mem_core_iff hS one_pos _).2 (by rw [D.base_core, root_zero])
      revert hx
      refine Fin.cases (fun _ => ⟨V 0, hcore 0 w, rfl⟩) (fun i hx => ?_) a
      exact absurd (hcore i.succ w) (hx i)
  · have hmem : ∀ a (θ t : ℝ), ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ((V a).boundaryPoint (Circle.exp θ, Circle.exp t) ∈ σ ↔ sndCoord y = ‖sndCoord y‖) ∧
        y = tubeFun n δ a ((Fin.cons 1 q : Fin (n + 1) → ℤ) a * θ - D.s a * t,
          Circle.exp ((Fin.cons (-b) fun i => (p i : ℤ) : Fin (n + 1) → ℤ) a * θ - D.r a * t)) :=
      fun a θ t => by
      obtain ⟨y, hy, hy'⟩ := D.exists_torus_eq a θ t
      refine ⟨y, (and_iff_right (hbdry a _ _)).trans ?_, hy'⟩
      rw [show (V a).boundaryPoint (Circle.exp θ, Circle.exp t) = D.map y from (hVt a _).trans hy,
        D.isOpenEmbedding_map.injective.mem_set_image]
      rfl
    refine Fin.cases ?_ (fun i => ?_) a
    · refine hasBoundaryPair_of_mem_iff (V 0) (a := -D.r 0) (κ := 1) ?_ fun u w => ?_
      · have := D.det 0
        simp only [Fin.cons_zero, one_mul] at this
        change -D.r 0 * 1 - b * D.s 0 = 1
        linarith
      · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        obtain ⟨t, rfl⟩ := Circle.exp_surjective w
        obtain ⟨y, hy, hy'⟩ := hmem 0 θ t
        obtain ⟨c, hc, hcy⟩ := sndCoord_tubeFun_zero hδ _
        rw [hy, hy', hcy, mul_coe_eq_norm_iff hc, one_mul, ← Circle.exp_intCast_mul,
          ← Circle.exp_intCast_mul, eq_comm (b := Circle.exp (_ * t))]
        refine exp_eq_one_iff ?_
        simp only [Fin.cons_zero]
        push_cast
        ring
    · refine hasBoundaryPair_of_mem_iff (V i.succ) (a := D.s i.succ)
        (κ := Circle.exp (-(Real.pi / 2))) ?_ fun u w => ?_
      · exact D.det i.succ
      · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        obtain ⟨t, rfl⟩ := Circle.exp_surjective w
        obtain ⟨y, hy, hy'⟩ := hmem i.succ θ t
        obtain ⟨c, hc, hcy⟩ := sndCoord_tubeFun_succ hδ i _
        rw [hy, hy', hcy, ← Circle.coe_exp, mul_coe_eq_norm_iff hc, ← Circle.exp_intCast_mul,
          ← Circle.exp_intCast_mul, ← Circle.exp_add]
        refine exp_eq_one_iff ?_
        simp only [Fin.cons_succ]
        ring

/-- **The Seifert invariants of a surgery on the key chain** with the coefficient `-b` on the
unknot and `pᵢ / qᵢ` on the keys. -/
theorem exists_hasInvariants_keyChain (hp : ∀ i, 2 ≤ p i)
    {T : Knot.Tube (Knot.keyChain n).toSphere} (hT : T.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (Fin.cons (-b) fun i => (p i : ℤ)) (Fin.cons 1 q) oM) :
    ∃ S : SeifertFibration M, S.HasInvariants oM
      ⟨b, true, 0, Finset.univ.val.map fun i => (p i, q i)⟩ := by
  obtain ⟨δ, hδ⟩ := exists_isRadius n
  obtain ⟨T', hT', hM'⟩ := hM.exists_of_isotopicB hT (isotopicB_roundChain n).toSphere
  exact exists_hasInvariants_roundChain hδ hp
    (hM'.of_isZeroFramed_sphere hT' (isZeroFramed_tube hδ) (preservesOrientation_tube hδ))

end FurtherTheory.KeyChainInvariants
