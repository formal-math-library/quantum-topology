/-
The scalar of a framed diagram whose upper circles move near one position.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.BlockTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.CurveReading

/-!
# The scalar of a diagram with moving circles

The upper circles of a framed diagram move on the Heegaard surface while the framing and the lower
circles stay. The common points stay in stable blocks, and tangencies are allowed on the way. Then
Kuperberg's rule gives one scalar for all members of the family whose circles cross transversally.

## Main results

* `isReadingElement_of_stableBlocks`: the scalar is the same.
-/

open Set Function Module Filter Canon Canon.CodeValue Kuperberg Manifold CategoryTheory
open MonoidalCategory
open scoped Manifold ContDiff Topology Real

universe v' u'

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {T : Type*} [TopologicalSpace T] [T2Space T]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] [IsManifold (𝓡 2) ∞ T] {ι : T → M} {g : ℕ}
  {f : Fin g → ℝ × ℝ → T} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : E → Fin g → SimpleClosedCurve (𝓡 2) T} {U : Set E} {c u : Fin g → ℝ} {K : Type}
  {α : Fin g → Circle → M} {β : E → Fin g → Circle → M} {σ : ℝ} {θl ψl₀ : Fin g → ℝ}
  {ϑl ψl : Fin g → ℝ → ℝ} {θu ψu₀ : Fin g → ℝ} {Ω Ψ : Fin g → E × ℝ → ℝ}

omit [T2Space T] [IsManifold (𝓡 2) ∞ T] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- In stable blocks the upper curves are off the starting points of the lower ones. -/
theorem StableBlocks.ne_cut (S : StableBlocks f b U c u K) (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    {p : E} (hp : p ∈ U) (i j : Fin g) (t : ℝ) : b p i t ≠ f j (c j, 0) := fun h => by
  obtain ⟨k, rfl, rfl, z, hz⟩ := S.cover p hp i j _ _ h
  have h1 := (S.mem p hp k _ (Ioo_subset_Icc_self hz)).2.1
  rw [apply_add_int, h, bandAngle_apply (hf _), toIcoMod_apply_left] at h1
  exact ((S.le_low k).trans_lt h1).false

omit [T2Space T] [IsManifold (𝓡 2) ∞ T] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- In stable blocks the starting points of the upper curves are off the lower ones. -/
theorem StableBlocks.start_ne (S : StableBlocks f b U c u K) {p : E} (hp : p ∈ U) (i j : Fin g)
    (s : ℝ) : b p i (u i) ≠ f j (s, 0) := fun h => by
  obtain ⟨k, rfl, rfl, z, hz⟩ := S.cover p hp i j _ _ h
  have h1 : (0 : ℝ) < z := by linarith [hz.1, S.lt_left k]
  have h2 : (z : ℝ) < 1 := by linarith [hz.2, S.right_lt k]
  have h3 : 0 < z := by exact_mod_cast h1
  have h4 : z < 1 := by exact_mod_cast h2
  omega

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H]

/-- **Kuperberg's rule gives one scalar along stable blocks.** The upper circles of a framed diagram
move in a family with stable blocks of common points, and their rotations and twists are continuous.
Then two members of the family whose circles cross the lower ones transversally have one scalar. -/
theorem isReadingElement_of_stableBlocks [Finite K] {L : C} (Q : TypedIntegrals H L)
    (S : StableBlocks f b U c u K) (oT : ManifoldOrientation (𝓡 2) T) (hF : IsFraming o F)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hι : ContMDiff (𝓡 2) I ∞ ι) (hιj : Injective ι)
    (hιi : ∀ x, Injective (mfderiv (𝓡 2) I ι x)) (h0 : ∀ x, h (ι x) = 0)
    (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    (hfd : Pairwise fun j j' => Disjoint (range (f j)) (range (f j')))
    (hb : ∀ i, ContMDiff 𝓘(ℝ, E × ℝ) (𝓡 2) ∞ fun z : E × ℝ => b z.1 i z.2)
    (hU : IsPreconnected U)
    (hα : ∀ j (τ : ℝ), α j (Circle.exp τ) = ι (f j (c j + τ / (2 * π), 0)))
    (hβ : ∀ p i (τ : ℝ), β p i (Circle.exp τ) = ι (b p i (u i + τ / (2 * π))))
    (hz : ∀ j, ∀ x ∈ Ioo (c j) (c j + 1) ×ˢ (univ : Set ℝ), ¬IsCombingZero F h (ι (f j x)))
    (hl : ∀ j, IsCircleRotation F h (α j) σ (ϑl j) (ψl j) (θl j) (ψl₀ j))
    (hΩ : ∀ i, ContinuousOn (Ω i) (U ×ˢ Ioo 0 (2 * π)))
    (hΨ : ∀ i, ContinuousOn (Ψ i) (U ×ˢ Ioo 0 (2 * π)))
    (hu : ∀ i, ∀ p ∈ U, IsCircleRotation F h (β p i) 1 (fun τ => Ω i (p, τ)) (fun τ => Ψ i (p, τ))
      (θu i) (ψu₀ i)) {p p' : E} (hp : p ∈ U) (hp' : p' ∈ U)
    (hbd : Pairwise fun i j => Disjoint (b p i).range (b p j).range)
    (hbd' : Pairwise fun i j => Disjoint (b p' i).range (b p' j).range)
    (htr : ∀ i j, ((hf j).parallel 0).IsTransverse (b p i))
    (htr' : ∀ i j, ((hf j).parallel 0).IsTransverse (b p' i)) {z : End (𝟙_ C)}
    (hv : IsReadingElement Q α (β p) θl ϑl ψl θu (fun i τ => Ω i (p, τ))
      (fun i τ => Ψ i (p, τ)) z) :
    IsReadingElement Q α (β p') θl ϑl ψl θu (fun i τ => Ω i (p', τ))
      (fun i τ => Ψ i (p', τ)) z := by
  have h2π := Real.two_pi_pos
  obtain ⟨lab, tilt, hlab, hturn⟩ := S.exists_turn_label hF hh hι hιi h0 hf hb hU hp hα hβ hz hl hΩ
    hΨ hu
  obtain ⟨N, lower, upper, n, t, hread, el, mu, hel, hmu, hval⟩ := hv
  obtain ⟨s, v, jX, iX, hC, hL⟩ := hread.exists_isCurveCode (a := fun j => (hf j).parallel 0)
    hιj hα (hβ p) hbd
  have hsub : ∀ j, ((hf j).parallel 0).range ⊆ range (f j) := by
    rintro j _ ⟨t, rfl⟩
    exact ⟨(t, 0), rfl⟩
  have hcore : Pairwise fun i j => Disjoint ((hf i).parallel 0).range ((hf j).parallel 0).range :=
    fun i j hij => (hfd hij).mono (hsub i) (hsub j)
  obtain ⟨N', lower', upper', s', v', jX', iX', hC'⟩ := exists_isCurveCode (c := c) (u := u) oT
    hcore hbd' htr' (fun i j t => S.ne_cut hf hp' i j t) fun i j s => S.start_ne hp' i j s
  -- the labels of a member at the points of a code
  have key : ∀ {q : E}, q ∈ U → (∀ i j, ((hf j).parallel 0).IsTransverse (b q i)) →
      ∀ {X : Type} {lower upper : Fin g → List X} {s v : X → ℝ} {jX iX : X → Fin g},
      IsCurveCode (fun j => (hf j).parallel 0) (b q) c u lower upper s v jX iX → ∀ k x,
      iX x = S.upper k → v x ∈ Ioo (S.left k) (S.right k) →
        (∀ z : ℤ, 2 * (ϑl (jX x) (2 * π * (s x - c (jX x))) -
          Ω (iX x) (q, 2 * π * (v x - u (iX x)))) ≠ z) ∧
        ⌊2 * (ϑl (jX x) (2 * π * (s x - c (jX x))) - Ω (iX x) (q, 2 * π * (v x - u (iX x))))⌋ + 1 =
          lab k (decide (0 < deriv (S.height q k) (v x))) ∧
        Ψ (iX x) (q, 2 * π * (v x - u (iX x))) - ψl (jX x) (2 * π * (s x - c (jX x))) = tilt k := by
    intro q hq htr X lower upper s v jX iX hC k x hx hxv
    obtain ⟨k', hu', hl', ht', ha', hh'⟩ := StableBlocks.exists_block (S := S) hf hq hC x
    obtain rfl := StableBlocks.eq_of_mem (hu'.trans hx) (Ioo_subset_Icc_self ht')
      (Ioo_subset_Icc_self hxv)
    have hxI := Ioo_subset_Icc_self hxv
    have hd : deriv (S.height q k') (v x) ≠ 0 :=
      ((hf _).isTransverse_parallel_iff _ 0).1 (htr _ _) _ (S.mem q hq k' _ hxI).1 hh'
    have h1 := hturn k' q hq _ hxI hh' hd
    rwa [ha', hl', hu'] at h1
  have hblk : ∀ x, ∃ k, iX' x = S.upper k ∧ v' x ∈ Ioo (S.left k) (S.right k) := fun x => by
    obtain ⟨k, hu', -, ht', -⟩ := StableBlocks.exists_block (S := S) hf hp' hC' x
    exact ⟨k, hu'.symm, ht'⟩
  choose blk hblk hblkv using hblk
  let n' : Fin N' → ℤ := fun x => ⌊2 * (ϑl (jX' x) (2 * π * (s' x - c (jX' x))) -
    Ω (iX' x) (p', 2 * π * (v' x - u (iX' x))))⌋
  refine ⟨N', lower', upper', n', fun x => tilt (blk x),
    isReading_of_isCurveCode hιj hα (hβ p') hC' fun x => ?_, el, mu, hel, hmu, ?_⟩
  · obtain ⟨h1, -, h2⟩ := key hp' htr' hC' (blk x) x (hblk x) (hblkv x)
    exact ⟨(Int.floor_le _).lt_of_ne' (h1 _), Int.lt_floor_add_one _, h2.symm⟩
  · rw [hval]
    refine contraction_eq_of_isBlockLabel Q S hf hlab tilt el mu hp hp' htr htr' hC
      (fun k x hx hxv => ?_) hC' fun k x hx hxv => ?_
    · obtain ⟨-, h1, h2⟩ := key hp htr hC k x hx hxv
      obtain ⟨h3, h4, h5⟩ := hL x
      refine ⟨?_, by exact_mod_cast h5.trans h2⟩
      rw [← h1, Int.floor_eq_iff.2 ⟨h3.le, h4⟩]
    · obtain ⟨-, h1, h2⟩ := key hp' htr' hC' k x hx hxv
      obtain rfl := StableBlocks.eq_of_mem ((hblk x).symm.trans hx) (Ioo_subset_Icc_self (hblkv x))
        (Ioo_subset_Icc_self hxv)
      exact ⟨h1, rfl⟩

end FurtherProofs.KuperbergFramed
