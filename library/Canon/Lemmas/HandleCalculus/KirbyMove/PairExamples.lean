/-
Round circles on which cancelling pairs and unknot additions are tried.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.KirbyMove.DotInvariant
import Canon.Lemmas.HandleCalculus.KirbyMove.PairData

/-!
# Cancelling pairs and unknot additions beside other circles

In space, a circle `a` in the plane `z = 0`, a circle `b` in the plane `y = 0` and a circle `c` in
the plane `z = 0` form a chain: `b` passes once through the discs of `a` and of `c`.

* `HandleCalculus.PairWitness.isCancellingPair_chain_iff`: with a dot on `a`, the pair `a`, `b` is
  added to the circle `c`, which `b` links, and `c` keeps its framing.
* `HandleCalculus.PairWitness.isUnknotAddition_apart_iff`: `a` is added to the circle `c`, which
  keeps its framing.
* `HandleCalculus.PairWitness.not_isCancellingPair_around`,
  `HandleCalculus.PairWitness.not_isCancellingPair_elsewhere`:
  a circle that touches the disc of a dotted one, or crosses it twice, makes no cancelling pair
  with it, and the old circle is not moved.
-/

open scoped Manifold ContDiff
open Metric Real Kirby

noncomputable section

namespace HandleCalculus.PairWitness

open KirbyDiagram

/-- A cancelling pair from a crossing that is transverse in 4-space. -/
theorem isCancellingPair_of_coe {D D' : KirbyDiagram} (a b : Fin D'.numComponents)
    (ι : Fin D.numComponents ↪ Fin D'.numComponents) (hab : a ≠ b) (ha : a ∈ D'.dotted)
    (hb : b ∉ D'.dotted) (hι : Set.range ι = {a, b}ᶜ)
    (hlink : D'.link.toLink.sublink ι = D.link.toLink)
    (hfr : ∀ k, D'.link.framing (ι k) = D.link.framing k)
    (hd : ∀ k, ι k ∈ D'.dotted ↔ k ∈ D.dotted) {Δ : ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hΔ : IsSpanningDisc D'.link.toLink a Δ)
    (hmiss : ∀ k, k ≠ a → k ≠ b → ∀ t, D'.link.toLink k t ∉ Δ '' closedBall 0 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {s : ℝ} (h0 : D'.link.toLink b s = Δ z)
    (honly : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, D'.link.toLink b t = Δ w → w = z)
    (h4 : deriv (fun t => (D'.link.toLink b t : EuclideanSpace ℝ (Fin 4))) s ∉
      Set.range (fderiv ℝ (fun w => (Δ w : EuclideanSpace ℝ (Fin 4))) z)) :
    D.IsCancellingPair D' :=
  ⟨a, b, ι, hab, ha, hb, hι, hlink, hfr, hd, Δ, hΔ, hmiss, z, hz, s, h0, honly,
    velocity_notMem_range_of_coe ((D'.link.toLink.contMDiff b).mdifferentiableAt (by simp))
      (hΔ.1.mdifferentiableAt (by simp)) h0 h4⟩

/-- **A cancelling pair beside a circle that its framed circle links**: it is added, with any
framing, and the old circle keeps its own. -/
theorem isCancellingPair_chain_iff (a f g : ℤ) :
    (lastCircle f).IsCancellingPair (chain a g) ↔ g = f := by
  constructor
  · rintro ⟨u, v, ι, -, -, -, -, hlink, hfr, hd, -⟩
    have hk : ι (0 : Fin 1) = (2 : Fin 3) :=
      index_eq (congrArg (fun L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 =>
        (L 0)) hlink)
    have h := hfr (0 : Fin 1)
    erw [hk] at h
    exact h
  · intro hg
    subst hg
    refine isCancellingPair_of_coe (D := lastCircle _) (D' := chain a _) (0 : Fin 3) (1 : Fin 3)
      lastOne (fun h : (0 : Fin 3) = 1 => absurd h (by decide))
      rfl (fun h : (1 : Fin 3) = 0 => absurd h (by decide)) ?_ rfl (fun _ => rfl)
      (fun _ => iff_of_false (fun h : (2 : Fin 3) = 0 => absurd h (by decide)) id)
      isSpanningDisc_chain.1 (fun k h0 h1 t => ?_) (mem_ball_self one_pos)
      chain_meets.1.1 chain_meets.1.2 chain_transverse.1
    · change Set.range lastOne = ({(0 : Fin 3), 1} : Set (Fin 3))ᶜ
      ext k
      rw [Set.range_unique]
      show k = (2 : Fin 3) ↔ ¬ (k = 0 ∨ k = 1)
      omega
    · change Fin 3 at k
      obtain rfl : k = (2 : Fin 3) := by
        have h0' : k ≠ 0 := h0
        have h1' : k ≠ 1 := h1
        omega
      exact chain_miss t

/-- **An unknot is added beside a circle**, which keeps its framing. -/
theorem isUnknotAddition_apart_iff (f g : ℤ) :
    (lastCircle f).IsUnknotAddition (apart 0 g) ↔ g = f := by
  constructor
  · rintro ⟨u, ι, -, -, hlink, hfr, -⟩
    have hk : ι (0 : Fin 1) = (1 : Fin 2) := by
      have h := index_eq (i := ends (ι (0 : Fin 1))) (j := 2)
        (congrArg (fun L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 =>
          (L 0)) hlink)
      exact ends.injective h
    have h := hfr (0 : Fin 1)
    erw [hk] at h
    exact h
  · rintro rfl
    refine ⟨(0 : Fin 2), secondOne, id, ?_, ?_,
      fun _ => rfl, fun _ => Iff.rfl, rfl, levelDisc 0 1, contMDiff_levelDisc _ _,
      (levelDisc_injective one_ne_zero).injOn, fun w _ => mfderiv_levelDisc_injective one_ne_zero w,
      isSpanningDisc_chain.1.2.2.2, fun j hj t => ?_⟩
    · change Set.range secondOne = ({(0 : Fin 2)} : Set (Fin 2))ᶜ
      ext k
      rw [Set.range_unique]
      show k = (1 : Fin 2) ↔ ¬ k = 0
      omega
    · exact Knot.Link.ext fun i t => rfl
    · change Fin 2 at j
      obtain rfl : j = (1 : Fin 2) := by
        have : j ≠ 0 := hj
        omega
      exact chain_miss t

/-- The old circle is kept where it was: neither move leads from the middle circle to the two
outer ones, or from a circle elsewhere to the chain. -/
theorem not_isUnknotAddition_middleCircle (f a g : ℤ) :
    ¬ (middleCircle f).IsUnknotAddition (apart a g) := by
  rintro ⟨u, ι, -, -, hlink, -⟩
  have h := index_eq (i := ends (ι (0 : Fin 1))) (j := 1)
    (congrArg (fun L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 => (L 0)) hlink)
  revert h
  generalize ι (0 : Fin 1) = k
  change Fin 2 at k
  fin_cases k <;> decide

/-- **A circle that links the dotted one zero times makes no cancelling pair with it**, whether
it misses the disc, touches it or crosses it twice. -/
theorem not_isCancellingPair_around (q r : ℝ) (hr : 0 < r) (hr1 : r < 1) (f : ℤ) :
    ¬ MoveWitness.empty.IsCancellingPair (around q r hr hr1 f) := by
  intro h
  have ht := (DotInvariant.trivial_iff_of_isCancellingPair h).1
    fun _ _ => funext fun k => k.elim0
  let y : Fin 2 → ZMod 2 := ![1, 0]
  have hmem : ∀ k : Fin 2, k ∉ ({(0 : Fin 2)} : Set (Fin 2)) → k = 1 := fun k hk => by
    have : k ≠ 0 := hk
    omega
  have hev : DotInvariant.IsEven (around q r hr hr1 f) y := by
    refine ⟨fun k hk => by rw [hmem k hk]; rfl, fun k hk => ?_⟩
    rw [hmem k hk]
    change ∑ d : Fin 2, y d *
      ((((around3 q r hr hr1).toSphere.sphereLinkingNumber 1 d : ℤ)) : ZMod 2) = 0
    rw [Fin.sum_univ_two, Knot.Link.sphereLinkingNumber_symm _ 1 0, sphereLinkingNumber_around]
    simp [y]
  exact absurd (congrFun (ht y hev) (0 : Fin 2)) (by decide : (1 : ZMod 2) ≠ 0)

/-- A cancelling pair keeps the old circle where it was. -/
theorem not_isCancellingPair_elsewhere (a f g : ℤ) :
    ¬ (ofUndotted ⟨((around3 (1 / 4) (1 / 4) (by norm_num) (by norm_num)).toSphere.sublink
        ⟨fun _ : Fin 1 => (1 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩), fun _ => f⟩
      ).IsCancellingPair (chain a g) := by
  rintro ⟨u, v, ι, -, -, -, -, hlink, -⟩
  have h := congrArg (fun L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 =>
    L 0 0) hlink
  change chainLink (ι (0 : Fin 1)) 0 = Knot.stereoInv (upright 0 (1 / 4) (1 / 4) 0) at h
  have h' := Knot.stereoInv_injective (a₁ := chainCurve (ι (0 : Fin 1)) 0) h
  have h2 := congrFun (congrArg WithLp.ofLp h') 2
  revert h2
  generalize ι (0 : Fin 1) = k
  change Fin 3 at k
  fin_cases k <;> simp [chainCurve, level, upright]

end HandleCalculus.PairWitness

end
