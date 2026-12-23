/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkArcs
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallRaise

/-!
# A fork at a wall

In place of a vertex near a wall there are strands that end on the wall, and two of them turn and
come back to the wall, where they have the highest state.  One after the other these arcs are
removed.  As the states at the ends in place of the vertex are different, one of the two factors is
zero.

## Main definitions

* `FurtherTheorems.SLnInjective.forkStrands`: the strands.

## Main results

* `FurtherTheorems.SLnInjective.mk_eq_zero_of_forkStrands`: the class of such a web is zero.
-/

open scoped Manifold ContDiff
open Set Function Real Skein Skein.WebPicture Skein.FramedWeb TangleB.Curve

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The place of the leg from which the arc `i` starts: the last legs of the vertex. -/
def legPlace (n : ℕ) (i : Fin 2) : ℝ :=
  (n - 1 - 2 * (i : ℕ)) / n

/-- The strands that end on a wall in place of a vertex, the last two of which turn and come back
to the wall at the places `a`. -/
def forkStrands (n : ℕ) (b : Bool) (a : Fin 2 → ℝ) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  oriented b ((⋃ i : Fin 2, framedPoints
    (halfCurve (forkDist i) (forkPlace (a i) (legPlace n i) i) fun t =>
      legPlace n i * smoothTransition (5 / 2 - t) + endHeight i (forkEnd i - t))
      (Icc 0 (forkEnd i))) ∪
    ⋃ l : Fin n, {z | (l : ℕ) + 2 < n ∧
      z ∈ wallStrand (strandPos n l) (strandPos n l) (strandPos n l)})

section Arcs

variable {n : ℕ} {i : Fin 2} {a b t : ℝ}

/-- The height of the arc `i`, raised away from the wall. -/
def raisedHeight (n : ℕ) (i : Fin 2) (t : ℝ) : ℝ :=
  legPlace n i * smoothTransition (5 / 2 - t) + endHeight i (forkEnd i - t) +
    smoothTransition (4 * forkDist i t - 1)

/-- The distances from the wall are smooth. -/
theorem contDiff_forkDist (i : Fin 2) : ContDiff ℝ ∞ (forkDist i) :=
  contDiff_const.add (contDiff_const.mul (smoothHump_contDiff.comp
    (contDiff_forkTime i)))

/-- The places are smooth. -/
theorem contDiff_forkPlace (a b : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (forkPlace a b i) :=
  contDiff_const.sub (contDiff_const.mul (smoothStep_contDiff.comp
    (contDiff_forkTime i)))

/-- The heights are smooth. -/
theorem contDiff_forkHeight (n : ℕ) (i : Fin 2) : ContDiff ℝ ∞ fun t =>
    legPlace n i * smoothTransition (5 / 2 - t) + endHeight i (forkEnd i - t) :=
  (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).add
    ((contDiff_endHeight i).comp (contDiff_const.sub contDiff_id))

/-- The raised heights are smooth. -/
theorem contDiff_raisedHeight (n : ℕ) (i : Fin 2) : ContDiff ℝ ∞ (raisedHeight n i) :=
  (contDiff_forkHeight n i).add (smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_forkDist i)).sub contDiff_const))

/-- The places of an arc are between its ends. -/
theorem forkPlace_mem (i : Fin 2) (h : b ≤ a) (t : ℝ) : forkPlace a b i t ∈ Icc b a := by
  have h0 := smoothStep_nonneg (forkTime i t)
  have h1 := smoothStep_le_one (forkTime i t)
  rw [forkPlace]
  constructor <;> nlinarith

/-- Near the wall the outer arc is at the places of its ends. -/
theorem forkPlace_eq_of_le (h : forkDist 1 t ≤ 30) :
    forkPlace a b 1 t = a ∨ forkPlace a b 1 t = b := by
  rw [forkPlace]
  rcases le_or_gt (forkTime 1 t) (1 / 3) with h1 | h1
  · left
    rw [smoothStep_of_le h1]
    ring
  rcases le_or_gt (2 / 3) (forkTime 1 t) with h2 | h2
  · right
    rw [smoothStep_of_ge h2]
    ring
  · have h3 := lt_smoothHump (m := -(1 / 4)) (by linarith) (by linarith : _ < 1 - forkTime 1 t)
    rw [forkDist] at h
    norm_num at h
    linarith

/-- The places of the legs. -/
theorem legPlace_mem (hn : n = 2 ∨ n = 3) :
    legPlace n 0 ∈ Icc (1 / 2) (2 / 3) ∧ legPlace n 1 ∈ Icc (-1 / 2) 0 := by
  rcases hn with rfl | rfl <;> norm_num [legPlace]

/-- The other strands are further down. -/
theorem strandPos_lt (hn : n = 2 ∨ n = 3) {l : Fin n} (hl : (l : ℕ) + 2 < n) :
    strandPos n l < -7 / 12 := by
  rcases hn with rfl | rfl
  · omega
  · obtain rfl : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    norm_num [strandPos]

/-- The legs are the last strands. -/
theorem strandPos_eq_legPlace {l : Fin n} (h : (l : ℕ) + 1 + (i : ℕ) = n) :
    strandPos n l = legPlace n i := by
  have h1 : (l : ℝ) = n - 1 - (i : ℕ) := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm]
    exact_mod_cast h
  rw [strandPos, legPlace, h1]
  ring

/-- The heights of the inner arc. -/
theorem raisedHeight_zero_mem (hn : n = 2 ∨ n = 3) (t : ℝ) :
    raisedHeight n 0 t ∈ Ioo (1 / 4) 12 := by
  obtain ⟨h1, h2⟩ := (legPlace_mem hn).1
  obtain ⟨h3, h4⟩ := endHeight_mem_Icc 0 (forkEnd 0 - t)
  have h5 := smoothTransition.nonneg (5 / 2 - t)
  have h6 := smoothTransition.le_one (5 / 2 - t)
  have h7 := smoothTransition.nonneg (4 * forkDist 0 t - 1)
  have h8 := smoothTransition.le_one (4 * forkDist 0 t - 1)
  have h9 : 0 ≤ legPlace n 0 * smoothTransition (5 / 2 - t) := mul_nonneg (by linarith) h5
  norm_num at h4
  rw [raisedHeight]
  refine ⟨?_, by nlinarith⟩
  rcases le_or_gt t (1 / 2) with h | h
  · rw [smoothTransition.one_of_one_le (x := 5 / 2 - t) (by linarith)] at h9 ⊢
    linarith
  rcases le_or_gt (forkEnd 0 - t) (1 / 2) with h' | h'
  · have h10 := smoothTransition.le_one (5 / 2 - 10 * (forkEnd 0 - t))
    have h11 : strandPos 2 0 = -1 / 2 := by norm_num [strandPos]
    rw [endHeight, smoothTransition.zero_of_nonpos (x := 4 * (forkEnd 0 - t) - 2) (by linarith),
      h11]
    linarith
  · rw [smoothTransition.one_of_one_le (x := 4 * forkDist 0 t - 1)]
    · linarith
    · rw [forkEnd] at h'
      norm_num at h'
      have h3 : -(35 / 32) < smoothHump (forkTime 0 t) := by
        refine lt_smoothHump ?_ ?_ <;> rw [forkTime] <;> norm_num <;> linarith
      rw [forkDist]
      norm_num
      linarith

/-- The heights of the outer arc. -/
theorem raisedHeight_one_mem (hn : n = 2 ∨ n = 3) (t : ℝ) :
    raisedHeight n 1 t ∈ Ioo (-7 / 12) 20 := by
  obtain ⟨h1, h2⟩ := (legPlace_mem hn).2
  obtain ⟨h3, h4⟩ := endHeight_mem_Icc 1 (forkEnd 1 - t)
  have h5 := smoothTransition.nonneg (5 / 2 - t)
  have h6 := smoothTransition.le_one (5 / 2 - t)
  have h7 := smoothTransition.nonneg (4 * forkDist 1 t - 1)
  have h8 := smoothTransition.le_one (4 * forkDist 1 t - 1)
  norm_num at h4
  rw [raisedHeight]
  constructor <;> nlinarith

end Arcs

section Removal

variable {n : ℕ} {a : Fin 2 → ℝ} {b : Bool}
  {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}

/-- The framed points of a fork. -/
theorem mem_forkStrands_iff : z ∈ forkStrands n b a ↔
    (∃ i : Fin 2, z ∈ oriented b (framedPoints
      (halfCurve (forkDist i) (forkPlace (a i) (legPlace n i) i) fun t =>
        legPlace n i * smoothTransition (5 / 2 - t) + endHeight i (forkEnd i - t))
        (Icc 0 (forkEnd i)))) ∨
      ∃ l : Fin n, (l : ℕ) + 2 < n ∧
        z ∈ oriented b (wallStrand (strandPos n l) (strandPos n l) (strandPos n l)) := by
  rw [forkStrands, mem_oriented_iff]
  simp only [mem_oriented_iff, mem_union, mem_iUnion, mem_ofPred_eq]

/-- The coordinates of the points of an arc. -/
theorem exists_of_mem_oriented_halfCurve {X Y Z : ℝ → ℝ} {s : Set ℝ} (hX : ∀ t ∈ s, 0 ≤ X t)
    (hz : z ∈ oriented b (framedPoints (halfCurve X Y Z) s)) :
    ∃ t ∈ s, z.1.1.1 0 = X t ∧ z.1.1.1 1 = Y t ∧ z.1.2 = Z t := by
  have h1 : ∃ t ∈ s, z.1 = (halfPoint (X t) (Y t), Z t) := by
    cases b <;> obtain ⟨t, ht, c, d, e, -, -, he⟩ := hz <;> exact ⟨t, ht, congrArg Sigma.fst he⟩
  obtain ⟨t, ht, h⟩ := h1
  refine ⟨t, ht, ?_, ?_, by rw [h]⟩ <;> rw [h, WebPicture.coe_halfPoint (hX t ht)] <;> rfl

/-- The heights of the ends of the arcs. -/
theorem forkHeight_zero_forkEnd (n : ℕ) (i : Fin 2) :
    legPlace n i * smoothTransition (5 / 2 - 0) + endHeight i (forkEnd i - 0) = legPlace n i ∧
      legPlace n i * smoothTransition (5 / 2 - forkEnd i) + endHeight i (forkEnd i - forkEnd i) =
        3 + 12 * ((i : ℕ) : ℝ) := by
  have h : 52 ≤ forkEnd i := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [forkEnd]
    linarith
  rw [smoothTransition.one_of_one_le (by norm_num), smoothTransition.zero_of_nonpos (by linarith),
    endHeight_of_le i (by linarith), sub_self, endHeight_zero]
  constructor <;> ring

/-- The arcs arrive at positive times. -/
theorem forkEnd_pos (i : Fin 2) : 0 < forkEnd i := by
  rw [forkEnd]
  positivity

/-- The heights of the ends of the raised arcs. -/
theorem raisedHeight_zero_forkEnd (n : ℕ) (i : Fin 2) :
    raisedHeight n i 0 = legPlace n i ∧ raisedHeight n i (forkEnd i) = 3 + 12 * ((i : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := forkHeight_zero_forkEnd n i
  rw [raisedHeight, raisedHeight, h1, h2, (forkDist_forkPlace_of_le i 0 0 (by norm_num)).1,
    (forkDist_forkPlace_forkEnd i 0 0).1, smoothTransition.zero_of_nonpos (by norm_num), add_zero,
    add_zero]
  exact ⟨rfl, rfl⟩

/-- The arcs are in front of the wall. -/
theorem forkDist_nonneg {i : Fin 2} {t : ℝ} (ht : t ∈ Icc 0 (forkEnd i)) : 0 ≤ forkDist i t := by
  rcases ht.1.eq_or_lt with rfl | h1
  · exact (forkDist_forkPlace_of_le i 0 0 (by norm_num)).1.ge
  · rcases ht.2.eq_or_lt with rfl | h2
    exacts [(forkDist_forkPlace_forkEnd i 0 0).1.ge, (forkDist_pos ⟨h1, h2⟩).le]

/-- The ends of a fork on the wall. -/
theorem end_of_mem_forkStrands (hn : n = 2 ∨ n = 3) (hz : z ∈ forkStrands n b a)
    (h0 : z.1.1.1 0 = 0) (h : -7 / 12 ≤ z.1.2) :
    ∃ i : Fin 2, z.1 = wallPoint (legPlace n i) ∨
      z.1 = (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ)) := by
  have key : ∀ y, z.1.1.1 1 = y → z.1.1 = halfPoint 0 y := fun y hy => Subtype.ext (by
    rw [WebPicture.coe_halfPoint le_rfl]
    ext i
    fin_cases i
    exacts [h0, hy])
  rcases mem_forkStrands_iff.1 hz with ⟨i, hi⟩ | ⟨l, hl, hz⟩
  · obtain ⟨t, ht, h1, h2, h3⟩ := exists_of_mem_oriented_halfCurve (fun _ => forkDist_nonneg) hi
    refine ⟨i, ?_⟩
    rcases ht.1.eq_or_lt with rfl | h4
    · left
      rw [(forkHeight_zero_forkEnd n i).1] at h3
      rw [(forkDist_forkPlace_of_le i _ _ (by norm_num)).2] at h2
      exact Prod.ext (key _ h2) h3
    · rcases ht.2.eq_or_lt with rfl | h5
      · right
        rw [(forkHeight_zero_forkEnd n i).2] at h3
        rw [(forkDist_forkPlace_forkEnd i _ _).2] at h2
        exact Prod.ext (key _ h2) h3
      · exact absurd (h1.symm.trans h0) (forkDist_pos ⟨h4, h5⟩).ne'
  · obtain ⟨t, -, h1, h2, h3⟩ := exists_of_mem_oriented_halfCurve (fun t ht => ht) hz
    obtain rfl : t = 0 := h1.symm.trans h0
    rw [smoothTransition.one_of_one_le (by norm_num), mul_one] at h3
    exact absurd (h3 ▸ h) (strandPos_lt hn hl).not_ge

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]
  {q : Rˣ} {ψ : EuclideanHalfSpace 2 → S} {φ : ℝ → ℝ} {u : S → ℝ} {μ ν : ℝ}

/-- The points of the wall in a box. -/
theorem halfPoint_mem_wallBox {τ y₀ y₁ h₀ h₁ y h : ℝ} : (halfPoint 0 y, h) ∈
    wallBox τ y₀ y₁ h₀ h₁ ↔ 0 ≤ τ ∧ y ∈ Icc y₀ y₁ ∧ h ∈ Icc h₀ h₁ := by
  show (halfPoint 0 y).1 0 ≤ τ ∧ (halfPoint 0 y).1 1 ∈ _ ∧ _ ↔ _
  rw [WebPicture.coe_halfPoint le_rfl]
  rfl

/-- **Removing one arc of a fork** from a box which contains it and nothing else of the web. -/
theorem exists_smul_of_forkArc [T2Space S] (hψ : IsOrientedHalfDisc o ψ) (hψ' : Injective ψ)
    (hφ : IsHeightChange φ) {W : FramedWeb (𝓡∂ 2) S n} {i : Fin 2} (hb : legPlace n i < 3)
    (ha : 3 < a i) {τ y₀ y₁ h₀ h₁ : ℝ} (hlt : ∀ t, forkDist i t < τ ∧
      forkPlace (a i) (legPlace n i) i t ∈ Ioo y₀ y₁ ∧ raisedHeight n i t ∈ Ioo h₀ h₁)
    {s₀ s₁ : Fin n} (hfr : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z.1 ∈ wallBox τ y₀ y₁ h₀ h₁ →
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈ W.frames ↔
          z ∈ oriented b (framedPoints (halfCurve (forkDist i)
            (forkPlace (a i) (legPlace n i) i) (raisedHeight n i)) (Icc 0 (forkEnd i)))))
    (hv : ∀ p ∈ wallBox τ y₀ y₁ h₀ h₁, Prod.map ψ φ p ∉ W.vertices)
    (hs₀ : Prod.map ψ φ (wallPoint (legPlace n i)) ∈ W.states s₀)
    (hs₁ : Prod.map ψ φ (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ)) ∈ W.states s₁)
    (hcons : ∀ p ∈ W.carrier, p.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      p.2 ∈ φ '' Icc h₀ h₁ → p ∈ Prod.map ψ φ '' wallBox τ y₀ y₁ h₀ h₁) :
    ∃ X : FramedWeb (𝓡∂ 2) S n,
      X.frames = W.frames \ pairsOver (Prod.map ψ φ '' wallBox τ y₀ y₁ h₀ h₁) ∧
      X.vertices = W.vertices \ Prod.map ψ φ '' wallBox τ y₀ y₁ h₀ h₁ ∧
      (∀ l, X.states l = W.states l \ Prod.map ψ φ '' wallBox τ y₀ y₁ h₀ h₁) ∧
      ∃ a : R, (s₁ ≠ Fin.rev s₀ → a = 0) ∧
        StatedSLnSkein.mk o R q W = a • StatedSLnSkein.mk o R q X := by
  obtain ⟨e1, e2⟩ := forkDist_forkPlace_of_le i (a i) (legPlace n i) (show (0 : ℝ) ≤ 4 by norm_num)
  obtain ⟨e3, e4⟩ := forkDist_forkPlace_forkEnd i (a i) (legPlace n i)
  obtain ⟨e5, e6⟩ := raisedHeight_zero_forkEnd n i
  refine exists_smul_of_arc_in_wallBox hψ hψ' hφ (contDiff_forkDist i) (contDiff_forkPlace _ _ i)
    (contDiff_raisedHeight n i) (forkEnd_pos i) (fun t _ => hlt t) (fun t ht => forkDist_pos ht) e1
    e3 one_ne_zero (fun t _ => ?_) ?_ hfr hv ?_ ?_ hcons
  · rw [zero_add]
    exact isTurning_fork i (hb.trans ha) t
  · rw [e5, e6]
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith
  · rwa [e2, e5]
  · rwa [e4, e6]

/-- **A fork at a wall**: two of the strands that end on a wall in place of a vertex turn and come
back to the wall, where they have the highest state.  Then the class of the web is zero. -/
theorem mk_eq_zero_of_forkStrands [T2Space S] (hn : n = 2 ∨ n = 3) (hψ : IsOrientedHalfDisc o ψ)
    (hψ' : Injective ψ) (hφ : IsHeightChange φ) (hμ : ∀ h ∈ Icc (-3 : ℝ) 21, φ h = μ * h + ν)
    -- a function along which the web may be raised
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hu₀ : ∀ x ∈ (𝓡∂ 2).boundary S, u x = 0)
    (hu₁ : ∀ x : EuclideanHalfSpace 2, x.1 0 < 48 → u (ψ x) = smoothTransition (4 * x.1 0 - 1))
    {W : FramedWeb (𝓡∂ 2) S n} (ha₀ : 3 < a 0) (ha₁ : a 0 < a 1) {s : Fin n → Fin n}
    (hs : Injective s)
    (hfr : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z.1.1.1 0 < 48 → -3 ≤ z.1.2 →
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈ W.frames ↔
          z ∈ forkStrands n b a))
    (hv : ∀ p : EuclideanHalfSpace 2 × ℝ, p.1.1 0 < 48 → -3 ≤ p.2 → Prod.map ψ φ p ∉ W.vertices)
    (hs₁ : ∀ (i : Fin 2) (l : Fin n), (l : ℕ) + 1 = n →
      Prod.map ψ φ (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ)) ∈ W.states l)
    (hs₂ : ∀ l, Prod.map ψ φ (wallPoint (strandPos n l)) ∈ W.states (s l))
    (hcons : ∀ p ∈ W.carrier, p.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) →
      p.2 ∈ φ '' Ici (-3) → p ∈ Prod.map ψ φ '' {p | -3 ≤ p.2}) :
    StatedSLnSkein.mk o R q W = 0 := by
  obtain ⟨⟨b₀, b₀'⟩, b₁, b₁'⟩ := legPlace_mem hn
  have hΦ : Injective (Prod.map ψ φ) := hψ'.prodMap (strictMono_of_deriv_pos hφ.2).injective
  obtain ⟨W', hi, hf, hv', hs'⟩ := exists_isotopic_heightShear W (contMDiff_mul_const hu μ)
    fun x hx => by rw [hu₀ x hx, mul_zero]
  rw [StatedSLnSkein.mk_eq_of_isotopic hi]
  -- the picture of the raised web
  have hpic : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z.1.1.1 0 < 48 → z.1.2 ∈ Ioo (-2) 21 → -7 / 12 ≤ z.1.1.1 1 →
      (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈ W'.frames ↔
        ∃ i : Fin 2, z ∈ oriented b (framedPoints (halfCurve (forkDist i)
          (forkPlace (a i) (legPlace n i) i) (raisedHeight n i)) (Icc 0 (forkEnd i)))) := by
    intro z hz hz' hz1
    have h1 := smoothTransition.le_one (4 * z.1.1.1 0 - 1)
    set z' := tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (heightShear (contMDiff_comp_dist contDiff_lowering)) z
    have h2 : -3 ≤ z'.1.2 := by
      show -3 ≤ z.1.2 + lowering (z.1.1.1 0)
      rw [lowering]
      linarith [hz'.1]
    rw [mem_frames_raised_iff hψ.1 hφ.1 hμ hu hu₁ hf hz hz', hfr z' hz h2, mem_forkStrands_iff,
      or_iff_left]
    · refine exists_congr fun i => ?_
      have h3 := mem_heightShear_halfCurve_iff (contDiff_forkDist i)
        (contDiff_forkPlace (a i) (legPlace n i) i) (contDiff_raisedHeight n i) contDiff_lowering
        (t₀ := 0) (t₁ := forkEnd i) (forkEnd_pos i) (fun _ => forkDist_nonneg) (b := b) (z := z)
      rw [← h3]
      simp only [raisedHeight, lowering, add_neg_cancel_right]
      rfl
    · rintro ⟨l, hl, h3⟩
      obtain ⟨t, -, -, h4, -⟩ := exists_of_mem_oriented_halfCurve (fun t ht => ht) h3
      rw [sub_self, zero_mul, add_zero] at h4
      exact absurd (hz1.trans h4.le) (strandPos_lt hn hl).not_ge
  have hvert : ∀ p : EuclideanHalfSpace 2 × ℝ, p.1.1 0 < 48 → p.2 ∈ Icc (-2) 21 →
      Prod.map ψ φ p ∉ W'.vertices := by
    intro p hp hp' h
    rw [hv', ← heightShear_prodMap_lowering hμ hu hu₁ hp hp'] at h
    obtain ⟨r, hr, he⟩ := h
    obtain rfl := (heightShear (contMDiff_mul_const hu μ)).injective he
    refine hv (heightShear (contMDiff_comp_dist contDiff_lowering) p) hp ?_ hr
    have h1 := smoothTransition.le_one (4 * p.1.1 0 - 1)
    show -3 ≤ p.2 + lowering (p.1.1 0)
    rw [lowering]
    linarith [hp'.1]
  have hbd : ∀ p : S × ℝ, p.1 ∈ (𝓡∂ 2).boundary S →
      heightShear (contMDiff_mul_const hu μ) p = p := fun p hp =>
    Prod.ext rfl (by simp [hu₀ _ hp])
  have hends : ∀ p ∈ W'.carrier, p.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) → ∀ h, -7 / 12 ≤ h → p.2 = φ h →
      ∃ i : Fin 2, (h = legPlace n i ∧ p = Prod.map ψ φ (wallPoint (legPlace n i))) ∨
        (h = 3 + 12 * ((i : ℕ) : ℝ) ∧
          p = Prod.map ψ φ (halfPoint 0 (a i), 3 + 12 * ((i : ℕ) : ℝ))) := by
    rintro _ ⟨_, hx, rfl⟩ hb hc h hh he
    rw [hf] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    have h1 : (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (heightShear (contMDiff_mul_const hu μ))
      x).1 = x.1 := hbd x.1 hb
    rw [h1] at hb hc he ⊢
    obtain ⟨r, hr, hrx⟩ := hcons x.1 ⟨x, hx, rfl⟩ hb hc
      ⟨h, (by linarith : -3 ≤ h), he.symm⟩
    obtain ⟨y, v, w⟩ := x
    obtain rfl : Prod.map ψ φ r = y := hrx
    obtain ⟨v, rfl⟩ := (KRel.bijective_mfderiv_prodMap hψ hφ r).surjective v
    obtain ⟨w, rfl⟩ := (KRel.bijective_mfderiv_prodMap hψ hφ r).surjective w
    have h0 : r.1.1 0 = 0 := (hψ.2.2.2 _).1 hb
    obtain rfl : r.2 = h := (strictMono_of_deriv_pos hφ.2).injective he
    have h2 := (hfr ⟨r, v, w⟩ (h0.trans_lt (by norm_num)) hr).1 hx
    obtain ⟨i, hi | hi⟩ := end_of_mem_forkStrands hn h2 h0 hh
    · exact ⟨i, .inl ⟨congrArg Prod.snd hi, congrArg (Prod.map ψ φ) hi⟩⟩
    · exact ⟨i, .inr ⟨congrArg Prod.snd hi, congrArg (Prod.map ψ φ) hi⟩⟩
  have hstate : ∀ {p : S × ℝ} {l}, p ∈ W.states l → p ∈ W'.states l := fun {p l} hp => by
    rw [hs', ← hbd p (W.states_subset hp).2]
    exact mem_image_of_mem _ hp
  -- the inner arc is in a box, and the outer arc is outside it
  set Q := wallBox 30 (1 / 4) ((a 0 + a 1) / 2) (1 / 4) 12
  have hlt : ∀ t, forkDist 0 t < 30 ∧ forkPlace (a 0) (legPlace n 0) 0 t ∈
      Ioo (1 / 4) ((a 0 + a 1) / 2) ∧ raisedHeight n 0 t ∈ Ioo (1 / 4) 12 := fun t => by
    obtain ⟨h1, h2⟩ := forkPlace_mem 0 (show legPlace n 0 ≤ a 0 by linarith) t
    have h3 := forkDist_le 0 t
    norm_num at h3
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, raisedHeight_zero_mem hn t⟩
  have hin : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z ∈ oriented b (framedPoints (halfCurve (forkDist 0) (forkPlace (a 0) (legPlace n 0) 0)
        (raisedHeight n 0)) (Icc 0 (forkEnd 0))) → z.1 ∈ Q := fun z hz => by
    obtain ⟨t, -, h1, h2, h3⟩ := exists_of_mem_oriented_halfCurve (fun _ => forkDist_nonneg) hz
    obtain ⟨h4, h5, h6⟩ := hlt t
    exact ⟨h1 ▸ h4.le, h2 ▸ Ioo_subset_Icc_self h5, h3 ▸ Ioo_subset_Icc_self h6⟩
  have hout : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z ∈ oriented b (framedPoints (halfCurve (forkDist 1) (forkPlace (a 1) (legPlace n 1) 1)
        (raisedHeight n 1)) (Icc 0 (forkEnd 1))) → z.1 ∉ Q := fun z hz hzQ => by
    obtain ⟨t, -, h1, h2, -⟩ := exists_of_mem_oriented_halfCurve (fun _ => forkDist_nonneg) hz
    obtain ⟨h4, h5, -⟩ := hzQ
    rw [h2] at h5
    rcases forkPlace_eq_of_le (a := a 1) (b := legPlace n 1) (h1 ▸ h4) with h | h <;> rw [h] at h5
    · linarith [h5.2]
    · linarith [h5.1]
  -- the removal of the inner arc
  have htop : n - 1 < n := by omega
  have htop' : n - 2 < n := by omega
  obtain ⟨W₀, f₀, v₀, s₀, r₀, hr₀, e₀⟩ := exists_smul_of_forkArc (R := R) (q := q) (b := b)
    hψ hψ' hφ (W := W') (i := 0) (a := a) (b₀'.trans_lt (by norm_num)) ha₀ hlt
    (s₀ := s ⟨n - 1, htop⟩) (s₁ := ⟨n - 1, htop⟩)
    (fun z hz => (hpic z (hz.1.trans_lt (by norm_num))
      ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩ (by linarith [hz.2.1.1])).trans
        ⟨fun ⟨i, hi⟩ => by
          fin_cases i
          exacts [hi, absurd hz (hout z hi)], fun h => ⟨0, h⟩⟩)
    (fun p hp => hvert p (hp.1.trans_lt (by norm_num))
      ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩)
    (hstate (by
      rw [← strandPos_eq_legPlace (l := ⟨n - 1, htop⟩) (by simp; omega)]
      exact hs₂ _)) (hstate (hs₁ 0 _ (by simp; omega)))
    (fun p hp hb hc hh => by
      obtain ⟨h, hh, he⟩ := hh
      rcases Fin.exists_fin_two.1 (hends p hp hb hc h (by linarith [hh.1]) he.symm) with
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact mem_image_of_mem _
          (halfPoint_mem_wallBox.2 ⟨by norm_num, ⟨by linarith, by linarith⟩, hh⟩)
      · exact mem_image_of_mem _
          (halfPoint_mem_wallBox.2 ⟨by norm_num, ⟨by linarith, by linarith⟩, hh⟩)
      · exact absurd hh.1 (by linarith)
      · exact absurd hh.2 (by norm_num))
  -- the removal of the outer arc
  have hlt₁ : ∀ t, forkDist 1 t < 47 ∧ forkPlace (a 1) (legPlace n 1) 1 t ∈
      Ioo (-7 / 12) (a 1 + 1) ∧ raisedHeight n 1 t ∈ Ioo (-7 / 12) 20 := fun t => by
    obtain ⟨h1, h2⟩ := forkPlace_mem 1 (show legPlace n 1 ≤ a 1 by linarith) t
    have h3 := forkDist_le 1 t
    norm_num at h3
    exact ⟨by linarith, ⟨by linarith, by linarith⟩, raisedHeight_one_mem hn t⟩
  obtain ⟨W₁, -, -, -, r₁, hr₁, e₁⟩ := exists_smul_of_forkArc (R := R) (q := q) (b := b)
    hψ hψ' hφ (W := W₀) (i := 1) (a := a) (b₁'.trans_lt (by norm_num)) (ha₀.trans ha₁) hlt₁
    (s₀ := s ⟨n - 2, htop'⟩) (s₁ := ⟨n - 1, htop⟩)
    (fun z hz => by
      rw [f₀, mem_sdiff, hpic z (hz.1.trans_lt (by norm_num))
        ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩ (by linarith [hz.2.1.1])]
      have h1 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈
          pairsOver (Prod.map ψ φ '' Q) ↔ z.1 ∈ Q := hΦ.mem_set_image
      rw [h1]
      refine ⟨fun ⟨⟨i, hi⟩, hzQ⟩ => ?_, fun h => ⟨⟨1, h⟩, hout z h⟩⟩
      fin_cases i
      exacts [absurd (hin z hi) hzQ, hi])
    (fun p hp => by
      rw [v₀]
      exact fun h => hvert p (hp.1.trans_lt (by norm_num))
        ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩ h.1)
    (by
      rw [s₀, ← strandPos_eq_legPlace (l := ⟨n - 2, htop'⟩) (by simp; omega)]
      refine ⟨hstate (hs₂ _), fun h => ?_⟩
      rw [hΦ.mem_set_image, strandPos_eq_legPlace (i := 1) (by simp; omega)] at h
      linarith [(halfPoint_mem_wallBox.1 h).2.1.1])
    (by
      rw [s₀]
      refine ⟨hstate (hs₁ 1 _ (by simp; omega)), fun h => ?_⟩
      rw [hΦ.mem_set_image] at h
      linarith [(halfPoint_mem_wallBox.1 h).2.1.2])
    (fun p hp hb hc hh => by
      obtain ⟨h, hh, he⟩ := hh
      have hp' : p ∈ W'.carrier := by
        obtain ⟨x, hx, rfl⟩ := hp
        exact ⟨x, (f₀.subset hx).1, rfl⟩
      rcases Fin.exists_fin_two.1 (hends p hp' hb hc h hh.1 he.symm) with
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact mem_image_of_mem _
        (halfPoint_mem_wallBox.2 ⟨by norm_num, ⟨by linarith, by linarith⟩, hh⟩))
  -- the states at the legs are different, so one of the factors is zero
  rw [e₀, e₁, smul_smul]
  by_cases h : (⟨n - 1, htop⟩ : Fin n) = Fin.rev (s ⟨n - 1, htop⟩)
  · rw [hr₁ fun h' => ?_, mul_zero, zero_smul]
    have h1 := congrArg Fin.val (hs (Fin.rev_injective (h.symm.trans h')))
    simp only at h1
    omega
  · rw [hr₀ h, zero_mul, zero_smul]

end Removal

end FurtherTheorems.SLnInjective
