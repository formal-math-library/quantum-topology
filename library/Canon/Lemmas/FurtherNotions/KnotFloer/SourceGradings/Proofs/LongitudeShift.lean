/-
The number of a class of triangles of a triple with a longitude that bounds.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.DualTorsion
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopTorsion
import Canon.Lemmas.FurtherNotions.ChernSquare.EndLoop
import Canon.Lemmas.FurtherNotions.ChernSquare.EndsRadical

/-!
# Triples of the zero surgery

In a triple of surgery on one component let the framing be in the boundary of a periodic domain of
the outgoing end: the knot bounds a surface, and its framing is the one of the surface.  Then no
triply periodic domain has the meridian in its boundary, so the intersection form is zero.  If in
addition the three vertices of a class of triangles have torsion, all values of its first Chern
class are zero, and the number `(c₁² - 2 χ - 3 σ) / 4` is `-1/2`.

## Main results

* `FurtherNotions.KnotFloer.hasTriangleChernPairing_zero_of_no_first_jump`: domains of the last pair.
* `FurtherNotions.KnotFloer.eq_zero_of_longitude`: no domain has the meridian in its boundary.
* `FurtherNotions.KnotFloer.hasTriangleShift_neg_half_of_longitude`: the number.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerTheory.AbsoluteGrading
  FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- In a triple of one component only the meridian and its framing have an intersection number. -/
theorem algebraicIntersection_eq_zero_of_ne (hT : IsTwoHandleTriple a b c z 1) {i j : Fin d}
    (hij : (range (b i) ∩ range (c j)).ncard = 1) {k l : Fin d} (h : k ≠ i ∨ l ≠ j) :
    algebraicIntersection (b k) (c l) = 0 := by
  obtain ⟨hT, σ, L, hL, hne, -, h2⟩ := hT
  have := hT.1.compactSpace
  obtain rfl : j = σ i := by
    by_contra hj
    rw [disjoint_iff_inter_eq_empty.1 (hne i j hj), ncard_empty] at hij
    exact absurd hij (by norm_num)
  have hi : i ∈ L := by
    by_contra hi
    rw [(h2 i hi).1] at hij
    exact absurd hij (by norm_num)
  obtain ⟨i', rfl⟩ := Finset.card_eq_one.1 hL
  obtain rfl := Finset.mem_singleton.1 hi
  rcases eq_or_ne l (σ k) with rfl | hl
  · have hk : k ≠ i := h.elim id fun h e => h (congrArg σ e)
    obtain ⟨-, F, hF, hF0, hinj, hr, -⟩ := h2 k fun h => hk (Finset.mem_singleton.1 h)
    exact algebraicIntersection_eq_zero_of_homotopic (hT.2.2.1.1 k) (hT.2.2.2.1.1 _)
      (hT.2.2.2.2.2.2.1 k (σ k)) hF hF0 hinj hr
  · exact algebraicIntersection_eq_zero_of_disjoint (hne k l hl)

/-- **No triply periodic domain has the meridian in its boundary** when some periodic domain of the
outgoing end has the framing in its boundary. -/
theorem eq_zero_of_longitude (hT : IsTwoHandleTriple a b c z 1) {i j : Fin d}
    (hij : (range (b i) ∩ range (c j)).ncard = 1) {P : S → ℤ} {ja jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja 0 jc) (hj : jc j ≠ 0) {R : S → ℤ}
    {ra rb rc : Fin d → ℤ} (hR : HasPeriodicBoundary a b c z R ra rb rc) : rb i = 0 := by
  have := hT.1.1.compactSpace
  have : Nonempty S := ⟨z⟩
  obtain ⟨q, hq⟩ := IsTriplyPeriodicDomain.exists_intersectionPairing (P := R) (P' := P)
    ⟨_, _, _, hR⟩ ⟨_, _, _, hP⟩
  have h0 := FurtherNotions.ChernSquare.eq_zero_of_hasIntersectionPairing hT.1 hP hq
  rw [hq.eq_sum (hasFreeSides_of_isPointedTriple hT.1) hR hP (fun _ _ => rfl) fun _ _ => rfl,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => Finset.sum_eq_zero fun l _ => by
      rw [algebraicIntersection_eq_zero_of_ne hT hij (Or.inl hk), mul_zero],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun l _ hl => by
      rw [algebraicIntersection_eq_zero_of_ne hT hij (Or.inr hl), mul_zero]] at h0
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hij
  have h1 := algebraicIntersection_mul_self_of_meet_once (hT.1.2.2.1.isCurveFamily.injective i)
    (hT.1.2.2.2.1.isCurveFamily.injective j) hp (hT.1.2.2.2.2.2.2.1 i j)
  have hne : algebraicIntersection (b i) (c j) ≠ 0 := fun h => by simp [h] at h1
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hne)).resolve_right hj

variable [Nonempty S] {x θ y : SymmetricProductSpace S d}

/-- **A periodic domain without boundary on the first family has Chern value zero** when the
discs at the second vertex have index twice their multiplicity at the basepoint. -/
theorem hasTriangleChernPairing_zero_of_no_first_jump (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {P : S → ℤ} {jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P 0 jb jc) :
    HasTriangleChernPairing z ψ P 0 := by
  have := hT.1.compactSpace
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, htri⟩ := id hT
  have hA := ha.isCurveFamily
  have hB := hb.isCurveFamily
  have hC := hc.isCurveFamily
  have hzT : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim ha.2.2.2 hb.2.2.2) hc.2.2.2
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hzT
  have hT' : IsPointedTriple b c a z := ⟨hT.1, hb, hc, ha, hbc,
    (isPointedTriple_comm₁₂ hT).2.2.2.2.1, fun i j s t e he => hac j i t s e.symm (by
      rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap, he, neg_zero]),
    by rwa [inter_comm, ← inter_assoc]⟩
  have hoff : offTriple b c a = offTriple a b c := by
    simp only [offTriple, union_assoc, union_comm (Manifold3.circleSet a)]
  obtain ⟨-, μ, n, hμ, hn, -⟩ := (hasQuadraticIndex_of_pos hd hT).exists_index ψ
  have key : ∀ {Q : S → ℤ} {kb kc : Fin d → ℤ}, HasPeriodicBoundary a b c z Q 0 kb kc →
      ∃ ψ', IsTranslatedBy ψ ψ' Q ∧ HasShiftedIndex z ψ' (μ - 2 * n) := by
    intro Q kb kc hQ
    obtain ⟨φ, f, k, hφ, hf⟩ := exists_isDomain_of_no_third_jump hT' hd hθ
      (hasPeriodicBoundary_comm₂₃ (hasPeriodicBoundary_comm₁₂ hQ))
    have hm : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b)
        (range ∘ c) p φ (Q p + k) := fun p hp => by
      have h := (hφ p (fun h => hp (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) _).2 rfl
      rwa [hf p (hoff ▸ hp)] at h
    obtain ⟨ν, hν, -⟩ :=
      DiagramClasses.existsUnique_hasClassMaslovIndex hB hC hbc.crosses φ
    have h2 := h0 φ ν _ hν (hm z hzT)
    refine ⟨spliceSecond φ ψ, ⟨k, fun p hp => ?_⟩, ν + μ, Q z + k + n,
      Polygon.isTriangleIndex_spliceSecond hA hB hC hab.crosses hbc.crosses hac.crosses hν hμ,
      isTriangleMultiplicity_spliceSecond hza hzb hzc (hm z hzT) hn, by rw [h2]; ring⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    obtain ⟨l, hl⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
    refine ⟨l, hl, ?_⟩
    have := isTriangleMultiplicity_spliceSecond hpa hpb hpc (hm p hp) hl
    rwa [show Q p + k + l = l + Q p + k by ring] at this
  obtain ⟨ψ₁, t₁, f₁⟩ := key hP
  obtain ⟨ψ₂, t₂, f₂⟩ := key (show HasPeriodicBoundary a b c z (-P) 0 (-jb) (-jc) by
    simpa using hP.combination (-1) 0 hP)
  exact ⟨ψ₁, ψ₂, _, _, t₁, t₂, f₁, f₂, by ring⟩

/-- **The number of the trace of a zero surgery** is `-1/2` on classes of triangles whose three
vertices have torsion. -/
theorem hasTriangleShift_neg_half_of_longitude (hd : 0 < d) (hT : IsTwoHandleTriple a b c z 1)
    {i j : Fin d} (hij : (range (b i) ∩ range (c j)).ncard = 1) {P : S → ℤ} {ja jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja 0 jc) (hj : jc j ≠ 0)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hx0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (hθ0 : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    (hy0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y) :
    HasTriangleShift z 1 ψ (-1 / 2) := by
  have hpair : ∀ R R' ra rb rc ra' rb' rc', HasPeriodicBoundary a b c z R ra rb rc →
      HasPeriodicBoundary a b c z R' ra' rb' rc' →
      ∑ k, ∑ l, rb k * rc' l * algebraicIntersection (b k) (c l) = 0 :=
    fun R R' ra rb rc ra' rb' rc' hR hR' => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => by
        rcases eq_or_ne k i with rfl | hk
        · rw [eq_zero_of_longitude hT hij hP hj hR, zero_mul, zero_mul]
        · rw [algebraicIntersection_eq_zero_of_ne hT hij (Or.inl hk), mul_zero]
  suffices h : HasTriangleShift z 1 ψ (-((1 : ℕ) : ℚ) / 2) by simpa using h
  refine hasTriangleShift_of_pairing_zero hT hpair fun R pR => ?_
  refine FurtherNotions.ChernSquare.hasTriangleChernPairing_zero_of_ends hd hT.1 ψ ?_ pR fun R' pR' => ?_
  · rintro Q ka kb kc hQ (rfl | rfl | rfl)
    exacts [hasTriangleChernPairing_zero_of_no_first_jump hT.1 hd hθ hθ0 ψ hQ,
      hasTriangleChernPairing_zero_of_no_middle_jump hT.1 hd hy hy0 ψ hQ,
      hasTriangleChernPairing_zero_of_no_third_jump hT.1 hd hx hθ hx0 ψ hQ]
  · obtain ⟨ra, rb, rc, hR⟩ := pR
    obtain ⟨ra', rb', rc', hR'⟩ := pR'
    exact ⟨_, _, _, _, _, _, hR, hR', (hpair _ _ _ _ _ _ _ _ hR hR').symm⟩

end FurtherNotions.KnotFloer

end
