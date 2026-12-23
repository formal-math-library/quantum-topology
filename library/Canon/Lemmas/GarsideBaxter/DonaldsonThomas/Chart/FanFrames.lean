/-
The frames along a fan of faces round a marked point.
-/
import Canon.Lemmas.FockGoncharov.Transition.TriangleTree
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.InvariantFlag
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Spec

/-!
# The fan of faces round a marked point in one frame

Let `c 0, c 1, …` be corners with the side from the third vertex to the corner `c s` glued to the
side at the corner `c (s + 1)`.  Carried by the crossings to the first face, their flags are one
flag `A` and the others form a sequence `R s`, so that the face of `c s` shows `A, R s, R (s + 1)`.
If the corners repeat after `N` steps, the transport once round moves the sequence on by `N`.
The coordinates at the vertices of these faces are vertex and edge functions of these frames.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.fanTransport T L c s`: from the face of `c s` to that of `c 0`.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_fanFrames`: the frames.
* `GarsideBaxter.DonaldsonThomas.eq_vertexCoordinate`,
  `GarsideBaxter.DonaldsonThomas.eq_edgeCoordinate`: the coordinate of one vertex.
* `GarsideBaxter.DonaldsonThomas.eq_frameVertexRatio_fan`,
  `GarsideBaxter.DonaldsonThomas.eq_frameEdgeFraction_fan`: the coordinates.
-/

open Cluster Surface Matrix FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*}

/-- The transport from the centre of the face of the corner `c s` back along the fan. -/
def fanTransport (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (L : FramedLocalSystem K m P) (c : ℕ → F × Fin 3) : ℕ → PGL(m, K)
  | 0 => 1
  | s + 1 => fanTransport T L c s * (centreCrossing T L ((c s).1, (c s).2 + 2) (c (s + 1)))⁻¹

variable {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {L L' : FramedLocalSystem K m P}
  {c : ℕ → F × Fin 3} {N : ℕ} {G : F → Fin 3 → Flag K m}

/-- The transports depend on the local system alone. -/
theorem fanTransport_congr (h : L'.localSystem = L.localSystem) :
    ∀ s, fanTransport T L' c s = fanTransport T L c s
  | 0 => rfl
  | s + 1 => by simp only [fanTransport, fanTransport_congr h s, centreCrossing, h]

/-- The transport after a period. -/
theorem fanTransport_add (hper : ∀ s, c (s + N) = c s) :
    ∀ s, fanTransport T L c (s + N) = fanTransport T L c N * fanTransport T L c s
  | 0 => by simp [fanTransport]
  | s + 1 => by
    rw [show s + 1 + N = s + N + 1 by omega]
    simp only [fanTransport, fanTransport_add hper s, hper, show s + N + 1 = s + 1 + N by omega,
      mul_assoc]

variable [T2Space M] (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
  (hmate : ∀ s, T.IsMate ((c s).1, (c s).2 + 2) (c (s + 1)))

include hG hmate in
/-- The flag at the centre of the fan. -/
theorem fanTransport_smul_centre :
    ∀ s, fanTransport T L c s • sideTriple G (c s) 0 = sideTriple G (c 0) 0
  | 0 => by simp [fanTransport]
  | s + 1 => by
    have h := (centreCrossing_smul_ends hG (hmate s)).2
    have e : sideTriple G ((c s).1, (c s).2 + 2) 1 = sideTriple G (c s) 0 := by
      simp [sideTriple, add_assoc]
    rw [e] at h
    rw [fanTransport, ← h, mul_smul, inv_smul_smul, fanTransport_smul_centre s]

include hG hmate in
/-- Adjacent faces share a flag. -/
theorem fanTransport_smul_next (s : ℕ) :
    fanTransport T L c (s + 1) • sideTriple G (c (s + 1)) 1 =
      fanTransport T L c s • sideTriple G (c s) 2 := by
  have h := (centreCrossing_smul_ends hG (hmate s)).1
  have e : sideTriple G ((c s).1, (c s).2 + 2) 0 = sideTriple G (c s) 2 := by simp [sideTriple]
  rw [e] at h
  rw [fanTransport, ← h, mul_smul, inv_smul_smul]

omit [T2Space M] in
/-- **Frames along the fan**: a lift of the transport once round moves them on by a period. -/
theorem exists_fanFrames (hper : ∀ s, c (s + N) = c s) (hN : 0 < N)
    (G : F → Fin 3 → Flag K m) :
    ∃ (A μ : GL (Fin m) K) (R : ℕ → GL (Fin m) K), (A : Flag K m) = sideTriple G (c 0) 0 ∧
      ProjGenLinGroup.mk μ = fanTransport T L c N ∧ (∀ s, R (s + N) = μ * R s) ∧
      ∀ s, (R s : Flag K m) = fanTransport T L c s • sideTriple G (c s) 1 := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (sideTriple G (c 0) 0)
  obtain ⟨μ, hμ⟩ := ProjGenLinGroup.mk_surjective (fanTransport T L c N)
  choose R₀ hR₀ using fun s => QuotientGroup.mk_surjective
    (fanTransport T L c s • sideTriple G (c s) 1)
  have hshift : ∀ s, μ ^ ((s + N) / N) * R₀ ((s + N) % N) = μ * (μ ^ (s / N) * R₀ (s % N)) :=
    fun s => by rw [Nat.add_div_right _ hN, Nat.add_mod_right, pow_succ', mul_assoc]
  refine ⟨A, μ, fun s => μ ^ (s / N) * R₀ (s % N), hA, hμ, hshift, fun s => ?_⟩
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases lt_or_ge s N with h | h
    · simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, hR₀]
    · obtain ⟨s, rfl⟩ : ∃ s', s = s' + N := ⟨s - N, by omega⟩
      simp only [hshift, fanTransport_add hper, mul_smul, hper, ← ih s (by omega), ← hμ]
      rfl

variable {A μ : GL (Fin m) K} {R : ℕ → GL (Fin m) K} (hA : (A : Flag K m) = sideTriple G (c 0) 0)
  (hR : ∀ s, (R s : Flag K m) = fanTransport T L c s • sideTriple G (c s) 1)

include hG hmate hA hR in
/-- The three flags of the face of `c s` in the first frame. -/
theorem fanTriple_eq (s : ℕ) :
    (fun i => fanTransport T L c s • sideTriple G (c s) i) =
      fun i => ((![A, R s, R (s + 1)] i : GL (Fin m) K) : Flag K m) := by
  funext i
  fin_cases i
  · exact (fanTransport_smul_centre hG hmate s).trans hA.symm
  · exact (hR s).symm
  · exact ((fanTransport_smul_next hG hmate s).symm.trans (hR (s + 1)).symm)

include hG hmate hA hR in
/-- The triangles of the fan are generic. -/
theorem isGenericFrames_fan (hgen : ∀ f, IsGenericTriple (G f)) (s : ℕ) :
    IsGenericFrames ![(A : Matrix (Fin m) (Fin m) K), R s, R (s + 1)] := by
  have h := (isGenericFrames_iff ![A, R s, R (s + 1)]).2 (by
    rw [← fanTriple_eq hG hmate hA hR s]
    exact isGenericTriple_smul ((hgen _).rotate _) _)
  convert h using 1
  funext i
  fin_cases i <;> rfl

include hG hmate hA in
/-- The transport once round is triangular in the frame of the centre. -/
theorem mul_centre_eq (hper : ∀ s, c (s + N) = c s)
    (hμ : ProjGenLinGroup.mk μ = fanTransport T L c N) :
    (A⁻¹ * μ * A : GL (Fin m) K) ∈ HigherTeichmuller.borelUpper m K := by
  refine smul_mk_eq_iff.1 ?_
  have h := fanTransport_smul_centre hG hmate N
  rwa [show c N = c 0 by simpa using hper 0, ← hA, ← hμ] at h

variable {x : Cluster.InnerVertex T.side m → K} (hx : HasInnerCoordinates T L x)

include hG hx in
/-- The coordinate at a vertex inside a face. -/
theorem eq_vertexCoordinate {f : F} {v : Cluster.InnerVertex T.side m} {p : TriangleVertex m}
    (hv : v.1 = Quot.mk _ (f, p)) (hp : ∀ i, faceWeight p i ≠ 0) :
    x v = vertexCoordinate (G f) (faceWeight p) := by
  obtain ⟨hvx, -⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hx
  have hmem : faceWeight p ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
    refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, hp⟩
    rw [Fin.sum_univ_three]
    exact sum_faceWeight p 0
  rw [← faceValues_eq (x := x) (w := ⟨_, hmem⟩) hv rfl, (hvx _).2]

include hG hx in
/-- The coordinate at a vertex on a glued side. -/
theorem eq_edgeCoordinate {f : F} {k : Fin 3} {v : Cluster.InnerVertex T.side m}
    {p : TriangleVertex m} (hv : v.1 = Quot.mk _ (f, p)) (hk : faceWeight p (k + 2) = 0)
    {q' : F × Fin 3} (h : T.IsMate (f, k) q') :
    x v = edgeCoordinate (sideQuad (T := T) L G (f, k) q') (faceWeight p k) := by
  obtain ⟨-, hex⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hx
  have hne : faceWeight p k ≠ 0 := fun h0 => by simpa using eq_of_faceWeight_eq_zero h0 hk
  rw [← sideValues_eq (x := x) hv hk, hex _ _ h _ (Nat.pos_of_ne_zero hne) (faceWeight_lt p k)]

include hG hmate hA hR hx in
/-- **The coordinate inside a face of the fan.** -/
theorem eq_frameVertexRatio_fan (s : ℕ) {v : Cluster.InnerVertex T.side m} {p : TriangleVertex m}
    (hv : v.1 = Quot.mk _ ((c s).1, p)) (hp : ∀ i, faceWeight p i ≠ 0) :
    x v = frameVertexRatio ![(A : Matrix (Fin m) (Fin m) K), R s, R (s + 1)]
      (faceWeight p (c s).2) (faceWeight p ((c s).2 + 1)) (faceWeight p ((c s).2 + 2)) := by
  have hsum := sum_faceWeight p (c s).2
  rw [eq_vertexCoordinate hG hx hv hp]
  have hrot := vertexCoordinate_rotate (G (c s).1) (c s).2
    (a := fun i => faceWeight p ((c s).2 + i)) (by simpa using hsum) fun i => hp _
  simp only [add_sub_cancel] at hrot
  rw [← hrot, ← vertexCoordinate_smul (fanTransport T L c s), fanTriple_eq hG hmate hA hR s,
    vertexCoordinate_eq_frameVertexRatio _ _ (by simpa using hsum) fun i => hp _]
  simp only [add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

include hG hmate hA hR hx in
/-- **The coordinate on a side through the centre.** -/
theorem eq_frameEdgeFraction_fan (s : ℕ) {v : Cluster.InnerVertex T.side m} {p : TriangleVertex m}
    (hv : v.1 = Quot.mk _ ((c (s + 1)).1, p)) (hp : faceWeight p ((c (s + 1)).2 + 2) = 0) :
    x v = frameEdgeFraction (A : Matrix (Fin m) (Fin m) K) (R s) (R (s + 1)) (R (s + 2))
      (faceWeight p (c (s + 1)).2) (faceWeight p ((c (s + 1)).2 + 1)) := by
  have hsum := sum_faceWeight p (c (s + 1)).2
  have hne : ∀ i, i ≠ (c (s + 1)).2 + 2 → faceWeight p i ≠ 0 := fun i hi h =>
    hi (eq_of_faceWeight_eq_zero h hp)
  have h0 : 0 < faceWeight p (c (s + 1)).2 := Nat.pos_of_ne_zero (hne _ (by simp))
  have h1 : 0 < faceWeight p ((c (s + 1)).2 + 1) := Nat.pos_of_ne_zero (hne _ (by simp))
  rw [eq_edgeCoordinate hG hx hv hp (hmate s).symm,
    ← edgeCoordinate_smul (fanTransport T L c (s + 1))]
  refine Eq.trans ?_ (frameEdgeFraction_eq_edgeCoordinate ![A, R s, R (s + 1), R (s + 2)]
    (show 1 ≤ faceWeight p (c (s + 1)).2 from h0)
    (show 1 ≤ faceWeight p ((c (s + 1)).2 + 1) from h1)
    (by omega)).symm
  congr 1
  funext i
  have hT := fun i => congrFun (fanTriple_eq hG hmate hA hR (s + 1)) i
  fin_cases i
  · exact hT 0
  · show fanTransport T L c (s + 1) •
      (centreCrossing T L (c (s + 1)) ((c s).1, (c s).2 + 2))⁻¹ •
        sideTriple G ((c s).1, (c s).2 + 2) 2 = (R s : Flag K m)
    rw [centreCrossing_inv ((c s).1, (c s).2 + 2) (c (s + 1)), inv_inv, smul_smul, hR s]
    simp [fanTransport, sideTriple, add_assoc]
  · exact hT 1
  · exact hT 2

end GarsideBaxter.DonaldsonThomas
