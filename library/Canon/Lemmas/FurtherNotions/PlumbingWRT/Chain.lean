/-
The coloured bracket of the zero-framed link of a tree.
-/
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.FurtherNotions.PlumbingWRT.HopfValue
import Canon.Lemmas.FurtherNotions.PlumbingWRT.SpaceTube
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Step
import Canon.Lemmas.FurtherNotions.PlumbingWRT.TreeProduct
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Unknot

/-!
# The coloured bracket of a chained link

The link of a tree is built by adding one meridian at a time.  With zero framings each new
component multiplies the coloured bracket by the value of a ring around its parent, so the bracket
is a product over the vertices and the edges of the tree.

## Main results

* `FurtherNotions.PlumbingWRT.bracket_thread_eq_prod_ringValue`: the bracket along the numbering.
* `FurtherNotions.PlumbingWRT.bracket_thread_mul_prod_of_isChainedLink`: the bracket of the tree.
-/

open scoped Manifold ContDiff
open Metric Polynomial LaurentPolynomial Skein

noncomputable section

namespace FurtherNotions.PlumbingWRT

/-- The components of a framed link picked out by an injection of index sets. -/
def framedSublink {m n : ℕ} (F : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (f : Fin m ↪ Fin n) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m :=
  .withFraming (F.toLink.sublink f) (fun i => F.framing (f i)) (fun i => F.contDiff_framing (f i))
    (fun i => F.periodic_framing (f i)) fun i => F.not_tangent (f i)

/-- **The bracket along the numbering.** -/
theorem bracket_thread_eq_prod_ringValue {A₀ : ℤ[T;T⁻¹]ˣ}
    (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit) {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (h0 : (L.component 0).IsotopicB Knot.unknot.toSphere) (p : (b : Fin m) → Fin (b.val + 1))
    (T : (b : Fin m) → Knot.Tube (L.sublink (Fin.castLEEmb (Nat.succ_le_succ b.isLt.le))))
    (hT : ∀ b, (L.component b.succ).carrier = ((T b).meridian (p b)).carrier)
    (F : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (m + 1)) (hF : F.toLink.toSphere.IsotopicB L)
    (hF0 : HasSelfLinking F 0) {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily (𝓡 3) (F.bandOfWidth w)) (c : Fin (m + 1) → ℕ) :
    SkeinModule.bracket A₀ (threadFamily (Manifold.Orientation.euclidean 3) A₀
        (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i)) (F.bandOfWidth w)) =
      unknotValue A₀ (c 0) * ∏ b, ringValue A₀ (c ((p b).castLE (Nat.succ_le_succ b.isLt.le)))
        (c b.succ) := by
  induction m generalizing w with
  | zero =>
    have hL : L.component 0 = L := Knot.Link.ext fun i t => by
      rw [Subsingleton.elim i 0]
      rfl
    rw [hL] at h0
    simpa [unknotValue] using bracket_thread_unknot A₀
      (Knot.Link.isotopic_of_isotopic_toSphere (hF.trans h0)) hF0 hw hb
      fun i => Chebyshev.S ℤ[T;T⁻¹] (c i)
  | succ m ih =>
    let F' := framedSublink F Fin.castSuccEmb
    obtain ⟨w', hw', hb'⟩ := F'.exists_pos_isBandFamily
    have hF'0 : HasSelfLinking F' 0 := hF0.imp fun _ h => ⟨h.1, fun ε hε hle i => h.2 ε hε hle _⟩
    obtain ⟨K, S, hK, hS, hc⟩ := exists_tube_space (n := m + 1)
      ((T (Fin.last m)).copy (L.sublink Fin.castSuccEmb) fun _ _ => rfl) (p (Fin.last m))
      (hT (Fin.last m))
    have hFK := Knot.Link.isotopic_of_isotopic_toSphere (hF.trans hK.symm)
    rw [bracket_thread_eq_ringValue_mul hA₀ S hS _ hc hFK hF0 (hFK.sublink Fin.castSuccEmb) hF'0
      hw hb hw' (hb' w' hw' le_rfl), ih (L := L.sublink Fin.castSuccEmb) h0
      (fun b => p b.castSucc) (fun b => (T b.castSucc).copy _ fun _ _ => rfl)
      (fun b => hT b.castSucc) F' (hF.sublink Fin.castSuccEmb) hF'0 hw' (hb' w' hw' le_rfl)
      fun i => c i.castSucc, Fin.prod_univ_castSucc]
    exact (mul_left_comm _ _ _).trans (congrArg _ (mul_comm _ _))

open Classical in
/-- **The coloured bracket of a zero-framed chained link.**  Let `F` be a framed link of space on
the chained link of a tree, with self-linking numbers zero.  The bracket of `F` coloured by
Chebyshev polynomials is, up to the powers of the values of the unknots by the degrees, the product
of these values and of the values of Hopf links over the edges. -/
theorem bracket_thread_mul_prod_of_isChainedLink {A₀ : ℤ[T;T⁻¹]ˣ}
    (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit) {n : ℕ} {G : SimpleGraph (Fin n)}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Plumbing.IsChainedLink G L)
    (F : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (hF : F.toLink.toSphere.IsotopicB L)
    (hF0 : HasSelfLinking F 0) {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily (𝓡 3) (F.bandOfWidth w)) (c : Fin n → ℕ) :
    SkeinModule.bracket A₀ (threadFamily (Manifold.Orientation.euclidean 3) A₀
        (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i)) (F.bandOfWidth w)) *
        ∏ v, unknotValue A₀ (c v) ^ (G.neighborSet v).ncard =
      (∏ v, unknotValue A₀ (c v)) *
        ∏ u, ∏ v, if u < v ∧ G.Adj u v then unknotValue A₀ (c u) * ringValue A₀ (c u) (c v)
          else 1 := by
  obtain ⟨hG, L', σ, hiso, hstep⟩ := hL
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    have := hG.connected.nonempty
    exact Nat.exists_eq_succ_of_ne_zero (Fin.pos (Classical.arbitrary (Fin n))).ne'
  choose T p hadj hT using fun b : Fin m => (hstep b.succ).2 (Nat.succ_ne_zero _)
  have hbσ : IsBandFamily (𝓡 3) ((framedSublink F σ.toEmbedding).bandOfWidth w) :=
    ⟨fun i => hb.1 (σ i), fun i => hb.2.1 (σ i), fun i => hb.2.2.1 (σ i),
      fun i j s t s' t' ht ht' e =>
        ⟨σ.injective (hb.2.2.2.1 (σ i) (σ j) s t s' t' ht ht' e).1,
          (hb.2.2.2.1 (σ i) (σ j) s t s' t' ht ht' e).2⟩, fun i => hb.2.2.2.2 (σ i)⟩
  have h1 := bracket_thread_eq_prod_ringValue hA₀ (L := L'.reindex σ) ((hstep 0).1 rfl) p
    (fun b => (T b).copy _ fun _ _ => rfl) hT (framedSublink F σ.toEmbedding)
    ((hF.trans hiso).sublink σ.toEmbedding)
    (hF0.imp fun _ h => ⟨h.1, fun ε hε hle i => h.2 ε hε hle _⟩) hw hbσ fun i => c (σ i)
  have h2 := KCF.thread_comp_equiv (o := Manifold.Orientation.euclidean 3) (A := A₀) σ
    (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i)) (F.bandOfWidth w)
  rw [← h2]
  refine (congrArg (· * _) h1).trans ?_
  have hp : ∀ b, ((p b).castLE (Nat.succ_le_succ b.isLt.le)).val ≤ b.val := fun b =>
    Nat.lt_succ_iff.1 (p b).isLt
  rw [prod_pow_ncard_neighborSet, prod_edges_eq_prod_parents hG σ _ hp hadj
      (fun u v => unknotValue A₀ (c u) * unknotValue A₀ (c v)) fun u v => mul_comm _ _,
    prod_edges_eq_prod_parents hG σ _ hp hadj
      (fun u v => unknotValue A₀ (c u) * ringValue A₀ (c u) (c v)) fun u v =>
        unknotValue_mul_ringValue_comm A₀ _ _,
    ← Equiv.prod_comp σ fun v => unknotValue A₀ (c v), Fin.prod_univ_succ]
  simp only [Finset.prod_mul_distrib]
  ring

end FurtherNotions.PlumbingWRT
