import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscResolution
import Canon.Topology.Knot.Khovanov.CrossinglessMatching

/-!
# Pairings of the rim of a disc and crossingless matchings

A framed link in an interval bundle over a surface, whose part over a disc has no crossings and no
circles, joins the points over the boundary circle of the disc in pairs.  The proof of the basis
theorem for skein modules uses these pairings.  They are the crossingless matchings of the points of
the boundary circle which are realised by such links.

## Main results

* `Published2.Links.DiscPairing.exists_crossinglessMatching`: a link without crossings over the disc
  joins the points of the rim by a crossingless matching.
* `Published2.Links.DiscPairing.equiv`: the pairings of the proof correspond to the crossingless
  matchings realised by links without crossings and without circles over the disc.
-/

noncomputable section

open Set Function Canon Canon.FibreWindow
open scoped Manifold ContDiff

namespace Published2.Links.DiscPairing

/-- A fixed-point free involution of points of the circle is a crossingless matching as soon as the
pairs are the ends of injective paths in the disc with disjoint images: the paths can be chosen such
that the path of the partner is the same path run backwards. -/
theorem exists_symmetric_arcs {n : ℕ} {q : Fin (2 * n) ↪ Circle} {a : Fin (2 * n) → Fin (2 * n)}
    (ha : ∀ i, a (a i) = i) (hne : ∀ i, a i ≠ i) (K : Fin (2 * n) → Set ℂ)
    (hK : ∀ i, ∃ γ : Path (q i : ℂ) (q (a i)), Injective γ ∧ range γ = K i)
    (hsymm : ∀ i, K (a i) = K i) :
    ∃ γ : ∀ i, Path (q i : ℂ) (q (a i)), ∀ i, Injective (γ i) ∧ range (γ i) = K i ∧
      ∀ t, γ (a i) t = γ i (unitInterval.symm t) := by
  choose δ hδ hδK using hK
  have hcongr : ∀ {j k : Fin (2 * n)} (_ : j = k) (t : unitInterval), δ j t = δ k t := by
    rintro j _ rfl t
    rfl
  refine ⟨fun i => if i < a i then δ i else (δ (a i)).symm.cast (by rw [ha]) rfl, fun i => ?_⟩
  by_cases h : i < a i
  · have h' : ¬ a i < a (a i) := by rw [ha]; exact h.not_gt
    simp only [if_pos h, if_neg h']
    exact ⟨hδ i, hδK i, fun t => hcongr (ha i) _⟩
  · have h' : a i < a (a i) := by rw [ha]; exact lt_of_le_of_ne (not_lt.1 h) (hne i)
    simp only [if_neg h, if_pos h']
    refine ⟨?_, ?_, fun t => ?_⟩
    · exact (hδ (a i)).comp unitInterval.symm_bijective.injective
    · rw [Path.cast_coe, Path.symm_range, hδK, hsymm]
    · exact congrArg (δ (a i)) (unitInterval.symm_symm t).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W : FibreWindow I o p} {r : ℝ} {L₀ L : FramedLink J M}

/-- The point of the complex plane under a point of space. -/
def planePoint (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 0, x 1⟩

/-- The point of the plane under a point of space depends continuously on it. -/
lemma continuous_planePoint : Continuous planePoint := by
  have h : planePoint = fun x => Complex.equivRealProdCLM.symm (x 0, x 1) := rfl
  rw [h]
  fun_prop

variable [T2Space F] [T2Space M]

/-- From a point of the rim a link without crossings over the disc runs to the partner of the point,
and different points of this strand lie over different points of the disc. -/
theorem exists_strand (hp : Continuous p) (hL : W.IsTransverseToRim L)
    (hs : W.IsSimpleOverDisc L) {y : M} (hy : y ∈ W.rim L) :
    ∃ (i : Fin L.numComponents) (t₀ d : ℝ), d ≠ 0 ∧ L.curve i t₀ = y ∧
      L.curve i (t₀ + d) = W.rimPartner L y ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, L.curve i (t₀ + d * t) ∈ W.openTube 1) ∧
      InjOn (fun t => p (L.curve i (t₀ + d * t))) (Icc 0 1) ∧
      connectedComponentIn (L.image ∩ W.tube 1) y =
        (fun t => L.curve i (t₀ + d * t)) '' Icc 0 1 := by
  obtain ⟨i, t₀, σ, u₁, hσ, hu₁, hu₁lt, hy0, hu₁rim, hin, hcomp⟩ := W.exists_rimArc hp hL hy
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hd : σ * u₁ ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> simp) hu₁.ne'
  have hset : Icc 0 u₁ = (u₁ * ·) '' Icc 0 1 := by
    rw [image_mul_left_Icc' hu₁, mul_zero, mul_one]
  rw [hset, image_image] at hcomp
  simp only [← mul_assoc] at hcomp
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      L.curve i (t₀ + σ * u₁ * s) = L.curve i (t₀ + σ * u₁ * t) → s = t := by
    intro s hs t ht e
    obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i _ _ e
    have hk' : σ * u₁ * (s - t) = -k := by linarith
    have h2 : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    obtain rfl : k = 0 := by
      refine Int.abs_lt_one_iff.1 ?_
      have h1 : |(k : ℝ)| = u₁ * |s - t| := by
        rw [← abs_neg, ← hk', abs_mul, abs_mul, hσ', abs_of_pos hu₁, one_mul]
      exact_mod_cast (h1.trans_lt (by nlinarith) : |(k : ℝ)| < 1)
    have h0 : σ * u₁ * (s - t) = 0 := by simpa using hk'
    linarith [(mul_eq_zero.1 h0).resolve_left hd]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨i, t₀, σ * u₁, hd, hy0, ?_, fun t ht => ?_, fun s hs' t ht e => hinj s hs' t ht ?_, hcomp⟩
  · refine (((W.rimPartner_spec hp hL hy).2.2 _ hu₁rim).1 ?_).resolve_left fun e => ?_
    · rw [IsJoined, hcomp]
      exact ⟨1, h1, by simp⟩
    · exact zero_ne_one (hinj 0 (left_mem_Icc.2 zero_le_one) 1 h1 (by simp [hy0, e]))
  · rw [mul_assoc]
    exact hin _ ⟨mul_pos hu₁ ht.1, mul_lt_of_lt_one_right hu₁ ht.2⟩
  · have hmem : ∀ t ∈ Icc (0 : ℝ) 1, L.curve i (t₀ + σ * u₁ * t) ∈ L.image ∩ W.tube 1 := fun t ht =>
      connectedComponentIn_subset _ y (hcomp ▸ ⟨t, ht, rfl⟩)
    exact hs (hmem s hs') (hmem t ht) e

/-- From a point of the rim a link without crossings over the disc runs to the partner of the point,
and the plane image of the way is a simple arc in the disc. -/
theorem exists_arc (hp : Continuous p) (hL : W.IsTransverseToRim L)
    (hs : W.IsSimpleOverDisc L) {y : M} (hy : y ∈ W.rim L) {u v : ℂ}
    (hu : p y = W.base (u.re, u.im)) (hv : p (W.rimPartner L y) = W.base (v.re, v.im)) :
    ∃ γ : Path u v, Injective γ ∧
      range γ = {z | W.base (z.re, z.im) ∈ p '' connectedComponentIn (L.image ∩ W.tube 1) y} := by
  obtain ⟨i, t₀, d, -, h0, h1, -, hinj, hcomp⟩ := exists_strand hp hL hs hy
  have hbase : ∀ t ∈ Icc (0 : ℝ) 1, p (L.curve i (t₀ + d * t)) ∈ range W.base := fun t ht =>
    W.proj_mem_range_of_mem_tube
      (connectedComponentIn_subset _ y (hcomp ▸ ⟨t, ht, rfl⟩) : _ ∈ L.image ∩ W.tube 1).2
  -- the plane point under the curve
  have hplane : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, p (L.curve i (t₀ + d * t)) = W.base (z.re, z.im) ↔
      planePoint (W.coord L i (t₀ + d * t)) = z := fun t ht z => by
    rw [← W.space_coord L (hbase t ht), W.proj_space, W.isSurfaceWindow.2.1.eq_iff, Complex.ext_iff,
      Prod.ext_iff]
    rfl
  refine ⟨⟨⟨fun t => planePoint (W.coord L i (t₀ + d * t)), ?_⟩, ?_, ?_⟩, fun s t e => ?_, ?_⟩
  · refine continuous_planePoint.comp (continuous_iff_continuousAt.2 fun t => ?_)
    exact (W.contDiffAt_coord L (hbase _ t.2)).continuousAt.comp
      (f := fun t : unitInterval => t₀ + d * t) (by fun_prop)
  · exact (hplane 0 (left_mem_Icc.2 zero_le_one) u).1 (by simpa [h0] using hu)
  · exact (hplane 1 (right_mem_Icc.2 zero_le_one) v).1 (by simpa [h1] using hv)
  · exact Subtype.ext (hinj s.2 t.2 (((hplane _ s.2 _).2 e).trans ((hplane _ t.2 _).2 rfl).symm))
  · rw [hcomp]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, t.2, rfl⟩, (hplane _ t.2 _).2 rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hz⟩
      exact ⟨⟨t, ht⟩, (hplane _ ht z).1 hz⟩

/-- **The rim is joined without crossings.**  Let a link cross the cylinder over the unit circle of
a window transversally and have no crossing over the disc.  Then it joins the points of the rim by a
crossingless matching of the points of the circle under them. -/
theorem exists_crossinglessMatching (hp : Continuous p) (hL : W.IsTransverseToRim L)
    (hs : W.IsSimpleOverDisc L) (hrim : W.rim L₀ = W.rim L) {n : ℕ} (e : Fin (2 * n) ≃ W.rim L₀)
    (q : Fin (2 * n) ↪ Circle) (hq : ∀ i, p (e i) = W.base ((q i : ℂ).re, (q i : ℂ).im)) :
    ∃ m : Circle.CrossinglessMatching q, ∀ i, (e (m.partner i) : M) = W.rimPartner L (e i) := by
  have he : ∀ i, (e i : M) ∈ W.rim L := fun i => hrim.subset (e i).2
  have hspec := fun i => W.rimPartner_spec hp hL (he i)
  let a : Fin (2 * n) → Fin (2 * n) := fun i =>
    e.symm ⟨W.rimPartner L (e i), hrim.symm.subset (hspec i).1⟩
  have ha : ∀ i, (e (a i) : M) = W.rimPartner L (e i) := fun i => by
    simp [a]
  have hinj : ∀ {i j}, (e i : M) = e j → i = j := fun {i j} h => e.injective (Subtype.ext h)
  have haa : ∀ i, a (a i) = i := fun i => hinj (by
    rw [ha, ha, W.rimPartner_rimPartner hp hL (he i)])
  have hne : ∀ i, a i ≠ i := fun i h => (hspec i).2.1 (by rw [← ha, h])
  set C : Fin (2 * n) → Set M := fun i => connectedComponentIn (L.image ∩ W.tube 1) (e i) with hC
  have hsub : ∀ i, C i ⊆ L.image ∩ W.tube 1 := fun i => connectedComponentIn_subset _ _
  have hsymm : ∀ i, C (a i) = C i := fun i => by
    have h1 : (e (a i) : M) ∈ C i := ((hspec i).2.2 _ (he (a i))).2 (Or.inr (ha i))
    exact (connectedComponentIn_eq h1).symm
  obtain ⟨γ, hγ⟩ := exists_symmetric_arcs (q := q) haa hne
    (fun i => {z | W.base (z.re, z.im) ∈ p '' C i})
    (fun i => exists_arc hp hL hs (he i) (hq i) (by rw [← ha i, hq (a i)]))
    fun i => by simp only [hsymm i]
  refine ⟨⟨a, haa, hne, γ, fun i => ⟨(hγ i).1, ?_, (hγ i).2.2⟩, fun i j hji hja => ?_⟩, ha⟩
  · rw [(hγ i).2.1]
    rintro z ⟨x, hx, hxz⟩
    obtain ⟨w, hw, rfl⟩ := (hsub i hx).2
    have h1 := W.planeProj_eq hxz
    have h0 : w 0 = z.re := congrArg Prod.fst h1
    have h1 : w 1 = z.im := congrArg Prod.snd h1
    have h2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      rw [← h0, ← h1]
      exact le_of_le_of_eq (show w 0 ^ 2 + w 1 ^ 2 ≤ 1 ^ 2 from hw) (one_pow 2)
    rw [mem_closedBall_zero_iff]
    refine (sq_le_one_iff₀ (norm_nonneg z)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  · rw [(hγ i).2.1, (hγ j).2.1, Set.disjoint_left]
    rintro z ⟨x, hx, hxz⟩ ⟨x', hx', hxz'⟩
    obtain rfl := hs (hsub i hx) (hsub j hx') (hxz.trans hxz'.symm)
    have h1 : C i = C j := (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
    have h2 : W.IsJoined L (e i) (e j) := by
      rw [IsJoined]
      change (e j : M) ∈ C i
      rw [h1]
      exact mem_connectedComponentIn ⟨(he j).1, ((W.rim_eq L).subset (he j)).1.2⟩
    rcases ((hspec i).2.2 _ (he j)).1 h2 with h | h
    · exact hji (hinj h)
    · exact hja (hinj (h.trans (ha i).symm))

section Equiv

variable (hp : Continuous p) (hr : r ^ 2 < 1) (hc : W.IsCollared r L₀) {n : ℕ}
  (e : Fin (2 * n) ≃ W.rim L₀) (q : Fin (2 * n) ↪ Circle)
  (hq : ∀ i, p (e i) = W.base ((q i : ℂ).re, (q i : ℂ).im))
include hp hr hc hq

/-- A pairing of the rim is a crossingless matching of the points under it. -/
theorem exists_matching_eq (pr : W.DiscPairing r L₀) :
    ∃ m : Circle.CrossinglessMatching q, ∀ i, (e (m.partner i) : M) = pr.1 (e i) := by
  obtain ⟨pr, S, hS, hSs, -, hpr⟩ := pr
  obtain ⟨m, hm⟩ := exists_crossinglessMatching hp ((hS.isCollared hp hc).isTransverseToRim hr) hSs
    (AgreesOutside.rim_eq W hr hS.agreesOutside) e q hq
  exact ⟨m, fun i => (hm i).trans (hpr (e i)).symm⟩

/-- **Pairings of the rim and crossingless matchings.**  Let the points of the rim be enumerated,
and let them lie over different points of the boundary circle of the disc.  The pairings of the
proof correspond to the crossingless matchings of these points of the circle that are realised by a
state: a link that agrees with the reference link outside a smaller disc, and has no crossing and no
circle over the disc. -/
def equiv : W.DiscPairing r L₀ ≃ {m : Circle.CrossinglessMatching q //
    ∃ S, W.IsState r L₀ S ∧ W.IsSimpleOverDisc S ∧ W.discCircles S = 0 ∧
      ∀ i, (e (m.partner i) : M) = W.rimPartner S (e i)} where
  toFun pr := ⟨(exists_matching_eq hp hr hc e q hq pr).choose, by
    obtain ⟨S, hS, hSs, hS0, hpr⟩ := pr.2
    exact ⟨S, hS, hSs, hS0, fun i =>
      ((exists_matching_eq hp hr hc e q hq pr).choose_spec i).trans (hpr (e i))⟩⟩
  invFun m := ⟨fun y => e (m.1.partner (e.symm y)), by
    obtain ⟨S, hS, hSs, hS0, hm⟩ := m.2
    exact ⟨S, hS, hSs, hS0, fun y => (hm (e.symm y)).trans (by rw [e.apply_symm_apply])⟩⟩
  left_inv pr := Subtype.ext <| funext fun y => by
    simpa using (exists_matching_eq hp hr hc e q hq pr).choose_spec (e.symm y)
  right_inv m := Subtype.ext <| Circle.CrossinglessMatching.ext <| funext fun i => by
    refine e.injective (Subtype.ext ?_)
    refine ((exists_matching_eq hp hr hc e q hq _).choose_spec i).trans ?_
    simp

/-- The partner of a point in the crossingless matching is its partner in the pairing. -/
theorem equiv_partner (pr : W.DiscPairing r L₀) (i : Fin (2 * n)) :
    (e ((equiv hp hr hc e q hq pr).1.partner i) : M) = pr.1 (e i) :=
  (exists_matching_eq hp hr hc e q hq pr).choose_spec i

end Equiv

end Published2.Links.DiscPairing
