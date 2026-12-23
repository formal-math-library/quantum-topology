/-
Lemmas only: the small triangles are units in multiplicity zero.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.RegionTriangle
import Canon.Lemmas.FloerTheory.TriangleLevels.DomainsInRegions
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies

/-!
# Small triangles at multiplicity zero

In a triple let the corners be the vertices of disjoint small regions off the basepoints, and let
a class that is nowhere below the product of the regions outside them, of its index and
multiplicities, have its domain.  A domain that is zero outside the regions is zero, so energy is
bounded, and near the complex structure one rigid triangle of multiplicity zero is left, whatever
the admissibility of the triple.  Its sign is a unit (Ozsváth and Szabó, the proof of
Theorem 7.3).

## Main definitions

* `FloerTheory.TriangleLevels.HasSmallTriangles`: the regions and the antichain outside them.

## Main results

* `FloerTheory.TriangleLevels.exists_nhds_forall_card_levelTriangle_zero`: one triangle.
* `FloerTheory.TriangleLevels.isUnit_signedTriangles_zero`: its count is a unit.
-/

open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Degeneration
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.TriangleLevels

/-- A circle has no continuous injection into the real line. -/
private theorem exists_ne_eq_of_circle {f : Circle → ℝ} (hf : Continuous f) :
    ∃ s t, s ≠ t ∧ f s = f t := by
  set g : ℝ → ℝ := fun u => f (Circle.exp u) - f (Circle.exp (u + π))
  have hg : Continuous g := by fun_prop
  have hπ : g π = -g 0 := by
    simp only [g, zero_add, show π + π = 2 * π by ring, Circle.exp_two_pi, Circle.exp_zero]
    ring
  obtain ⟨u, hu⟩ : ∃ u, g u = 0 := by
    have h := intermediate_value_univ 0 π hg
    have h' := intermediate_value_univ π 0 hg
    rcases le_total (g 0) 0 with h0 | h0
    · exact h ⟨h0, by rw [hπ]; linarith⟩
    · exact h' ⟨by rw [hπ]; linarith, h0⟩
  refine ⟨_, _, fun h => ?_, sub_eq_zero.1 hu⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h2 : (m : ℝ) * 2 = -1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have : (m * 2 : ℤ) = -1 := by exact_mod_cast h2
  omega

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The regions of small translates at the corners, off the basepoints, with an antichain of
triangle domains read outside them. -/
def HasSmallTriangles (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) : Prop :=
  ∃ (τ : Equiv.Perm (Fin D.d)) (K E : Fin D.d → Set D.Surface) (Φ : Fin D.d → D.Surface → ℂ)
    (Ψ : Fin D.d → ℂ → D.Surface) (χ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ),
    (∀ k, HS.IsTranslateRegion (circleSet (D.curve i)) (D.curve i k) (D.curve j (τ k))
      (D.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k)) ∧
    Pairwise (onFun Disjoint K) ∧
    (∀ k, circleSet (D.curve j) ∩ K k ⊆ range (D.curve j (τ k))) ∧
    (∀ k, circleSet (D.curve l) ∩ K k ⊆ range (D.curve l (τ k))) ∧
    x.1 = SymmetricProductSpace.mk (fun k => Ψ k (-Complex.I)) ∧
    y.1 = SymmetricProductSpace.mk (fun k => Ψ k (-1)) ∧
    v.1 = SymmetricProductSpace.mk (fun k => Ψ k Complex.I) ∧
    (∀ m k, D.w m ∉ K k) ∧ HasTriangleAntichain (⋃ k, K k) x y v

/-- A circle on the left sides of disjoint regions does not lie in them. -/
private theorem not_range_subset {K : Fin D.d → Set D.Surface} {A : Fin D.d → Set D.Surface}
    {B : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ} {Ψ : Fin D.d → ℂ → D.Surface}
    (hR : ∀ k, IsTriangleRegion (K k) (A k) (B k) (Φ k) (Ψ k))
    (hdisj : Pairwise (onFun Disjoint K)) {a : Fin N}
    (hB : ∀ k, circleSet (D.curve a) ∩ K k ⊆ B k) (c : Fin D.d) :
    ¬ range (D.curve a c) ⊆ ⋃ k, K k := by
  intro hsub
  have hb := (D.isCurveFamily_curve a).continuous c
  have hKc : ∀ k, IsClosed (K k) := fun k => ((hR k).image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).inv_continuousOn :
      IsCompact (K k)).isClosed
  obtain ⟨k, hk⟩ : ∃ k, range (D.curve a c) ⊆ K k := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub (mem_range_self (1 : Circle)))
    refine ⟨k, ?_⟩
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have h := isPreconnected_closed_iff.1 (isPreconnected_range hb) (K k)
      (⋃ k' ∈ {k' | k' ≠ k}, K k') (hKc k)
      ((Set.toFinite _).isClosed_biUnion fun k' _ => hKc k')
    intro z hz
    by_contra hzk
    obtain ⟨k', hk'⟩ := mem_iUnion.1 (hsub hz)
    have hne : k' ≠ k := fun e => hzk (e ▸ hk')
    obtain ⟨q, -, hq, hq'⟩ := h (fun z hz => by
      obtain ⟨k'', hk''⟩ := mem_iUnion.1 (hsub hz)
      rcases eq_or_ne k'' k with rfl | h'
      · exact Or.inl hk''
      · exact Or.inr (mem_iUnion₂.2 ⟨k'', h', hk''⟩))
      ⟨_, mem_range_self _, hk⟩ ⟨z, hz, mem_iUnion₂.2 ⟨k', hne, hk'⟩⟩
    obtain ⟨k'', h'', hq''⟩ := mem_iUnion₂.1 hq'
    exact disjoint_left.1 (hdisj (Ne.symm h'')) hq hq''
  have hside : ∀ t, ‖Φ k (D.curve a c t)‖ = 1 ∧ (Φ k (D.curve a c t)).re ≤ 0 := fun t =>
    (hR k).side_left _ (hk (mem_range_self t))
      (hB k ⟨mem_iUnion.2 ⟨c, mem_range_self t⟩, hk (mem_range_self t)⟩)
  obtain ⟨s, t, hst, he⟩ := exists_ne_eq_of_circle (f := fun t => (Φ k (D.curve a c t)).im)
    (Complex.continuous_im.comp ((hR k).continuousOn.comp_continuous hb fun t =>
      hk (mem_range_self t)))
  have hsq : ∀ t, (Φ k (D.curve a c t)).re ^ 2 + (Φ k (D.curve a c t)).im ^ 2 = 1 := fun t => by
    have := Complex.sq_norm (Φ k (D.curve a c t))
    rw [(hside t).1, Complex.normSq_apply] at this
    linarith [sq (Φ k (D.curve a c t)).re, sq (Φ k (D.curve a c t)).im]
  have hre : (Φ k (D.curve a c s)).re = (Φ k (D.curve a c t)).re := by
    have := hsq s
    have := hsq t
    have := (hside s).2
    have := (hside t).2
    rw [he] at *
    nlinarith
  exact hst ((D.isCurveFamily_curve a).injective c (((hR k).left_inv _ (hk (mem_range_self s))).symm
    |>.trans ((congrArg (Ψ k) (Complex.ext hre he)).trans
      ((hR k).left_inv _ (hk (mem_range_self t))))))

variable (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hall : ∀ a, a = i ∨ a = j ∨ a = l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (m₀ : Fin D.k) (hk : D.k = 1)

include hij hjl hil hall hp hp' hk in
/-- **One triangle of multiplicity zero** eventually along families that tend to the complex
structure. -/
theorem eventually_card_levelTriangle_zero {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (h : HasSmallTriangles x y v)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    {L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hL : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))) :
    ∀ᶠ n in atTop, Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l)
      (D.w m₀) (L n) x y v 0) = 1 := by
  classical
  obtain ⟨τ, K, E, Φ, Ψ, χ, hR, hdisj, hsecond, hthird, hx, hy, hv, hwK, hanti⟩ := h
  have hmem : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ K k := fun k z hz =>
    (hR k).region.inv_mapsTo hz
  have hKc : ∀ k, IsCompact (K k) := fun k => (hR k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).region.inv_continuousOn
  have hKcl : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k => (hKc k).isClosed
  -- the test points
  set P : Set D.Surface := (⋃ a, familySet D.curve a)ᶜ \ ⋃ k, K k with hP
  have hPw : range D.w ⊆ P := by
    rintro _ ⟨m, rfl⟩
    exact ⟨D.w_notMem_familySet m, fun h => (mem_iUnion.1 h).elim fun k hk' => hwK m k hk'⟩
  have hPdense : (⋃ k, K k)ᶜ ⊆ closure P := by
    rw [hP, sdiff_eq, inter_comm]
    exact D.dense_compl_curves.open_subset_closure_inter hKcl.isOpen_compl
  have hPK : ∀ q ∈ P, ∀ k, q ∉ K k := fun q hq k hk' => hq.2 (mem_iUnion.2 ⟨k, hk'⟩)
  have hPoff : ∀ q ∈ P, ∀ a, q ∉ circleSet (D.curve a) := fun q hq a hm =>
    hq.1 (mem_iUnion.2 ⟨a, hm⟩)
  have hPoff₃ : ∀ q ∈ P,
      q ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) ∪ circleSet (D.curve l) :=
    fun q hq h => by rcases h with (h | h) | h <;> exact hPoff q hq _ h
  have hother : ∀ k, ∀ q ∈ K k, q ∈ circleSet (D.curve j) ∪ circleSet (D.curve l) →
      q ∈ range (D.curve j (τ k)) ∪ range (D.curve l (τ k)) := fun k q hq h =>
    h.imp (fun h => hsecond k ⟨h, hq⟩) fun h => hthird k ⟨h, hq⟩
  obtain ⟨u, hu₀, hu, hindex, hzero, huniq⟩ := HS.exists_translateTriangle
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) τ hR hdisj
    hother hx hy hv hPdense hPoff₃ hPK
  set ψ₀ : D.TriClass x y v := Quot.mk _ ⟨u, hu₀⟩
  -- the non-negative classes that vanish at the test points are bounded at the marked points
  have hbd : ∃ M : ℕ, ∀ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) →
      (∀ z ∈ Δ.marked, ∀ r, IsTriangleMultiplicity z c r → 0 ≤ r) →
      ∀ z ∈ Δ.marked, ∀ r, IsTriangleMultiplicity z c r → r ≤ (M : ℤ) := by
    obtain ⟨f₀, hf₀c, halt₀, hf₀⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ₀
    have hoff := Δ.marked_finite_and_off
    refine ⟨∑ z ∈ hoff.1.toFinset, (f₀ z).toNat, fun c hc _ z hz r hr => ?_⟩
    obtain ⟨f, hfc, halt, hf⟩ := D.exists_triangleDomain_of_class hij hjl hil c
    have hφw : ∀ m, (f - f₀) (D.w m) = 0 := fun m => by
      have hm := D.w_notMem_familySet m
      simp [← (hf _ hm 0).1 (hc _ (hPw ⟨m, rfl⟩)), ← (hf₀ _ hm 0).1 (hzero _ (hPw ⟨m, rfl⟩))]
    have hφ : D.IsMultiPeriodicDomain (f - f₀) :=
      D.isMultiPeriodicDomain_of_alternating (hfc.sub hf₀c) hφw fun a b q κ δ Ψ' hab hd => by
        have e := mul_left_cancel₀ two_ne_zero ((halt a b q κ δ Ψ' hab hd).trans
          (halt₀ a b q κ δ Ψ' hab hd).symm)
        simp only [Pi.sub_apply]
        linarith
    have := eq_zero_of_eqOn_zero_off hφ hKcl i (fun a ha c' => by
        rcases hall a with rfl | rfl | rfl
        · exact absurd rfl ha
        · exact not_range_subset (fun k => (hR k).region) hdisj
            (fun k => (hsecond k).trans (subset_union_left (t := range (D.curve l (τ k))))) c'
        · exact not_range_subset (fun k => (hR k).region) hdisj
            (fun k => (hthird k).trans (subset_union_right (s := range (D.curve j (τ k))))) c')
      (fun q hq hqK => by
        simp [← (hf q hq 0).1 (hc q ⟨hq, hqK⟩), ← (hf₀ q hq 0).1 (hzero q ⟨hq, hqK⟩)])
      (hoff.2 z hz)
    rw [(hf z (hoff.2 z hz) r).1 hr, sub_eq_zero.1 this]
    exact (Int.self_le_toNat _).trans (Int.ofNat_le.2 (Finset.single_le_sum
      (f := fun z => (f₀ z).toNat) (fun _ _ => Nat.zero_le _) (hoff.1.mem_toFinset.2 hz)))
  -- one triangle in the classes that vanish at the test points
  obtain ⟨hfred, hindexF⟩ :=
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1
  have hno := fun k => (hR k).hasNoDisc (B := circleSet (D.curve j))
    (C₀ := circleSet (D.curve l)) (subset_iUnion (fun c => range (D.curve i c)) k) (hsecond k)
    (hthird k) ((D.finite_inter hjl).subset (inter_subset_inter
      (subset_iUnion (fun c => range (D.curve j c)) _)
      (subset_iUnion (fun c => range (D.curve l c)) _)))
  have hseen : ∀ {a b : Fin N} {g : D.Generator a b} {e : Fin D.d → D.Surface}
      (_ : ∀ k, e k ∈ K k) (_ : g.1 = SymmetricProductSpace.mk e)
      (_ : ∀ k, HasNoDisc (circleSet (D.curve a)) (circleSet (D.curve b)) (K k)
        (e k)), D.HasPositiveDiscsAt P g := fun he hg h =>
    FarFloer.Signs.hasPositiveDiscsAt_of_noDisc hKc hdisj hPdense
      (fun q hq hm => hm.elim (hPoff q hq _) (hPoff q hq _)) he hg h
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => (hR k).directions
  have hsrc : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ (χ k).source := fun k z hz =>
    (hR k).subset_source (hmem k z hz)
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, (χ k).symm (χ k (Ψ k z)) = Ψ k z :=
    fun k z hz => (χ k).left_inv (hsrc k z hz)
  have hex : ∀ k (t : ℝ), Ψ k (Complex.exp (t * Complex.I)) =
      (χ k).symm (χ k (Ψ k (Complex.exp (t * Complex.I)))) := fun k t =>
    (hback k _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le)).symm
  have himg : ∀ k, ((χ k).symm ∘ fun z => χ k (Ψ k z)) '' closedBall 0 1 ⊆ K k := fun k => by
    rintro _ ⟨z, hz, rfl⟩
    show (χ k).symm (χ k (Ψ k z)) ∈ K k
    rw [hback k z hz]
    exact hmem k z hz
  have hone := FarFloer.Signs.eventually_ncard_immersedTriangle Δ hij hjl hil hp hp' hfred hindexF
    hu₀ hPw
    (fun q hq c => ⟨fun hm => hPoff q hq i (mem_iUnion.2 ⟨c, hm⟩),
      fun hm => hPoff q hq j (mem_iUnion.2 ⟨c, hm⟩),
      fun hm => hPoff q hq l (mem_iUnion.2 ⟨c, hm⟩)⟩)
    huniq hJ hlim hL hLlim (w := fun k z => χ k (Ψ k z))
    (fun k => isImmersedChart_of_mem_maximalAtlas (hR k).mem_maximalAtlas)
    (fun k => (χ k).continuousOn.comp (hR k).region.inv_continuousOn (hsrc k))
    (fun k z hz => (χ k).map_source (hsrc k z hz))
    (fun k k' hkk => (hdisj hkk).mono (himg k) (himg k'))
    (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm)))
    (hseen (fun k => hmem k _ (by simp)) hx fun k => (hno k).1)
    (hseen (fun k => hmem k _ (by simp)) hy fun k => (hno k).2.1)
    (hseen (fun k => hmem k _ (by simp)) hv fun k => (hno k).2.2) hbd 1 τ τ
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => (e1 k t ht).trans (hex k t)) (fun t ht k => (e2 k t ht).trans (hex k t))
    (fun t ht k => (e3 k t ht).trans (hex k t)) e4 e5 e6
    (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
    (mx := fun _ => 1) (my := fun _ => 0) (mv := fun _ => 1)
    (fun k => by simpa using e10 k) (fun k => by simpa using e11 k) (fun k => by simpa using e12 k)
    fun _ => rfl
  filter_upwards [hone] with n hn
  -- those of multiplicity zero at the basepoint are these
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hclass : ∀ t : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m₀)
      (L n) x y v 0, ∀ q ∈ P, IsTriangleMultiplicity q t.1.1.1 0 := by
    intro t q hq
    refine hanti ψ₀ t.1.1.1 0 hindex t.1.1.2 (fun m r hr => ?_) (fun q' hq' hqK r r' hr hr' => ?_)
      q hq.1 0 (hzero q hq)
    · obtain rfl := Subsingleton.elim m m₀
      rw [(existsUnique_isTriangleMultiplicity (D.w_notMem_circle' _ i) (D.w_notMem_circle' _ j)
        (D.w_notMem_circle' _ l) ψ₀).unique hr (hzero _ (hPw ⟨m, rfl⟩))]
      exact t.2
    · have hoff' : ∀ a c, q' ∉ range (D.curve a c) := fun a c hm =>
        hq' (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨c, hm⟩⟩)
      rw [(existsUnique_isTriangleMultiplicity (hoff' i) (hoff' j) (hoff' l) ψ₀).unique hr
        (hzero q' ⟨hq', hqK⟩)]
      exact (Δ.multiplicity_nonneg_of_triangle (hL n) t.1.2.2 hq' hr').1
  rw [← hn, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun t => ⟨t.1.2.1, t.1.1.1, hclass t, fun μ =>
    ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) t.1.1.1).unique hμ t.1.1.2,
      fun e => e ▸ t.1.1.2⟩, t.1.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨⟨ψ, hψ⟩, w, hw⟩, hm⟩ ⟨⟨⟨ψ', hψ'⟩, w', hw'⟩, hm'⟩ e
    obtain rfl : w = w' := congrArg Subtype.val e
    obtain rfl : ψ = ψ' := hw.choose_spec.1.symm.trans hw'.choose_spec.1
    rfl
  · rintro ⟨w, ψ, hzero', hμ, hw⟩
    exact ⟨⟨⟨⟨ψ, (hμ 0).2 rfl⟩, w, hw⟩, hzero' _ (hPw ⟨m₀, rfl⟩)⟩, rfl⟩

include hij hjl hil hall hp hp' hk in
/-- **One triangle near the complex structure** at each of several triples of corners with small
regions: some family of every generic set has it. -/
theorem exists_nhds_forall_card_levelTriangle_zero {y : D.Generator j l}
    {R : D.Generator i j → D.Generator i l → Prop}
    (hR : ∀ x v, R x v → HasSmallTriangles x y v) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData i j hij).IsPath J₁ →
        (Δ.pairData j l hjl).IsPath J₂ → (Δ.pairData i l hil).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
            (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ x v, R x v → Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
            (D.curve l) (D.w m₀) K x y v 0) = 1 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine FloerAnalysis.exists_nhds_forall_generic (hJ₀ i j).1 (hJ₀ j l).1
    fun J hJ hlim L hL hLlim =>
    eventually_all.2 fun x => eventually_all.2 fun v => ?_
  by_cases hxv : R x v
  · filter_upwards [eventually_card_levelTriangle_zero Δ hij hjl hil hall hp hp' m₀ hk (hR x v hxv)
      hJ hlim hL hLlim] with n hn
    exact fun _ => hn
  · exact Eventually.of_forall fun _ h => absurd h hxv

variable {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
  {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)

include hij hjl hil hp hp' hJij hJjl hJil hK hK𝒦 in
/-- **One triangle counts a unit.** -/
theorem isUnit_signedTriangles_zero {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (h : Nat.card (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
      (D.curve l) (D.w m₀) K x y v 0) = 1) :
    IsUnit (signedTriangles o K (D.w m₀) x y v 0) := by
  obtain ⟨hs, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  have : Unique (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m₀) K x y v
    0) := uniqueOfSubsingleton t
  show IsUnit (∑ᶠ t : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m₀) K x y
    v 0, o.triangleSign (x := x) (y := y) (v := v) K t.1.1.1 t.1.2.1)
  rw [finsum_unique]
  exact Int.isUnit_iff.2 (FarFloer.Signs.triangleSign_eq_one_or o
    (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp' hJij hJjl hJil
      hK o hK𝒦 (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m₀)
        K x y v 0).1.1.2 (default : MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l)
        (D.w m₀) K x y v 0).1.2.2))

end FloerTheory.TriangleLevels

end
