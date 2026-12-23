import Canon.Lemmas.FloerAnalysis.SURG.TriangleProfiles
import Canon.Lemmas.Links2.Proofs.SurgeryTriangle.Frame
import Canon.Published2.SurgeryQuadruple

/-!
# The quadruple of a frame and the official quadruple of the surgery exact triangle

The proofs build the surgery exact triangle of a knot from four families of circles of a frame: the
lower circles and three upper families next to the cores of the tunnels, with the meridian, the
middle curve and the longitude of the torus. They form an official Heegaard quadruple of the
surgeries on a framed knot, in this order.

## Main results

* `isSurgeryQuadruple_quadruple`
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

noncomputable section

namespace Published2.Links.SurgeryTriangle

section Position

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {a b : Fin (t + 1) → Circle → S} {h₁ h₂ : ℝ → ℝ}

/-- In a family of graphs over the cores of the tunnels with one circle of the torus, only the
circle of a tunnel has points in its strip. -/
theorem eq_castSucc_of_band_mem (ha : ∀ i φ, a (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, h₁ φ))
    (ha' : range (a (Fin.last t)) ⊆ F.torus '' cross F.radius) (hs : ∀ s, |h₁ s| < 1) {k : Fin t}
    {p : ℝ × ℝ} (hp : |p.2| < 1) {j : Fin (t + 1)} (h : F.band k p ∈ range (a j)) :
    j = k.castSucc := by
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨x, hx, he⟩ := ha' h
    exact absurd he.symm (F.band_ne_torus k p hp x hx)
  | cast j =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [ha] at hu
    exact congrArg Fin.castSucc (F.band_disjoint j k _ _ (hs θ) hp hu)

/-- Two families of graphs over the cores of the tunnels, each with one circle of the torus, are in
subordinate position, when the graphs of a tunnel agree at two opposite phases and the circles of
the torus meet once. -/
theorem hasSubordinatePosition_graphs
    (ha : ∀ i φ, a (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, h₁ φ))
    (hb : ∀ i φ, b (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, h₂ φ))
    (ha' : range (a (Fin.last t)) ⊆ F.torus '' cross F.radius)
    (hb' : range (b (Fin.last t)) ⊆ F.torus '' cross F.radius)
    (hc₁ : Continuous h₁) (hc₂ : Continuous h₂) (hp₁ : Periodic h₁ (2 * Real.pi))
    (hp₂ : Periodic h₂ (2 * Real.pi)) (hs₁ : ∀ s, |h₁ s| < 1 / 2) (hs₂ : ∀ s, |h₂ s| < 1 / 2)
    {c : ℝ} (hc : ∀ s, h₁ s = h₂ s ↔ Real.sin (s - c) = 0) (hinj : ∀ i, Injective (b i))
    (hlast : (range (a (Fin.last t)) ∩ range (b (Fin.last t))).ncard = 1) :
    HasSubordinatePosition a b F.base 1 := by
  have hs₁' (s : ℝ) : |h₁ s| < 1 := (hs₁ s).trans (by norm_num)
  have hs₂' (s : ℝ) : |h₂ s| < 1 := (hs₂ s).trans (by norm_num)
  refine ⟨Equiv.refl _, {Fin.last t}, Finset.card_singleton _, fun i j hji => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact hji rfl
      | cast j =>
        obtain ⟨v, hv⟩ := h
        obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
        exact Fin.castSucc_ne_last j (eq_castSucc_of_band_mem F ha ha' hs₁' (hs₂' φ)
          ⟨_, hv.symm.trans (hb j φ)⟩).symm
    | cast i => exact hji (eq_castSucc_of_band_mem F hb hb' hs₂' (hs₁' θ) (ha i θ ▸ h))
  · rw [Finset.mem_singleton.1 hi]
    exact hlast
  · induction i using Fin.lastCases with
    | last => simp at hi
    | cast k =>
      have hper : Periodic (fun s => F.band k (s, h₁ s)) (2 * Real.pi) :=
        (F.isBand k).periodic_graph hp₁
      have hπ := Real.pi_pos
      have hr (r : ℝ) : Periodic (fun s => F.band k (s, h₁ s + r * (h₂ s - h₁ s)))
          (2 * Real.pi) :=
        (F.isBand k).periodic_graph fun s => by simp only [hp₁ s, hp₂ s]
      set H : I × Circle → S := fun p => circleDescent
        (fun s => F.band k (s, h₁ s + (p.1 : ℝ) * (h₂ s - h₁ s))) p.2 with hH
      have h1 : (fun u => H (1, u)) = b k.castSucc := funext fun u => by
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        refine (circleDescent_exp (hr 1) θ).trans ((hb k θ).trans ?_).symm
        rw [one_mul, add_sub_cancel]
      refine ⟨?_, H, ?_, fun u => ?_, h1 ▸ hinj _, congrArg range h1, fun p => ?_⟩
      · have hne : F.band k (c, h₁ c) ≠ F.band k (c + Real.pi, h₁ (c + Real.pi)) := fun e => by
          obtain ⟨-, m, hm⟩ := (F.isBand k).injective _ _ (hs₁' _) (hs₁' _) e
          simp only at hm
          have h2 : ((2 * m + 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
          have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast (mul_eq_zero.1 h2).resolve_right hπ.ne'
          omega
        rw [← ncard_pair hne]
        refine congrArg ncard (Subset.antisymm ?_ ?_)
        · rintro _ ⟨⟨u, rfl⟩, v, h⟩
          obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
          obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
          rw [ha]
          rw [ha, Equiv.refl_apply, hb] at h
          obtain ⟨h2, m, hm⟩ := (F.isBand k).injective _ _ (hs₂' φ) (hs₁' θ) h
          simp only at h2 hm
          have hφ : φ = θ + m * (2 * Real.pi) := by linarith
          have h12 : h₁ θ = h₂ θ := by rw [← h2, hφ, hp₂.int_mul m θ]
          obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.1 ((hc θ).1 h12)
          obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' l
          · left
            rw [show θ = c + j * (2 * Real.pi) by push_cast at hl; linarith]
            exact (hper.int_mul j) c
          · right
            rw [show θ = c + Real.pi + j * (2 * Real.pi) by push_cast at hl; linarith]
            exact (hper.int_mul j) (c + Real.pi)
        · have key (s : ℝ) (hs : Real.sin (s - c) = 0) : F.band k (s, h₁ s) ∈
              range (a k.castSucc) ∩ range (b (Equiv.refl _ k.castSucc)) :=
            ⟨⟨Circle.exp s, ha k s⟩, Circle.exp s, (hb k s).trans (by rw [(hc s).2 hs])⟩
          rintro _ (rfl | rfl)
          exacts [key c (by simp), key _ (by simp)]
      · refine (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
          Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap
            |>.continuous_iff.2 ?_
        have hcont : Continuous fun p : I × ℝ =>
            F.band k (p.2, h₁ p.2 + (p.1 : ℝ) * (h₂ p.2 - h₁ p.2)) :=
          (F.isBand k).contMDiff.continuous.comp (by fun_prop)
        exact hcont.congr fun p => (circleDescent_exp (hr p.1) p.2).symm
      · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
        refine (circleDescent_exp (hr 0) θ).trans ((ha k θ).trans ?_).symm
        rw [zero_mul, add_zero]
      · obtain ⟨r, u⟩ := p
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [show H (r, Circle.exp s) = F.band k (s, h₁ s + r * (h₂ s - h₁ s)) from
          circleDescent_exp (hr r) s]
        have hy : |h₁ s + r * (h₂ s - h₁ s)| < 1 / 2 := by
          have h := (convex_ball (0 : ℝ) (1 / 2)).add_smul_sub_mem (mem_ball_zero_iff.2 (hs₁ s))
            (mem_ball_zero_iff.2 (hs₂ s)) r.2
          exact mem_ball_zero_iff.1 h
        have hy1 : |h₁ s + r * (h₂ s - h₁ s)| < 1 := hy.trans (by norm_num)
        rintro (hz | (hm | hm) | (hm | hm))
        · exact F.base_outside (Or.inl (mem_iUnion.2 ⟨k, _, hy, hz⟩))
        · exact hm
        · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
          exact hj (eq_castSucc_of_band_mem F ha ha' hs₁' hy1 hm)
        · exact hm
        · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
          exact hj (eq_castSucc_of_band_mem F hb hb' hs₂' hy1 hm)

end Position

/-- Any three families of a multi-diagram with one basepoint form an official pointed triple. -/
theorem isPointedTriple_multiDiagram {n : ℕ} (Q : MultiDiagram n) (hk : Q.k = 1) (m : Fin Q.k)
    {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    IsPointedTriple (Q.curve i) (Q.curve j) (Q.curve l) (Q.w m) := by
  have hA (i : Fin n) : IsAttachingFamily (Q.curve i) (Q.w m) := by
    refine ⟨Q.curve_isSmoothEmbedding i, Q.curve_disjoint i,
      isPreconnected_of_forall (Q.w m) fun p hp => ?_, Q.w_notMem m i⟩
    obtain ⟨m', hm', -⟩ := Q.component i p hp
    obtain rfl : m' = m := Fin.ext (by omega)
    exact ⟨_, connectedComponentIn_subset _ _, hm', mem_connectedComponentIn hp,
      isPreconnected_connectedComponentIn⟩
  have hT {i j : Fin n} (hij : i ≠ j) : IsTransversePair (Q.curve i) (Q.curve j) :=
    fun k l s u e => by
      rw [crossingSign]
      rcases lt_or_gt_of_ne (Q.transverse i j hij k l s u e) with h | h
      · rw [sign_neg h]
        decide
      · rw [sign_pos h]
        decide
  refine ⟨(show Q.d = Q.genus by have := Q.d_add_one; omega) ▸ Q.isOfType, hA i, hA j, hA l, hT hij,
    hT hil, hT hjl, eq_empty_of_forall_notMem ?_⟩
  rintro p ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨m₁, h1⟩ := mem_iUnion.1 h1
  obtain ⟨m₂, h2⟩ := mem_iUnion.1 h2
  obtain ⟨m₃, h3⟩ := mem_iUnion.1 h3
  exact notMem_empty p (Q.no_triple_point i j l hij hjl hil m₁ m₂ m₃ ▸ ⟨⟨h1, h2⟩, h3⟩)

section Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  (F : TriangleFrame S t)

/-- Two circles of the torus that meet once have the intersection number that their velocities have
in the coordinates. -/
theorem algebraicIntersection_torus {a b : Circle → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a (Circle.exp θ))
    (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b (Circle.exp θ)) (hai : Injective a)
    (hbi : Injective b) (hab : (range a ∩ range b).ncard = 1) {q₁ q₂ v₁ v₂ : ℝ → ℝ × ℝ}
    (ha' : ∀ φ, a (Circle.exp φ) = F.torus (q₁ φ)) (hb' : ∀ φ, b (Circle.exp φ) = F.torus (q₂ φ))
    (hq₁ : ∀ φ, HasDerivAt q₁ (v₁ φ) φ ∧ q₁ φ ∈ cross F.radius)
    (hq₂ : ∀ φ, HasDerivAt q₂ (v₂ φ) φ ∧ q₂ φ ∈ cross F.radius) {e : SignType}
    (he : ∀ θ φ, SignType.sign ((v₁ θ).1 * (v₂ φ).2 - (v₁ θ).2 * (v₂ φ).1) = e) :
    algebraicIntersection a b = e := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hab
  obtain ⟨⟨s, rfl⟩, u, hu⟩ : p ∈ range a ∩ range b := hp ▸ mem_singleton p
  have h : {x : Circle × Circle | a x.1 = b x.2} = {(s, u)} := by
    ext ⟨s', u'⟩
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have h1 : a s' = a s := mem_singleton_iff.1 (hp ▸ ⟨⟨s', rfl⟩, u', h'.symm⟩)
      exact Prod.ext (hai h1) (hbi (h'.symm.trans (h1.trans hu.symm)))
    · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h'
      exact hu.symm
  rw [algebraicIntersection, h, finsum_mem_singleton, crossingSign]
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
  rw [ha', hb'] at hu
  obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ (hq₁ θ).2 _ (hq₂ φ).2 hu.symm
  rw [velocity_eq_bandDeriv ha
      ((F.torus_isLocalDiffeomorphAt _ (hq₁ θ).2).mdifferentiableAt (by simp)) (hq₁ θ).1 ha',
    velocity_eq_bandDeriv hb
      ((F.torus_isLocalDiffeomorphAt _ (hq₂ φ).2).mdifferentiableAt (by simp)) (hq₂ φ).1 hb',
    F.bandDeriv_torus_translate (hq₂ φ).2 m n
      (show q₁ θ = ((q₂ φ).1 + m, (q₂ φ).2 + n) from Prod.ext (by linarith) (by linarith)),
    im_conj_mul_eq_signedArea, Isotopy.signedArea_map, sign_mul, he, sign_pos, mul_one]
  exact F.torus_pos _ (hq₂ φ).2

end Signs

section Parameters

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t) {ε : ℝ}

/-- The graphs of the middle family repeat with the period. -/
theorem periodic_middleGraph (ε : ℝ) : Periodic (fun s => ε * Real.sin s) (2 * Real.pi) :=
  fun s => by simp

/-- The graphs of the third family repeat with the period. -/
theorem periodic_longitudeGraph (ε : ℝ) :
    Periodic (fun s => 2 * ε * Real.sin (s - Real.pi / 3)) (2 * Real.pi) := fun s => by
  simp only
  rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- The circles of the tunnels in the first family are the cores. -/
theorem meridianSystem_castSucc_exp (i : Fin t) (φ : ℝ) :
    F.meridianSystem (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, 0) := by
  simp only [meridianSystem, Fin.snoc_castSucc, graphCircle]
  exact circleDescent_exp ((F.isBand i).periodic_graph (h := 0) fun _ => rfl) φ

/-- The circle of the torus in the first family is the meridian. -/
theorem meridianSystem_last_exp (φ : ℝ) :
    F.meridianSystem (Fin.last t) (Circle.exp φ) = F.torus (0, φ / (2 * Real.pi)) := by
  simp only [meridianSystem, Fin.snoc_last, graphCircle]
  exact circleDescent_exp F.periodic_meridianChart φ

/-- The circles of the tunnels in the middle family are graphs over the cores. -/
theorem middleSystem_castSucc_exp (hε : 0 < ε) (hε' : ε ≤ 1) (i : Fin t) (φ : ℝ) :
    F.middleSystem hε hε' (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, ε * Real.sin φ) := by
  simp only [middleSystem, Fin.snoc_castSucc, graphCircle]
  exact circleDescent_exp ((F.isBand i).periodic_graph (periodic_middleGraph ε)) φ

/-- The circle of the torus in the middle family is the middle curve. -/
theorem middleSystem_last_exp (hε : 0 < ε) (hε' : ε ≤ 1) (φ : ℝ) :
    F.middleSystem hε hε' (Fin.last t) (Circle.exp φ) =
      F.torus (φ / (2 * Real.pi), middleHeight hε hε' (φ / (2 * Real.pi))) := by
  simp only [middleSystem, Fin.snoc_last, graphCircle]
  exact circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10) u 1
    push_cast at this ⊢
    linarith⟩) φ

/-- The circles of the tunnels in the third family are graphs over the cores. -/
theorem longitudeSystem_castSucc_exp (i : Fin t) (φ : ℝ) :
    F.longitudeSystem ε (Fin.castSucc i) (Circle.exp φ) =
      F.band i (φ, 2 * ε * Real.sin (φ - Real.pi / 3)) := by
  simp only [longitudeSystem, Fin.snoc_castSucc, graphCircle]
  exact circleDescent_exp ((F.isBand i).periodic_graph (periodic_longitudeGraph ε)) φ

/-- The circle of the torus in the third family is the longitude. -/
theorem longitudeSystem_last_exp (φ : ℝ) :
    F.longitudeSystem ε (Fin.last t) (Circle.exp φ) = F.torus (φ / (2 * Real.pi), 0) := by
  simp only [longitudeSystem, Fin.snoc_last, graphCircle]
  exact circleDescent_exp F.periodic_longitude φ

/-- A circle that runs in the cross lies in it. -/
theorem range_subset_of_exp {a : Circle → S} {q : ℝ → ℝ × ℝ}
    (ha : ∀ φ, a (Circle.exp φ) = F.torus (q φ)) (hq : ∀ φ, q φ ∈ cross F.radius) :
    range a ⊆ F.torus '' cross F.radius := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
  exact ⟨_, hq φ, (ha φ).symm⟩

end Parameters

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1}

/-- The quadruple that the proofs build from a frame is an official Heegaard quadruple of the
surgeries on a framed knot, for every width less than `1 / 4`: the lower circles, the family of the
meridian, that of the middle curve, which is the framing, and that of the longitude, which is the
framing with the meridian added. -/
theorem isSurgeryQuadruple_quadruple (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) (hε4 : ε < 1 / 4) :
    IsSurgeryQuadruple ((F.quadruple h hS hconn).curve 0) ((F.quadruple h hS hconn).curve 1)
      ((F.quadruple h hS hconn).curve 2) ((F.quadruple h hS hconn).curve 3) F.base 1 := by
  have hP {i j l : Fin 4} := isPointedTriple_multiDiagram (F.quadruple h hS hconn) rfl (0 : Fin 1)
    (i := i) (j := j) (l := l)
  have hβ := F.isCurveFamily_meridianSystem
  have hγ := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) h.le_radius)
    (F.disjoint_middleSystem hε (by linarith) h.le_radius)
  have hδ := Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_longitudeSystem hε
    h.lt_half) (F.disjoint_longitudeSystem hε h.lt_half)
  set c : ℝ := (2 * Real.pi)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 Real.two_pi_pos
  have hlin (φ : ℝ) : HasDerivAt (fun φ => φ / (2 * Real.pi)) c φ := by
    simpa [hc, one_div] using (hasDerivAt_id' φ).div_const (2 * Real.pi)
  have qβ (φ : ℝ) : HasDerivAt (fun φ : ℝ => ((0 : ℝ), φ / (2 * Real.pi))) ((0 : ℝ), c) φ ∧
      ((0 : ℝ), φ / (2 * Real.pi)) ∈ cross F.radius :=
    ⟨(hasDerivAt_const _ _).prodMk (hlin φ), F.meridian_mem_cross _⟩
  have qγ (φ : ℝ) : HasDerivAt
      (fun φ : ℝ => (φ / (2 * Real.pi), middleHeight hε hε' (φ / (2 * Real.pi))))
        (c, deriv (middleHeight hε hε') (φ / (2 * Real.pi)) * c) φ ∧
      (φ / (2 * Real.pi), middleHeight hε hε' (φ / (2 * Real.pi))) ∈ cross F.radius :=
    ⟨(hlin φ).prodMk ((((contDiff_diagonalHeight _ _ hε hε' _).differentiable (by simp)
      _).hasDerivAt).comp φ (hlin φ)),
      diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) h.le_radius _⟩
  have qδ (φ : ℝ) : HasDerivAt (fun φ : ℝ => (φ / (2 * Real.pi), (0 : ℝ))) (c, (0 : ℝ)) φ ∧
      (φ / (2 * Real.pi), (0 : ℝ)) ∈ cross F.radius :=
    ⟨(hlin φ).prodMk (hasDerivAt_const _ _), F.longitude_mem_cross _⟩
  have rβ := range_subset_of_exp F (meridianSystem_last_exp F) fun φ => (qβ φ).2
  have rγ := range_subset_of_exp F (middleSystem_last_exp F hε hε') fun φ => (qγ φ).2
  have rδ := range_subset_of_exp F (longitudeSystem_last_exp F (ε := ε)) fun φ => (qδ φ).2
  have nβγ : (range (F.meridianSystem (Fin.last t)) ∩
      range (F.middleSystem hε hε' (Fin.last t))).ncard = 1 :=
    (FloerTheory.NegativeDefinite.meridian_inter_middle F hε h.lt_half h.le_radius).2.1
  have nγδ : (range (F.middleSystem hε hε' (Fin.last t)) ∩
      range (F.longitudeSystem ε (Fin.last t))).ncard = 1 := by
    refine ncard_eq_one.2 ⟨F.torus (3 / 10 * ε, 0), Subset.antisymm (fun p hp => ?_)
      (singleton_subset_iff.2 ⟨(F.torus_mem_middle hε hε').2,
        Circle.exp (3 / 10 * ε * (2 * Real.pi)), ?_⟩)⟩
    · refine (F.mem_middle_longitude hε h.lt_half h.le_radius
        ⟨mem_iUnion.2 ⟨_, hp.1⟩, mem_iUnion.2 ⟨_, hp.2⟩⟩).resolve_left ?_
      rintro ⟨i, s, -, rfl⟩
      obtain ⟨x, hx, he⟩ := rγ hp.1
      exact F.band_ne_torus i _ (abs_middleGraph_lt hε (by linarith) s) x hx he.symm
    · rw [longitudeSystem_last_exp, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have nδβ : (range (F.longitudeSystem ε (Fin.last t)) ∩
      range (F.meridianSystem (Fin.last t))).ncard = 1 := by
    refine ncard_eq_one.2 ⟨F.torus (0, 0), Subset.antisymm (fun p hp => ?_)
      (singleton_subset_iff.2 ⟨⟨Circle.exp 0, ?_⟩, Circle.exp 0, ?_⟩)⟩
    · refine (F.mem_meridian_longitude ⟨mem_iUnion.2 ⟨_, hp.2⟩, mem_iUnion.2 ⟨_, hp.1⟩⟩ hε
        h.lt_half).resolve_left ?_
      rintro ⟨i, s, -, rfl⟩
      obtain ⟨x, hx, he⟩ := rβ hp.2
      exact F.band_ne_torus i (s, 0) (by simp) x hx he.symm
    · rw [longitudeSystem_last_exp, zero_div]
    · rw [meridianSystem_last_exp, zero_div]
  have bγ (s : ℝ) : |ε * Real.sin s| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [Real.abs_sin_le_one s]
  have bδ (s : ℝ) : |2 * ε * Real.sin (s - Real.pi / 3)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ε)]
    nlinarith [Real.abs_sin_le_one (s - Real.pi / 3)]
  refine ⟨FloerTheory.NegativeDefinite.isTwoHandleTriple_frame h hS hconn,
    ⟨hP (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide), ?_⟩,
    ⟨hP (i := 0) (j := 3) (l := 1) (by decide) (by decide) (by decide), ?_⟩, ?_,
    {Fin.last t}, Finset.card_singleton _, fun i hi => ⟨Fin.last t, Fin.last t, ?_⟩⟩
  · exact hasSubordinatePosition_graphs F (middleSystem_castSucc_exp F hε hε')
      (longitudeSystem_castSucc_exp F) rγ rδ (by fun_prop) (by fun_prop) (periodic_middleGraph ε)
      (periodic_longitudeGraph ε) bγ bδ (c := Real.pi / 2) (fun s => by
        rw [eq_comm, ← sub_eq_zero, longitudeGraph_sub_middleGraph, mul_eq_zero]
        simp [hε.ne']) hδ.injective nγδ
  · exact hasSubordinatePosition_graphs F (longitudeSystem_castSucc_exp F)
      (meridianSystem_castSucc_exp F) rδ rβ (by fun_prop) continuous_const
      (periodic_longitudeGraph ε) (fun _ => rfl) bδ (by simp) (c := Real.pi / 3)
      (fun s => by simp [hε.ne']) hβ.injective nδβ
  · rw [inter_assoc]
    exact h.no_triple.2.2.2
  · obtain rfl := Finset.mem_singleton.1 hi
    have h1 := algebraicIntersection_torus F (hβ.contMDiff _) (hγ.contMDiff _) (hβ.injective _)
      (hγ.injective _) nβγ (meridianSystem_last_exp F) (middleSystem_last_exp F hε hε') qβ qγ
      (e := -1) fun _ _ => sign_neg (by simp; positivity)
    have h2 := algebraicIntersection_torus F (hγ.contMDiff _) (hδ.contMDiff _) (hγ.injective _)
      (hδ.injective _) nγδ (middleSystem_last_exp F hε hε') (longitudeSystem_last_exp F) qγ qδ
      (e := 1) fun θ _ => sign_pos (by
        have := deriv_middleHeight_neg hε hε' (θ / (2 * Real.pi))
        simp only
        nlinarith [mul_pos hc0 hc0])
    have h3 := algebraicIntersection_torus F (hδ.contMDiff _) (hβ.contMDiff _) (hδ.injective _)
      (hβ.injective _) nδβ (longitudeSystem_last_exp F) (meridianSystem_last_exp F) qδ qβ
      (e := 1) fun _ _ => sign_pos (by simp; positivity)
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) h3

end Published2.Links.SurgeryTriangle
