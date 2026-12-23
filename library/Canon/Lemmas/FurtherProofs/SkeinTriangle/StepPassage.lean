/-
The part between two slices is equivalent to the whole bundle of three changes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PieceEquivalence
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusFloerSlice
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TripleStep
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The part between two slices of three changes

Before and after the three changes the four-orbifold is a cylinder.  So the part between two slices
there, which has infinite ends, is equivalent to the whole four-orbifold.  The equivalence only
changes the time, and it does so on the ends.

## Main result

* `FurtherProofs.SkeinTriangle.IsTripleStep.exists_isEquivalence`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {N N' : FloerSlice} {r a a' s : ℝ} {K : Wall F N.datum r}
  {K' : Wall F N'.datum r} {q : M → ℝ} (X : Passage K K') (hs : 0 < s)
  (hK' : ∀ x, K'.place x = (q x - a') / s)
include X hs hK'

/-- The slices lie one after the other. -/
private theorem Passage.add_le {x : M} (hx : x ∈ K.core) (h : q x = a + s * (r + 3)) :
    a + s * (r + 3) ≤ a' - s * (r + 4) := by
  have h1 : 1 * K'.place x ≤ -(r + 4) :=
    X.isPiece.place_le (k := .inl ()) (l := .inr ()) Sum.inl_ne_inr hx
  rw [hK', one_mul, div_le_iff₀ hs] at h1
  linarith

variable (hK : ∀ x, K.place x = (q x - a) / s)
include hK

/-- The part between two slices at constant times. -/
private theorem Passage.mem_part_iff {x : M} :
    x ∈ X.part ↔ q x ∈ Ioo (a - s * (r + 3)) (a' + s * (r + 3)) := by
  have h1 : -1 * K.place x < r + 3 ↔ a - s * (r + 3) < q x := by
    rw [hK, ← mul_div_assoc, div_lt_iff₀ hs]
    constructor <;> intro <;> linarith
  have h2 : 1 * K'.place x < r + 3 ↔ q x < a' + s * (r + 3) := by
    rw [hK', one_mul, div_lt_iff₀ hs]
    constructor <;> intro <;> linarith
  refine X.isPiece.mem_iff.trans ⟨fun h => ⟨h1.1 (h (.inl ())), h2.1 (h (.inr ()))⟩, fun h => ?_⟩
  rintro (k | k)
  exacts [h1.2 h.1, h2.2 h.2]

/-- The ends of the part between two slices at constant times. -/
private theorem Passage.time_pos_iff (hr : 0 ≤ r) {x : X.part} :
    0 < X.ends.time x ↔ q x < a + s * (r + 3) ∨ a' - s * (r + 3) < q x := by
  have h1 : -(r + 3) < -1 * K.place x ↔ q x < a + s * (r + 3) := by
    rw [hK, ← mul_div_assoc, lt_div_iff₀ hs]
    constructor <;> intro <;> linarith
  have h2 : -(r + 3) < 1 * K'.place x ↔ a' - s * (r + 3) < q x := by
    rw [hK', one_mul, lt_div_iff₀ hs]
    constructor <;> intro <;> linarith
  refine (X.isPiece.time_pos_iff hr).trans (Sum.exists.trans (or_congr ?_ ?_))
  · exact (exists_const Unit).trans h1
  · exact (exists_const Unit).trans h2

end

end FurtherProofs.Orbifold

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace Bordism

/-- The times on the line, as a function of those on the part between the slices. -/
private theorem exists_stepTime {r : ℝ} (hr : 0 ≤ r) {a a' s b : ℝ} (hs : 0 < s)
    (h : a + s * (r + 3) ≤ a' - s * (r + 3)) (hb : |a| + s * (r + 4) ≤ b)
    (hb' : |a'| + s * (r + 4) ≤ b) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      range g = Ioo (a - s * (r + 3)) (a' + s * (r + 3)) ∧
      (∀ t ∈ Icc (a + s * (r + 3)) (a' - s * (r + 3)), g t = t) ∧
      (∀ t, 1 / 2 ≤ t → g (-t - b) = a - s * endPlace r t) ∧
      ∀ t, 1 / 2 ≤ t → g (t + b) = a' + s * endPlace r t := by
  obtain ⟨h1, h2⟩ := contDiff_endPlace hr
  have h3 := mul_nonneg hs.le hr
  have h4 : endPlace r (1 / 2) = 1 / 2 - (r + 3) := endPlace_of_le hr (by linarith)
  have h5 (a ε : ℝ) (hε : ε * ε = 1) :
      ContDiff ℝ ∞ (fun t => a + s * (ε * endPlace r (ε * t - b))) ∧
        ∀ t, 0 < deriv (fun t => a + s * (ε * endPlace r (ε * t - b))) t := by
    refine ⟨by fun_prop, fun t => ?_⟩
    have h6 := ((((h1.differentiable (by simp) (ε * t - b)).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul ε).sub_const b)).const_mul ε).const_mul s).const_add a
    refine (mul_pos hs (h2 (ε * t - b))).trans_eq (Eq.trans ?_ h6.deriv.symm)
    linear_combination -s * deriv (endPlace r) (ε * t - b) * hε
  obtain ⟨f, hf, hf', hf1, hf2⟩ := RibbonGraphB.exists_smooth_increasing_glue (g := id)
    (a := -(1 / 2) - b) (b := a + s * (r + 3)) (h5 a (-1) (by norm_num)).1 contDiff_id
    (h5 a (-1) (by norm_num)).2 (fun t => by simp) (by linarith [neg_abs_le a]) (by
      rw [show -1 * (-(1 / 2) - b) - b = 1 / 2 by ring, h4, id_eq]
      linarith)
  obtain ⟨g, hg, hg', hg1, hg2⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (a := a' - s * (r + 3)) (b := 1 / 2 + b) hf (h5 a' 1 (by norm_num)).1 hf'
    (h5 a' 1 (by norm_num)).2 (by linarith [le_abs_self a']) (by
      rw [hf2 _ h, show 1 * (1 / 2 + b) - b = 1 / 2 by ring, h4, id_eq]
      linarith)
  have h6 (t : ℝ) (ht : 1 / 2 ≤ t) : g (-t - b) = a - s * endPlace r t := by
    rw [hg1 _ (by linarith [neg_abs_le a]), hf1 _ (by linarith)]
    ring_nf
  have h7 (t : ℝ) (ht : 1 / 2 ≤ t) : g (t + b) = a' + s * endPlace r t := by
    rw [hg2 _ (by linarith)]
    ring_nf
  have h8 {v : ℝ} (hv : v < r + 3) : ∃ t, 1 / 2 ≤ t ∧ v ≤ endPlace r t := by
    obtain ⟨t, -, ht⟩ := exists_endPlace_eq hr (p := max v 0) (lt_max_of_lt_right (by linarith))
      (max_lt hv (by linarith))
    exact ⟨max t (1 / 2), le_max_right _ _, (le_max_left v 0).trans (ht.symm.trans_le
      ((strictMono_of_deriv_pos h2).monotone (le_max_left _ _)))⟩
  have h9 {t : ℝ} (ht : 1 / 2 ≤ t) : endPlace r t < r + 3 := (endPlace_mem hr (by linarith)).2
  refine ⟨g, hg, hg', subset_antisymm ?_ fun v hv => ?_, fun t ht => ?_, h6, h7⟩
  · rintro _ ⟨t, rfl⟩
    have hm := (strictMono_of_deriv_pos hg').monotone
    constructor
    · refine lt_of_lt_of_le ?_ (hm (show -max (-t - b) (1 / 2) - b ≤ t by
        linarith [le_max_left (-t - b) (1 / 2)]))
      rw [h6 _ (le_max_right _ _)]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left (h9 (le_max_right _ _)) hs) a
    · refine (hm (show t ≤ max (t - b) (1 / 2) + b by
        linarith [le_max_left (t - b) (1 / 2)])).trans_lt ?_
      rw [h7 _ (le_max_right _ _)]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (h9 (le_max_right _ _)) hs) a'
  · obtain ⟨t, ht, h10⟩ := h8 (v := (a - v) / s) ((div_lt_iff₀' hs).2 (by linarith [hv.1]))
    obtain ⟨t', ht', h11⟩ := h8 (v := (v - a') / s) ((div_lt_iff₀' hs).2 (by linarith [hv.2]))
    rw [div_le_iff₀' hs] at h10 h11
    exact mem_range_of_exists_le_of_exists_ge hg.continuous
      ⟨_, (h6 t ht).trans_le (by linarith)⟩ ⟨_, (by linarith : v ≤ _).trans_eq (h7 t' ht').symm⟩
  · rw [hg1 t ht.2, hf2 t ht.1, id_eq]

variable {Q : SaddleEquations} {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
  {S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3} {τ : Fin 3 → ℝ}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {G : QuaternionBundle R}
  {j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D)}

/-- The bundle does not change when the time changes before and after the changes. -/
private theorem IsTripleStep.exists_agreesAlong (hG : IsTripleStep Q B S τ G j) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t) {u u' : ℝ} (hu : u < τ 2) (hu' : τ 0 + 1 < u')
    (h : ∀ t ∈ Icc u u', g t = t) :
    ∃ ψ : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D), ψ.source = univ ∧
      (∀ p, ψ p = (g p.1, p.2)) ∧ G.toMetricBundle.AgreesAlong G.toMetricBundle ψ := by
  have hm := (strictMono_of_deriv_pos hg').injective
  have : Nonempty (ConeManifold D) := ⟨(0, B 0)⟩
  let f (p : ConeManifold D) : ConeManifold D := (g p.1, p.2)
  refine MetricBundle.exists_agreesAlong_of_agreesAt (f := f) isOpen_univ
    (Injective.injOn fun p q hpq => ?_) fun p _ => ?_
  · exact Prod.ext (hm (congrArg Prod.fst hpq :)) (congrArg Prod.snd hpq :)
  by_cases hp : p.1 ∈ Icc (τ 2) (τ 0 + 1)
  · refine ((MetricBundle.AgreesAlong.refl G.toMetricBundle).agreesAt (mem_univ p)).congr ?_
    have h1 : Continuous fun p : ConeManifold D => p.1 := continuous_fst
    filter_upwards [h1.continuousAt.preimage_mem_nhds (Icc_mem_nhds (hu.trans_le hp.1)
      (hp.2.trans_lt hu'))] with q hq using Prod.ext (h q.1 hq) rfl
  · have h1 {q : ℝ × torusSlice.Slice} (hq : q.1 ∉ Icc (τ 2) (τ 0 + 1)) : q ∈ j.source :=
      hG.source_eq ▸ fun h' => absurd h' hq
    have h2 : g p.1 ∉ Icc (τ 2) (τ 0 + 1) := fun h2 =>
      hp (hm (h _ ⟨hu.le.trans h2.1, h2.2.trans hu'.le⟩) ▸ h2)
    obtain ⟨J, hJ, hJv, hJA⟩ := torusSlice.bundle.toMetricBundle.exists_agreesAlong_time
      (u := fun q => g q.1) (hg.contMDiff.comp contMDiff_fst) fun q => hg' q.1
    have h3 : torusSlice.bundle.cylinder.AgreesAlong G.toMetricBundle j :=
      ⟨hG.isIdentification.toIsIdentification.isPositive, hG.isIdentification.isCovered⟩
    let q : ℝ × torusSlice.Slice := p
    have h4 : j q = p := hG.apply_eq q
    rw [← h4]
    refine .of_comp_eq (h3.agreesAt (h1 hp)) ((hJA.trans h3).agreesAt (x := q) ⟨hJ.ge trivial, ?_⟩)
      (.of_forall fun q => ?_)
    · show J q ∈ j.source
      rw [hJv]
      exact h1 h2
    · show f (j q) = j (J q)
      rw [hG.apply_eq, hG.apply_eq, hJv]
      rfl

variable {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c₀ (ConeManifold D)) 4} {F : QuaternionBundle T}
  {r : ℝ}

/-- The time may be changed before and after the changes. -/
private theorem IsTripleStep.exists_isCovered (hG : IsTripleStep Q B S τ G j)
    (hT : (R.remodel c₀).IsPositive T (.refl _))
    {V₀ : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hF : (G.remodel c₀).IsCovered F.toMetricBundle (.refl _) V₀) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t) {u u' : ℝ} (hu : u < τ 2) (hu' : τ 0 + 1 < u')
    (h : ∀ t ∈ Icc u u', g t = t) :
    ∃ ψ : OpenPartialHomeomorph (ConeManifold D) (Remodel c₀ (ConeManifold D)), ψ.source = univ ∧
      (∀ p, ψ p = (g p.1, p.2)) ∧ R.IsPositive T ψ ∧
        G.toMetricBundle.IsCovered F.toMetricBundle ψ fun p => V₀ (ψ p) := by
  have h1 := hG.exists_agreesAlong hg hg' hu hu' h
  obtain ⟨ψ, h1, h2, h3⟩ := h1
  have h4 := G.isIdentification_remodel c₀
  refine ⟨ψ.trans (OpenPartialHomeomorph.trans (.refl (ConeManifold D)) (.refl _)), ?_, h2,
    h3.isPositive.trans (h4.toIsIdentification.isPositive.trans hT),
      h3.isCovered.trans (h4.isCovered.trans hF)⟩
  exact univ_subset_iff.1 fun p _ => ⟨h1.ge trivial, trivial, trivial⟩

variable [MeasurableSpace (Remodel c₀ (ConeManifold D))] [BorelSpace (Remodel c₀ (ConeManifold D))]

/-- **The part between the slices** before and after the three changes is equivalent to the whole
bundle. -/
theorem IsTripleStep.exists_isEquivalence (hG : IsTripleStep Q B S τ G j)
    (hT : (R.remodel c₀).IsPositive T (.refl _))
    {V₀ : Remodel c₀ (ConeManifold D) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV₀ : ∀ x p q, V₀ x (p * q) = V₀ x p * V₀ x q)
    (hF : (G.remodel c₀).IsCovered F.toMetricBundle (.refl _) V₀)
    {K K' : Wall F torusFloer.datum r} (hr : 0 ≤ r) {a a' s : ℝ} (hs : 0 < s)
    (ha : a + s * (r + 4) < τ 2) (ha' : τ 0 + 1 < a' - s * (r + 4))
    (hK : ∀ p : ℝ × CircleSphere, K.map p = (a + s * p.1, p.2))
    (hKp : ∀ x : Remodel c₀ (ConeManifold D), K.place x = (x.1 - a) / s)
    (hK' : ∀ p : ℝ × CircleSphere, K'.map p = (a' + s * p.1, p.2))
    (hKp' : ∀ x : Remodel c₀ (ConeManifold D), K'.place x = (x.1 - a') / s)
    (hV : ∀ x, x ∈ K.core ∨ x ∈ K'.core → V₀ x = .refl ℝ ℍ[ℝ]) (X : Passage K K') {b : ℝ}
    (hb : |a| + s * (r + 4) ≤ b) (hb' : |a'| + s * (r + 4) ≤ b) :
    ∃ (e : OpenPartialHomeomorph X.part (ConeManifold D)) (U : X.part → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (C : Set X.part), X.bundle.IsEquivalence G e U C ∧ (∀ x ∈ C, X.ends.time x ≤ 1 / 2) ∧
      (∀ x, X.ends.time x ≤ 0 → e x = (x : Remodel c₀ (ConeManifold D))) ∧
      (∀ t y, t < -1 / 2 → e ((X.ends.endAt (.inl ())).map (t, y)) = (t - b, y)) ∧
      (∀ t y, 1 / 2 < t → e ((X.ends.endAt (.inr ())).map (t, y)) = (t + b, y)) ∧
      ∀ x, 0 < X.ends.time x → (e x).1 ∉ Icc (τ 2) (τ 0 + 1) := by
  have h0 : a + s * (r + 3) ≤ a' - s * (r + 4) := by
    have h1 : (r + 3, B 0) ∈ K.map.source := by
      rw [K.source_eq]
      exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
    exact X.add_le hs hKp' (K.target_subset (K.map.map_source h1)) (congrArg Prod.fst (hK _))
  have h1 := exists_stepTime hr hs (h0.trans (by linarith)) hb hb'
  obtain ⟨g, hg, hg', hgr, hgi, hgl, hgR⟩ := h1
  have h1 := hG.exists_isCovered hT hF hg hg' (u := a + s * (r + 3)) (u' := a' - s * (r + 3))
    (by linarith) (by linarith) hgi
  obtain ⟨ψ, hψ, hψv, hψp, hψc⟩ := h1
  have hψO : ψ.target = X.part := by
    ext x
    refine Iff.trans ⟨fun hx => ?_, fun hx => ?_⟩
      ((Iff.of_eq (congrArg (x.1 ∈ ·) hgr)).trans (X.mem_part_iff hs hKp' hKp).symm)
    · rw [← ψ.right_inv hx, hψv]
      exact mem_range_self _
    · obtain ⟨t, ht⟩ := hx
      have h2 : ψ (t, x.2) = x := (hψv _).trans (Prod.ext ht rfl)
      exact h2 ▸ ψ.map_source (hψ.ge trivial)
  have hl (t : ℝ) (y : torusSlice.Slice) (ht : t < -1 / 2) :
      ψ (t - b, y) = (X.ends.endAt (.inl ())).map (t, y) := by
    have h2 : g (t - b) = a + s * (-1 * endPlace r (-1 * t)) := by
      rw [neg_one_mul, neg_one_mul, mul_neg, ← sub_eq_add_neg, ← hgl (-t) (by linarith), neg_neg]
    exact (hψv (t - b, y)).trans ((congrArg (·, y) h2).trans
      ((X.isPiece.coe_map (.inl ()) (t, y) (show 0 < -1 * t by linarith)).trans (hK _)).symm)
  have hR (t : ℝ) (y : torusSlice.Slice) (ht : 1 / 2 < t) :
      ψ (t + b, y) = (X.ends.endAt (.inr ())).map (t, y) := by
    have h2 : g (t + b) = a' + s * (1 * endPlace r (1 * t)) := by
      rw [one_mul, one_mul, hgR t ht.le]
    exact (hψv (t + b, y)).trans ((congrArg (·, y) h2).trans
      ((X.isPiece.coe_map (.inr ()) (t, y) (show 0 < 1 * t by linarith)).trans (hK' _)).symm)
  have hj {t : ℝ} (ht : t ∉ Icc (τ 2) (τ 0 + 1)) (y : torusSlice.Slice) :
      (t, y) ∈ j.source ∧ ψ (j (t, y)) = ψ (t, y) :=
    ⟨hG.source_eq ▸ fun h => absurd h ht, congrArg ψ (hG.apply_eq (t, y))⟩
  have hs' : 0 < s * (r + 4) := mul_pos hs (by linarith)
  have h2 := X.isPiece.exists_isEquivalence_of_cylinders hr (G := G) hψ hψO hψp
    (fun x => hV₀ (ψ x)) hψc (fun x k hx => hV _ (by
      rcases k with k | k
      exacts [.inl hx, .inr hx])) (c := 1 / 2) (by norm_num) (by
      rintro (k | k)
      · refine ⟨j, -b, hG.isIdentification, fun t y ht => ?_⟩
        have ht' : 1 / 2 < -1 * t := ht
        have h3 := hj (t := t - b) (fun h => by linarith [h.1, neg_abs_le a]) y
        exact ⟨h3.1, h3.2.trans (hl t y (by linarith))⟩
      · refine ⟨j, b, hG.isIdentification, fun t y ht => ?_⟩
        have ht' : 1 / 2 < 1 * t := ht
        have h3 := hj (t := t + b) (fun h => by linarith [h.2, le_abs_self a']) y
        exact ⟨h3.1, h3.2.trans (hR t y (by linarith))⟩)
  refine h2.imp fun e h2 => h2.imp fun U h2 => ⟨_, h2.1, fun _ => id, fun x hx => ?_,
    fun t y ht => (h2.2 _ _).2 (hl t y ht), fun t y ht => (h2.2 _ _).2 (hR t y ht),
    fun x hx h3 => ?_⟩
  · have h3 := (X.time_pos_iff hs hKp' hKp hr).not.1 hx.not_gt
    push Not at h3
    exact (h2.2 _ _).2 ((hψv _).trans (Prod.ext (hgi _ h3) rfl))
  · have h4 : g (e x).1 = (x : Remodel c₀ (ConeManifold D)).1 :=
      congrArg Prod.fst ((hψv (e x)).symm.trans ((h2.2 x (e x)).1 rfl))
    rw [hgi _ ⟨by linarith [h3.1], by linarith [h3.2]⟩] at h4
    rcases (X.time_pos_iff hs hKp' hKp hr).1 hx with h5 | h5
    · linarith [h3.1]
    · linarith [h3.2]

end FurtherProofs.SkeinTriangle
