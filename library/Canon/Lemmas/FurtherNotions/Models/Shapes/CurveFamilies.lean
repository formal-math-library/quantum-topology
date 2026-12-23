/-
Cobordisms swept by curves that move through a smooth family have equal maps.
-/
import Canon.Lemmas.FurtherNotions.Models.Shapes.TimeShift
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Families of curves

Let curves of pairs move smoothly, embedded over each component and with the vector `I` nowhere
tangent, their ends standing still.  The displacement from one time to a near one extends to a
small perturbation of the identity, which follows the curves at all times in between.  So diagrams
swept by the curves at two times have equal maps: unlike for the maps at the two ends of an
ambient isotopy, nothing has to be known about the vector `I` away from the curves.

## Main results

* `Lasagna.Shape.map_ofCurves`: moved curves sweep the moved shape.
* `Lasagna.Theory.totalMap_eq_of_curveFamily`: the maps agree.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {κ : Type} {comp : κ → Fin m}

/-- Functions that agree on the unit interval have the same derivative there, if both are
differentiable. -/
theorem Shape.deriv_eq_of_eqOn_unit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : EqOn f g (Icc 0 1)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : deriv f u = deriv g u :=
  (uniqueDiffOn_Icc zero_lt_one u hu).eq_deriv _ (hf u).hasDerivAt.hasDerivWithinAt
    ((hg u).hasDerivAt.hasDerivWithinAt.congr h (h hu))

/-- **Moved curves sweep the moved shape.** -/
theorem Shape.map_ofCurves {Φ : Fin m → ℝ × ℂ → ℝ × ℂ} (hΦ : ∀ i, Differentiable ℝ (Φ i))
    {curve curve' : κ → ℝ → ℝ × ℂ} (hc : ∀ α, Differentiable ℝ (curve α))
    (hc' : ∀ α, Differentiable ℝ (curve' α))
    (h : ∀ α, EqOn (Φ (comp α) ∘ curve α) (curve' α) (Icc 0 1)) :
    Shape.map Φ (Shape.ofCurves comp curve) = Shape.ofCurves comp curve' := by
  have hd : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (Φ (comp α)) (curve α u) (deriv (curve α) u) = deriv (curve' α) u := fun α u hu =>
    ((hΦ _ _).hasFDerivAt.comp_hasDerivAt u (hc α u).hasDerivAt).deriv.symm.trans
      (Shape.deriv_eq_of_eqOn_unit ((hΦ _).comp (hc α)) (hc' α) (h α) hu)
  ext q
  constructor
  · rintro ⟨_, ⟨α, u, hu, a, ha, rfl⟩, rfl⟩
    refine ⟨α, u, hu, a, ha, ?_⟩
    dsimp only
    rw [map_smul, hd α u hu, ← h α hu]
    rfl
  · rintro ⟨α, u, hu, a, ha, rfl⟩
    refine ⟨_, ⟨α, u, hu, a, ha, rfl⟩, ?_⟩
    dsimp only
    rw [map_smul, hd α u hu, ← h α hu]
    rfl

variable {R : Type w} [CommRing R] {N : ℕ} {K K' : SphereLink}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} [Finite κ]
  {r η : ℝ} {c : κ → ℝ → ℝ → ℝ × ℂ}

/-- **Moving curves**: at the times of `[0, 1]` they are embedded over each component in the shell
outside the radius `r`, with the vector `I` nowhere tangent, and only the parameters in
`[η, 1 - η]` move. -/
structure Shape.IsCurveFamily (comp : κ → Fin m) (r η : ℝ) (c : κ → ℝ → ℝ → ℝ × ℂ) : Prop where
  /-- The curves depend smoothly on time and parameter. -/
  contDiff : ∀ α, ContDiff ℝ ∞ fun q : ℝ × ℝ => c α q.1 q.2
  /-- They stay in the closed shell. -/
  mem_Icc : ∀ α, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (c α s u).1 ∈ Icc r 1
  /-- Their moving points are in the open shell. -/
  mem_Ioo : ∀ α, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc η (1 - η), (c α s u).1 ∈ Ioo r 1
  /-- The vector `I` is not tangent. -/
  re_ne_zero : ∀ α, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (deriv (c α s) u).1 = 0 →
    (deriv (c α s) u).2.re ≠ 0
  /-- They are embedded and disjoint over each component. -/
  injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
    comp α = comp β → c α s u = c β s v → α = β ∧ u = v
  /-- The other parameters stand still. -/
  fixed : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc η (1 - η) → ∀ s s', c α s u = c α s' u

/-- **Embedded curves moving**: as for moving curves, but the vector `I` may be tangent as long as
the curves stay immersed. -/
structure Shape.IsEmbeddedFamily (comp : κ → Fin m) (r η : ℝ) (c : κ → ℝ → ℝ → ℝ × ℂ) : Prop where
  /-- The curves depend smoothly on time and parameter. -/
  contDiff : ∀ α, ContDiff ℝ ∞ fun q : ℝ × ℝ => c α q.1 q.2
  /-- They stay in the closed shell. -/
  mem_Icc : ∀ α, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (c α s u).1 ∈ Icc r 1
  /-- Their moving points are in the open shell. -/
  mem_Ioo : ∀ α, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc η (1 - η), (c α s u).1 ∈ Ioo r 1
  /-- They are immersed. -/
  deriv_ne_zero : ∀ α, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, deriv (c α s) u ≠ 0
  /-- They are embedded and disjoint over each component. -/
  injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
    comp α = comp β → c α s u = c β s v → α = β ∧ u = v
  /-- The other parameters stand still. -/
  fixed : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc η (1 - η) → ∀ s s', c α s u = c α s' u

omit [Finite κ] in
/-- Moving curves are embedded curves moving. -/
theorem Shape.IsCurveFamily.isEmbeddedFamily (h : Shape.IsCurveFamily comp r η c) :
    Shape.IsEmbeddedFamily comp r η c :=
  ⟨h.contDiff, h.mem_Icc, h.mem_Ioo,
    fun α s hs u hu h0 => h.re_ne_zero α s hs u hu (by rw [h0]; rfl) (by rw [h0]; rfl),
    h.injective, h.fixed⟩

/-- Small motions of the curves over one component extend to perturbations of the identity. -/
theorem Shape.IsEmbeddedFamily.exists_displacement (h : Shape.IsEmbeddedFamily comp r η c)
    (hr : r < 1)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (i : Fin m) :
    ∃ (G : ℝ → ℝ × ℂ → ℝ × ℂ) (C : Set (ℝ × ℂ)), ContDiff ℝ ∞ (uncurry G) ∧ (∀ x, G 0 x = 0) ∧
      IsCompact C ∧ C ⊆ Ioo r 1 ×ˢ univ ∧ (∀ q, ∀ x ∉ C, G q x = 0) ∧
      ∀ α, comp α = i → ∀ q, ∀ u ∈ Icc (0 : ℝ) 1,
        c α s₀ u + G q (c α s₀ u) = c α (s₀ + q) u := by
  classical
  have hcs : ∀ α, Continuous (c α s₀) := fun α =>
    (h.contDiff α).continuous.comp (continuous_const.prodMk continuous_id)
  let D : {α : κ // comp α = i} → Set ℝ := fun _ => Icc 0 1
  obtain ⟨g, hg, hg0, -, hgc, R, hR⟩ := IsotopyExtension.exists_displacement_field
    (∅ : Set (ℝ × ℂ)) D (fun α => c α.1) s₀ (fun α => h.contDiff α.1)
    (isCompact_iUnion fun α => isCompact_Icc.image (hcs α.1))
    (fun α u₀ hu₀ ε hε => by
      set Q : Set (ℝ × ℂ) := ⋃ β : {α : κ // comp α = i}, c β.1 s₀ ''
        (Icc 0 1 \ if β = α then ball u₀ ε else ∅)
      have hQ : IsCompact Q := isCompact_iUnion fun β => by
        refine (isCompact_Icc.diff ?_).image (hcs β.1)
        split_ifs
        exacts [isOpen_ball, isOpen_empty]
      refine ⟨Qᶜ, hQ.isClosed.isOpen_compl.mem_nhds fun hQ' => ?_, fun β v hv hU => ⟨v, ?_⟩⟩
      · obtain ⟨β, v, ⟨hv, hv'⟩, he⟩ := mem_iUnion.1 hQ'
        obtain ⟨e1, rfl⟩ := h.injective s₀ hs₀ β.1 α.1 v hv u₀ hu₀ (β.2.trans α.2.symm) he
        simp [Subtype.ext e1, hε] at hv'
      · have hv' : v ∈ if β = α then ball u₀ ε else ∅ := by
          by_contra hv'
          exact hU (mem_iUnion.2 ⟨β, v, ⟨hv, hv'⟩, rfl⟩)
        split_ifs at hv' with e
        · subst e
          exact ⟨by simpa [Real.dist_eq] using hv', fun _ => rfl⟩
        · exact hv'.elim)
    (fun α u hu => .inl ⟨h.deriv_ne_zero α.1 s₀ hs₀ u hu, by simp⟩)
  set P : Set ℝ := insert ((r + 1) / 2)
    (⋃ α : κ, (fun q : ℝ × ℝ => (c α q.1 q.2).1) '' (Icc 0 1 ×ˢ Icc η (1 - η)))
  have hP : IsCompact P := (isCompact_iUnion fun α =>
    (isCompact_Icc.prod isCompact_Icc).image (h.contDiff α).continuous.fst).insert _
  have hPsub : P ⊆ Ioo r 1 := by
    rintro x (rfl | hx)
    · constructor <;> linarith
    · obtain ⟨α, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact h.mem_Ioo α _ hq.1 _ hq.2
  have hne : P.Nonempty := ⟨_, mem_insert _ _⟩
  set a := sInf P
  set b := sSup P
  have ha : r < a := (hPsub (hP.sInf_mem hne)).1
  have hb : b < 1 := (hPsub (hP.sSup_mem hne)).2
  have hab : ∀ x ∈ P, a ≤ x ∧ x ≤ b :=
    fun x hx => ⟨csInf_le hP.bddBelow hx, le_csSup hP.bddAbove hx⟩
  set lam : ℝ → ℝ := fun x => Real.smoothTransition ((x - (r + a) / 2) / ((a - r) / 2)) *
    Real.smoothTransition (((b + 1) / 2 - x) / ((1 - b) / 2))
  have hlam : ContDiff ℝ ∞ lam :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  refine ⟨fun q x => lam x.1 • g (s₀ + q, x),
    Icc ((r + a) / 2) ((b + 1) / 2) ×ˢ closedBall (0 : ℂ) R,
    (hlam.comp (contDiff_fst.comp contDiff_snd)).smul
      (hg.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)),
    fun x => by simp [hg0], isCompact_Icc.prod (isCompact_closedBall _ _),
    fun x hx => ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, mem_univ _⟩, fun q x hx => ?_,
    fun α hα q u hu => ?_⟩
  · simp only [mem_prod, mem_closedBall_zero_iff, not_and_or, not_le] at hx
    rcases hx with hx | hx
    rcases not_and_or.1 hx with hx | hx
    · rw [not_le] at hx
      simp [lam, Real.smoothTransition.zero_of_nonpos
        (x := (x.1 - (r + a) / 2) / ((a - r) / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    · rw [not_le] at hx
      simp [lam, Real.smoothTransition.zero_of_nonpos
        (x := ((b + 1) / 2 - x.1) / ((1 - b) / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    · simp [hR _ x (hx.le.trans (norm_snd_le x))]
  · have hgc' : g (s₀ + q, c α s₀ u) = c α (s₀ + q) u - c α s₀ u := hgc (s₀ + q) ⟨α, hα⟩ u hu
    show c α s₀ u + lam (c α s₀ u).1 • g (s₀ + q, c α s₀ u) = _
    rw [hgc']
    by_cases hu' : u ∈ Icc η (1 - η)
    · obtain ⟨h1, h2⟩ := hab _ (mem_insert_of_mem _
        (mem_iUnion.2 ⟨α, (s₀, u), ⟨hs₀, hu'⟩, rfl⟩))
      simp only at h1 h2
      have e : lam (c α s₀ u).1 = 1 := by
        simp only [lam]
        rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
          Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), one_mul]
      rw [e, one_smul, add_sub_cancel]
    · rw [h.fixed α u hu hu' (s₀ + q) s₀, sub_self, smul_zero, add_zero]

/-- Diagrams swept at near times have equal maps. -/
theorem Theory.eventually_totalMap_eq_of_curveFamily (A : Theory.{v} R N) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : Shape.IsCurveFamily comp r η c) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 s₀, s ∈ Icc (0 : ℝ) 1 → ∀ D D' : Diagram (fun _ : Unit => K) K',
      (∀ x, (D.ball ()).toFun x = r • x) → (∀ x, (D'.ball ()).toFun x = r • x) →
      D.surface.HasShape T (Shape.ofCurves comp fun α => c α s₀) →
      D'.surface.HasShape T (Shape.ofCurves comp fun α => c α s) →
      A.totalMap D' = A.totalMap D := by
  choose G C hG hG0 hC hCO hGC hGc using h.isEmbeddedFamily.exists_displacement hr.2 hs₀
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    Manifold.eventually_nnnorm_fderiv_le (hG i) (hG0 i) (hC i) (hGC i) (η := 1 / 2) (by norm_num))
  filter_upwards [ball_mem_nhds s₀ hδ] with s hs hs01 D D' hb hb' hD hD'
  rw [Metric.mem_ball, Real.dist_eq] at hs
  set σ : ℝ → ℝ := fun t => Real.smoothTransition t * (s - s₀)
  have hσ : ∀ t, dist (σ t) 0 < δ := fun t => by
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one t)).trans_lt hs
  have hσ01 : ∀ t, s₀ + σ t ∈ Icc (0 : ℝ) 1 := fun t => by
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.2 h1) hs₀.1, mul_nonneg h0 hs01.1,
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs₀.2), mul_nonneg h0 (sub_nonneg.2 hs01.2)]
  let Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ := fun i t x => x + G i (σ t) x
  have hΦ : ∀ i, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (Φ i) := fun i =>
    Manifold.isSupportedFamily_add
      ((hG i).comp ((((Real.smoothTransition.contDiff.mul contDiff_const).comp contDiff_fst)).prodMk
        contDiff_snd))
      (fun x => by simp [σ, Real.smoothTransition.zero, hG0 i]) (hC i) (hCO i)
      (fun t x hx => hGC i _ x hx) fun t => hsmall (hσ t) i
  have hd : ∀ t α, Differentiable ℝ (c α t) := fun t α =>
    ((h.contDiff α).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hmap : ∀ t, Shape.map (fun i => Φ i t) (Shape.ofCurves comp fun α => c α s₀) =
      Shape.ofCurves comp fun α => c α (s₀ + σ t) := fun t =>
    Shape.map_ofCurves (fun i => ((hΦ i).contDiff t).differentiable (by simp)) (hd _) (hd _)
      fun α u hu => hGc (comp α) α rfl (σ t) u hu
  refine A.totalMap_eq_of_shapeMove D D' hr.1 hb hb' hD hD' hΦ ?_ ?_ ?_
  · rw [hmap 1, show s₀ + σ 1 = s by simp [σ, Real.smoothTransition.one]]
  · rintro i p v ⟨α, u, hu, a, -, e⟩
    obtain ⟨-, rfl, -⟩ := by simpa using e
    exact hr.1.trans_le (h.mem_Icc α s₀ hs₀ u hu).1
  · intro t _ i p v hp hv
    obtain ⟨α, u, hu, a, ha, e⟩ := (hmap t).le
      (show (i, Φ i t p, fderiv ℝ (Φ i t) p v) ∈
        Shape.map (fun i => Φ i t) (Shape.ofCurves comp fun α => c α s₀) from ⟨(i, p, v), hp, rfl⟩)
    simp only [Prod.mk.injEq] at e
    rw [e.2.2] at hv ⊢
    simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, ha.ne', false_or] at hv
    simp only [Prod.smul_snd, Complex.smul_re, smul_eq_mul]
    exact mul_ne_zero ha.ne' (h.re_ne_zero α _ (hσ01 t) u hu hv)

/-- **Moving curves keep the map.**  Diagrams swept by the curves at the times `0` and `1` have
equal maps, as soon as every time in between has a diagram. -/
theorem Theory.totalMap_eq_of_curveFamily (A : Theory.{v} R N) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : Shape.IsCurveFamily comp r η c)
    (hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ E : Diagram (fun _ : Unit => K) K',
      (∀ x, (E.ball ()).toFun x = r • x) ∧
        E.surface.HasShape T (Shape.ofCurves comp fun α => c α s))
    (D D' : Diagram (fun _ : Unit => K) K') (hb : ∀ x, (D.ball ()).toFun x = r • x)
    (hb' : ∀ x, (D'.ball ()).toFun x = r • x)
    (hD : D.surface.HasShape T (Shape.ofCurves comp fun α => c α 0))
    (hD' : D'.surface.HasShape T (Shape.ofCurves comp fun α => c α 1)) :
    A.totalMap D' = A.totalMap D := by
  choose E hEb hE using hex
  have loc := fun s (hs : s ∈ Icc (0 : ℝ) 1) =>
    A.eventually_totalMap_eq_of_curveFamily (K := K) (K' := K') (T := T) hr h hs
  let f : Icc (0 : ℝ) 1 → _ := fun s => A.totalMap (E s.1 s.2)
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun s => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (loc s.1 s.2)] with t ht
    exact ht t.2 _ _ (hEb _ _) (hEb _ _) (hE _ _) (hE _ _)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  rw [(loc 1 h1).self_of_nhds h1 (E 1 h1) D' (hEb _ _) hb' (hE _ _) hD',
    ← (loc 0 h0).self_of_nhds h0 D (E 0 h0) hb (hEb _ _) hD (hE _ _)]
  exact hf.apply_eq_of_preconnectedSpace ⟨1, h1⟩ ⟨0, h0⟩

end Lasagna

end
