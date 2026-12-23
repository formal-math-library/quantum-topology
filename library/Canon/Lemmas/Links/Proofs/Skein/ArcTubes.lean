import Canon.Bridge.Proofs.Skein.Marked.Tube

/-!
# Tubes about framed arcs

The arcs of a tangle over a compact oriented surface are pushed along a motion of the surface and
upwards, in two directions that form a frame with the velocity. This gives disjoint tubes about the
arcs. One of the two directions lies on the side of the framing and is upward at the ends, so the
arcs are the middle lines of ribbons with this framing.

## Main definitions and results

* `Published.Links.TangleTubes.IsFramedArc`: the arcs of tangles.
* `Published.Links.TangleTubes.SameSide`: two vectors on one side of a line.
* `Published.Links.TangleTubes.exists_isArcTubes`: the tubes.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Published.Links.TangleTubes

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}
  {d n : ℝ → V × ℝ} {γ : ℝ → F × ℝ}

/-- The points near the curve `γ` that a motion of the surface and changes of height reach from it,
with the coefficients `d` and `n`. -/
def tube (P : V × F → F) (d n : ℝ → V × ℝ) (γ : ℝ → F × ℝ) (z : ℝ × ℝ × ℝ) : F × ℝ :=
  pushMap P (z.2.1 • d z.1 + z.2.2 • n z.1, γ z.1)

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem tube_zero (hP : IsMotion P) (t : ℝ) : tube P d n γ (t, 0, 0) = γ t := by
  simp [tube, pushMap_zero hP]

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem contMDiffOn_tube (hP : IsMotion P) (hd : ContDiff ℝ ∞ d) (hn : ContDiff ℝ ∞ n)
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (tube P d n γ) tubeDom := by
  have hγ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ × ℝ => γ z.1) tubeDom :=
    hγ.comp contDiff_fst.contMDiff.contMDiffOn fun _ hz => hz.1
  exact (contMDiff_pushMap hP).comp_contMDiffOn (((contDiff_snd.fst.smul (hd.comp contDiff_fst)).add
    (contDiff_snd.snd.smul (hn.comp contDiff_fst))).contMDiff.contMDiffOn.prodMk hγ')

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of a push in a fixed direction. -/
theorem hasMFDerivAt_push (hP : IsMotion P) (z : F × ℝ) (c : V × ℝ) :
    ∃ L : ℝ →L[ℝ] Vec3, HasMFDerivAt 𝓘(ℝ) thickeningModel (fun s : ℝ => pushMap P (s • c, z)) 0 L ∧
      L 1 = (pushVec P z.1 c.1, c.2) := by
  have h1 : HasFDerivAt (fun s : ℝ => s • c) ((ContinuousLinearMap.id ℝ ℝ).smulRight c) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const _
  have h2 : MDifferentiableAt 𝓘(ℝ, V × ℝ) thickeningModel (fun c => pushMap P (c, z))
      ((0 : ℝ) • c) :=
    ((contMDiff_pushMap hP).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  refine ⟨_, HasMFDerivAt.comp (0 : ℝ) h2.hasMFDerivAt h1.hasMFDerivAt, ?_⟩
  rw [← mfderiv_pushMap_zero hP]
  show mfderiv 𝓘(ℝ, V × ℝ) thickeningModel (fun c => pushMap P (c, z)) ((0 : ℝ) • c)
    ((1 : ℝ) • c) = _
  rw [zero_smul, one_smul]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of a tube at the points of the curve. -/
theorem mfderivWithin_tube (hP : IsMotion P) (hd : ContDiff ℝ ∞ d) (hn : ContDiff ℝ ∞ n)
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (v : ℝ × ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (tube P d n γ) tubeDom (t, 0, 0) v : Vec3) =
      v.1 • arcVelocity γ t + v.2.1 • ((pushVec P (γ t).1 (d t).1, (d t).2) : Vec3) +
        v.2.2 • ((pushVec P (γ t).1 (n t).1, (n t).2) : Vec3) := by
  set D : ℝ × ℝ × ℝ →L[ℝ] Vec3 :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (tube P d n γ) tubeDom (t, 0, 0)
  have ht' : ((t, 0, 0) : ℝ × ℝ × ℝ) ∈ tubeDom := ⟨ht, trivial⟩
  have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (tube P d n γ) tubeDom (t, 0, 0) D :=
    ((contMDiffOn_tube hP hd hn hγ _ ht').mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
  -- along a curve of parameters
  have key : ∀ {f : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} {x : ℝ} {w : ℝ × ℝ × ℝ} {L : ℝ →L[ℝ] Vec3},
      HasDerivWithinAt f w s x → MapsTo f s tubeDom → f x = (t, 0, 0) →
      UniqueDiffWithinAt ℝ s x → HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (tube P d n γ ∘ f) s x L →
      D w = L 1 := by
    intro f s x w L hf hm hx hs hL
    rw [← hx] at hD
    have h := HasMFDerivWithinAt.comp x hD hf.hasFDerivWithinAt.hasMFDerivWithinAt hm
    have e := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs).eq h hL
    rw [← e]
    show D w = D ((1 : ℝ) • w)
    rw [one_smul]
  have h1 : D (1, 0, 0) = arcVelocity γ t := by
    refine key (f := fun u => (u, 0, 0)) (x := t) (s := Icc 0 1)
      ((hasDerivAt_id t).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
        (hasDerivAt_const t (0 : ℝ)))).hasDerivWithinAt (fun u hu => ⟨hu, trivial⟩) rfl
      (uniqueDiffOn_Icc zero_lt_one t ht) ?_
    rw [show tube P d n γ ∘ (fun u : ℝ => (u, (0 : ℝ), (0 : ℝ))) = γ from
      funext fun u => tube_zero hP u]
    exact ((hγ t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 : D (0, 1, 0) = ((pushVec P (γ t).1 (d t).1, (d t).2) : Vec3) := by
    obtain ⟨L, hL, hL1⟩ := hasMFDerivAt_push hP (γ t) (d t)
    rw [← hL1]
    refine key (f := fun s => (t, s, 0)) (x := 0) (s := univ)
      ((hasDerivAt_const 0 t).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk
        (hasDerivAt_const 0 (0 : ℝ)))).hasDerivWithinAt (fun u _ => ⟨ht, trivial⟩) rfl
      uniqueDiffWithinAt_univ ?_
    rw [show tube P d n γ ∘ (fun s : ℝ => (t, s, (0 : ℝ))) = fun s => pushMap P (s • d t, γ t) from
      funext fun s => by simp [tube]]
    exact hL.hasMFDerivWithinAt
  have h3 : D (0, 0, 1) = ((pushVec P (γ t).1 (n t).1, (n t).2) : Vec3) := by
    obtain ⟨L, hL, hL1⟩ := hasMFDerivAt_push hP (γ t) (n t)
    rw [← hL1]
    refine key (f := fun s => (t, 0, s)) (x := 0) (s := univ)
      ((hasDerivAt_const 0 t).prodMk ((hasDerivAt_const 0 (0 : ℝ)).prodMk
        (hasDerivAt_id (0 : ℝ)))).hasDerivWithinAt (fun u _ => ⟨ht, trivial⟩) rfl
      uniqueDiffWithinAt_univ ?_
    rw [show tube P d n γ ∘ (fun s : ℝ => (t, (0 : ℝ), s)) = fun s => pushMap P (s • n t, γ t) from
      funext fun s => by simp [tube]]
    exact hL.hasMFDerivWithinAt
  have e : v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) := by simp
  rw [← h1, ← h2, ← h3, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← e]
  rfl

/-- One of the framed arcs of a tangle over a surface: it is smooth, its ends are its points over
the boundary, which it meets transversally, and its framing is nowhere tangent and upward at the
ends. -/
structure IsFramedArc (A : ℝ → FramedPoint F) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ A (Icc 0 1)
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (A t).proj.1
  boundary : ∀ b, (𝓡∂ 2).IsBoundaryPoint (A (endTime b)).proj.1
  transverse : ∀ b, (arcVelocity (fun u => (A u).proj) (endTime b)).1 0 ≠ 0
  independent : ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcVelocity (fun u => (A u).proj) t, (A t).vector]
  vertical : ∀ b, ∃ k > (0 : ℝ), (A (endTime b)).vector = (0, k)

variable (o : ManifoldOrientation (𝓡∂ 2) F) {A : ℝ → FramedPoint F}

/-- Coefficients whose velocities lie on the side of the framing of an arc, with respect to a given
transversal direction, and are upward at the ends. -/
theorem exists_ribbonCoeff (hP : IsMotion P) (hspan : ∀ x, IsSpanningAt P x) (hA : IsFramedArc A)
    (hn : ContDiff ℝ ∞ n)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (A t).proj.1 (arcVelocity (fun u => (A u).proj) t)
      (pushVec P (A t).proj.1 (n t).1, (n t).2) (A t).vector) :
    ∃ d : ℝ → V × ℝ, ContDiff ℝ ∞ d ∧ (∀ b, (d (endTime b)).1 = 0 ∧ 0 < (d (endTime b)).2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (A t).proj.1 (arcVelocity (fun u => (A u).proj) t)
        (pushVec P (A t).proj.1 (n t).1, (n t).2) (pushVec P (A t).proj.1 (d t).1, (d t).2) := by
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun u => (A u).proj) (Icc 0 1) :=
    (Bundle.contMDiff_proj _).comp_contMDiffOn hA.smooth
  have hvel := (contMDiffOn_arcVelocityField hγ).continuousOn
  set B : ℝ → V × ℝ → ℝ := fun t c => vol o (A t).proj.1 (arcVelocity (fun u => (A u).proj) t)
    (pushVec P (A t).proj.1 (n t).1, (n t).2) (pushVec P (A t).proj.1 c.1, c.2)
  have hB : ∀ t c c' (α β : ℝ), B t (α • c + β • c') = α * B t c + β * B t c' := by
    intro t c c' α β
    have e : ((pushVec P (A t).proj.1 (α • c + β • c').1, (α • c + β • c').2) : Vec3) =
        α • (pushVec P (A t).proj.1 c.1, c.2) + β • (pushVec P (A t).proj.1 c'.1, c'.2) := by
      ext <;> simp
    show vol o _ _ _ _ = _
    rw [e, vol_add_right, vol_smul_right, vol_smul_right]
  set C : ℝ → Set (V × ℝ) := fun t =>
    {c | (t ∈ Icc (0 : ℝ) 1 → 0 < B t c) ∧ (t = 0 ∨ t = 1 → c.1 = 0 ∧ 0 < c.2)}
  have hconv : ∀ {x y α β : ℝ}, 0 < x → 0 < y → 0 ≤ α → 0 ≤ β → α + β = 1 →
      0 < α * x + β * y := by
    intro x y α β hx hy hα hβ h
    rcases hα.eq_or_lt with rfl | hα'
    · rw [zero_add] at h
      simpa [h] using hy
    · nlinarith [mul_pos hα' hx, mul_nonneg hβ hy.le]
  have hC : ∀ t, Convex ℝ (C t) := fun t c hc c' hc' α β hα hβ hαβ =>
    ⟨fun ht => hB t c c' α β ▸ hconv (hc.1 ht) (hc'.1 ht) hα hβ hαβ, fun ht =>
      ⟨by simp [(hc.2 ht).1, (hc'.2 ht).1], hconv (hc.2 ht).2 (hc'.2 ht).2 hα hβ hαβ⟩⟩
  have hlift : Continuous fun z : (F × ℝ) × (V × ℝ) => liftVec P z.1 z.2 :=
    (contMDiff_liftVec hP).continuous
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, 0 < B t c →
      ∀ᶠ y in 𝓝 t, y ∈ Icc (0 : ℝ) 1 → 0 < B y c := fun t ht c hc => by
    have h1 : ContinuousOn (fun y => liftVec P (A y).proj (n y)) (Icc 0 1) :=
      hlift.comp_continuousOn (hγ.continuousOn.prodMk hn.continuous.continuousOn)
    have h2 : ContinuousOn (fun y => liftVec P (A y).proj c) (Icc 0 1) :=
      hlift.comp_continuousOn (hγ.continuousOn.prodMk (continuousOn_const (c := c)))
    have h3 := eventually_vol_pos o
      (A := fun y => (⟨(A y).proj, arcVelocity (fun u => (A u).proj) y⟩ : FramedPoint F))
      (B := fun y => liftVec P (A y).proj (n y)) (C := fun y => liftVec P (A y).proj c)
      (hvel t ht) (h1 t ht) (h2 t ht) (fun _ _ => rfl) (fun _ _ => rfl) hc
    exact eventually_nhdsWithin_iff.1 h3
  suffices hloc : ∀ t, ∃ c, ∀ᶠ y in 𝓝 t, c ∈ C y by
    obtain ⟨d, hd, hdC⟩ := exists_contDiff_selection hC hloc
    exact ⟨d, hd, fun b => (hdC _).2 (by cases b <;> simp [endTime]), fun t ht => (hdC t).1 ht⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with y hy
    exact ⟨fun h => absurd h hy, fun h => absurd (by
      rcases h with rfl | rfl <;> simp : y ∈ Icc (0 : ℝ) 1) hy⟩
  by_cases hte : t = 0 ∨ t = 1
  · obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
      rcases hte with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨k, hk, hw⟩ := hA.vertical b
    have h := hpos _ ht
    rw [hw] at h
    have h0 : 0 < B (endTime b) (0, k) := by simpa [B] using h
    exact ⟨(0, k), (hopen _ ht _ h0).mono fun y hy => ⟨hy, fun _ => ⟨rfl, hk⟩⟩⟩
  · have hti : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1.lt_of_ne fun e => hte (.inl e.symm), ht.2.lt_of_ne fun e => hte (.inr e)⟩
    obtain ⟨v, hv⟩ := (hspan (A t).proj.1).1 (hA.interior t hti) (A t).vector.1
    have h0 : 0 < B t (v, (A t).vector.2) := by
      simp only [B, hv]
      exact hpos t ht
    refine ⟨(v, (A t).vector.2), ?_⟩
    filter_upwards [hopen t ht _ h0, isOpen_Ioo.mem_nhds hti] with y hy hy'
    exact ⟨hy, fun h => by rcases h with rfl | rfl <;> simp at hy'⟩

/-- The vectors `w` and `d` lie on one side of the line of `v`: no combination of them with
non-negative coefficients, not both zero, lies on this line. -/
def SameSide (v w d : Vec3) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → LinearIndependent ℝ ![v, a • w + b • d]

/-- Rescaling the second vector keeps it on the same side. -/
theorem SameSide.smul {v w d : Vec3} (h : SameSide v w d) {r : ℝ} (hr : 0 < r) :
    SameSide v w (r • d) := fun a b ha hb hab => by
  rw [smul_smul]
  refine h a (b * r) ha (by positivity) ?_
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab ⊢
    positivity
  · positivity

/-- A vector off a line lies on the same side of it as itself. -/
theorem sameSide_self {v w : Vec3} (h : LinearIndependent ℝ ![v, w]) : SameSide v w w :=
  fun a b _ _ hab => by
    rw [← add_smul]
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    rw [smul_smul] at hst
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ hst
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hab.ne'⟩

/-- The maps `T i` are tubes about the framed arcs `A i`, with middle line `A i`: they meet the
boundary only at the ends of the arcs, where their ribbons are upward; the ribbons leave the arcs on
the side of the framing, and the thin tubes are disjoint and embedded. -/
structure IsArcTubes {m : ℕ} (A : Fin m → ℝ → FramedPoint F) (T : Fin m → ℝ × ℝ × ℝ → F × ℝ) :
    Prop where
  continuousOn : ∀ i, ContinuousOn (T i) tubeDom
  core : ∀ i t, T i (t, 0, 0) = (A i t).proj
  boundary : ∀ i z, (𝓡∂ 2).IsBoundaryPoint (T i z).1 ↔ (𝓡∂ 2).IsBoundaryPoint (A i z.1).proj.1
  upward : ∀ i b, ∃ c > (0 : ℝ), ∀ s, T i (endTime b, s, 0) =
    ((A i (endTime b)).proj.1, (A i (endTime b)).proj.2 + s * c)
  framed : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ L : ℝ →L[ℝ] Vec3,
    HasMFDerivAt 𝓘(ℝ) thickeningModel (fun s => T i (t, s, 0)) 0 L ∧
      SameSide (arcVelocity (fun u => (A i u).proj) t) (A i t).vector (L 1)
  injective : ∃ η > (0 : ℝ), ∀ i j, ∀ z ∈ tubeDom, ∀ z' ∈ tubeDom, |z.2.1| ≤ η → |z.2.2| ≤ η →
    |z'.2.1| ≤ η → |z'.2.2| ≤ η → T i z = T j z' → i = j ∧ z = z'

include o in
/-- **Tubes about the arcs of a tangle** over a compact oriented surface. -/
theorem exists_isArcTubes [CompactSpace F] [T2Space F] {m : ℕ} {A : Fin m → ℝ → FramedPoint F}
    (hA : ∀ i, IsFramedArc (A i)) (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (A i s).proj = (A j t).proj → i = j ∧ s = t) : ∃ T, IsArcTubes A T := by
  obtain ⟨N, P, hP, hspan⟩ := exists_spanning_motion o
  choose n hn hn0 hnpos using fun i => exists_acrossCoeff o hP hspan (hA i).smooth (hA i).interior
    (hA i).boundary (hA i).transverse (hA i).independent (hA i).vertical
  choose d hd hd0 hdpos using fun i => exists_ribbonCoeff o hP hspan (hA i) (hn i) (hnpos i)
  have hγ : ∀ i, ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun u => (A i u).proj) (Icc 0 1) := fun i =>
    (Bundle.contMDiff_proj _).comp_contMDiffOn (hA i).smooth
  set T : Fin m → ℝ × ℝ × ℝ → F × ℝ := fun i => tube P (d i) (n i) fun u => (A i u).proj
  have hT : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (T i) tubeDom := fun i =>
    contMDiffOn_tube hP (hd i) (hn i) (hγ i)
  have hT0 : ∀ i t, T i (t, 0, 0) = (A i t).proj := fun i t => tube_zero hP t
  refine ⟨T, fun i => (hT i).continuousOn, hT0, fun i z => hP.isBoundaryPoint_iff _ _,
    fun i b => ⟨(d i (endTime b)).2, (hd0 i b).2, fun s => ?_⟩, fun i t ht => ?_, ?_⟩
  · simp [T, tube, pushMap, (hd0 i b).1, hP.zero]
  · obtain ⟨L, hL, hL1⟩ := hasMFDerivAt_push hP (A i t).proj (d i t)
    refine ⟨L, ?_, fun a b ha hb hab => ?_⟩
    · rw [show (fun s => T i (t, s, 0)) = fun s => pushMap P (s • d i t, (A i t).proj) from
        funext fun s => by simp [T, tube]]
      exact hL
    · have h3 : 0 < vol o (A i t).proj.1 (arcVelocity (fun u => (A i u).proj) t)
          (pushVec P (A i t).proj.1 (n i t).1, (n i t).2) (a • (A i t).vector + b • L 1) := by
        rw [vol_add_right, vol_smul_right, vol_smul_right, hL1]
        rcases ha.eq_or_lt with rfl | h
        · rw [zero_add] at hab
          rw [zero_mul, zero_add]
          exact mul_pos hab (hdpos i t ht)
        · exact add_pos_of_pos_of_nonneg (mul_pos h (hnpos i t ht))
            (mul_nonneg hb (hdpos i t ht).le)
      have h4 := (linearIndependent_of_vol_ne_zero o h3.ne').comp ![0, 2] (by decide)
      convert h4 using 1
      funext k
      fin_cases k <;> rfl
  · have himm : ∀ i, ∀ x : ℝ × (ℝ × ℝ × ℝ), x.2.1 ∈ Icc (0 : ℝ) 1 → x.2.2 = 0 →
        Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel (T i) tubeDom x.2) := by
      rintro i ⟨u, t, y⟩ ht (rfl : y = 0)
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' := (mfderivWithin_tube hP (hd i) (hn i) (hγ i) ht v).symm.trans hv
      have hl := linearIndependent_of_vol_ne_zero o (hdpos i t ht).ne'
      have h := Fintype.linearIndependent_iff.1 hl ![v.1, v.2.2, v.2.1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [add_right_comm]
        exact hv')
      exact Prod.ext (h 0) (Prod.ext (h 2) (h 1))
    obtain ⟨ε, hε, hεinj⟩ := _root_.Skein.KRel.exists_pos_forall_eq_slice_prod (m := m)
      (Φ := fun i (x : ℝ × (ℝ × ℝ × ℝ)) => T i x.2)
      uniqueDiffOn_tubeDom ((convex_Icc 0 1).prod convex_univ)
      (fun i => (hT i).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2)
      (K := {0} ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)))
      (isCompact_singleton.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
      (fun x hx => ⟨trivial, hx.2.1, trivial⟩)
      (h := fun x => |x.2.2.1| + |x.2.2.2|)
      (continuous_snd.snd.fst.abs.add continuous_snd.snd.snd.abs)
      (by
        rintro i j ⟨u, t, a, b⟩ ⟨-, ht, -⟩ ⟨u', t', a', b'⟩ ⟨-, ht', -⟩ h h' (rfl : u = u') e
        have z : ∀ p q : ℝ, |p| + |q| ≤ 0 → p = 0 ∧ q = 0 := fun p q hpq =>
          ⟨abs_nonpos_iff.1 (by linarith [abs_nonneg q]),
            abs_nonpos_iff.1 (by linarith [abs_nonneg p])⟩
        obtain ⟨rfl, rfl⟩ := z a b h
        obtain ⟨rfl, rfl⟩ := z a' b' h'
        simp only [hT0] at e
        obtain ⟨rfl, rfl⟩ := hinj i j t ht t' ht' e
        exact ⟨rfl, rfl⟩)
      (by
        rintro i ⟨u, t, a, b⟩ ⟨-, ht, -⟩ h
        refine himm i _ ht ?_
        exact Prod.ext (abs_nonpos_iff.1 (by linarith [abs_nonneg b, h]))
          (abs_nonpos_iff.1 (by linarith [abs_nonneg a, h])))
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, ?_⟩
    intro i j z hz z' hz' h1 h2 h1' h2' e
    have hK : ∀ w : ℝ × ℝ × ℝ, w ∈ tubeDom → |w.2.1| ≤ min (ε / 2) 1 → |w.2.2| ≤ min (ε / 2) 1 →
        ((0 : ℝ), w) ∈ ({0} : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)) :=
      fun w hw ha hb => ⟨rfl, hw.1, abs_le.1 (ha.trans (min_le_right _ _)),
        abs_le.1 (hb.trans (min_le_right _ _))⟩
    have hs : min (ε / 2) 1 + min (ε / 2) 1 ≤ ε := by linarith [min_le_left (ε / 2) 1]
    obtain ⟨h, h'⟩ := hεinj i j _ (hK z hz h1 h2) _ (hK z' hz' h1' h2')
      ((add_le_add h1 h2).trans hs) ((add_le_add h1' h2').trans hs) rfl e
    exact ⟨h, congrArg Prod.snd h'⟩

end Published.Links.TangleTubes
