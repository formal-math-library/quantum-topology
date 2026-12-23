/-
The transport of a marking round its curve is a half turn.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.AbelianLift
import Canon.Lemmas.GaugeAnalysis.Irreducible.LocalCocycle
import Mathlib.Analysis.Convex.Contractible

/-!
# The meridian of the curve of a marking

Off the curve, where a parallel section does not vanish, the cocycle of a marking has a transport
along paths.  In a product neighbourhood of a point of the curve the complement of the curve is
covered by two slit halves with contractible pieces, on each of which the transport has a
potential whose squares are the changes to one frame.  The two potentials cannot agree, as the
marking does not extend across the curve, so round a small circle the transport is a half turn.

## Main results

* `GaugeAnalysis.FlatSection.exists_transport`: the transport and its potentials.
* `GaugeAnalysis.FlatSection.transport_meridian`: round a small meridian it is a half turn.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter Metric InstantonWeb FloerAnalysis

/-- Over a simply connected space an additive invariant of paths has a potential. -/
theorem exists_potential_of_simplyConnected {X : Type*} [TopologicalSpace X] {G : Type*}
    [AddCommGroup G] {Θ : ∀ ⦃x y : X⦄, Path x y → G} (hΘ : IsPathInvariant Θ) {T : Type*}
    [TopologicalSpace T] [SimplyConnectedSpace T] {f : T → X} (hf : Continuous f) :
    ∃ a : T → G, ∀ (x y : T) (p : Path x y), Θ (p.map hf) = a y - a x := by
  have hne : Nonempty T := PathConnectedSpace.nonempty
  obtain ⟨b⟩ := hne
  refine ⟨fun x => Θ ((PathConnectedSpace.somePath b x).map hf), fun x y p => ?_⟩
  have h := hΘ.homotopic ((SimplyConnectedSpace.paths_homotopic
    ((PathConnectedSpace.somePath b x).trans p) (PathConnectedSpace.somePath b y)).map ⟨f, hf⟩)
  rw [Path.map_trans, hΘ.trans] at h
  exact eq_sub_of_add_eq' h

/-- The three arcs of a loop through two potentials. -/
theorem arcs_sum {G : Type*} [AddCommGroup G] (z t₁ t₂ b₁ b₂ : G) :
    t₁ - z + (b₂ - t₂) + (z - b₁) = b₂ - b₁ - (t₂ - t₁) := by
  abel

/-- Every element of the additive circle is twice another. -/
theorem exists_two_nsmul_eq (d : Additive Circle) : ∃ e : Additive Circle, 2 • e = d := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective d.toMul
  refine ⟨Additive.ofMul (Circle.exp (t / 2)), Additive.toMul.injective ?_⟩
  rw [two_nsmul, toMul_add, toMul_ofMul, ← Circle.exp_add, add_halves, ht]

/-- The only non-zero element of order two of the additive circle is the half turn. -/
theorem eq_half_turn {d : Additive Circle} (h : 2 • d = 0) (hd : d ≠ 0) :
    d = Additive.ofMul (Circle.exp π) := by
  have h2 : d.toMul * d.toMul = 1 := by rw [← toMul_add, ← two_nsmul, h, toMul_zero]
  have h3 : (d.toMul : ℂ) * d.toMul = 1 * 1 := by rw [← Circle.coe_mul, h2, Circle.coe_one, one_mul]
  rcases mul_self_eq_mul_self_iff.1 h3 with e | e
  · refine absurd (Additive.toMul.injective (Circle.ext ?_)) hd
    rw [e, toMul_zero, Circle.coe_one]
  · refine Additive.toMul.injective (Circle.ext ?_)
    rw [e, toMul_ofMul, Circle.coe_exp, Complex.exp_pi_mul_I]

/-! ### Slit halves of a box -/

/-- The box `(-δ, δ) × D(δ)`. -/
def modelBox (δ : ℝ) : Set (ℝ × ℂ) := Ioo (-δ) δ ×ˢ ball (0 : ℂ) δ

/-- The box without the half `s • z ≤ 0` of the real diameters. -/
def slitBox (δ s : ℝ) : Set (ℝ × ℂ) :=
  {p | p ∈ modelBox δ ∧ (p.2.im ≠ 0 ∨ 0 < s * p.2.re)}

/-- The box is open. -/
theorem isOpen_modelBox (δ : ℝ) : IsOpen (modelBox δ) := isOpen_Ioo.prod isOpen_ball

/-- A slit half is open. -/
theorem isOpen_slitBox (δ s : ℝ) : IsOpen (slitBox δ s) :=
  (isOpen_modelBox δ).inter
    ((isOpen_ne_fun (Complex.continuous_im.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const
        (continuous_const.mul (Complex.continuous_re.comp continuous_snd))))

/-- The axis misses the slit halves. -/
theorem snd_ne_zero_of_mem_slitBox {δ s : ℝ} {p : ℝ × ℂ} (hp : p ∈ slitBox δ s) : p.2 ≠ 0 := by
  intro h
  simpa [h] using hp.2

/-- A slit half is star shaped. -/
theorem starConvex_slitBox {δ r : ℝ} (hr : 0 < r) (hrδ : r < δ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    StarConvex ℝ ((0 : ℝ), ((s * r : ℝ) : ℂ)) (slitBox δ s) ∧
      ((0 : ℝ), ((s * r : ℝ) : ℂ)) ∈ slitBox δ s := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hbox : ((0 : ℝ), ((s * r : ℝ) : ℂ)) ∈ modelBox δ := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      show |s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul, abs_of_pos hr]
    exact hrδ
  refine ⟨fun p hp a b ha hb hab => ?_, hbox, Or.inr ?_⟩
  · refine ⟨((convex_Ioo (-δ) δ).prod (convex_ball (0 : ℂ) δ)) hbox hp.1 ha hb hab, ?_⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · right
      simp [show a = 1 by linarith, ← mul_assoc, hss, hr]
    · by_cases hi : p.2.im = 0
      · right
        have h := hp.2.resolve_left (not_not_intro hi)
        have e : s * (a • ((0 : ℝ), ((s * r : ℝ) : ℂ)) + b • p).2.re =
            a * r + b * (s * p.2.re) := by
          simp
          linear_combination a * r * hss
        rw [e]
        nlinarith [mul_pos (lt_of_le_of_ne hb hb0.symm) h]
      · left
        simpa [hb0] using hi
  · simp [← mul_assoc, hss, hr]

/-- Off the axis the box is covered by the two slit halves. -/
theorem mem_slitBox_or {δ : ℝ} {p : ℝ × ℂ} (hp : p ∈ modelBox δ) (h : p.2 ≠ 0) :
    p ∈ slitBox δ 1 ∨ p ∈ slitBox δ (-1) := by
  by_cases hi : p.2.im = 0
  · rcases lt_trichotomy p.2.re 0 with hr | hr | hr
    · exact Or.inr ⟨hp, Or.inr (by linarith)⟩
    · exact absurd (Complex.ext hr hi) h
    · exact Or.inl ⟨hp, Or.inr (by linarith)⟩
  · exact Or.inl ⟨hp, Or.inl hi⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {w : Set M} {c : MarkedConnection A univ w}

namespace FlatSection

variable (σ : FlatSection c)

/-- The part of the support off the curve. -/
def offCurve : TopologicalSpace.Opens M :=
  ⟨σ.support ∩ wᶜ, σ.isOpen_support.inter (isOpen_compl_curve c)⟩

/-- The cocycle of the marking has a transport along paths, with a potential in each frame. -/
theorem exists_transport :
    ∃ (Θ : ∀ ⦃x y : σ.offCurve⦄, Path x y → Additive Circle)
      (χ : σ.PieceFrame → σ.offCurve → Additive Circle), IsPathInvariant Θ ∧
      (∀ a b : σ.PieceFrame, ∀ x : σ.offCurve, (x : M) ∈ frameSet a.frame →
        (x : M) ∈ frameSet b.frame → χ b x = χ a x + change b a x) ∧
      ∀ (a : σ.PieceFrame) (x y : σ.offCurve) (p : Path x y),
        (∀ t, (p t : M) ∈ frameSet a.frame) → Θ p = χ a y - χ a x := by
  have hcov : ∀ x : σ.offCurve, ∃ a : σ.PieceFrame,
      x ∈ (Subtype.val : σ.offCurve → M) ⁻¹' frameSet a.frame := fun x => by
    obtain ⟨p, hp, y, hy, he⟩ := c.spin.exists_piece x.1 ⟨trivial, by simpa using x.2.2⟩
    obtain ⟨k, hk, hky⟩ := exists_pieceFrame hp hy (σ := σ) (he ▸ x.2.1)
    exact ⟨k, y, hky, by rw [k.index_eq, hk, he]⟩
  have hloc : ∀ a b : σ.PieceFrame, IsLocallyConstant
      (((Subtype.val : σ.offCurve → M) ⁻¹' frameSet a.frame ∩
        (Subtype.val : σ.offCurve → M) ⁻¹' frameSet b.frame).domRestrict
          fun x => change a b x.1) := fun a b => by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    exact (continuous_subtype_val.comp continuous_subtype_val).continuousAt.eventually
      (eventually_change_eq x.2.1 x.2.2)
  obtain ⟨Θ, χ, hΘ, hχ, hp⟩ := exists_pathInvariant_of_cocycle (X := σ.offCurve)
    (g := fun a b x => change a b x.1)
    (fun a => (isOpen_frameSet _).preimage continuous_subtype_val) hcov hloc
    fun a b d x hx => change_comp hx.1.1 hx.1.2 hx.2
  exact ⟨Θ, χ, hΘ, fun a b x ha hb => hχ a b x ⟨ha, hb⟩, hp⟩

variable {σ}

/-- **Round a small meridian the transport is a half turn.**  The box is a product neighbourhood
of a point of the curve, inside the support and inside one frame, with the curve as its axis. -/
theorem transport_meridian {Θ : ∀ ⦃x y : σ.offCurve⦄, Path x y → Additive Circle}
    {χ : σ.PieceFrame → σ.offCurve → Additive Circle} (hΘ : IsPathInvariant Θ)
    (hχ : ∀ a b : σ.PieceFrame, ∀ x : σ.offCurve, (x : M) ∈ frameSet a.frame →
      (x : M) ∈ frameSet b.frame → χ b x = χ a x + change b a x)
    (hp : ∀ (a : σ.PieceFrame) (x y : σ.offCurve) (p : Path x y),
      (∀ t, (p t : M) ∈ frameSet a.frame) → Θ p = χ a y - χ a x)
    (Ψ : OpenPartialHomeomorph M (ℝ × ℂ)) {δ : ℝ} (hδ : modelBox δ ⊆ Ψ.target)
    (hsupp : Ψ.symm '' modelBox δ ⊆ σ.support) {k₀ : σ.Frame}
    (hk₀ : Ψ.symm '' modelBox δ ⊆ frameSet k₀)
    (haxis : ∀ p ∈ modelBox δ, Ψ.symm p ∈ w ↔ p.2 = 0) {r : ℝ} (hr : 0 < r) (hrδ : r < δ)
    {cv : Circle → σ.offCurve} (hcv : Continuous cv)
    (hcvΨ : ∀ z : Circle, (cv z : M) = Ψ.symm (0, r * (z : ℂ))) :
    Θ (curvePath cv hcv 0 (2 * π)) = Additive.ofMul (Circle.exp π) := by
  classical
  set N : Set M := Ψ.symm '' modelBox δ with hN
  have hNo : IsOpen N := Ψ.isOpen_image_symm_of_subset_target (isOpen_modelBox δ) hδ
  have hoff : ∀ p ∈ modelBox δ, p.2 ≠ 0 → Ψ.symm p ∈ σ.offCurve := fun p hpB hp0 =>
    ⟨hsupp (mem_image_of_mem _ hpB), fun hw => hp0 ((haxis p hpB).1 hw)⟩
  -- a point of the box off the axis
  have hpt : ∀ {p}, p ∈ modelBox δ → p.2 ≠ 0 → ∃ b : σ.PieceFrame, Ψ.symm p ∈ frameSet b.frame :=
    fun {p} hpB hp0 => by
      obtain ⟨q, hq, y, hy, he⟩ :=
        c.spin.exists_piece (Ψ.symm p) ⟨trivial, by simpa using (hoff p hpB hp0).2⟩
      obtain ⟨b, hb, hby⟩ := exists_pieceFrame hq hy (σ := σ) (he ▸ (hoff p hpB hp0).1)
      exact ⟨b, y, hby, by rw [b.index_eq, hb, he]⟩
  set ι : ∀ s, slitBox δ s → σ.offCurve := fun s p =>
    ⟨Ψ.symm p.1, hoff p.1 p.2.1 (snd_ne_zero_of_mem_slitBox p.2)⟩ with hι
  have hιc : ∀ s, Continuous (ι s) := fun s => Continuous.subtype_mk
    (Ψ.continuousOn_symm.comp_continuous continuous_subtype_val fun p => hδ p.2.1) _
  -- the normalised potential on a slit half
  have hhalf : ∀ s, s = 1 ∨ s = -1 → ∃ a : slitBox δ s → Additive Circle,
      (∀ (x y : slitBox δ s) (p : Path x y), Θ (p.map (hιc s)) = a y - a x) ∧
      ∀ (x : slitBox δ s) (b : σ.PieceFrame), (ι s x : M) ∈ frameSet b.frame →
        2 • (χ b (ι s x) - a x) = squareChange b.frame k₀ (ι s x) ∧
        ∀ᶠ y in 𝓝 x, χ b (ι s y) - a y = χ b (ι s x) - a x := by
    intro s hs
    obtain ⟨hstar, hmem⟩ := starConvex_slitBox hr hrδ hs
    have : ContractibleSpace (slitBox δ s) := hstar.contractibleSpace ⟨_, hmem⟩
    obtain ⟨a, ha⟩ := exists_potential_of_simplyConnected hΘ (hιc s)
    have hlc : ∀ (x : slitBox δ s) (b : σ.PieceFrame), (ι s x : M) ∈ frameSet b.frame →
        ∀ᶠ y in 𝓝 x, χ b (ι s y) - a y = χ b (ι s x) - a x := by
      intro x b hb
      have hW : slitBox δ s ∩ (modelBox δ ∩ Ψ.symm ⁻¹' frameSet b.frame) ∈ 𝓝 x.1 :=
        inter_mem ((isOpen_slitBox δ s).mem_nhds x.2) (((Ψ.continuousOn_symm.mono
          hδ).isOpen_inter_preimage (isOpen_modelBox δ) (isOpen_frameSet _)).mem_nhds ⟨x.2.1, hb⟩)
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hW
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds x.1 hρ)]
        with y hy
      have hseg : ∀ t : unitInterval, Path.segment x.1 y.1 t ∈ ball x.1 ρ := fun t => by
        rw [Path.segment_apply]
        exact (convex_ball x.1 ρ).segment_subset (mem_ball_self hρ) hy
          (segment_eq_image_lineMap ℝ x.1 y.1 ▸ ⟨t.1, t.2, rfl⟩)
      let P : Path x y :=
        { toFun := fun t => ⟨Path.segment x.1 y.1 t, (hball (hseg t)).1⟩
          continuous_toFun := Continuous.subtype_mk (Path.segment x.1 y.1).continuous _
          source' := Subtype.ext (Path.segment x.1 y.1).source
          target' := Subtype.ext (Path.segment x.1 y.1).target }
      have h1 := ha x y P
      rw [hp b _ _ (P.map (hιc s)) fun t => (hball (hseg t)).2.2] at h1
      exact sub_eq_sub_iff_sub_eq_sub.1 h1
    set D : slitBox δ s → Additive Circle := fun x =>
      2 • (χ (Classical.choose (hpt x.2.1 (snd_ne_zero_of_mem_slitBox x.2))) (ι s x) - a x) -
        squareChange (Classical.choose (hpt x.2.1 (snd_ne_zero_of_mem_slitBox x.2))).frame k₀
          (ι s x) with hD
    have hDeq : ∀ (x : slitBox δ s) (b : σ.PieceFrame), (ι s x : M) ∈ frameSet b.frame →
        D x = 2 • (χ b (ι s x) - a x) - squareChange b.frame k₀ (ι s x) := by
      intro x b hb
      set b' := Classical.choose (hpt x.2.1 (snd_ne_zero_of_mem_slitBox x.2))
      have hb' : (ι s x : M) ∈ frameSet b'.frame :=
        Classical.choose_spec (hpt x.2.1 (snd_ne_zero_of_mem_slitBox x.2))
      have hk : (ι s x : M) ∈ frameSet k₀ := hk₀ (mem_image_of_mem _ x.2.1)
      show 2 • (χ b' (ι s x) - a x) - squareChange b'.frame k₀ (ι s x) = _
      rw [hχ b' b _ hb' hb, nsmul_sub, nsmul_sub, nsmul_add, two_nsmul_change hb hb',
        ← squareChange_comp hb hb' hk]
      abel
    have hDc : IsLocallyConstant D := by
      refine (IsLocallyConstant.iff_eventually_eq D).2 fun x => ?_
      obtain ⟨b, hb⟩ := hpt x.2.1 (snd_ne_zero_of_mem_slitBox x.2)
      have hval : ContinuousAt (fun y : slitBox δ s => (ι s y : M)) x :=
        (continuous_subtype_val.comp (hιc s)).continuousAt
      filter_upwards [hlc x b hb, hval.eventually ((isOpen_frameSet _).eventually_mem hb),
        hval.eventually (eventually_squareChange_eq (k := b.frame) (l := k₀) hb
          (hk₀ (mem_image_of_mem _ x.2.1)))] with y h1 h2 h3
      rw [hDeq y b h2, hDeq x b hb, h1, h3]
    obtain ⟨e, he⟩ := exists_two_nsmul_eq (D ⟨_, hmem⟩)
    refine ⟨fun x => a x + e, fun x y p => ?_, fun x b hb => ⟨?_, ?_⟩⟩
    · rw [ha x y p, add_sub_add_right_eq_sub]
    · have h := hDeq x b hb
      rw [hDc.apply_eq_of_preconnectedSpace x ⟨_, hmem⟩, ← he] at h
      rw [← sub_eq_zero, show χ b (ι s x) - (a x + e) = χ b (ι s x) - a x - e by abel, nsmul_sub,
        sub_right_comm, ← h, sub_self]
    · filter_upwards [hlc x b hb] with y hy
      rw [← sub_sub, ← sub_sub, hy]
  obtain ⟨a₁, ha₁, ha₁'⟩ := hhalf 1 (Or.inl rfl)
  obtain ⟨a₂, ha₂, ha₂'⟩ := hhalf (-1) (Or.inr rfl)
  -- the two halves where both are defined
  have hboth : ∀ p : ℝ × ℂ, p ∈ modelBox δ → p.2.im ≠ 0 → p ∈ slitBox δ 1 ∧ p ∈ slitBox δ (-1) :=
    fun p hpB hi => ⟨⟨hpB, Or.inl hi⟩, ⟨hpB, Or.inl hi⟩⟩
  set d : {p : ℝ × ℂ // p ∈ modelBox δ ∧ p.2.im ≠ 0} → Additive Circle := fun p =>
    a₂ ⟨p.1, (hboth p.1 p.2.1 p.2.2).2⟩ - a₁ ⟨p.1, (hboth p.1 p.2.1 p.2.2).1⟩ with hd
  have hd2 : ∀ p, 2 • d p = 0 := fun p => by
    obtain ⟨b, hb⟩ := hpt p.2.1 (snd_ne_zero_of_mem_slitBox (hboth p.1 p.2.1 p.2.2).1)
    have h1 := (ha₁' ⟨p.1, (hboth p.1 p.2.1 p.2.2).1⟩ b hb).1
    have h2 := (ha₂' ⟨p.1, (hboth p.1 p.2.1 p.2.2).2⟩ b hb).1
    rw [hd]
    dsimp only
    rw [show a₂ ⟨p.1, (hboth p.1 p.2.1 p.2.2).2⟩ - a₁ ⟨p.1, (hboth p.1 p.2.1 p.2.2).1⟩ =
      (χ b (ι 1 ⟨p.1, (hboth p.1 p.2.1 p.2.2).1⟩) - a₁ ⟨p.1, (hboth p.1 p.2.1 p.2.2).1⟩) -
      (χ b (ι (-1) ⟨p.1, (hboth p.1 p.2.1 p.2.2).2⟩) - a₂ ⟨p.1, (hboth p.1 p.2.1 p.2.2).2⟩) by
        simp [hι], nsmul_sub, h1, h2, sub_eq_zero]
  have hdc : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_eventually_eq d).2 fun p => ?_
    obtain ⟨b, hb⟩ := hpt p.2.1 (snd_ne_zero_of_mem_slitBox (hboth p.1 p.2.1 p.2.2).1)
    have hv : Continuous fun q : {p : ℝ × ℂ // p ∈ modelBox δ ∧ p.2.im ≠ 0} => q.1 :=
      continuous_subtype_val
    filter_upwards [
      (hv.subtype_mk fun q => (hboth q.1 q.2.1 q.2.2).1).continuousAt.eventually
        (ha₁' ⟨p.1, (hboth p.1 p.2.1 p.2.2).1⟩ b hb).2,
      (hv.subtype_mk fun q => (hboth q.1 q.2.1 q.2.2).2).continuousAt.eventually
        (ha₂' ⟨p.1, (hboth p.1 p.2.1 p.2.2).2⟩ b hb).2] with q h1 h2
    have h := congrArg₂ (· - ·) h1 h2
    simpa [hd, hι] using h
  have hq : ∀ σ' : ℝ, σ' = 1 ∨ σ' = -1 →
      ((0 : ℝ), ((r * σ' : ℝ) : ℂ) * Complex.I) ∈ modelBox δ ∧
        ((((r * σ' : ℝ) : ℂ) * Complex.I).im ≠ 0) := fun σ' hσ' => by
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs]
      rcases hσ' with rfl | rfl <;> simp [abs_of_pos hr, hrδ]
    · rcases hσ' with rfl | rfl <;> simp [hr.ne']
  set top : {p : ℝ × ℂ // p ∈ modelBox δ ∧ p.2.im ≠ 0} :=
    ⟨((0 : ℝ), ((r * 1 : ℝ) : ℂ) * Complex.I), hq 1 (Or.inl rfl)⟩ with htop
  set bot : {p : ℝ × ℂ // p ∈ modelBox δ ∧ p.2.im ≠ 0} :=
    ⟨((0 : ℝ), ((r * (-1) : ℝ) : ℂ) * Complex.I), hq (-1) (Or.inr rfl)⟩ with hbot
  -- the loop
  have hloop : Θ (curvePath cv hcv 0 (2 * π)) = d bot - d top := by
    have hmem : ∀ θ : ℝ, ((0 : ℝ), (r : ℂ) * Circle.exp θ) ∈ modelBox δ := fun θ => by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos hr]
      exact hrδ
    have hcoord : ∀ θ : ℝ, ((r : ℂ) * Circle.exp θ).im = r * Real.sin θ ∧
        ((r : ℂ) * Circle.exp θ).re = r * Real.cos θ := fun θ => by
      constructor <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
    have harc : ∀ (s : ℝ) (a : slitBox δ s → Additive Circle),
        (∀ (x y : slitBox δ s) (p : Path x y), Θ (p.map (hιc s)) = a y - a x) →
        ∀ α β : ℝ, (∀ θ ∈ uIcc α β, Real.sin θ ≠ 0 ∨ 0 < s * Real.cos θ) →
        ∀ x y : slitBox δ s, x.1 = ((0 : ℝ), (r : ℂ) * Circle.exp α) →
          y.1 = ((0 : ℝ), (r : ℂ) * Circle.exp β) →
          Θ (curvePath cv hcv α β) = a y - a x := by
      intro s a ha α β hαβ x y hx hy
      have hin : ∀ t : unitInterval, (1 - (t : ℝ)) * α + t * β ∈ uIcc α β := fun t =>
        (convex_uIcc α β) left_mem_uIcc right_mem_uIcc (by linarith [t.2.2]) t.2.1 (by ring)
      let P : Path x y :=
        { toFun := fun t => ⟨((0 : ℝ), (r : ℂ) * Circle.exp ((1 - (t : ℝ)) * α + t * β)),
            hmem _, by
              dsimp only
              rw [(hcoord _).1, (hcoord _).2]
              rcases hαβ _ (hin t) with h | h
              · exact Or.inl (mul_ne_zero hr.ne' h)
              · right
                rw [mul_left_comm]
                exact mul_pos hr h⟩
          continuous_toFun := Continuous.subtype_mk (by fun_prop) _
          source' := Subtype.ext (by simp [hx])
          target' := Subtype.ext (by simp [hy]) }
      rw [← ha x y P]
      exact IsPathInvariant.congr Θ _ _ fun t => Subtype.ext (hcvΨ _)
    have hsin : ∀ θ : ℝ, (0 < θ ∧ θ < π) ∨ (π < θ ∧ θ < 2 * π) → Real.sin θ ≠ 0 := by
      rintro θ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
      · rw [← Real.sin_sub_two_pi]
        exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
    have hpi := Real.pi_pos
    have hz : ((0 : ℝ), (r : ℂ)) ∈ slitBox δ 1 :=
      ⟨by simpa using hmem 0, Or.inr (by simpa using hr)⟩
    have et : top.1 = ((0 : ℝ), (r : ℂ) * Circle.exp (π / 2)) := by
      simp [htop, Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
    have eb : bot.1 = ((0 : ℝ), (r : ℂ) * Circle.exp (3 * π / 2)) := by
      rw [show 3 * π / 2 = π + π / 2 by ring, Circle.exp_add]
      simp [hbot, Circle.coe_exp, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    have A1 := harc 1 a₁ ha₁ 0 (π / 2) (fun θ hθ => by
      rw [uIcc_of_le (by linarith)] at hθ
      rcases eq_or_lt_of_le hθ.1 with h | h
      · right; simp [← h]
      · exact Or.inl (hsin θ (Or.inl ⟨h, by linarith [hθ.2]⟩))) ⟨_, hz⟩
      ⟨top.1, (hboth _ top.2.1 top.2.2).1⟩ (by simp) et
    have A2 := harc (-1) a₂ ha₂ (π / 2) (3 * π / 2) (fun θ hθ => by
      rw [uIcc_of_le (by linarith)] at hθ
      rcases eq_or_ne θ π with rfl | h
      · right; simp
      · rcases lt_or_gt_of_ne h with h | h
        · exact Or.inl (hsin θ (Or.inl ⟨by linarith [hθ.1], h⟩))
        · exact Or.inl (hsin θ (Or.inr ⟨h, by linarith [hθ.2]⟩)))
      ⟨top.1, (hboth _ top.2.1 top.2.2).2⟩ ⟨bot.1, (hboth _ bot.2.1 bot.2.2).2⟩ et eb
    have A3 := harc 1 a₁ ha₁ (3 * π / 2) (2 * π) (fun θ hθ => by
      rw [uIcc_of_le (by linarith)] at hθ
      rcases eq_or_lt_of_le hθ.2 with h | h
      · right; simp [h]
      · exact Or.inl (hsin θ (Or.inr ⟨by linarith [hθ.1], h⟩)))
      ⟨bot.1, (hboth _ bot.2.1 bot.2.2).1⟩ ⟨_, hz⟩ eb (by simp [Circle.exp_two_pi])
    rw [← hΘ.curvePath_trans hcv 0 (3 * π / 2) (2 * π), ← hΘ.curvePath_trans hcv 0 (π / 2)
      (3 * π / 2), A1, A2, A3]
    exact arcs_sum _ _ _ _ _
  rw [hloop]
  refine eq_half_turn (by rw [nsmul_sub, hd2, hd2, sub_zero]) fun h0 => ?_
  rw [sub_eq_zero] at h0
  -- equal differences would trivialise the marking across the curve
  have hdall : ∀ p, d p = d top := by
    intro p
    have hbox : Convex ℝ (modelBox δ) := (convex_Ioo (-δ) δ).prod (convex_ball (0 : ℂ) δ)
    have himl : IsLinearMap ℝ fun q : ℝ × ℂ => q.2.im := ⟨by simp, by simp⟩
    have hup : IsPreconnected {q : ℝ × ℂ | q ∈ modelBox δ ∧ 0 < q.2.im} :=
      (hbox.inter (convex_halfSpace_gt himl 0)).isPreconnected
    have hdn : IsPreconnected {q : ℝ × ℂ | q ∈ modelBox δ ∧ q.2.im < 0} :=
      (hbox.inter (convex_halfSpace_lt himl 0)).isPreconnected
    rcases lt_or_gt_of_ne p.2.2 with h | h
    · rw [← h0]
      exact hdc.apply_eq_of_isPreconnected
        (s := Subtype.val ⁻¹' {q : ℝ × ℂ | q ∈ modelBox δ ∧ q.2.im < 0})
        (Topology.IsInducing.subtypeVal.isPreconnected_image.1
          (by
            convert hdn using 1
            exact image_preimage_eq_of_subset fun q hq => ⟨⟨q, hq.1, hq.2.ne⟩, rfl⟩)) ⟨p.2.1, h⟩ ⟨bot.2.1, by simp [hbot, hr]⟩
    · exact hdc.apply_eq_of_isPreconnected
        (s := Subtype.val ⁻¹' {q : ℝ × ℂ | q ∈ modelBox δ ∧ 0 < q.2.im})
        (Topology.IsInducing.subtypeVal.isPreconnected_image.1
          (by
            convert hup using 1
            exact image_preimage_eq_of_subset fun q hq => ⟨⟨q, hq.1, hq.2.ne'⟩, rfl⟩)) ⟨p.2.1, h⟩ ⟨top.2.1, by simp [htop, hr]⟩
  set e := d top
  set A₀ : ℝ × ℂ → Additive Circle := fun p =>
    if h : p ∈ slitBox δ 1 then a₁ ⟨p, h⟩
    else if h' : p ∈ slitBox δ (-1) then a₂ ⟨p, h'⟩ - e else 0 with hA₀
  have hA₂ : ∀ p (h' : p ∈ slitBox δ (-1)), A₀ p = a₂ ⟨p, h'⟩ - e := fun p h' => by
    by_cases h : p ∈ slitBox δ 1
    · have hi : p.2.im ≠ 0 := fun hi => by
        have h1 := h.2.resolve_left (not_not_intro hi)
        have h2 := h'.2.resolve_left (not_not_intro hi)
        linarith
      rw [hA₀]
      dsimp only
      rw [dif_pos h, ← hdall ⟨p, h.1, hi⟩, hd]
      dsimp only
      abel
    · simp [hA₀, h, h']
  set Φ : σ.PieceFrame → M → Additive Circle := fun b z =>
    if hz : z ∈ σ.offCurve then χ b ⟨z, hz⟩ - A₀ (Ψ z) else 0 with hΦ
  have hN' : ∀ z ∈ N \ w, ∃ p ∈ modelBox δ, p.2 ≠ 0 ∧ Ψ z = p ∧ Ψ.symm p = z ∧ z ∈ σ.offCurve := by
    rintro z ⟨⟨p, hpB, rfl⟩, hzw⟩
    exact ⟨p, hpB, fun h => hzw ((haxis p hpB).2 h), Ψ.right_inv (hδ hpB), rfl,
      hoff p hpB fun h => hzw ((haxis p hpB).2 h)⟩
  have hm : Ψ.symm (0, 0) ∈ N ∩ w := by
    have h0 : ((0 : ℝ), (0 : ℂ)) ∈ modelBox δ :=
      ⟨⟨by linarith, by linarith⟩, mem_ball_self (by linarith)⟩
    exact ⟨mem_image_of_mem _ h0, (haxis _ h0).2 rfl⟩
  refine not_exists_trivialisation k₀ hNo hk₀ hsupp hm.1 hm.2 Φ (fun a b z hz ha hb => ?_)
    (fun b z hz hb => ?_) fun b z hz hb => ?_
  · obtain ⟨p, -, -, -, -, hzo⟩ := hN' z hz
    simp only [hΦ, dif_pos hzo]
    rw [hχ b a ⟨z, hzo⟩ hb ha]
    abel
  · obtain ⟨p, hpB, hp0, hΨz, rfl, hzo⟩ := hN' z hz
    simp only [hΦ, dif_pos hzo, hΨz]
    rcases mem_slitBox_or hpB hp0 with h | h
    · rw [show A₀ p = a₁ ⟨p, h⟩ from dif_pos h]
      exact (ha₁' ⟨p, h⟩ b hb).1
    · rw [hA₂ p h, sub_sub_eq_add_sub, add_sub_right_comm, nsmul_add, hd2, add_zero]
      exact (ha₂' ⟨p, h⟩ b hb).1
  · obtain ⟨p, hpB, hp0, hΨz, rfl, hzo⟩ := hN' z hz
    have hsrc : Ψ.symm p ∈ Ψ.source := Ψ.map_target (hδ hpB)
    have hkey : ∀ (s : ℝ) (a : slitBox δ s → Additive Circle) (cst : Additive Circle),
        (∀ (x : slitBox δ s), A₀ x.1 = a x + cst) → ∀ h : p ∈ slitBox δ s,
        (∀ᶠ y in 𝓝 (⟨p, h⟩ : slitBox δ s), χ b (ι s y) - a y = χ b (ι s ⟨p, h⟩) - a ⟨p, h⟩) →
        ∀ᶠ z' in 𝓝 (Ψ.symm p), Φ b z' = Φ b (Ψ.symm p) := by
      intro s a cst hA h hev
      obtain ⟨W, hWp, hW⟩ := (mem_nhds_subtype _ _ _).1 hev
      filter_upwards [Ψ.open_source.mem_nhds hsrc, (Ψ.continuousAt hsrc).preimage_mem_nhds
        (show W ∩ slitBox δ s ∈ 𝓝 (Ψ (Ψ.symm p)) by
          rw [hΨz]; exact inter_mem hWp ((isOpen_slitBox δ s).mem_nhds h))] with z' hz' hz''
      have hpz : Ψ.symm (Ψ z') = z' := Ψ.left_inv hz'
      have hzo' : z' ∈ σ.offCurve :=
        hpz ▸ hoff (Ψ z') hz''.2.1 (snd_ne_zero_of_mem_slitBox hz''.2)
      simp only [hΦ, dif_pos hzo, dif_pos hzo', hΨz]
      rw [hA ⟨Ψ z', hz''.2⟩, hA ⟨p, h⟩, ← sub_sub, ← sub_sub]
      congr 1
      have hι' : ι s ⟨Ψ z', hz''.2⟩ = ⟨z', hzo'⟩ := Subtype.ext hpz
      have := hW (show (⟨Ψ z', hz''.2⟩ : slitBox δ s) ∈ Subtype.val ⁻¹' W from hz''.1)
      simp only [mem_ofPred_eq] at this
      rw [hι'] at this
      exact this
    rcases mem_slitBox_or hpB hp0 with h | h
    · exact hkey 1 a₁ 0 (fun x => by rw [show A₀ x.1 = a₁ x from dif_pos x.2, add_zero]) h
        (ha₁' ⟨p, h⟩ b hb).2
    · exact hkey (-1) a₂ (-e) (fun x => by rw [hA₂ x.1 x.2, sub_eq_add_neg]) h
        (ha₂' ⟨p, h⟩ b hb).2

end FlatSection

end GaugeAnalysis
