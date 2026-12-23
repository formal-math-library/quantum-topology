/-
Isotopies relative to half discs, made relative to collars of boundary circles about them.
-/
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Squeeze
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Isotopy
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.TwistsNone
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyTransport
import Canon.Lemmas.StatementNotions.OpenModuli.Proofs.SmoothGroup

/-!
# Isotopies relative to collars

A diffeomorphism that fixes collars of boundary circles about half discs, and is isotopic to the
identity relative to the half discs, is isotopic to it relative to the collars. Families of such
diffeomorphisms extend from the boundary hyperplanes of an extended simplex.

## Main results

* `FurtherNotions.CircleCapping.IsCollars.hasExtensions`
* `FurtherNotions.CircleCapping.IsCollars.mem_isotopyGroup`
-/

open Set Filter Function Topology Manifold StatementNotions.OpenModuli
open StableMappingClass.EarleEells
open scoped ContDiff unitInterval

noncomputable section

namespace FurtherNotions.CircleCapping

/-- Near a boundary circle, a loop of diffeomorphisms that fixes a point of the circle is undone by
a family of diffeomorphisms supported in the collar, which is trivial where the loop fixes the
collar. -/
theorem exists_move_undo {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {c : Cylinder → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    {f : Move (𝓡∂ 2) ℝ S} {R : ℝ} (hR : ∀ t x, R ≤ ‖t‖ → f.toFun (t, x) = x) {y₀ : Circle}
    (h₀ : ∀ t, f.toFun (t, c (halfLineMk 0, y₀)) = c (halfLineMk 0, y₀)) :
    ∃ (N : Move (𝓡∂ 2) ℝ S) (ε : ℝ), 0 < ε ∧
      (∀ t z, halfLineCoord z.1 < ε → N.toFun (t, f.toFun (t, c z)) = c z) ∧
      (∀ t, ∀ x ∉ range c, N.toFun (t, x) = x) ∧
      ∀ t, (∀ z, f.toFun (t, c z) = c z) → ∀ x, N.toFun (t, x) = x := by
  -- the angle by which the loop turns the circle
  have hread : ∀ p y, c (halfLineMk 0, (reading c f.toFun (p, (halfLineMk 0, y))).2) =
      f.toFun (p, c (halfLineMk 0, y)) := fun p y => by
    obtain ⟨y', hy'⟩ := exists_apply_end hc f hR p y
    rw [reading_eq hinj (w := (p, (halfLineMk 0, y))) hy', hy']
  have hid : ∀ {p z}, f.toFun (p, c z) = c z → reading c f.toFun (p, z) = z := fun {p z} h =>
    reading_eq hinj (w := (p, z)) h
  obtain ⟨p₀, hp₀⟩ := NormedSpace.exists_lt_norm ℝ ℝ R
  obtain ⟨v, hv, hvr, -, hvfix⟩ := exists_angle (P := ℝ) (Z := Circle) (J := 𝓡 1)
    (r := fun w => (reading c f.toFun (w.1, (halfLineMk 0, w.2))).2 * w.2⁻¹) (p₀ := p₀)
    (fun w => (contMDiffAt_snd.comp w (ContMDiffAt.comp (g := reading c f.toFun) w
      (contMDiffAt_reading hc hinj f.contMDiff_toFun
        (w := (w.1, (halfLineMk 0, w.2))) ⟨_, hread w.1 w.2⟩)
      (contMDiffAt_fst.prodMk (contMDiffAt_const.prodMk contMDiffAt_snd)))).mul
        contMDiff_snd.inv.contMDiffAt)
    fun y => by rw [hid (hR p₀ _ hp₀.le), mul_inv_cancel]
  have hvf : ∀ p y, f.toFun (p, c (halfLineMk 0, y)) =
      c (halfLineMk 0, Circle.exp (v (p, y)) * y) := fun p y => by
    rw [hvr, inv_mul_cancel_right, hread]
  obtain ⟨N, ε, hε, -, hN1, hNoff, -, hNfix⟩ :=
    exists_move_eq_self_near_end hc hinj f hR hv.continuous hvf
  refine ⟨N.comap (fun t => (1, t)) (contDiff_const.prodMk contDiff_id), ε, hε, hN1,
    fun t x hx => hNoff _ x hx, fun t ht x => ?_⟩
  show N.toFun ((1, t), x) = x
  by_cases hx : x ∈ range c
  · obtain ⟨⟨a, y⟩, rfl⟩ := hx
    refine hNfix t a y ?_ (fun t' _ => ht _) 1
    refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun y => v (t, y))
      (g₂ := fun _ => 0) (hv.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const (funext fun y => ?_) y₀ (hvfix y₀ (fun p => ?_) t)) y
    · show Circle.exp (v (t, y)) = Circle.exp 0
      rw [hvr, hid (ht _), mul_inv_cancel, Circle.exp_zero]
    · rw [hid (h₀ p), mul_inv_cancel]
  · exact hNoff _ x hx

variable {ι κ : Type} {M : CappedSurface ι} {s : κ → ι} {r R : ℝ} {c : κ → Cylinder → M.carrier}

/-- The centres of the half discs lie on the boundary. -/
theorem cap_zero_mem_boundary (i : ι) :
    M.cap i ((𝓡∂ 2).symm 0) ∈ (𝓡∂ 2).boundary M.carrier :=
  ((M.isLocalDiffeomorph_cap i _).isBoundaryPoint_iff (by simp)).1
    (isBoundaryPoint_halfSpace_self_iff.2 (by
      rw [HalfSpace.val_symm (by simp)]
      rfl))

/-- The centres of the half discs lie in the half discs. -/
theorem cap_zero_mem_discs (hr : 0 < r) (i : ι) : M.cap i ((𝓡∂ 2).symm 0) ∈ discs M r :=
  mem_iUnion.2 ⟨i, _, norm_symm_zero.trans_lt hr, rfl⟩

namespace IsCollars

/-- The centre of the half disc in a collar is a point of the circle. -/
theorem exists_cap_eq (hc : IsCollars M s r R c) (hr : 0 < r) (k : κ) :
    ∃ y, M.cap (s k) ((𝓡∂ 2).symm 0) = c k (halfLineMk 0, y) := by
  obtain ⟨z, -, hz⟩ := hc.subset k ⟨_, norm_symm_zero.trans_le hr.le, rfl⟩
  have h1 : ((𝓡∂ 1).prod (𝓡 1)).IsBoundaryPoint z :=
    ((hc.isLocalDiffeomorph k z).isBoundaryPoint_iff (by simp)).2 (hz ▸ cap_zero_mem_boundary _)
  rw [isBoundaryPoint_cylinder_iff] at h1
  exact ⟨z.2, hz.symm.trans (congrArg (c k) (Prod.ext (h1 ▸ (halfLineMk_coord _).symm) rfl))⟩

/-- The centres of the half discs and the circles lie on the boundary. -/
theorem subset_boundary (hc : IsCollars M s r R c) :
    (⋃ i ∈ (range s)ᶜ, {M.cap i ((𝓡∂ 2).symm 0)}) ∪ ⋃ k, range (fun y => c k (halfLineMk 0, y)) ⊆
      (𝓡∂ 2).boundary M.carrier :=
  union_subset (iUnion₂_subset fun i _ => singleton_subset_iff.2 (cap_zero_mem_boundary i))
    (iUnion_subset fun k => range_subset_iff.2 fun y =>
      isBoundaryPoint_end (hc.isLocalDiffeomorph k) y)

variable [Finite ι] [Finite κ]

/-- **Families of isotopies relative to half discs and collars extend.** -/
theorem hasExtensions (hc : IsCollars M s r R c) (hr : 0 < r) (hR : r < R)
    (hb : ∀ x : M.carrier, (connectedComponent x ∩ (𝓡∂ 2).boundary M.carrier).Nonempty)
    (h : ∀ x : M.carrier, (∃ i, M.cap i ((𝓡∂ 2).symm 0) ∈ connectedComponent x) ∨
      IsEmpty (connectedComponent x ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
        IsEmpty (connectedComponent x ≃ₜ Circle × I)) :
    (smoothIsotopyGroup (𝓡∂ 2) (discs M r ∪ low c 1)).HasExtensions := fun _ _ hg =>
  exists_extension_isotopyGroup M.orientation hb (hc.isSqueezable hr hR) hc.subset_boundary
    (twistsNone M.orientation fun x => (h x).imp_left fun ⟨i, hi⟩ =>
      ⟨_, ⟨hi, cap_zero_mem_boundary i⟩, .inl (cap_zero_mem_discs hr i)⟩) hg

/-- **A diffeomorphism that fixes the collars and is isotopic to the identity relative to the half
discs is isotopic to it relative to the half discs and the collars.** -/
theorem mem_isotopyGroup (hc : IsCollars M s r R c) (hr : 0 < r) (hR : r < R)
    {φ : Equiv.Perm M.carrier} (hφ : φ ∈ isotopyGroup (𝓡∂ 2) (discs M r))
    (h : ∀ x ∈ low c 1, φ x = x) : φ ∈ isotopyGroup (𝓡∂ 2) (discs M r ∪ low c 1) := by
  have hφ' := fun x hx => isotopyGroup_apply_eq hφ (x := x) hx
  obtain ⟨F, hF0, hF1, hFK⟩ := hφ
  obtain rfl : (member F 1).toEquiv = φ := Equiv.ext hF1
  -- the isotopy, continued to a loop
  set β : ℝ → ℝ := fun t => Real.smoothTransition t * Real.smoothTransition (2 - t) with hβ
  have hβs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  set f : Move (𝓡∂ 2) ℝ M.carrier := F.comap β hβs
  have hf : ∀ t x, f.toFun (t, x) = F.toFun (β t, x) := fun _ _ => rfl
  have hf0 : ∀ x, f.toFun (0, x) = x := fun x => by
    rw [hf, hβ]
    simp [hF0]
  have hf1 : ∀ x, f.toFun (1, x) = F.toFun (1, x) := fun x => by
    rw [hf, hβ]
    norm_num [Real.smoothTransition.one]
  have hfar : ∀ t x, 2 ≤ ‖t‖ → f.toFun (t, x) = x := fun t x ht => by
    have h1 : β t = 0 := by
      rcases le_abs'.1 ht with ht | ht
      · simp [hβ, Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0)]
      · simp [hβ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - t ≤ 0)]
    rw [hf, h1, hF0]
  -- it is undone near the circles, inside the collars below height `1`
  set d : κ → Cylinder → M.carrier := fun k => shrunkCollar (c k) 1 with hd
  have hdc : ∀ k z, d k z ∈ c k '' {z | halfLineCoord z.1 < 1} := fun k z =>
    shrunkCollar_mem_image (c k) one_pos z
  have hdr : ∀ k, range (d k) ⊆ range (c k) := fun k => range_subset_iff.2 fun z =>
    image_subset_range _ _ (hdc k z)
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hd0 : ∀ k y, d k (halfLineMk 0, y) = c k (halfLineMk 0, y) := fun k y =>
    shrunkCollar_of_lt one_pos (hzero.trans_lt (by norm_num))
  have hdl : ∀ k, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (d k) := fun k =>
    isLocalDiffeomorph_shrunkCollar (hc.isLocalDiffeomorph k) one_pos
  have key : ∀ k, ∃ (N : Move (𝓡∂ 2) ℝ M.carrier) (ε : ℝ), 0 < ε ∧
      (∀ t z, halfLineCoord z.1 < ε → N.toFun (t, f.toFun (t, d k z)) = d k z) ∧
      (∀ t, ∀ x ∉ range (d k), N.toFun (t, x) = x) ∧
      ∀ t, (∀ z, f.toFun (t, d k z) = d k z) → ∀ x, N.toFun (t, x) = x := fun k => by
    obtain ⟨y₀, hy₀⟩ := hc.exists_cap_eq hr k
    refine exists_move_undo (hdl k) (injective_shrunkCollar (hc.injective k) one_pos) hfar
      (y₀ := y₀) fun t => ?_
    show f.toFun (t, d k _) = d k _
    rw [hd0, ← hy₀]
    exact hFK _ _ (cap_zero_mem_discs hr _)
  choose N ε hε hN hNoff hNid using key
  obtain ⟨N', hN', hN'off⟩ := exists_move_of_disjoint
    (fun k k' h => (hc.disjoint h).mono (hdr k) (hdr k')) N hNoff
  have hN'k : ∀ k t z, halfLineCoord z.1 < ε k → N'.toFun (t, f.toFun (t, d k z)) = d k z :=
    fun k t z hz => by
      by_cases h1 : f.toFun (t, d k z) ∈ range (d k)
      · rw [hN' k t _ h1, hN k t z hz]
      · exact absurd ⟨z, ((hNoff k t _ h1).symm.trans (hN k t z hz)).symm⟩ h1
  have hN'id : ∀ t, (∀ k z, f.toFun (t, d k z) = d k z) → ∀ x, N'.toFun (t, x) = x :=
    fun t ht x => by
      by_cases hx : ∃ k, x ∈ range (d k)
      · obtain ⟨k, hk⟩ := hx
        rw [hN' k t x hk, hNid k t (ht k)]
      · exact hN'off t x fun k hk => hx ⟨k, hk⟩
  have hval : ∀ t x, (N'.mul f).toFun (t, x) = N'.toFun (t, f.toFun (t, x)) := fun _ _ => rfl
  refine (hc.isSqueezable hr hR).mem_isotopyGroup (φ := member F 1)
    (fun x hx => hx.elim (hφ' x) (h x)) (U := (⋃ i ∈ (range s)ᶜ, M.cap i '' {y | ‖y.1‖ < r}) ∪
      ⋃ k, d k '' {z | halfLineCoord z.1 < ε k}) ?_ ?_
    ⟨N'.mul f, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · exact (isOpen_biUnion fun i _ => (M.isLocalDiffeomorph_cap i).isLocalHomeomorph.isOpenMap _
      (isOpen_lt continuous_subtype_val.norm continuous_const)).union (isOpen_iUnion fun k =>
        (hdl k).isLocalHomeomorph.isOpenMap _
          (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
  · exact union_subset_union (iUnion₂_mono fun i _ => singleton_subset_iff.2
      ⟨_, norm_symm_zero.trans_lt hr, rfl⟩) (iUnion_mono fun k => range_subset_iff.2 fun y =>
        ⟨_, hzero.trans_lt (hε k), hd0 k y⟩)
  · rw [hval, hf0, hN'id 0 fun _ _ => hf0 _]
  · rw [hval, hf1, hN'id 1 fun k z => (hf1 _).trans (h _ (mem_iUnion.2 ⟨k, hdc k z⟩))]
    rfl
  · rw [hval]
    rcases hx with hx | hx
    · obtain ⟨i, hi, y, hy, rfl⟩ := mem_iUnion₂.1 hx
      rw [hf, hFK _ _ (mem_iUnion.2 ⟨i, y, hy, rfl⟩)]
      exact hN'off t _ fun k hk => hc.notMem k i hi y (hy.trans hR).le (hdr k hk)
    · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact hN'k k t z hz

end IsCollars

end FurtherNotions.CircleCapping
