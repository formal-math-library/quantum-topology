/-
An annulus glued to a closed surface less two discs.
-/
import Canon.Lemmas.FurtherTheory.Disorientation.Tubes
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.Manifold.CutCap
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Virtual.StableEquivalence

/-!
# An annulus glued to the complement of two discs

An annulus around the unit circle of the plane is glued to a surface less two disjoint smooth
discs: its part outside of the unit circle to the collar of the first disc, its part inside of the
unit circle, turned inside out, to the collar of the second one.

## Main definitions

* `annulus`: an annulus around the unit circle.
* `neck`: its map to the collars of the discs.

## Main results

* `exists_disc_preserves`: a smooth disc has an orientation preserving parametrisation.
* `exists_annulus_gluing`: the glued surface.
* `exists_link_carrier_eq`: the unit circle as a simple closed curve on a surface.
* `exists_isClopen_of_cover`: clopen subsets of a space glued from two parts.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric TopologicalSpace Virtual EuclideanGeometry
open FurtherTheory.Disorientation (norm_inversion isLocalDiffeomorphAt_inversion)

noncomputable section

namespace FurtherNotions.StableSurfaceLink

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

section Circle

/-- The unit circle of the plane, run through once with period `2π`. -/
theorem exists_unitCircle : ∃ γ : ℝ → Plane, ContDiff ℝ ∞ γ ∧ Periodic γ (2 * Real.pi) ∧
    (∀ t, deriv γ t ≠ 0) ∧ (∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
    range γ = sphere 0 1 := by
  let L := Complex.orthonormalBasisOneI.repr
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L (Complex.exp (t * Complex.I)))
      (L (Complex.exp (t * Complex.I) * Complex.I)) t := fun t => by
    have h : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      simpa using (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp).comp_ofReal
    exact L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun t => L (Complex.exp (t * Complex.I)), ?_, fun t => ?_, fun t => ?_, fun s t h => ?_,
    ?_⟩
  · exact L.contDiff.comp ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  · refine congrArg L ?_
    push_cast
    rw [add_mul, Complex.exp_periodic]
  · rw [(hd t).deriv]
    simp
  · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (L.injective h)
    refine ⟨k, ?_⟩
    have h1 := congrArg Complex.im hk
    simp at h1
    linarith
  · ext v
    constructor
    · rintro ⟨t, rfl⟩
      simp [Complex.norm_exp_ofReal_mul_I]
    · intro hv
      have h1 : ‖L.symm v‖ = 1 := by rw [L.symm.norm_map]; simpa using hv
      refine ⟨(L.symm v).arg, ?_⟩
      have h2 := Complex.norm_mul_exp_arg_mul_I (L.symm v)
      rw [h1, Complex.ofReal_one, one_mul] at h2
      simp only [h2, L.apply_symm_apply]

/-- A map from the plane to a surface which is injective on the unit circle and a local
diffeomorphism there carries the unit circle to a simple closed curve. -/
theorem exists_link_carrier_eq {W : Type*} [TopologicalSpace W] [ChartedSpace Plane W]
    [IsManifold (𝓡 2) ∞ W] [T2Space W] {K : Plane → W}
    (hK : ∀ u ∈ sphere (0 : Plane) 1, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ K u)
    (hi : InjOn K (sphere 0 1)) : ∃ c : Knot.Link (𝓡 2) W 1, c.carrier = K '' sphere 0 1 := by
  obtain ⟨γ, hγ, hγp, hγ', hγi, hγr⟩ := exists_unitCircle
  have hγ1 : ∀ t, γ t ∈ sphere (0 : Plane) 1 := fun t => hγr ▸ mem_range_self t
  refine ⟨{ toFun := fun _ t => K (γ t)
            contMDiff' := fun _ t => (hK _ (hγ1 t)).contMDiffAt.comp t hγ.contMDiff.contMDiffAt
            periodic' := fun _ t => congrArg K (hγp t)
            mfderiv_ne_zero' := fun _ t h => ?_
            injective' := fun i j s t h => ⟨Subsingleton.elim _ _,
              hγi s t (hi (hγ1 s) (hγ1 t) h)⟩ }, ?_⟩
  · have h1 := mfderiv_comp t ((hK _ (hγ1 t)).mdifferentiableAt (by simp))
      (hγ.contMDiff.mdifferentiable (by simp) t)
    have h2 := DFunLike.congr_fun (h1.symm.trans h) (1 : ℝ)
    refine hγ' t (((hK _ (hγ1 t)).bijective_mfderiv (by simp)).1 (Eq.trans ?_ (map_zero _).symm))
    rw [mfderiv_eq_fderiv] at h2
    exact h2
  · rw [← hγr, ← range_comp]
    show ⋃ _ : Fin 1, range (K ∘ γ) = _
    exact iUnion_const _

end Circle

/-- Let a space `W` be covered by an open part `U` of `M` and a connected space, and let the
complement of `U` have a neighbourhood `T` whose points in `U` are points of the connected space.
Then each clopen subset of `W` contains the points in `U` of a clopen subset of `M`. -/
theorem exists_isClopen_of_cover {M W N : Type*} [TopologicalSpace M] [TopologicalSpace W]
    [TopologicalSpace N] [PreconnectedSpace N] {U : Opens M} {T : Set M} (hT : IsOpen T)
    (hT' : T.Nonempty) (hUT : ∀ x ∉ U, x ∈ T) {j : U → W} {k : N → W} (hj : Continuous j)
    (hk : Continuous k) (hjk : range j ∪ range k = univ)
    (h : ∀ x : U, (x : M) ∈ T → j x ∈ range k) {C : Set W} (hC : IsClopen C) (hC' : C.Nonempty) :
    ∃ B : Set M, IsClopen B ∧ B.Nonempty ∧ ∀ x : U, (x : M) ∈ B → j x ∈ C := by
  have hopen : ∀ {A : Set W}, IsOpen A → IsOpen (Subtype.val '' (j ⁻¹' A)) := fun hA =>
    U.isOpen.isOpenMap_subtype_val _ (hA.preimage hj)
  -- a clopen set which contains the connected part
  have key : ∀ {A : Set W}, (∀ n, k n ∈ A) →
      (Subtype.val '' (j ⁻¹' A) ∪ T)ᶜ = Subtype.val '' (j ⁻¹' Aᶜ) := by
    intro A hA
    ext x
    constructor
    · intro hx
      have hU : x ∈ U := not_not.1 fun h' => hx (Or.inr (hUT x h'))
      exact ⟨⟨x, hU⟩, fun h' => hx (Or.inl ⟨_, h', rfl⟩), rfl⟩
    · rintro ⟨x, hx, rfl⟩ (⟨y, hy, hxy⟩ | hx')
      · exact hx (Subtype.ext hxy ▸ hy)
      · obtain ⟨n, hn⟩ := h x hx'
        exact hx (hn ▸ hA n)
  rcases isClopen_iff.1 (hC.preimage hk) with h' | h'
  · have h1 := key (A := Cᶜ) fun n hn => (h' ▸ hn : n ∈ (∅ : Set N))
    rw [compl_compl] at h1
    refine ⟨Subtype.val '' (j ⁻¹' C), ⟨?_, hopen hC.isOpen⟩, ?_, ?_⟩
    · rw [← h1]
      exact ((hopen hC.compl.isOpen).union hT).isClosed_compl
    · obtain ⟨w, hw⟩ := hC'
      rcases eq_univ_iff_forall.1 hjk w with ⟨x, rfl⟩ | ⟨n, rfl⟩
      · exact ⟨_, x, hw, rfl⟩
      · exact (h' ▸ hw : n ∈ (∅ : Set N)).elim
    · rintro x ⟨y, hy, hxy⟩
      exact Subtype.ext hxy ▸ hy
  · have hn : ∀ n, k n ∈ C := fun n => (h' ▸ mem_univ n : n ∈ k ⁻¹' C)
    refine ⟨Subtype.val '' (j ⁻¹' C) ∪ T, ⟨⟨?_⟩, (hopen hC.isOpen).union hT⟩, hT'.inr, ?_⟩
    · rw [key hn]
      exact hopen hC.compl.isOpen
    · rintro x (⟨y, hy, hxy⟩ | hx)
      · exact Subtype.ext hxy ▸ hy
      · obtain ⟨n, hn'⟩ := h x hx
        exact hn' ▸ hn n

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth disc in an oriented surface has a parametrisation that preserves orientation. -/
theorem exists_disc_preserves (hE : finrank ℝ E = 2) {D : Set M}
    (hD : IsSmoothDisc I D) (o : Manifold.Orientation I M) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → M, IsLocalDiffeomorph (𝓡 2) I ∞ d ∧ Injective d ∧
      (Manifold.Orientation.euclidean 2).Preserves o d ∧ d '' closedBall 0 1 = D := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨d, hd, hi, hm, rfl⟩ := hD
  have hb : ∀ z, Bijective (mfderiv (𝓡 2) I d z) := fun z => by
    have : FiniteDimensional ℝ (TangentSpace I (d z)) := inferInstanceAs (FiniteDimensional ℝ E)
    exact ⟨hm z, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓡 2) I d z).toLinearMap)
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).trans hE.symm)).1 (hm z)⟩
  have hl : IsLocalDiffeomorph (𝓡 2) I ∞ d := fun z =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hd y) (hb z)
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves o (hd.of_le (by simp)) hb
  rcases Manifold.Orientation.eq_or_eq_neg o' (Manifold.Orientation.euclidean 2) with rfl | rfl
  · exact ⟨d, hl, hi, ho', rfl⟩
  · -- precompose with a reflection
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    let r := (Submodule.span ℝ {v})ᗮ.reflection
    have hr : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ r :=
      r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
    refine ⟨d ∘ r, fun z => (hr z).comp _ _ (hl _), hi.comp r.injective, fun z => ?_, ?_⟩
    · exact (ho' _).comp (Manifold.Orientation.euclidean_reverses_reflection v hv z)
        (hd.mdifferentiable (by simp) _) (hr.contMDiff.mdifferentiable (by simp) _)
    · rw [image_comp, r.image_closedBall, map_zero]

section Neck

variable {e₁ e₂ : Plane → M}

/-- An annulus around the unit circle. -/
def annulus (s : ℝ) : Set Plane := {u | s⁻¹ < ‖u‖ ∧ ‖u‖ < s}

/-- The points of the annulus outside of the unit circle go to the collar of the first disc, those
inside it to the collar of the second one. -/
def neck (e₁ e₂ : Plane → M) (u : Plane) : M := if 1 < ‖u‖ then e₁ u else e₂ (inversion 0 1 u)

/-- The annulus around the unit circle is open. -/
theorem isOpen_annulus (s : ℝ) : IsOpen (annulus s) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The annulus around the unit circle is preconnected. -/
theorem isPreconnected_annulus {s : ℝ} (hs : 0 < s) : IsPreconnected (annulus s) := by
  simpa [annulus] using Manifold.isPreconnected_norm_sub_mem_Ioo (E := Plane) (a := s⁻¹) (b := s)
    (by simp [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]) 0
    (inv_nonneg.2 hs.le)

/-- The unit circle lies in the annulus with outer radius `s > 1`. -/
theorem sphere_subset_annulus {s : ℝ} (hs : 1 < s) : sphere (0 : Plane) 1 ⊆ annulus s := by
  intro u hu
  rw [mem_sphere_zero_iff_norm] at hu
  exact ⟨hu.symm ▸ inv_lt_one_of_one_lt₀ hs, hu.symm ▸ hs⟩

/-- The inversion in the unit circle takes the annulus to itself. -/
theorem inversion_mem_annulus {s : ℝ} {u : Plane} (hs : 0 < s) (hu : u ∈ annulus s) :
    inversion 0 1 u ∈ annulus s := by
  have h0 : 0 < ‖u‖ := (inv_pos.2 hs).trans hu.1
  rw [annulus, mem_ofPred_eq, norm_inversion]
  exact ⟨(inv_lt_inv₀ hs h0).2 hu.2, (inv_lt_comm₀ hs h0).1 hu.1⟩

omit [TopologicalSpace M] in
/-- The annulus goes to small balls around the discs. -/
theorem neck_mem_image {s : ℝ} {u : Plane} (hs : 0 < s) (hu : u ∈ annulus s) :
    neck e₁ e₂ u ∈ e₁ '' ball 0 s ∪ e₂ '' ball 0 s := by
  rw [neck]
  split_ifs
  · exact Or.inl (mem_image_of_mem _ (by simpa using hu.2))
  · exact Or.inr (mem_image_of_mem _ (by simpa using (inversion_mem_annulus hs hu).2))

omit [TopologicalSpace M] in
/-- The points of the collars come from the annulus. -/
theorem exists_neck_eq {s : ℝ} {x : M} (hx : x ∉ e₁ '' closedBall 0 1 ∪ e₂ '' closedBall 0 1)
    (h : x ∈ e₁ '' ball 0 s ∪ e₂ '' ball 0 s) : ∃ u ∈ annulus s, ‖u‖ ≠ 1 ∧ neck e₁ e₂ u = x := by
  rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> rw [mem_ball_zero_iff] at hv
  · have h1 : 1 < ‖v‖ := not_le.1 fun h => hx (Or.inl (mem_image_of_mem _ (by simpa using h)))
    exact ⟨v, ⟨(inv_lt_one_of_one_lt₀ (h1.trans hv)).trans h1, hv⟩, h1.ne', if_pos h1⟩
  · have h1 : 1 < ‖v‖ := not_le.1 fun h => hx (Or.inr (mem_image_of_mem _ (by simpa using h)))
    have h2 : ‖inversion (0 : Plane) 1 v‖ < 1 := by
      rw [norm_inversion]
      exact inv_lt_one_of_one_lt₀ h1
    exact ⟨inversion 0 1 v, inversion_mem_annulus (by linarith)
      ⟨(inv_lt_one_of_one_lt₀ (h1.trans hv)).trans h1, hv⟩, h2.ne,
      (if_neg h2.not_gt).trans (congrArg e₂ (inversion_inversion _ one_ne_zero _))⟩

omit [TopologicalSpace M] in
/-- Off the unit circle, the annulus goes to the complement of the discs. -/
theorem neck_notMem {s : ℝ} {u : Plane} (i₁ : Injective e₁) (i₂ : Injective e₂)
    (hd : Disjoint (e₁ '' closedBall 0 s) (e₂ '' closedBall 0 s)) (hs : 1 < s)
    (hu : u ∈ annulus s) (h1 : ‖u‖ ≠ 1) :
    neck e₁ e₂ u ∉ e₁ '' closedBall 0 1 ∪ e₂ '' closedBall 0 1 := by
  have hs' := closedBall_subset_closedBall (x := (0 : Plane)) hs.le
  rw [neck]
  split_ifs with h
  · rintro (h' | h')
    · exact h.not_ge (by simpa using i₁.mem_set_image.1 h')
    · exact disjoint_left.1 hd (mem_image_of_mem _ (by simpa using hu.2.le)) (image_mono hs' h')
  · have h2 := (inversion_mem_annulus (one_pos.trans hs) hu).2
    rintro (h' | h')
    · exact disjoint_left.1 hd (image_mono hs' h') (mem_image_of_mem _ (by simpa using h2.le))
    · have h3 : ‖inversion (0 : Plane) 1 u‖ ≤ 1 := by simpa using i₂.mem_set_image.1 h'
      rw [norm_inversion] at h3
      have h0 : 0 < ‖u‖ := (inv_pos.2 (one_pos.trans hs)).trans hu.1
      exact h1 (le_antisymm (not_lt.1 h) ((inv_le_one₀ h0).1 h3))

omit [TopologicalSpace M] in
/-- The map of the annulus to the collars of two disjoint discs is injective. -/
theorem injOn_neck {s : ℝ} (i₁ : Injective e₁) (i₂ : Injective e₂)
    (hd : Disjoint (e₁ '' closedBall 0 s) (e₂ '' closedBall 0 s)) (hs : 0 < s) :
    InjOn (neck e₁ e₂) (annulus s) := by
  have key : ∀ u v : Plane, u ∈ annulus s → v ∈ annulus s → 1 < ‖u‖ → ¬ 1 < ‖v‖ →
      neck e₁ e₂ u ≠ neck e₁ e₂ v := by
    intro u v hu hv h1 h2 h
    rw [neck, neck, if_pos h1, if_neg h2] at h
    exact disjoint_left.1 hd (mem_image_of_mem _ (by simpa using hu.2.le))
      ⟨_, by simpa using (inversion_mem_annulus hs hv).2.le, h.symm⟩
  intro u hu v hv h
  by_cases h1 : 1 < ‖u‖ <;> by_cases h2 : 1 < ‖v‖
  · rw [neck, neck, if_pos h1, if_pos h2] at h
    exact i₁ h
  · exact (key u v hu hv h1 h2 h).elim
  · exact (key v u hv hu h2 h1 h.symm).elim
  · rw [neck, neck, if_neg h1, if_neg h2] at h
    rw [← inversion_inversion (0 : Plane) one_ne_zero u, i₂ h, inversion_inversion _ one_ne_zero]

/-- Two disjoint discs are still disjoint when they are made a little larger. -/
theorem exists_disjoint_closedBall [T2Space M] (h₁ : Continuous e₁) (h₂ : Continuous e₂)
    (hd : Disjoint (e₁ '' closedBall 0 1) (e₂ '' closedBall 0 1)) :
    ∃ ρ : ℝ, 1 < ρ ∧ Disjoint (e₁ '' closedBall 0 ρ) (e₂ '' closedBall 0 ρ) := by
  obtain ⟨A, B, hA, hB, hA', hB', hAB⟩ := SeparatedNhds.of_isCompact_isCompact
    ((isCompact_closedBall 0 1).image h₁) ((isCompact_closedBall 0 1).image h₂) hd
  have key : ∀ {e : Plane → M} (_ : Continuous e) {C : Set M}, IsOpen C → e '' closedBall 0 1 ⊆ C →
      ∃ δ : ℝ, 0 < δ ∧ e '' closedBall 0 (1 + δ) ⊆ C := by
    intro e he C hC h
    obtain ⟨δ, hδ, h'⟩ := (isCompact_closedBall (0 : Plane) 1).exists_cthickening_subset_open
      (hC.preimage he) (image_subset_iff.1 h)
    rw [cthickening_closedBall hδ.le zero_le_one, add_comm] at h'
    exact ⟨δ, hδ, image_subset_iff.2 h'⟩
  obtain ⟨δ, hδ, h3⟩ := key h₁ hA hA'
  obtain ⟨ε, hε, h4⟩ := key h₂ hB hB'
  refine ⟨1 + min δ ε, lt_add_of_pos_right 1 (lt_min hδ hε), hAB.mono ?_ ?_⟩
  · exact (image_mono (closedBall_subset_closedBall (by gcongr; exact min_le_left _ _))).trans h3
  · exact (image_mono (closedBall_subset_closedBall (by gcongr; exact min_le_right _ _))).trans h4

/-- The map of the annulus is a local diffeomorphism off the unit circle and preserves
orientation, if the parametrisations of the two discs have opposite orientations. -/
theorem neck_preservesAt (h₁ : IsLocalDiffeomorph (𝓡 2) I ∞ e₁)
    (h₂ : IsLocalDiffeomorph (𝓡 2) I ∞ e₂) {o : Manifold.Orientation I M}
    (o₁ : (Manifold.Orientation.euclidean 2).Preserves o e₁)
    (o₂ : (Manifold.Orientation.euclidean 2).Preserves (-o) e₂) {u : Plane} (h0 : u ≠ 0)
    (h1 : ‖u‖ ≠ 1) : IsLocalDiffeomorphAt (𝓡 2) I ∞ (neck e₁ e₂) u ∧
      (Manifold.Orientation.euclidean 2).PreservesAt o (neck e₁ e₂) u := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have he : e₂ ∘ inversion 0 1 =ᶠ[𝓝 u] neck e₁ e₂ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with v hv
      exact (if_neg (not_lt.2 (le_of_lt hv))).symm
    have hi := isLocalDiffeomorphAt_inversion h0
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hi.comp _ _ (h₂ _)) he, ?_⟩
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he
    have h3 := (o₂ (inversion 0 1 u)).neg
    rw [Manifold.Orientation.neg_neg] at h3
    exact h3.comp (Manifold.Orientation.preservesAt_neg_inversion _ h0)
      ((h₂ _).mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  · have he : e₁ =ᶠ[𝓝 u] neck e₁ e₂ := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with v hv
      exact (if_pos hv).symm
    exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h₁ u) he,
      (o₁ u).congr_of_eventuallyEq he⟩

/-- **The annulus glued to the complement of the discs**: both are open subsets of an oriented
surface. -/
theorem exists_annulus_gluing [T2Space M] [BoundarylessManifold I M] (hE : finrank ℝ E = 2)
    (h₁ : IsLocalDiffeomorph (𝓡 2) I ∞ e₁) (h₂ : IsLocalDiffeomorph (𝓡 2) I ∞ e₂)
    (i₁ : Injective e₁) (i₂ : Injective e₂) {o : Manifold.Orientation I M}
    (o₁ : (Manifold.Orientation.euclidean 2).Preserves o e₁)
    (o₂ : (Manifold.Orientation.euclidean 2).Preserves (-o) e₂) {ρ : ℝ} (hρ : 1 < ρ)
    (hd : Disjoint (e₁ '' closedBall 0 ρ) (e₂ '' closedBall 0 ρ)) {U : Opens M}
    (hU : (U : Set M) = (e₁ '' closedBall 0 1 ∪ e₂ '' closedBall 0 1)ᶜ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace Plane W) (_ : IsManifold (𝓡 2) ∞ W)
      (_ : T2Space W) (oW : Manifold.Orientation (𝓡 2) W) (j : U → W) (K : Plane → W), Injective j ∧
      IsLocalDiffeomorph I (𝓡 2) ∞ j ∧ (o.restrictOpens U).Preserves oW j ∧
      (∀ u ∈ annulus ρ, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ K u) ∧ InjOn K (annulus ρ) ∧
      range j ∪ K '' annulus ρ = univ ∧
      (∀ u ∈ annulus ρ, ∀ x : U, neck e₁ e₂ u = x → ‖u‖ ≠ 1 → K u = j x) ∧
      ∀ u, ‖u‖ = 1 → K u ∉ range j := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hρ0 : 0 < ρ := one_pos.trans hρ
  obtain ⟨r, hr, hrρ⟩ := exists_between hρ
  -- the annulus, and its points off the unit circle
  let N : Opens Plane := ⟨annulus ρ, isOpen_annulus ρ⟩
  let O : Opens N := ⟨{u | ‖(u : Plane)‖ ≠ 1},
    isOpen_ne_fun (continuous_norm.comp continuous_subtype_val) continuous_const⟩
  have hmem : ∀ u : O, neck e₁ e₂ (u : N) ∈ U := fun u => by
    rw [← SetLike.mem_coe, hU]
    exact neck_notMem i₁ i₂ hd hρ u.1.2 u.2
  let σ : O → U := fun u => ⟨neck e₁ e₂ (u : N), hmem u⟩
  have hσ : Injective σ := fun u v h =>
    Subtype.ext (Subtype.ext (injOn_neck i₁ i₂ hd hρ0 u.1.2 v.1.2 (congrArg Subtype.val h)))
  -- the map is a local diffeomorphism and preserves orientation
  have hloc : ∀ u : O, IsLocalDiffeomorphAt (𝓡 2) I ∞ (Subtype.val ∘ σ) u ∧
      (((Manifold.Orientation.euclidean 2).restrictOpens N).restrictOpens O).PreservesAt o
        (Subtype.val ∘ σ) u := by
    intro u
    obtain ⟨ha, hb⟩ := neck_preservesAt h₁ h₂ o₁ o₂
      (norm_pos_iff.1 ((inv_pos.2 hρ0).trans u.1.2.1)) u.2
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) O u
    have hv' := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) N u
    refine ⟨(hv.comp _ _ hv').comp _ _ ha, ?_⟩
    have h1 := (Manifold.Orientation.restrictOpens_preserves
      (Manifold.Orientation.euclidean 2) N u).comp
        (Manifold.Orientation.restrictOpens_preserves _ O u) (hv'.mdifferentiableAt (by simp))
        (hv.mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (x := u)
      (f := (Subtype.val : N → Plane) ∘ (Subtype.val : O → N)) hb h1
      (ha.mdifferentiableAt (by simp)) ((hv.comp _ _ hv').mdifferentiableAt (by simp))
  have hσl : IsLocalDiffeomorph (𝓡 2) I ∞ σ := fun u =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val U _) (hloc u).1
  have hσo : (((Manifold.Orientation.euclidean 2).restrictOpens N).restrictOpens O).Preserves
      (o.restrictOpens U) σ := fun u =>
    (o.restrictOpens_preserves U (σ u)).of_comp_left (hloc u).2
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U _).mdifferentiableAt (by simp))
      ((hσl u).mdifferentiableAt (by simp))
  obtain ⟨n₀, hn₀⟩ : (annulus ρ).Nonempty :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).mono (sphere_subset_annulus hρ)
  have : Nonempty N := ⟨⟨n₀, hn₀⟩⟩
  -- a smaller annulus separates the unit circle from the points outside of the collars
  have hsep : ∀ a b, a ∉ range σ → b ∉ O → ∃ (P : Set U) (Q : Set N), IsOpen P ∧ IsOpen Q ∧
      a ∈ P ∧ b ∈ Q ∧ ∀ x : O, (x : N) ∈ Q → σ x ∉ P := by
    intro a b ha hb
    refine ⟨Subtype.val ⁻¹' (e₁ '' closedBall 0 r ∪ e₂ '' closedBall 0 r)ᶜ,
      Subtype.val ⁻¹' annulus r, ?_, (isOpen_annulus r).preimage continuous_subtype_val, ?_,
      sphere_subset_annulus hr (by simpa using not_not.1 hb), fun u hu h => h ?_⟩
    · exact ((((isCompact_closedBall 0 r).image h₁.contMDiff.continuous).union
        ((isCompact_closedBall 0 r).image h₂.contMDiff.continuous)).isClosed.isOpen_compl).preimage
          continuous_subtype_val
    · intro h
      have ha' := hU.subset a.2
      obtain ⟨u, hu, h1, h2⟩ := exists_neck_eq ha' (union_subset_union
        (image_mono (closedBall_subset_ball hrρ)) (image_mono (closedBall_subset_ball hrρ)) h)
      exact ha ⟨⟨⟨u, hu⟩, h1⟩, Subtype.ext h2⟩
    · exact union_subset_union (image_mono ball_subset_closedBall)
        (image_mono ball_subset_closedBall) (neck_mem_image (one_pos.trans hr) hu)
  obtain ⟨W, _, _, _, _, j, k, hj, hk, lj, lk, hjk, hσjk, hor⟩ :=
    GaugeAnalysis.Closure.exists_euclideanGluing hE (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) O σ
      hσ hσl hsep
  obtain ⟨oW, hoW, -⟩ := hor _ _ hσo
  let K : Plane → W := extend Subtype.val k fun _ => k ⟨n₀, hn₀⟩
  have hK : ∀ u : N, K u = k u := Subtype.val_injective.extend_apply _ _
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, oW, j, K, hj.injective, lj,
    hoW, fun u hu => ?_, fun u hu v hv h => ?_, ?_, fun u hu x hx h1 => ?_, fun u hu h => ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (⟨u, hu⟩ : N))
      (Manifold.isLocalDiffeomorph_subtype_val N _) (lk _) (Eventually.of_forall hK)
  · exact congrArg Subtype.val
      (hk.injective ((hK ⟨u, hu⟩).symm.trans (h.trans (hK ⟨v, hv⟩))))
  · refine hjk ▸ congrArg (range j ∪ ·) ?_
    ext w
    exact ⟨fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, (hK _).symm.trans h⟩, fun ⟨u, h⟩ => ⟨u, u.2, (hK u).trans h⟩⟩
  · exact (hK ⟨u, hu⟩).trans ((hσjk x ⟨u, hu⟩).2 ⟨h1, Subtype.ext hx⟩).symm
  · obtain ⟨a, ha⟩ := h
    have hu' : u ∈ annulus ρ := sphere_subset_annulus hρ (by simpa using hu)
    obtain ⟨h, -⟩ := (hσjk a ⟨u, hu'⟩).1 (ha.trans (hK ⟨u, hu'⟩))
    exact h hu

end Neck

end FurtherNotions.StableSurfaceLink
