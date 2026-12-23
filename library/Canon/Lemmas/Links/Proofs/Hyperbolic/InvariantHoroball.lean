import Canon.Bridge.Proofs.Hyperbolic.EndCusp
import Canon.Lemmas.Hyperbolic.HoroballColumn
import Mathlib.Analysis.Complex.Isometry

/-!
# Torus ends in invariant horoballs

Let `Γ` be the group of a complete hyperbolic structure on a space `X`, and let each element of `Γ`
map a horoball onto itself or off itself. If an end of `X` of the form torus times half-line lies in
the image of the horoball, then the elements of `Γ` that preserve the horoball are the translations
along it by a lattice of rank two, and the end lifts to the horoball equivariantly. Nothing is
assumed about the other ends of `X`, about its volume or about orientations.

The elements that preserve the horoball are isometries of its bounding plane. The end leaves every
compact set and does not come near the plane, so it contains the deep part of the horoball, and the
isometries act cocompactly. They are then represented by loops of the torus, so they commute, and an
isometry that commutes with a cocompact group moves all points by a bounded amount and is a
translation.

## Main definitions

* `Published.Links.SlopeLength.IsInvariantHoroball`: each element of the group maps the horoball
  onto itself or off itself.

## Main results

* `Published.Links.SlopeLength.exists_plane_isometry`: an isometry that preserves a horoball is an
  isometry of the horizontal coordinate.
* `Published.Links.SlopeLength.IsInvariantHoroball.exists_lift`: the lattice and the lift of the
  end.
-/

noncomputable section

open Set Matrix Topology ComplexConjugate
open scoped MatrixGroups

namespace Published.Links.SlopeLength

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The points of the horoball of height one about infinity. -/
theorem mem_horoball_one {p : UpperHalfSpace} : p ∈ horoball 1 ↔ 1 < p.t := by
  simp [horoball]

/-- An isometry that maps the horoball of height one about infinity onto itself is the extension of
an isometry of the plane. -/
theorem exists_plane_isometry_of_image_eq {f : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : f '' horoball 1 = horoball 1) :
    ∃ (A : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ), ∀ p, f p = mk (A p.z + b) p.t p.t_pos := by
  have key : ∀ A : SL(2, ℂ), horoball A = horoball 1 →
      ∃ (u : Circle) (b : ℂ), ∀ p, moebius A p = mk (u * p.z + b) p.t p.t_pos := by
    intro A hA
    have hcol := columnProduct_eq_one_of_horoball_eq hA
    have hc : A 1 0 = 0 := by
      simpa [columnProduct, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hcol
    have ha : A 0 0 * conj (A 0 0) = 1 := by
      simpa [columnProduct, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hcol
    have hn : Complex.normSq (A 0 0) = 1 := by
      rw [Complex.mul_conj] at ha
      exact_mod_cast ha
    have hn' : ‖A 0 0 * A 0 0‖ = 1 := by
      rw [norm_mul, Complex.norm_mul_self_eq_normSq, hn]
    refine ⟨⟨A 0 0 * A 0 0, mem_sphere_zero_iff_norm.2 hn'⟩, A 0 0 * A 0 1,
      fun p => UpperHalfSpace.ext ?_ ?_⟩
    · show (A • p).z = A 0 0 * A 0 0 * p.z + A 0 0 * A 0 1
      rw [smul_z_of_lower_left_eq_zero A hc, sq]
    · show (A • p).t = p.t
      rw [smul_t_of_lower_left_eq_zero A hc, hn, one_mul]
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · rw [moebius_image_horoball, mul_one] at hf
    obtain ⟨u, b, h⟩ := key A hf
    exact ⟨rotation u, b, h⟩
  · have hr : reflection '' horoball 1 = horoball 1 := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact mem_horoball_one.2 (mem_horoball_one.1 hq :)
      · intro hp
        refine ⟨reflection p, mem_horoball_one.2 (mem_horoball_one.1 hp :), ?_⟩
        exact DFunLike.congr_fun reflection_mul_reflection p
    rw [IsometryEquiv.coe_mul, image_comp, hr, moebius_image_horoball, mul_one] at hf
    obtain ⟨u, b, h⟩ := key A hf
    exact ⟨Complex.conjLIE.trans (rotation u), b, fun p => h (reflection p)⟩

/-- An isometry that maps a horoball onto itself is, in the coordinate of the horoball, the
extension of an isometry of the plane. -/
theorem exists_plane_isometry {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : SL(2, ℂ)}
    (h : γ '' horoball g = horoball g) :
    ∃ (A : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ), ∀ p, γ (g • p) = g • mk (A p.z + b) p.t p.t_pos := by
  have hf : (moebius g⁻¹ * γ * moebius g) '' horoball 1 = horoball 1 := by
    rw [IsometryEquiv.coe_mul, image_comp, moebius_image_horoball, mul_one, IsometryEquiv.coe_mul,
      image_comp, h, moebius_image_horoball, inv_mul_cancel]
  obtain ⟨A, b, hA⟩ := exists_plane_isometry_of_image_eq hf
  exact ⟨A, b, fun p => inv_smul_eq_iff.1 (hA p)⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {g : SL(2, ℂ)}
  {e : (Circle × Circle) × ℝ → X}

/-- A compact set in the image of a horoball is the image of a compact set of the horoball. -/
theorem exists_isCompact_subset_horoball {F : Set X} (hF : IsCompact F)
    (hsub : F ⊆ S.proj '' horoball g) :
    ∃ Q : Set UpperHalfSpace, IsCompact Q ∧ (∀ p ∈ Q, 1 < p.t) ∧
      F ⊆ S.proj '' ((fun p => g • p) '' Q) := by
  refine hF.induction_on (p := fun F => ∃ Q : Set UpperHalfSpace, IsCompact Q ∧
    (∀ p ∈ Q, 1 < p.t) ∧ F ⊆ S.proj '' ((fun p => g • p) '' Q))
    ⟨∅, isCompact_empty, by simp, by simp⟩ ?_ ?_ ?_
  · exact fun s t hst ⟨Q, hQ, h1, ht⟩ => ⟨Q, hQ, h1, hst.trans ht⟩
  · rintro s t ⟨Q, hQ, h1, hs⟩ ⟨Q', hQ', h1', ht⟩
    refine ⟨Q ∪ Q', hQ.union hQ', fun p hp => hp.elim (h1 p) (h1' p), ?_⟩
    rw [image_union, image_union]
    exact union_subset_union hs ht
  · intro x hx
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hsub hx
    have hopen : IsOpen {p : UpperHalfSpace | 1 < p.t} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_coords)
    obtain ⟨Q, hQ, hpQ, hQ1⟩ := exists_compact_subset hopen hp
    refine ⟨S.proj '' ((fun p => g • p) '' interior Q), mem_nhdsWithin_of_mem_nhds ?_, Q, hQ, hQ1,
      image_mono (image_mono interior_subset)⟩
    exact (S.proj_isOpenMap _ ((moebius g).toHomeomorph.isOpenMap _ isOpen_interior)).mem_nhds
      ⟨_, ⟨p, hpQ, rfl⟩, rfl⟩

/-- A connected set that misses a level of a torus end lies above the level or off the part above
it. -/
theorem subset_or_disjoint_end (he : Manifold3.IsTorusEnd e) {C : Set X} (hC : IsPreconnected C)
    (hF : Disjoint C (e '' {q | q.2 = 0})) :
    C ⊆ e '' {q | 0 < q.2} ∨ Disjoint C (e '' {q | 0 ≤ q.2}) := by
  rw [← subset_compl_iff_disjoint_right]
  refine hC.subset_or_subset (he.isOpen_image_Ioi 0) (he.isClosed_image_Ici 0).isOpen_compl ?_ ?_
  · exact disjoint_compl_right_iff_subset.2 (image_mono fun q hq => show 0 ≤ q.2 from le_of_lt hq)
  · intro x hx
    by_cases h : x ∈ e '' {q | 0 ≤ q.2}
    · obtain ⟨q, hq, rfl⟩ := h
      refine Or.inl ⟨q, (show 0 < q.2 from lt_of_le_of_ne hq fun h0 => ?_), rfl⟩
      exact disjoint_left.1 hF hx ⟨q, h0.symm, rfl⟩
    · exact Or.inr h

/-- The point with horizontal coordinate `z` and height `exp s`. -/
def point (v : ℂ × ℝ) : UpperHalfSpace := mk v.1 (Real.exp v.2) (Real.exp_pos _)

/-- The point depends continuously on its coordinates. -/
theorem continuous_point : Continuous point := Continuous.subtype_mk (by fun_prop) _

/-- Every point has such coordinates. -/
theorem point_log (p : UpperHalfSpace) : point (p.z, Real.log p.t) = p :=
  UpperHalfSpace.ext rfl (Real.exp_log p.t_pos)

/-- In these coordinates a horoball consists of the points with `0 < s`. -/
theorem smul_point_mem_horoball {v : ℂ × ℝ} : g • point v ∈ horoball g ↔ 0 < v.2 := by
  rw [horoball_eq_image_moebius, show g • point v = moebius g (point v) from rfl,
    (moebius g).injective.mem_set_image]
  exact Real.one_lt_exp_iff

/-- Each element of the group of the structure maps the open horoball with coordinate `g` onto
itself or off itself. -/
def IsInvariantHoroball (S : CompleteStructure X) (g : SL(2, ℂ)) : Prop :=
  ∀ γ ∈ S.Γ, (γ '' horoball g ∩ horoball g).Nonempty → γ '' horoball g = horoball g

/-- Two points of an invariant horoball with the same image are exchanged by an element of the group
that preserves the horoball. -/
theorem IsInvariantHoroball.exists_of_proj_eq (hg : IsInvariantHoroball S g) {v w : ℂ × ℝ}
    (hv : 0 < v.2) (hw : 0 < w.2) (h : S.proj (g • point v) = S.proj (g • point w)) :
    ∃ γ ∈ S.Γ, γ '' horoball g = horoball g ∧ γ (g • point v) = g • point w := by
  obtain ⟨γ, hγ, hγv⟩ := S.proj_eq_iff_exists_mem.1 h
  exact ⟨γ, hγ, hg γ hγ ⟨g • point w, ⟨_, smul_point_mem_horoball.2 hv, hγv⟩,
    smul_point_mem_horoball.2 hw⟩, hγv⟩

/-- An isometry that preserves a horoball, in the coordinates `(z, s)`. -/
theorem exists_apply_smul_point {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : γ '' horoball g = horoball g) :
    ∃ (A : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ), ∀ z s, γ (g • point (z, s)) = g • point (A z + b, s) := by
  obtain ⟨A, b, hA⟩ := exists_plane_isometry h
  exact ⟨A, b, fun z s => hA _⟩

/-- A point determines its coordinates. -/
theorem point_injective : Function.Injective point := fun _ _ h =>
  Prod.ext (congrArg UpperHalfSpace.z h) (Real.exp_injective (congrArg UpperHalfSpace.t h))

/-- The horosphere that bounds an invariant horoball misses the image of the horoball. -/
theorem IsInvariantHoroball.proj_smul_point_zero_notMem (hg : IsInvariantHoroball S g) (z : ℂ) :
    S.proj (g • point (z, 0)) ∉ S.proj '' horoball g := by
  rintro ⟨q, hq, hqz⟩
  obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hqz
  have hcl : g • point (z, 0) ∈ closure (horoball g) := by
    have h0 : (z, (0 : ℝ)) ∈ closure (univ ×ˢ Ioi (0 : ℝ) : Set (ℂ × ℝ)) := by
      rw [closure_prod_eq, closure_Ioi]
      exact ⟨subset_closure (mem_univ z), self_mem_Ici⟩
    have hcont : Continuous fun v => g • point v := (continuous_const_smul g).comp continuous_point
    refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨_, h0, rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    exact smul_point_mem_horoball.2 hv.2
  have hopen : IsOpen (γ '' horoball g) := γ.toHomeomorph.isOpenMap _ (isOpen_horoball g)
  have hmem : g • point (z, 0) ∈ γ '' horoball g := ⟨q, hq, hγq⟩
  have := hg γ hγ (mem_closure_iff.1 hcl _ hopen hmem)
  rw [this, smul_point_mem_horoball] at hmem
  exact lt_irrefl _ hmem

/-- When a torus end lies in the image of an invariant horoball, the elements of the group that
preserve the horoball act cocompactly along it, and the deep part of the horoball lies in the
end. -/
theorem IsInvariantHoroball.exists_bounds (hg : IsInvariantHoroball S g)
    (he : Manifold3.IsTorusEnd e) (hsub : range e ⊆ S.proj '' horoball g) :
    (∃ r : ℝ, ∀ z : ℂ, ∃ γ ∈ S.Γ, γ '' horoball g = horoball g ∧
      ∃ w : ℂ, ‖w‖ ≤ r ∧ ∀ s, γ (g • point (z, s)) = g • point (w, s)) ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∀ z s, T < s → S.proj (g • point (z, s)) ∈ e '' {q | 0 < q.2} := by
  set Q : ℂ × ℝ → X := fun v => S.proj (g • point v) with hQdef
  have hQ : Continuous Q :=
    S.proj_continuous.comp ((continuous_const_smul g).comp continuous_point)
  set F : Set X := e '' {q | q.2 = 0} with hFdef
  have hFsub : F ⊆ S.proj '' horoball g := (image_subset_range _ _).trans hsub
  obtain ⟨K, hK, hK1, hKF⟩ := exists_isCompact_subset_horoball (he.isCompact_level 0) hFsub
  have hKne : K.Nonempty := by
    obtain ⟨_, ⟨p, hp, rfl⟩, -⟩ := hKF ⟨((1, 1), 0), rfl, rfl⟩
    exact ⟨p, hp⟩
  have hct : Continuous UpperHalfSpace.t := continuous_snd.comp continuous_coords
  have hcz : Continuous UpperHalfSpace.z := continuous_fst.comp continuous_coords
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne hct.continuousOn
  obtain ⟨p₁, hp₁, hmax⟩ := hK.exists_isMaxOn hKne hct.continuousOn
  obtain ⟨r, hr⟩ := (hK.image hcz).isBounded.exists_norm_le
  set a : ℝ := Real.log p₀.t with ha
  set b : ℝ := Real.log p₁.t with hb
  have ha0 : 0 < a := Real.log_pos (hK1 p₀ hp₀)
  have hb0 : 0 < b := Real.log_pos (hK1 p₁ hp₁)
  have hmem : ∀ v : ℂ × ℝ, 0 < v.2 → Q v ∈ F → (a ≤ v.2 ∧ v.2 ≤ b) ∧ ∃ γ ∈ S.Γ,
      γ '' horoball g = horoball g ∧
        ∃ w : ℂ, ‖w‖ ≤ r ∧ ∀ s, γ (g • point (v.1, s)) = g • point (w, s) := by
    intro v hv hvF
    obtain ⟨_, ⟨p, hp, rfl⟩, hpv⟩ := hKF hvF
    rw [← point_log p] at hpv
    obtain ⟨γ, hγ, hγg, hγv⟩ := hg.exists_of_proj_eq hv (Real.log_pos (hK1 p hp)) hpv.symm
    obtain ⟨A, c, hA⟩ := exists_apply_smul_point hγg
    have h1 := point_injective (MulAction.injective g ((hA v.1 v.2).symm.trans hγv))
    have h2 : v.2 = Real.log p.t := congrArg Prod.snd h1
    refine ⟨?_, γ, hγ, hγg, A v.1 + c, ?_, hA v.1⟩
    · rw [h2]
      exact ⟨Real.log_le_log p₀.t_pos (hmin hp), Real.log_le_log p.t_pos (hmax hp)⟩
    · rw [show A v.1 + c = p.z from congrArg Prod.fst h1]
      exact hr _ ⟨p, hp, rfl⟩
  have hle : e '' {q | 0 < q.2} ⊆ e '' {q | 0 ≤ q.2} :=
    image_mono fun q hq => show 0 ≤ q.2 from le_of_lt hq
  have hdich : ∀ {D : Set (ℂ × ℝ)}, IsPreconnected D → (∀ v ∈ D, Q v ∉ F) →
      Q '' D ⊆ e '' {q | 0 < q.2} ∨ Disjoint (Q '' D) (e '' {q | 0 ≤ q.2}) := fun hD hDF => by
    refine subset_or_disjoint_end he (hD.image Q hQ.continuousOn) (disjoint_left.2 ?_)
    rintro _ ⟨v, hv, rfl⟩ hvF
    exact hDF v hv hvF
  -- the part near the sphere of the horoball is not in the end
  have hlow : ∀ v : ℂ × ℝ, 0 < v.2 → v.2 < a → Q v ∉ e '' {q | 0 ≤ q.2} := by
    have hpre : IsPreconnected (univ ×ˢ Ioo 0 a : Set (ℂ × ℝ)) :=
      isPreconnected_univ.prod isPreconnected_Ioo
    rcases hdich hpre fun v hv hvF => absurd (hmem v hv.2.1 hvF).1.1 (not_le.2 hv.2.2) with h | h
    · exfalso
      have h0 : ((0 : ℂ), (0 : ℝ)) ∈ closure (univ ×ˢ Ioo 0 a : Set (ℂ × ℝ)) := by
        rw [closure_prod_eq, closure_Ioo ha0.ne]
        exact ⟨subset_closure (mem_univ _), left_mem_Icc.2 ha0.le⟩
      have h1 : Q (0, 0) ∈ e '' {q | 0 ≤ q.2} :=
        closure_minimal (h.trans hle) (he.isClosed_image_Ici 0)
          (image_closure_subset_closure_image hQ ⟨_, h0, rfl⟩)
      exact hg.proj_smul_point_zero_notMem 0 (hsub (image_subset_range _ _ h1))
    · exact fun v h0 h1 => disjoint_left.1 h ⟨v, ⟨mem_univ _, h0, h1⟩, rfl⟩
  -- the end does not lie in a compact part of the horoball
  have hcpt : ¬ ∀ v : ℂ × ℝ, 0 < v.2 → Q v ∈ e '' {q | 0 < q.2} → v.2 ≤ b ∧ ∃ γ ∈ S.Γ,
      γ '' horoball g = horoball g ∧
        ∃ w : ℂ, ‖w‖ ≤ r ∧ ∀ s, γ (g • point (v.1, s)) = g • point (w, s) := by
    intro h
    obtain ⟨t, ht⟩ := he.exists_disjoint_of_isCompact
      (((isCompact_closedBall (0 : ℂ) r).prod (isCompact_Icc (a := a) (b := b))).image hQ)
    set x := e ((1, 1), max t 0 + 1)
    have hx0 : x ∈ e '' {q | 0 < q.2} :=
      ⟨_, show 0 < max t 0 + 1 from add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos, rfl⟩
    have hxt : x ∈ e '' {q | t < q.2} :=
      ⟨_, show t < max t 0 + 1 from (le_max_left t 0).trans_lt (lt_add_one _), rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hpx⟩ := hsub (mem_range_self ((1, 1), max t 0 + 1))
    have hpQ : Q (p.z, Real.log p.t) = x := by
      rw [hQdef]
      simp only [point_log]
      exact hpx
    have hp0 : 0 < Real.log p.t := Real.log_pos hp
    obtain ⟨hb, γ, hγ, -, w, hw, hγw⟩ := h (p.z, Real.log p.t) hp0 (hpQ.symm ▸ hx0)
    refine disjoint_left.1 ht hxt ⟨(w, Real.log p.t), ⟨mem_closedBall_zero_iff.2 hw, ?_, hb⟩, ?_⟩
    · exact not_lt.1 fun hlt => hlow (p.z, Real.log p.t) hp0 hlt (hpQ.symm ▸ hle hx0)
    · rw [← hpQ, hQdef]
      simp only
      rw [← hγw, S.proj_apply_of_mem hγ]
  have hhigh : IsPreconnected (univ ×ˢ Ioi b : Set (ℂ × ℝ)) :=
    isPreconnected_univ.prod isPreconnected_Ioi
  have hhighF : ∀ v ∈ (univ ×ˢ Ioi b : Set (ℂ × ℝ)), Q v ∉ F := fun v hv hvF =>
    absurd (hmem v (hb0.trans hv.2) hvF).1.2 (not_le.2 hv.2)
  have hcocpt : ∀ z : ℂ, ∃ γ ∈ S.Γ, γ '' horoball g = horoball g ∧
      ∃ w : ℂ, ‖w‖ ≤ r ∧ ∀ s, γ (g • point (z, s)) = g • point (w, s) := by
    by_contra hne
    push Not at hne
    obtain ⟨z₁, hz₁⟩ := hne
    have hfar : ∀ z : ℂ, (∀ γ ∈ S.Γ, γ '' horoball g = horoball g →
        ∀ w : ℂ, ‖w‖ ≤ r → ∃ s, γ (g • point (z, s)) ≠ g • point (w, s)) →
        Disjoint (Q '' (univ ×ˢ Ioo 0 a ∪ {z} ×ˢ Ioi 0 ∪ univ ×ˢ Ioi b)) (e '' {q | 0 ≤ q.2}) := by
      intro z hz
      have hpre : IsPreconnected
          (univ ×ˢ Ioo 0 a ∪ {z} ×ˢ Ioi 0 ∪ univ ×ˢ Ioi b : Set (ℂ × ℝ)) := by
        refine IsPreconnected.union (z, b + 1) ?_ ⟨mem_univ _, lt_add_one b⟩ ?_ hhigh
        · exact Or.inr ⟨rfl, hb0.trans (lt_add_one b)⟩
        · exact IsPreconnected.union (z, a / 2) ⟨mem_univ _, half_pos ha0, half_lt_self ha0⟩
            ⟨rfl, half_pos ha0⟩ (isPreconnected_univ.prod isPreconnected_Ioo)
            (isPreconnected_singleton.prod isPreconnected_Ioi)
      refine (hdich hpre ?_).resolve_left fun h => ?_
      · rintro v ((hv | hv) | hv) hvF
        · exact absurd (hmem v hv.2.1 hvF).1.1 (not_le.2 hv.2.2)
        · obtain ⟨-, γ, hγ, hγg, w, hw, hγw⟩ := hmem v hv.2 hvF
          obtain ⟨s, hs⟩ := hz γ hγ hγg w hw
          have hvz : v.1 = z := hv.1
          exact hs (hvz ▸ hγw s)
        · exact hhighF v hv hvF
      · exact hlow (0, a / 2) (half_pos ha0) (half_lt_self ha0)
          (hle (h ⟨_, Or.inl (Or.inl ⟨mem_univ _, half_pos ha0, half_lt_self ha0⟩), rfl⟩))
    refine hcpt fun v hv hvR => ⟨not_lt.1 fun hlt => ?_, ?_⟩
    · exact disjoint_left.1 (hfar z₁ hz₁) ⟨v, Or.inr ⟨mem_univ _, hlt⟩, rfl⟩ (hle hvR)
    · by_contra hne
      push Not at hne
      exact disjoint_left.1 (hfar v.1 hne) ⟨v, Or.inl (Or.inr ⟨rfl, hv⟩), rfl⟩ (hle hvR)
  refine ⟨⟨r, hcocpt⟩, b, hb0.le, fun z s hs => ?_⟩
  rcases hdich hhigh hhighF with h | h
  · exact h ⟨(z, s), ⟨mem_univ _, hs⟩, rfl⟩
  · refine absurd (fun v _ hv => ⟨not_lt.1 fun hlt => ?_, hcocpt v.1⟩) hcpt
    exact disjoint_left.1 h ⟨v, ⟨mem_univ _, hlt⟩, rfl⟩ (hle hv)

/-- A continuous map of a connected space into the preimage of the image of an invariant horoball
stays in the horoball as soon as it meets it. -/
theorem IsInvariantHoroball.mem_horoball (hg : IsInvariantHoroball S g) {α : Type*}
    [TopologicalSpace α] [PreconnectedSpace α] {F : α → UpperHalfSpace} (hF : Continuous F)
    (hp : ∀ v, S.proj (F v) ∈ S.proj '' horoball g) {v₀ : α} (hv₀ : F v₀ ∈ horoball g) (v : α) :
    F v ∈ horoball g := by
  have hopen : ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, IsOpen (F ⁻¹' (γ '' horoball g)) := fun γ =>
    (γ.toHomeomorph.isOpenMap _ (isOpen_horoball g)).preimage hF
  have hclopen : IsClopen (F ⁻¹' horoball g) := by
    refine ⟨⟨?_⟩, (isOpen_horoball g).preimage hF⟩
    have : (F ⁻¹' horoball g)ᶜ = ⋃ γ ∈ {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧
        γ '' horoball g ≠ horoball g}, F ⁻¹' (γ '' horoball g) := by
      ext w
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
      constructor
      · intro hw
        obtain ⟨q, hq, hqw⟩ := hp w
        obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hqw
        exact ⟨γ, ⟨hγ, fun h => hw (h ▸ ⟨q, hq, hγq⟩)⟩, q, hq, hγq⟩
      · rintro ⟨γ, ⟨hγ, hne⟩, hw⟩ hw'
        exact hne (hg γ hγ ⟨_, hw, hw'⟩)
    rw [this]
    exact isOpen_biUnion fun γ _ => hopen γ
  exact (hclopen.eq_univ ⟨v₀, hv₀⟩).ge (mem_univ v)

/-- Products of powers of two elements lie in the group that they generate. -/
theorem zpow_mul_zpow_mem_closure {G : Type*} [Group G] (m l : G) (i j : ℤ) :
    m ^ i * l ^ j ∈ Subgroup.closure {m, l} := by
  have hm : m ∈ Subgroup.closure {m, l} := Subgroup.subset_closure (mem_insert m {l})
  have hl : l ∈ Subgroup.closure {m, l} :=
    Subgroup.subset_closure (mem_insert_of_mem m (mem_singleton l))
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm i) (Subgroup.zpow_mem _ hl j)

/-- The elements of the group that preserve a horoball are closed under products and inverses. -/
theorem mem_and_image_eq_of_mem_closure {m l γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hm : m ∈ S.Γ ∧ m '' horoball g = horoball g) (hl : l ∈ S.Γ ∧ l '' horoball g = horoball g)
    (h : γ ∈ Subgroup.closure {m, l}) : γ ∈ S.Γ ∧ γ '' horoball g = horoball g := by
  induction h using Subgroup.closure_induction with
  | mem γ hγ =>
    rcases hγ with rfl | rfl
    · exact hm
    · exact hl
  | one => exact ⟨S.Γ.one_mem, by rw [IsometryEquiv.coe_one, image_id]⟩
  | mul γ δ _ _ h h' =>
    refine ⟨S.Γ.mul_mem h.1 h'.1, ?_⟩
    rw [IsometryEquiv.coe_mul, image_comp, h'.2, h.2]
  | inv γ _ h =>
    refine ⟨S.Γ.inv_mem h.1, ?_⟩
    nth_rw 1 [← h.2]
    rw [← image_comp, ← IsometryEquiv.coe_mul, inv_mul_cancel, IsometryEquiv.coe_one, image_id]

/-- A torus end in the image of an invariant horoball whose deep part it contains lifts to the
horoball, equivariantly under two commuting elements that generate the group of the horoball. -/
theorem IsInvariantHoroball.exists_lift_aux (hg : IsInvariantHoroball S g)
    (he : Manifold3.IsTorusEnd e) (hsub : range e ⊆ S.proj '' horoball g) {T : ℝ} (hT : 0 ≤ T)
    (hTe : ∀ z s, T < s → S.proj (g • point (z, s)) ∈ e '' {q | 0 < q.2}) :
    ∃ (F : C(ℝ × ℝ × ℝ, UpperHalfSpace)) (M L : S.Γ),
      (∀ x y t : ℝ, S.proj (F (x, y, t)) =
        e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), 0 + Real.exp t)) ∧
      (∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) =
        ((M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q)
          (F (x, y, t))) ∧
      (∀ v, F v ∈ horoball g) ∧ M * L = L * M ∧
      ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, γ ∈ S.Γ ∧ γ '' horoball g = horoball g ↔
        γ ∈ Subgroup.closure
          {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  have cov := S.proj_isCoveringMap
  set Q : C(ℝ × ℝ × ℝ, X) := ⟨fun v =>
    e ((Circle.exp (2 * Real.pi * v.1), Circle.exp (2 * Real.pi * v.2.1)), 0 + Real.exp v.2.2),
    he.isOpenEmbedding.continuous.comp (by fun_prop)⟩ with hQ
  set P₀ : UpperHalfSpace := g • point (0, T + 1) with hP₀
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, S.proj P₀ = Q v₀ := by
    obtain ⟨q, hq, hqP⟩ := hTe 0 (T + 1) (lt_add_one T)
    obtain ⟨θ₁, hθ₁⟩ := Circle.exp_surjective q.1.1
    obtain ⟨θ₂, hθ₂⟩ := Circle.exp_surjective q.1.2
    refine ⟨(θ₁ / (2 * Real.pi), θ₂ / (2 * Real.pi), Real.log q.2), hqP.symm.trans ?_⟩
    simp only [hQ, ContinuousMap.coe_mk, mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ₁, hθ₂,
      Real.exp_log hq, zero_add]
  obtain ⟨F, ⟨hF0, hFQ⟩, -⟩ := cov.existsUnique_continuousMap_lifts Q v₀ P₀ hv₀
  have hproj : ∀ v, S.proj (F v) = Q v := fun v => congrFun hFQ v
  have hball : ∀ v, F v ∈ horoball g := fun v =>
    hg.mem_horoball F.continuous (fun w => hproj w ▸ hsub (mem_range_self _)) (v₀ := v₀)
      (hF0 ▸ smul_point_mem_horoball.2 (show 0 < T + 1 by linarith)) v
  have htr : ∀ d : ℝ × ℝ × ℝ, (∀ v, Q (v + d) = Q v) → ∃ γ : S.Γ,
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball g = horoball g ∧
      ∀ v, F (v + d) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (F v) := by
    intro d hd
    obtain ⟨γ, hγ, hγF⟩ := S.proj_eq_iff_exists_mem.1
      (show S.proj (F 0) = S.proj (F (0 + d)) by rw [hproj, hproj, hd])
    have heq : (fun v => F (v + d)) = fun v => γ (F v) :=
      cov.eq_of_comp_eq (F.continuous.comp (continuous_id.add continuous_const))
        (γ.continuous.comp F.continuous) (funext fun v => by
          show S.proj (F (v + d)) = S.proj (γ (F v))
          rw [S.proj_apply_of_mem hγ, hproj, hproj, hd]) 0 hγF.symm
    exact ⟨⟨γ, hγ⟩, hg γ hγ ⟨_, ⟨_, hball 0, hγF⟩, hball (0 + d)⟩, congrFun heq⟩
  have hper : ∀ x : ℝ, Circle.exp (2 * Real.pi * (x + 1)) = Circle.exp (2 * Real.pi * x) := by
    intro x
    rw [mul_add, mul_one]
    exact Circle.periodic_exp _
  obtain ⟨M, hMg, hM⟩ := htr (1, 0, 0) fun v => by simp [hQ, hper]
  obtain ⟨L, hLg, hL⟩ := htr (0, 1, 0) fun v => by simp [hQ, hper]
  have hequiv : ∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) =
      ((M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q)
        (F (x, y, t)) := fun p q x y t => by
    have hx := apply_add_intCast_of_apply_add_one (σ := fun s => F (s, y + q, t))
      (γ := (M : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (fun s => by simpa using hM (s, y + q, t)) p x
    have hy := apply_add_intCast_of_apply_add_one (σ := fun s => F (x, s, t))
      (γ := (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (fun s => by simpa using hL (x, s, t)) q y
    exact hx.trans (congrArg _ hy)
  refine ⟨F, M, L, fun x y t => hproj (x, y, t), hequiv, hball, ?_, fun γ => ⟨?_, fun h => ?_⟩⟩
  · have h1 : M.1 (L.1 (F 0)) = L.1 (M.1 (F 0)) := by
      rw [← hL, ← hM, ← hM, ← hL, add_right_comm]
    have h2 := S.free (((L * M)⁻¹ * (M * L) : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (Subtype.prop _) (F 0) (by
        show ((L * M : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm _ = _
        exact (IsometryEquiv.symm_apply_eq _).2 h1)
    exact (inv_mul_eq_one.1 (Subtype.ext h2)).symm
  · rintro ⟨hγ, hγg⟩
    obtain ⟨A, b, hA⟩ := exists_apply_smul_point hγg
    let P : C(unitInterval, UpperHalfSpace) :=
      ⟨fun s => g • point ((s : ℝ) * (A 0 + b), T + 1),
        (continuous_const_smul _).comp (continuous_point.comp (by fun_prop))⟩
    have hP0 : P 0 = P₀ := by simp [P, hP₀]
    have hP1 : P 1 = γ P₀ := by
      rw [hP₀, hA]
      simp [P]
    obtain ⟨v, p, q, hv, hv1⟩ := CompleteStructure.IsCuspCoordinates.exists_path_coordinates he
      (t₀ := 0) (c := ⟨fun s => S.proj (P s), S.proj_continuous.comp P.continuous⟩)
      (fun s => hTe _ _ (lt_add_one T))
      (show S.proj (P 1) = S.proj (P 0) by rw [hP1, hP0, S.proj_apply_of_mem hγ])
    have hvQ : ∀ s, S.proj (F (v s)) = S.proj (P s) := fun s => (hproj (v s)).trans (hv s)
    -- the two lifts of the path differ by an element of the group of `M` and `L`
    obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, F (v 0) = ((M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ m *
        (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ n) P₀ := by
      have h0 : Q (v 0) = Q v₀ := by rw [← hproj, hvQ, hP0, hv₀]
      have h1 := he.isOpenEmbedding.injective h0
      simp only [Prod.mk.injEq, zero_add, Real.exp_eq_exp] at h1
      obtain ⟨⟨h11, h12⟩, h13⟩ := h1
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h11
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h12
      refine ⟨m, n, ?_⟩
      have hpi := Real.two_pi_pos.ne'
      rw [← hF0, ← hequiv]
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ h13)
      · exact mul_left_cancel₀ hpi (by rw [hm]; ring)
      · exact mul_left_cancel₀ hpi (by rw [hn]; ring)
    set N : UpperHalfSpace ≃ᵢ UpperHalfSpace := (M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ m *
        (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ n with hN
    set N' : UpperHalfSpace ≃ᵢ UpperHalfSpace := (M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p *
        (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q with hN'
    have hmemG : ∀ i j : ℤ, (M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ i *
        (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ j ∈ S.Γ := fun i j =>
      S.Γ.mul_mem (S.Γ.zpow_mem M.2 i) (S.Γ.zpow_mem L.2 j)
    have heq : (fun s => F (v s)) = fun s => N (P s) :=
      cov.eq_of_comp_eq (F.continuous.comp v.continuous) (N.continuous.comp P.continuous)
        (funext fun s => by
          show S.proj (F (v s)) = S.proj (N (P s))
          rw [S.proj_apply_of_mem (hmemG m n), hvQ]) 0 (by
            show F (v 0) = N (P 0)
            rw [hmn, hP0])
    have h1 : N' (N P₀) = N (γ P₀) := by
      rw [← hmn, ← hP1, ← congrFun heq 1, hv1]
      exact (hequiv p q _ _ _).symm
    have h2 : (N * γ)⁻¹ * (N' * N) = 1 :=
      S.free _ (S.Γ.mul_mem (S.Γ.inv_mem (S.Γ.mul_mem (hmemG m n) hγ))
        (S.Γ.mul_mem (hmemG p q) (hmemG m n))) P₀ ((IsometryEquiv.symm_apply_eq (N * γ)).2 h1)
    have h3 : γ = N⁻¹ * (N' * N) := eq_inv_mul_of_mul_eq (inv_mul_eq_one.1 h2)
    rw [h3]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (zpow_mul_zpow_mem_closure _ _ m n))
      (Subgroup.mul_mem _ (zpow_mul_zpow_mem_closure _ _ p q) (zpow_mul_zpow_mem_closure _ _ m n))
  · exact mem_and_image_eq_of_mem_closure ⟨M.2, hMg⟩ ⟨L.2, hLg⟩ h

/-- An isometry that preserves a horoball and commutes with isometries that act cocompactly along it
is a translation along the horoball. -/
theorem exists_shift_of_commute {r : ℝ} (hr : ∀ z : ℂ, ∃ γ ∈ S.Γ, γ '' horoball g = horoball g ∧
      ∃ w : ℂ, ‖w‖ ≤ r ∧ ∀ s, γ (g • point (z, s)) = g • point (w, s))
    {κ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hκ : κ '' horoball g = horoball g)
    (hcomm : ∀ γ ∈ S.Γ, γ '' horoball g = horoball g → κ * γ = γ * κ) :
    ∃ c : ℂ, ∀ p, κ (g • p) = g • UpperHalfSpace.shift c p := by
  obtain ⟨A, b, hA⟩ := exists_apply_smul_point hκ
  have hbound : ∀ z : ℂ, ‖A z - z‖ ≤ 2 * r + 2 * ‖b‖ := by
    intro z
    obtain ⟨γ, hγ, hγg, w, hw, hγw⟩ := hr z
    obtain ⟨A', b', hA'⟩ := exists_apply_smul_point hγg
    have hw' : w = A' z + b' :=
      congrArg Prod.fst (point_injective (MulAction.injective g ((hγw 0).symm.trans (hA' z 0))))
    have h1 : A (A' z + b') + b = A' (A z + b) + b' := by
      have h2 := DFunLike.congr_fun (hcomm γ hγ hγg) (g • point (z, 0))
      simp only [IsometryEquiv.mul_apply, hA, hA'] at h2
      exact congrArg Prod.fst (point_injective (MulAction.injective g h2))
    have h3 : ‖A z + b - z‖ = ‖A w + b - w‖ := by
      rw [hw', h1, show A' (A z + b) + b' - (A' z + b') = A' (A z + b - z) by
        rw [map_sub]; ring, A'.norm_map]
    calc ‖A z - z‖ = ‖(A z + b - z) - b‖ := by congr 1; ring
      _ ≤ ‖A z + b - z‖ + ‖b‖ := norm_sub_le _ _
      _ = ‖A w + b - w‖ + ‖b‖ := by rw [h3]
      _ ≤ ‖A w + b‖ + ‖w‖ + ‖b‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖A w‖ + ‖b‖ + ‖w‖ + ‖b‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * r + 2 * ‖b‖ := by rw [A.norm_map]; linarith
  have hA1 : ∀ z, A z = z := by
    intro z
    by_contra hne
    have hpos : 0 < ‖A z - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * r + 2 * ‖b‖) / ‖A z - z‖)
    rw [div_lt_iff₀ hpos] at hn
    have h := hbound ((n : ℝ) • z)
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_natCast] at h
    exact absurd h (not_le.2 hn)
  refine ⟨b, fun p => ?_⟩
  have h := hA p.z (Real.log p.t)
  rw [point_log, hA1] at h
  rw [h]
  congr 1
  exact UpperHalfSpace.ext rfl (Real.exp_log p.t_pos)

/-- Two vectors whose integer combinations come near to every point are independent. -/
theorem linearIndependent_of_forall_exists_norm_le {a b : ℂ} {r : ℝ}
    (h : ∀ z : ℂ, ∃ m n : ℤ, ‖z + (m * a + n * b)‖ ≤ r) : LinearIndependent ℝ ![a, b] := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun z _ => ?_)
    (by simp [Complex.finrank_real_complex])
  set V := Submodule.span ℝ (range ![a, b])
  have hV : IsClosed (V : Set ℂ) := V.closed_of_finiteDimensional
  have hab : ∀ m n : ℤ, (m * a + n * b : ℂ) ∈ V := fun m n => by
    have h1 : (m : ℝ) • a + (n : ℝ) • b ∈ V :=
      V.add_mem (V.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (V.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    simpa using h1
  refine hV.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  obtain ⟨m, n, hmn⟩ := h (((N : ℝ) + 1) • z)
  refine ⟨-(((N : ℝ) + 1)⁻¹ • (m * a + n * b)), V.neg_mem (V.smul_mem _ (hab m n)), ?_⟩
  have h1 : z + ((N : ℝ) + 1)⁻¹ • (m * a + n * b) =
      ((N : ℝ) + 1)⁻¹ • (((N : ℝ) + 1) • z + (m * a + n * b)) := by
    rw [smul_add _ (((N : ℝ) + 1) • z), inv_smul_smul₀ hN0.ne']
  rw [dist_eq_norm, sub_neg_eq_add, h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN0.le),
    inv_mul_lt_iff₀ hN0]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-- **A torus end in the image of an invariant horoball is a cusp of rank two.** The end lifts to
the horoball, equivariantly under two translations along it that generate the group of the horoball
and whose vectors are independent. -/
theorem IsInvariantHoroball.exists_lift (hg : IsInvariantHoroball S g)
    (he : Manifold3.IsTorusEnd e) (hsub : range e ⊆ S.proj '' horoball g) :
    ∃ (F : C(ℝ × ℝ × ℝ, UpperHalfSpace)) (M L : S.Γ) (a b : ℂ),
      (∀ x y t : ℝ, S.proj (F (x, y, t)) =
        e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), 0 + Real.exp t)) ∧
      (∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) =
        ((M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q)
          (F (x, y, t))) ∧
      (∀ v, F v ∈ horoball g) ∧ LinearIndependent ℝ ![a, b] ∧
      (∀ p, (M : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift a p) ∧
      (∀ p, (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift b p) ∧
      ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, γ ∈ S.Γ ∧ γ '' horoball g = horoball g ↔
        γ ∈ Subgroup.closure
          {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  obtain ⟨⟨r, hr⟩, T, hT, hTe⟩ := hg.exists_bounds he hsub
  obtain ⟨F, M, L, hproj, hequiv, hball, hML, hK⟩ := hg.exists_lift_aux he hsub hT hTe
  have hcomm : ∀ {γ δ : UpperHalfSpace ≃ᵢ UpperHalfSpace}, γ ∈ Subgroup.closure
      {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)} →
      δ ∈ Subgroup.closure
      {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)} →
      γ * δ = δ * γ := fun hγ hδ => by
    have := Subgroup.isMulCommutative_closure (k :=
      {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) (by
        have hML' := congrArg (Subtype.val : S.Γ → UpperHalfSpace ≃ᵢ UpperHalfSpace) hML
        simp only [Subgroup.coe_mul] at hML'
        rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp [hML'])
    exact setLike_mul_comm hγ hδ
  have hMc := Subgroup.subset_closure (mem_insert (M : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {(L : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
  have hLc := Subgroup.subset_closure (mem_insert_of_mem (M : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (mem_singleton (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)))
  obtain ⟨a, ha⟩ := exists_shift_of_commute hr ((hK _).2 hMc).2
    fun γ hγ hγg => hcomm hMc ((hK γ).1 ⟨hγ, hγg⟩)
  obtain ⟨b, hb⟩ := exists_shift_of_commute hr ((hK _).2 hLc).2
    fun γ hγ hγg => hcomm hLc ((hK γ).1 ⟨hγ, hγg⟩)
  refine ⟨F, M, L, a, b, hproj, hequiv, hball, ?_, ha, hb, hK⟩
  refine linearIndependent_of_forall_exists_norm_le (r := r) fun z => ?_
  obtain ⟨γ, hγ, hγg, w, hw, hγw⟩ := hr z
  obtain ⟨m, n, hmn⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow ha hb).1 ((hK γ).1 ⟨hγ, hγg⟩)
  refine ⟨m, n, ?_⟩
  have h1 := hγw 0
  rw [← hmn, zpow_mul_zpow_apply_smul ha hb] at h1
  rw [show z + (m * a + n * b) = w from congrArg UpperHalfSpace.z (MulAction.injective g h1)]
  exact hw

end Published.Links.SlopeLength
