/-
Surfaces which are the fibres of a map to the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting

/-!
# Fibres of maps to the plane

The fibres of a proper map from an open part of a four-manifold to a part of the plane move with the
point of the plane.  They may be given by any functions on the plane which preserve its orientation.

## Main definitions

* `FurtherProofs.PropertyP.IsPlaneMap c V D`: proper maps from `V` to the part `D` of the plane.
* `FurtherProofs.PropertyP.Place.IsPoint c V z p`: the surface of `p` is the fibre over `z`.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.eq_of_isPoint`: one surface.
* `FurtherProofs.PropertyP.IsInvariant.eq_of_forall₂_isPoint`: lists of surfaces.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Near a zero a function which preserves the orientation of the plane can be joined to a complex
linear one without further zeros. -/
theorem exists_eventually_eq_of_add_eq_zero {Q : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hQ : HasFDerivAt Q L z) (h0 : Q z = 0) (hL : 0 < (conj (L 1) * L Complex.I).im) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t : ℝ) * Q w + t * (a * (w - z)) = 0 → w = z := by
  set a : ℂ := (L 1 - Complex.I * L Complex.I) / 2
  set b : ℂ := (L 1 + Complex.I * L Complex.I) / 2
  have hab : ‖b‖ < ‖a‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [a, b] at hL ⊢
    simp at hL ⊢
    nlinarith
  have hLv : ∀ v, L v = a * v + b * conj v := fun v => by
    have h1 : L v = v.re * L 1 + v.im * L Complex.I := by
      have h2 : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
      conv_lhs => rw [h2, map_add, map_smul, map_smul]
      simp
    have h2 : conj v = v.re - v.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [h1, h2]
    simp only [a, b]
    linear_combination (L 1 - Complex.I * L Complex.I) / 2 * Complex.re_add_im v +
      v.im * L Complex.I * Complex.I_sq
  refine ⟨a, norm_pos_iff.1 ((norm_nonneg b).trans_lt hab), ?_⟩
  filter_upwards [hQ.isLittleO.def (half_pos (sub_pos.2 hab))] with w hw t ht h
  rw [h0, sub_zero] at hw
  have h1 : a * (w - z) =
      (1 - t : ℝ) * (-(Q w - L (w - z)) - b * conj (w - z)) := by
    rw [hLv]
    push_cast at h ⊢
    linear_combination h
  have h2 : ‖a‖ * ‖w - z‖ ≤ 1 * ((‖a‖ - ‖b‖) / 2 * ‖w - z‖ + ‖b‖ * ‖w - z‖) := by
    rw [← norm_mul, h1, norm_mul]
    refine mul_le_mul ?_ ((norm_sub_le _ _).trans ?_) (norm_nonneg _) zero_le_one
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [norm_neg, norm_mul, Complex.norm_conj]
      exact add_le_add_left hw _
  have h3 : ‖w - z‖ ≤ 0 := by nlinarith [norm_nonneg (w - z)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

section Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {c : X → ℂ} {V : Set X} {D : Set ℂ}
  {z z' : ℂ} {p : Place X}

/-- The function `c` is a smooth invariant map of the open set `V` to the plane, which is proper
over `D`. -/
structure IsPlaneMap (c : X → ℂ) (V : Set X) (D : Set ℂ) : Prop where
  isOpen : IsOpen V
  smul_mem (g : G) {x : X} : x ∈ V → g • x ∈ V
  apply_smul (g : G) {x : X} : x ∈ V → c (g • x) = c x
  contMDiffOn : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ c V
  isCompact {C : Set ℂ} : IsCompact C → C ⊆ D → IsCompact {x | x ∈ V ∧ c x ∈ C}

/-- The surface of the place `p` is the fibre of `c` over `z`.  Next to it the function of `p` is
that of `c` up to a map `Q` of the plane which preserves the orientation. -/
structure Place.IsPoint (c : X → ℂ) (V : Set X) (z : ℂ) (p : Place X) : Prop where
  zeros_eq : p.zeros = {x | x ∈ V ∧ c x = z}
  exists_eq : ∃ (Q : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ), Q z = 0 ∧ HasFDerivAt Q L z ∧
    0 < (conj (L 1) * L Complex.I).im ∧ ∀ x ∈ p.zeros, ∀ᶠ y in 𝓝 x, p.toFun y = Q (c y)

namespace IsPlaneMap

variable (hc : IsPlaneMap c V D)

/-- The fibre over a point. -/
def place (hz : z ∈ D) : Place X where
  region := V
  toFun x := c x - z
  isOpen_region := hc.isOpen
  smul_mem := hc.smul_mem
  apply_smul g x hx := by rw [hc.apply_smul g hx]
  contMDiffOn := hc.contMDiffOn.sub contMDiffOn_const
  isCompact := by
    simpa [sub_eq_zero] using hc.isCompact isCompact_singleton (singleton_subset_iff.2 hz)

theorem zeros_place (hz : z ∈ D) : (hc.place hz).zeros = {x | x ∈ V ∧ c x = z} := by
  simp [Place.zeros, place, sub_eq_zero]

/-- The fibres are moved along segments. -/
theorem isMove_place (hz : z ∈ D) (hz' : z' ∈ D) (h : segment ℝ z z' ⊆ D) :
    (hc.place hz).IsMove (hc.place hz') := by
  have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞
      (fun y : ℝ × X => c y.2 - (z + y.1 * (z' - z))) (univ ×ˢ V) := by
    have h2 : ContDiff ℝ ∞ fun t : ℝ => z + t * (z' - z) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact (hc.contMDiffOn.comp contMDiffOn_snd fun y hy => hy.2).sub
      (h2.contMDiff.comp contMDiff_fst).contMDiffOn
  refine ⟨V, fun y => c y.2 - (z + y.1 * (z' - z)), fun _ => 1, hc.isOpen,
    fun g x hx => hc.smul_mem g hx, ⟨subset_inter subset_rfl subset_rfl,
      union_subset (fun x hx => hx.1) fun x hx => hx.1⟩, h1, contMDiffOn_const,
    fun g x hx => ⟨rfl, fun t => by simp only [hc.apply_smul g hx]⟩,
    fun x hx => ⟨by simp [place], one_ne_zero, by simp [place]⟩, ?_⟩
  have h2 : IsCompact (segment ℝ z z') := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have h3 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (hc.isCompact h2 h)
  have h4 : {y : ℝ × X | y.1 ∈ Icc 0 1 ∧ y.2 ∈ V ∧ c y.2 - (z + y.1 * (z' - z)) = 0} =
      (Icc (0 : ℝ) 1 ×ˢ {x | x ∈ V ∧ c x ∈ segment ℝ z z'}) ∩
        (fun y : ℝ × X => c y.2 - (z + y.1 * (z' - z))) ⁻¹' {0} := by
    ext y
    refine ⟨fun hy => ⟨⟨hy.1, hy.2.1, ?_⟩, hy.2.2⟩, fun hy => ⟨hy.1.1, hy.1.2.1, hy.2⟩⟩
    rw [segment_eq_image', sub_eq_zero.1 hy.2.2]
    exact ⟨y.1, hy.1, by simp⟩
  rw [h4]
  exact h3.of_isClosed_subset ((h1.continuousOn.mono fun y hy =>
    ⟨mem_univ _, hy.2.1⟩).preimage_isClosed_of_isClosed h3.isClosed isClosed_singleton)
      inter_subset_left

end IsPlaneMap

/-- A place which is a point is moved to the fibre. -/
theorem Place.IsPoint.isMove (hp : p.IsPoint c V z) (hc : IsPlaneMap c V D) (hz : z ∈ D) :
    p.IsMove (hc.place hz) := by
  obtain ⟨Q, L, h0, hQ, hL, hpQ⟩ := hp.exists_eq
  obtain ⟨a, ha, hw⟩ := exists_eventually_eq_of_add_eq_zero hQ h0 hL
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 hw
  have hz' : ∀ x ∈ p.zeros, x ∈ V ∧ c x = z := fun x hx => by rwa [hp.zeros_eq] at hx
  -- the points next to the surface
  let A : Set X := {x | x ∈ p.region ∩ V ∧ p.toFun x = Q (c x)}
  have hA : ∀ (g : G), ∀ x ∈ A, g • x ∈ A := fun g x hx =>
    ⟨⟨p.smul_mem g hx.1.1, hc.smul_mem g hx.1.2⟩, by
      rw [p.apply_smul g hx.1.1, hc.apply_smul g hx.1.2, hx.2]⟩
  have hAi : ∀ (g : G), ∀ x ∈ interior A, g • x ∈ interior A := fun g x hx =>
    interior_maximal (s := A) (t := (fun y => g⁻¹ • y) ⁻¹' interior A)
      (fun y hy => by simpa using hA g _ (interior_subset hy))
      (isOpen_interior.preimage (X.isTwist.contMDiff_smul g⁻¹).continuous) (by simpa using hx)
  have hzA : p.zeros ⊆ interior A := fun x hx => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hpQ x hx, p.isOpen_region.mem_nhds hx.1, hc.isOpen.mem_nhds (hz' x hx).1]
      with y h1 h2 h3 using ⟨⟨h2, h3⟩, h1⟩
  have hU : ∀ x ∈ interior A ∩ (V ∩ c ⁻¹' N), x ∈ p.region ∧ x ∈ V ∧ p.toFun x = Q (c x) ∧
      c x ∈ N := fun x hx =>
    ⟨(interior_subset hx.1).1.1, hx.2.1, (interior_subset hx.1).2, hx.2.2⟩
  have hzU : p.zeros ⊆ interior A ∩ (V ∩ c ⁻¹' N) := fun x hx =>
    ⟨hzA hx, (hz' x hx).1, by rw [mem_preimage, (hz' x hx).2]; exact hzN⟩
  refine ⟨interior A ∩ (V ∩ c ⁻¹' N),
    fun y => (1 - y.1 : ℝ) * p.toFun y.2 + y.1 * (a * (c y.2 - z)), fun _ => a,
    isOpen_interior.inter (hc.contMDiffOn.continuousOn.isOpen_inter_preimage hc.isOpen hNo),
    fun g x hx => ⟨hAi g x hx.1, hc.smul_mem g hx.2.1, ?_⟩,
    ⟨fun x hx => ⟨(hU x hx).1, hx.2.1⟩, union_subset hzU ?_⟩, ?_, contMDiffOn_const,
    fun g x hx => ⟨rfl, fun t => ?_⟩, fun x hx => ⟨?_, ha, ?_⟩, ?_⟩
  · rw [mem_preimage, hc.apply_smul g hx.2.1]
    exact hx.2.2
  · rw [hc.zeros_place hz, ← hp.zeros_eq]
    exact hzU
  · have h1 : ContDiff ℝ ∞ fun w : ℝ × ℂ × ℂ =>
        (1 - w.1 : ℝ) * w.2.1 + w.1 * (a * (w.2.2 - z)) := by
      have h2 : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
      exact ((h2.comp (contDiff_const.sub contDiff_fst)).mul (contDiff_fst.comp contDiff_snd)).add
        ((h2.comp contDiff_fst).mul (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).sub
          contDiff_const)))
    exact h1.contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk_space
      ((p.contMDiffOn.comp contMDiffOn_snd fun y hy => (hU _ hy.2).1).prodMk_space
        (hc.contMDiffOn.comp contMDiffOn_snd fun y hy => hy.2.2.1)))
  · simp only [p.apply_smul g (hU x hx).1, hc.apply_smul g hx.2.1]
  · simp
  · simp [IsPlaneMap.place]
  · have h1 : {y : ℝ × X | y.1 ∈ Icc 0 1 ∧ y.2 ∈ interior A ∩ (V ∩ c ⁻¹' N) ∧
        (1 - y.1 : ℝ) * p.toFun y.2 + y.1 * (a * (c y.2 - z)) = 0} = Icc 0 1 ×ˢ p.zeros := by
      ext y
      constructor
      · rintro ⟨ht, hy, h⟩
        obtain ⟨h2, h3, h4, h5⟩ := hU y.2 hy
        rw [h4] at h
        have h6 := hN _ h5 y.1 ht h
        exact ⟨ht, h2, by rw [h4, h6, h0]⟩
      · rintro ⟨ht, hy⟩
        exact ⟨ht, hzU hy, by rw [hy.2, (hz' y.2 hy).2]; simp⟩
    rw [h1]
    exact isCompact_Icc.prod p.isCompact

section Map

variable {Y : Piece G q} {f : X → Y} (hf : Piece.IsPart f)

include hf

/-- The image of a map to the plane in a larger piece. -/
theorem IsPlaneMap.map (hc : IsPlaneMap c V D) :
    IsPlaneMap (Function.extend f c 0) (f '' V) D where
  isOpen := hf.isOpenEmbedding.isOpenMap _ hc.isOpen
  smul_mem g {y} := by
    rintro ⟨x, hx, rfl⟩
    exact ⟨g • x, hc.smul_mem g hx, hf.map_smul g x⟩
  apply_smul g {y} := by
    rintro ⟨x, hx, rfl⟩
    rw [← hf.map_smul, hf.injective.extend_apply, hf.injective.extend_apply, hc.apply_smul g hx]
  contMDiffOn := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : Function.extend f c 0 ∘ f = c := funext fun x => hf.injective.extend_apply _ _ x
    refine ((hf.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [h1]
    exact (hc.contMDiffOn x hx).contMDiffAt (hc.isOpen.mem_nhds hx)
  isCompact {C} hC hCD := by
    have h1 : {y | y ∈ f '' V ∧ Function.extend f c 0 y ∈ C} = f '' {x | x ∈ V ∧ c x ∈ C} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        rw [hf.injective.extend_apply] at hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rwa [hf.injective.extend_apply]⟩
    rw [h1]
    exact (hc.isCompact hC hCD).image hf.contMDiff.continuous

/-- The image of a place which is a point. -/
theorem Place.IsPoint.map (hp : p.IsPoint c V z) :
    (p.map hf).IsPoint (Function.extend f c 0) (f '' V) z where
  zeros_eq := by
    have h1 : ∀ x, x ∈ p.zeros ↔ x ∈ V ∧ c x = z := fun x => by rw [hp.zeros_eq]; rfl
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      have h2 := (h1 x).1 ⟨hx, (hf.injective.extend_apply _ _ x).symm.trans h⟩
      exact ⟨⟨x, h2.1, rfl⟩, (hf.injective.extend_apply _ _ x).trans h2.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      have h2 := (h1 x).2 ⟨hx, (hf.injective.extend_apply _ _ x).symm.trans h⟩
      exact ⟨⟨x, h2.1, rfl⟩, (hf.injective.extend_apply _ _ x).trans h2.2⟩
  exists_eq := by
    obtain ⟨Q, L, h0, hQ, hL, hpQ⟩ := hp.exists_eq
    refine ⟨Q, L, h0, hQ, hL, ?_⟩
    rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    rw [← hf.isOpenEmbedding.map_nhds_eq x, eventually_map]
    filter_upwards [hpQ x ⟨hx, (hf.injective.extend_apply _ _ x).symm.trans h⟩] with w hw
    rw [hf.injective.extend_apply, ← hw]
    exact hf.injective.extend_apply _ _ w

end Map

end Piece

namespace IsInvariant

variable {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
  {c : X.toPiece → ℂ} {V : Set X.toPiece} {D : Set ℂ} (hc : IsPlaneMap c V D)

include hn hX hc

/-- **A fibre is moved with the point.** -/
theorem eq_of_isPoint {z z' : ℂ} (h : segment ℝ z z' ⊆ D) {p p' : Place X.toPiece}
    (hp : p.IsPoint c V z) (hp' : p'.IsPoint c V z') {l : List (Place X.toPiece)}
    (hl : IsSeparated (p :: l)) (hl' : IsSeparated (p' :: l)) : n X (p :: l) = n X (p' :: l) := by
  have h1 : ∀ {w : ℂ} (hw : w ∈ D) {r : Place X.toPiece}, r.IsPoint c V w →
      IsSeparated (r :: l) → IsSeparated (hc.place hw :: l) := fun hw r hr h => by
    rw [IsSeparated, List.pairwise_cons] at h ⊢
    rwa [hc.zeros_place hw, ← hr.zeros_eq]
  have hz := h (left_mem_segment ℝ z z')
  have hz' := h (right_mem_segment ℝ z z')
  rw [hn.move hX hl (h1 hz hp hl) (hp.isMove hc hz), hn.move hX hl' (h1 hz' hp' hl')
    (hp'.isMove hc hz')]
  exact hn.move hX (h1 hz hp hl) (h1 hz' hp' hl') (hc.isMove_place hz hz' h)

/-- **Fibres are moved with the points**, one after the other. -/
theorem eq_of_forall₂_isPoint {m m' : List (Place X.toPiece)}
    (h : List.Forall₂ (fun p p' => ∃ z z', segment ℝ z z' ⊆ D ∧ p.IsPoint c V z ∧
      p'.IsPoint c V z') m m') {l : List (Place X.toPiece)} (hl : IsSeparated (m ++ l))
    (hl' : IsSeparated (m' ++ l)) (hm : ∀ p ∈ m, ∀ p' ∈ m', Disjoint p.zeros p'.zeros) :
    n X (m ++ l) = n X (m' ++ l) := by
  induction h generalizing l with
  | nil => rfl
  | @cons p p' m m' hp h ih =>
    obtain ⟨z, z', hz, hp, hp'⟩ := hp
    have hs : ∀ r : List (Place X.toPiece), IsSeparated (r ++ p' :: l) ↔
        IsSeparated (p' :: (r ++ l)) := fun r =>
      List.Perm.pairwise_iff (fun h => h.symm) List.perm_middle
    have h1 : IsSeparated (p' :: (m ++ l)) := by
      refine List.pairwise_cons.2 ⟨fun r hr => ?_, (List.pairwise_cons.1 hl).2⟩
      rcases List.mem_append.1 hr with hr | hr
      · exact (hm r (List.mem_cons_of_mem _ hr) p' List.mem_cons_self).symm
      · exact (List.pairwise_cons.1 hl').1 r (List.mem_append_right _ hr)
    have h2 := ih ((hs m).2 h1) ((hs m').2 hl') fun r hr r' hr' =>
      hm r (List.mem_cons_of_mem _ hr) r' (List.mem_cons_of_mem _ hr')
    rw [hn.perm hX ((hs m).2 h1) List.perm_middle,
      hn.perm hX ((hs m').2 hl') List.perm_middle] at h2
    exact (hn.eq_of_isPoint hX hc hz hp hp' hl h1).trans h2

end IsInvariant

end FurtherProofs.PropertyP
