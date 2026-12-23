/-
Connectedness of necks and of their halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse

/-!
# Connected necks

Up to the group a neck around a surface is connected, and so are its two halves.  A connected piece
remains connected if a part of the middle of a neck is removed, but not the whole of it.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.forall_mem`: parts of necks are connected.
* `FurtherProofs.PropertyP.Piece.IsConnected.restrict`: connected pieces with a hole.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- A connected piece lies in one of two disjoint open sets which cover it. -/
theorem Piece.IsConnected.forall_mem {G : Type} [Group G] {q : G → ℍ[ℝ]} {Q P : Piece G q}
    (hQ : Q.IsConnected) {f : Q → P} (hf : Piece.IsPart f) {D D' : Set P} (hD : IsOpen D)
    (hD' : IsOpen D') (hDD' : Disjoint D D') (hDG : ∀ (g : G), ∀ x ∈ D, g • x ∈ D)
    (h : ∀ x, f x ∈ D ∨ f x ∈ D') (hne : ∃ x, f x ∈ D) (x : Q) : f x ∈ D := by
  have h1 : (f ⁻¹' D)ᶜ = f ⁻¹' D' := by
    ext x
    exact ⟨(h x).resolve_left, fun hx hx' => disjoint_left.1 hDD' hx' hx⟩
  refine (hQ (f ⁻¹' D) ⟨⟨h1 ▸ hD'.preimage hf.contMDiff.continuous⟩,
    hD.preimage hf.contMDiff.continuous⟩ (fun g x hx => ?_) hne).superset (mem_univ x)
  rw [mem_preimage, hf.map_smul]
  exact hDG g _ hx

namespace SurfaceNeck

variable {K : SurfaceNeck}

/-- Annuli are connected. -/
private theorem isPreconnected_annulus {S : Set ℝ} (hS : S.OrdConnected) :
    IsPreconnected {z : ℂ | (Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1) ∧ ‖z‖ ∈ S} := by
  have h1 : Convex ℝ {w : ℂ | w.re ∈ Ioo (-1 : ℝ) 1 ∩ Real.exp ⁻¹' S} :=
    (ordConnected_Ioo.inter (hS.preimage_mono Real.exp_monotone)).convex.is_linear_preimage
      Complex.reLm.isLinear
  convert h1.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn
  ext z
  constructor
  · rintro ⟨h2, h3⟩
    have h4 : 0 < ‖z‖ := (Real.exp_pos _).trans h2.1
    refine ⟨Complex.log z, ⟨⟨?_, ?_⟩, ?_⟩, Complex.exp_log (norm_pos_iff.1 h4)⟩
    · rw [Complex.log_re]
      exact (Real.lt_log_iff_exp_lt h4).2 h2.1
    · rw [Complex.log_re]
      exact (Real.log_lt_iff_lt_exp h4).2 h2.2
    · rwa [mem_preimage, Complex.log_re, Real.exp_log h4]
  · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
    rw [mem_ofPred, Complex.norm_exp]
    exact ⟨⟨Real.exp_lt_exp.2 h2.1, Real.exp_lt_exp.2 h2.2⟩, h3⟩

/-- **The part of a neck over an annulus** is connected up to the group. -/
theorem isConnected_restrict {S : Set ℝ} (hS : S.OrdConnected) (C : Opens K.piece)
    (hC : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ C, g • x ∈ C) (h : ∀ x, x ∈ C ↔ ‖K.plane x‖ ∈ S) :
    (K.piece.restrict C hC).IsConnected :=
  IsLabelling.isConnected_restrict ((isPreconnected_annulus hS).prod isPreconnected_univ) C hC
    (fun _ hp => hp.1.1) fun x => (h x).trans
      ⟨fun hx => ⟨⟨base_mem x, hx⟩, trivial⟩, fun hx => hx.1.2⟩

/-- The part of a neck over an annulus lies in one of two disjoint open sets which cover it. -/
theorem forall_mem {S : Set ℝ} (hS : S.OrdConnected) (hSo : IsOpen S)
    {P : Piece (Fin 2 → ℤˣ) pairTwist} {k : K.piece → P} (hk : Piece.IsPart k) {D D' : Set P}
    (hD : IsOpen D) (hD' : IsOpen D') (hDD' : Disjoint D D')
    (hDG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D) (h : ∀ x, ‖K.plane x‖ ∈ S → k x ∈ D ∨ k x ∈ D')
    (hne : ∃ x, ‖K.plane x‖ ∈ S ∧ k x ∈ D) {x : K.piece} (hx : ‖K.plane x‖ ∈ S) : k x ∈ D := by
  let C : Opens K.piece := ⟨{x | ‖K.plane x‖ ∈ S}, hSo.preimage contMDiff_plane.continuous.norm⟩
  have hC : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ C, g • x ∈ C := fun g x hx => by
    show ‖(K.base (g • x)).1‖ ∈ S
    rwa [base_smul]
  obtain ⟨y, hy, hyD⟩ := hne
  exact (isConnected_restrict hS C hC fun _ => Iff.rfl).forall_mem
    (hk.comp (Piece.isEmbedding_val C hC).isPart) hD hD' hDD' hDG (fun x => h _ x.2)
    ⟨⟨y, hy⟩, hyD⟩ ⟨x, hx⟩

variable (K) in
theorem exists_middle : ∃ x : K.piece, ‖K.plane x‖ = 1 := by
  obtain ⟨s⟩ : Nonempty K := inferInstance
  have h1 : ((1 : ℂ), s) ∈ range K.base := by
    rw [range_base]
    show Real.exp (-1) < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < Real.exp 1
    simp
  exact h1.imp fun x hx => by rw [plane, hx, norm_one]

/-- Both halves of a neck come near to every point of the middle. -/
theorem exists_near_middle {x : K.piece} (hx : ‖K.plane x‖ = 1) {O : Set K.piece} (hO : O ∈ 𝓝 x) :
    (∃ z ∈ O, ‖K.plane z‖ < 1) ∧ ∃ z ∈ O, 1 < ‖K.plane z‖ := by
  have h1 := (isOpenMap_fst.comp isLocalDiffeomorph_base.isOpenMap).image_mem_nhds hO
  have h2 : Tendsto (fun t : ℝ => t • K.plane x) (𝓝 1) (𝓝 (K.plane x)) := by
    have h3 : Continuous fun t : ℝ => t • K.plane x := by fun_prop
    simpa using h3.tendsto 1
  have h4 : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ ∃ z ∈ O, ‖K.plane z‖ = t := by
    filter_upwards [h2.eventually_mem h1, lt_mem_nhds one_pos] with t ht ht0
    obtain ⟨z, hz, hzt⟩ := ht
    refine ⟨ht0, z, hz, ?_⟩
    rw [plane, show (K.base z).1 = t • K.plane x from hzt, norm_smul, hx, mul_one,
      Real.norm_of_nonneg ht0.le]
  constructor
  · obtain ⟨t, ⟨-, z, hz, hzt⟩, ht⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1))).exists
    exact ⟨z, hz, hzt.trans_lt ht⟩
  · obtain ⟨t, ⟨-, z, hz, hzt⟩, ht⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1))).exists
    exact ⟨z, hz, ht.trans_eq hzt.symm⟩

variable (K) in
theorem exists_inner : ∃ x : K.piece, ‖K.plane x‖ < 1 :=
  have ⟨_, hx⟩ := K.exists_middle
  (exists_near_middle hx univ_mem).1.imp fun _ h => h.2

variable (K) in
theorem exists_outer : ∃ x : K.piece, 1 < ‖K.plane x‖ :=
  have ⟨_, hx⟩ := K.exists_middle
  (exists_near_middle hx univ_mem).2.imp fun _ h => h.2

end SurfaceNeck

/-- **A connected piece with a hole** in the middle of a neck is connected, if the middle is not
removed altogether. -/
theorem Piece.IsConnected.restrict {P : Piece (Fin 2 → ℤˣ) pairTwist} (hP : P.IsConnected)
    {K : SurfaceNeck} {k : K.piece → P} (hk : Piece.IsPart k) {U : Opens P}
    (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U)
    (h : ∀ x, x ∈ U ∨ ∃ y, ‖K.plane y‖ = 1 ∧ k y = x) (hy : ∃ y, ‖K.plane y‖ = 1 ∧ k y ∈ U) :
    (P.restrict U hU).IsConnected := by
  obtain ⟨y, hy, hyU⟩ := hy
  have h1 : ∀ z, ‖K.plane z‖ ≠ 1 → k z ∈ U := fun z hz => (h _).resolve_right fun ⟨w, hw, hwz⟩ =>
    hz (hk.injective hwz ▸ hw)
  have key : ∀ D D' : Set P, IsOpen D → IsOpen D' → Disjoint D D' → D ∪ D' = U →
      (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D) → k y ∈ D' → D = ∅ := by
    intro D D' hD hD' hDD' hDU hDG hyD
    have h2 : ∀ x, x ∈ U → x ∈ D ∨ x ∈ D' := fun x hx => hDU.superset hx
    have h3 : ∀ S : Set ℝ, S.OrdConnected → IsOpen S → 1 ∉ S →
        (∀ O ∈ 𝓝 y, ∃ z ∈ O, ‖K.plane z‖ ∈ S) → ∀ z, ‖K.plane z‖ ∈ S → k z ∉ D := by
      intro S hS hSo hS1 hyS z hz hzD
      obtain ⟨w, hw, hwS⟩ := hyS _ ((hD'.preimage hk.contMDiff.continuous).mem_nhds hyD)
      exact disjoint_left.1 hDD' (SurfaceNeck.forall_mem hS hSo hk hD hD' hDD' hDG
        (fun x hx => h2 _ (h1 x fun h => hS1 (h ▸ hx))) ⟨z, hz, hzD⟩ hwS) hw
    have h4 := h3 (Iio 1) ordConnected_Iio isOpen_Iio self_notMem_Iio fun O hO =>
      (SurfaceNeck.exists_near_middle hy hO).1
    have h5 := h3 (Ioi 1) ordConnected_Ioi isOpen_Ioi self_notMem_Ioi fun O hO =>
      (SurfaceNeck.exists_near_middle hy hO).2
    have h6 : ∀ z, k z ∉ D := fun z hz => by
      rcases lt_trichotomy ‖K.plane z‖ 1 with h6 | h6 | h6
      · exact h4 z h6 hz
      · obtain ⟨w, hw, hw1⟩ := (SurfaceNeck.exists_near_middle h6
          ((hD.preimage hk.contMDiff.continuous).mem_nhds hz)).1
        exact h4 w hw1 hw
      · exact h5 z h6 hz
    have h7 : Dᶜ = D' ∪ range k := by
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · rcases h x with hx' | ⟨z, -, rfl⟩
        exacts [.inl ((h2 x hx').resolve_left hx), .inr ⟨z, rfl⟩]
      · rintro (hx | ⟨z, rfl⟩)
        exacts [disjoint_right.1 hDD' hx, h6 z]
    by_contra h8
    exact h6 y ((hP D ⟨⟨h7 ▸ hD'.union hk.isOpenEmbedding.isOpen_range⟩, hD⟩ hDG
      (nonempty_iff_ne_empty.2 h8)).superset trivial)
  intro D hD hDG hne
  obtain ⟨v, hv, hvU⟩ : ∃ v : P.restrict U hU → P, Piece.IsPart v ∧ range v = U :=
    ⟨_, (Piece.isEmbedding_val U hU).isPart, Subtype.range_coe⟩
  have h2 : ∀ E E' : Set (P.restrict U hU), IsClopen E → Eᶜ = E' →
      (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ E, g • x ∈ E) → k y ∈ v '' E' → E = ∅ := by
    rintro E _ hE rfl hEG hy
    refine image_eq_empty.1 (key (v '' E) (v '' Eᶜ) (hv.isOpenEmbedding.isOpenMap _ hE.isOpen)
      (hv.isOpenEmbedding.isOpenMap _ hE.compl.isOpen)
      ((disjoint_image_iff hv.injective).2 disjoint_compl_right) ?_ ?_ hy)
    · rw [← image_union, union_compl_self, image_univ, hvU]
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨g • x, hEG g x hx, hv.map_smul g x⟩
  obtain ⟨x, hx⟩ := hvU.superset hyU
  by_cases hxD : x ∈ D
  · refine compl_empty_iff.1 (h2 Dᶜ D hD.compl (compl_compl D) (fun g z hz hz' => hz ?_)
      ⟨x, hxD, hx⟩)
    simpa using hDG g⁻¹ _ hz'
  · exact absurd (h2 D Dᶜ hD rfl hDG ⟨x, hxD, hx⟩) hne.ne_empty

end FurtherProofs.PropertyP
