/-
A thick planar surface with three parallel sutures on each annulus is taut.
-/
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.PlanarBalls
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.PlanarMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.SutureClasses

/-!
# Thick planar surfaces with parallel sutures

A sphere with `n ≥ 2` holes times an interval is taut if each of its annuli has three parallel
sutures.  The sutures on an annulus form a class, and for two of the holes there is a map to the
circle that winds around these two only.

## Main definitions

* `FurtherProofs.PropertyP.IsThickPlanar`

## Main results

* `FurtherProofs.PropertyP.IsThickPlanar.isTaut`
-/

noncomputable section

open Set Function Topology Metric Canon Canon.Sutured GaugeAnalysis.Closure unitInterval
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

section Euler

variable {B : Type} [TopologicalSpace B]

/-- A subset of a product with the interval that lies over `F` and reaches from each of its points
down to the height `v` has the Euler characteristic of `F`. -/
private theorem hasEulerChar_of_down {F : Set B} {Y : Set (B × I)} {v : I}
    (h1 : ∀ p ∈ Y, p.1 ∈ F ∧ v ≤ p.2) (h2 : ∀ q ∈ F, (q, v) ∈ Y)
    (h3 : ∀ p ∈ Y, ∀ s ≤ p.2, v ≤ s → (p.1, s) ∈ Y) {χ : ℤ} (hF : HasEulerChar F χ) :
    HasEulerChar Y χ := by
  let f : C(F, Y) := ⟨fun q => ⟨(q, v), h2 q q.2⟩, by fun_prop⟩
  let g : C(Y, F) := ⟨fun p => ⟨p.1.1, (h1 p p.2).1⟩, by fun_prop⟩
  have hm : ∀ x : I × Y, v ⊔ x.1 * x.2.1.2 ≤ x.2.1.2 := fun x =>
    sup_le (h1 x.2 x.2.2).2 unitInterval.mul_le_right
  refine hF.of_homotopyEquiv ⟨f, g, .refl _, ⟨⟨⟨fun x => ⟨(x.2.1.1, v ⊔ x.1 * x.2.1.2),
    h3 x.2 x.2.2 _ (hm x) le_sup_left⟩, by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩⟩
  · exact Subtype.ext (Prod.ext rfl (by simp [f, g]))
  · exact Subtype.ext (Prod.ext rfl (by simpa using (h1 p p.2).2))

variable {n : ℕ} (d : Discs 0 n)

/-- The rim of a disc is its unit circle. -/
private theorem coe_rim_eq (i : Fin n) (z : Circle) :
    (d.rim i z : Surface.standard 0) = d.disc i z := by
  simp [Discs.band, GaugeAnalysis.Closure.bandPolar]

/-- The rims have Euler characteristic zero. -/
private theorem hasEulerChar_rims : HasEulerChar ↥(⋃ i, range (d.rim i)) 0 := by
  let f : Circle × Fin n → d.body := fun p => d.rim p.2 p.1
  have hf : Continuous f := continuous_prod_of_discrete_right.2 fun i => (d.rim i).continuous
  have hi : Injective f := fun p q h => by
    have h1 := d.band_eq (by norm_num) (by norm_num) (congrArg Subtype.val h)
    exact Prod.ext (Prod.mk.inj h1.2).1 h1.1
  have hr : range f = ⋃ i, range (d.rim i) := by
    ext x
    simp [f, @eq_comm _ _ x, exists_comm (α := Circle)]
  simpa using (hasEulerChar_circle.prod_finite (Fin n)).of_homeomorph
    ((hf.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr))

/-- The Euler characteristic of the bottom of a thick surface with a collar of its rims and an
annulus over each of them. -/
private theorem hasEulerChar_face {u v w : I} (huv : u < v) (hvw : v ≤ w) :
    HasEulerChar {p : d.body × I | p.2 = 0 ∨
      p.1 ∈ ⋃ i, range (d.rim i) ∧ (p.2 ≤ u ∨ p.2 ∈ Icc v w)} (2 - n) := by
  set R := ⋃ i, range (d.rim i)
  set A := {p : d.body × I | p.2 = 0 ∨ p.1 ∈ R ∧ (p.2 ≤ u ∨ p.2 ∈ Icc v w)}
  have h0 : 0 < v := bot_le.trans_lt huv
  have h1 : HasEulerChar ↥(A ∩ {p | p.2 < v}) (2 - n) := by
    have hA : ∀ p ∈ A ∩ {p | p.2 < v}, p.2 = 0 ∨ p.1 ∈ R ∧ p.2 ≤ u := fun p hp =>
      hp.1.imp_right fun h => ⟨h.1, h.2.resolve_right fun h' => hp.2.not_ge h'.1⟩
    refine hasEulerChar_of_down (F := univ) (v := 0) (fun p _ => ⟨trivial, bot_le⟩)
      (fun q _ => show (q, (0 : I)) ∈ A ∩ {p | p.2 < v} from ⟨.inl rfl, h0⟩)
      (fun p hp s hs _ => ⟨(hA p hp).imp (fun h => ?_) fun h => ⟨h.1, .inl (hs.trans h.2)⟩,
        hs.trans_lt hp.2⟩) ?_
    · exact bot_unique (hs.trans h.le)
    · simpa using d.isOfType_body.hasEulerChar.of_homeomorph (Homeomorph.Set.univ _).symm
  have h2 : HasEulerChar ↥(A ∩ {p | u < p.2}) 0 := by
    have hA : ∀ p ∈ A ∩ {p | u < p.2}, p.1 ∈ R ∧ p.2 ∈ Icc v w := fun p hp =>
      (hp.1.resolve_left fun h => (h ▸ hp.2 : u < 0).not_ge bot_le).imp_right
        fun h => h.resolve_left hp.2.not_ge
    exact hasEulerChar_of_down (F := R) (v := v) (fun p hp => ⟨(hA p hp).1, (hA p hp).2.1⟩)
      (fun q hq => show (q, v) ∈ A ∩ {p | u < p.2} from ⟨.inr ⟨hq, .inr ⟨le_rfl, hvw⟩⟩, huv⟩)
      (fun p hp s hs hv => ⟨.inr ⟨(hA p hp).1, .inr ⟨hv, hs.trans (hA p hp).2.2⟩⟩,
        huv.trans_le hv⟩) (hasEulerChar_rims d)
  have h3 : IsEmpty ↥(A ∩ ({p | p.2 < v} ∩ {p | u < p.2})) := ⟨fun ⟨p, hp, h, h'⟩ =>
    hp.elim (fun h0 => (h0 ▸ h' : u < 0).not_ge bot_le) fun h0 =>
      h0.2.elim h'.not_ge fun h0 => h.not_ge h0.1⟩
  have h := HasEulerChar.of_split (isOpen_lt continuous_snd continuous_const)
    (isOpen_lt continuous_const continuous_snd) (fun p _ => ?_) h1 h2 hasEulerChar_of_isEmpty
  · simpa using h
  · exact (lt_or_ge p.2 v).imp id huv.trans_le

end Euler

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The side of the piece is a thick planar surface, positive below and negative above, with three
parallel sutures on each annulus, at the heights `t`. -/
structure IsThickPlanar (P : Piece N) {n : ℕ} (d : Discs 0 n) (f : d.body × I → N)
    (t : Fin 3 → I) : Prop where
  continuous : Continuous f
  injective : Injective f
  range_eq : range f = P.side
  height_eq_zero_iff : ∀ p, P.height (f p) = 0 ↔
    p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ ⋃ i, range (d.rim i)
  sign_zero : ∀ q, 0 < P.sign (f (q, 0))
  sign_one : ∀ q, P.sign (f (q, 1)) < 0
  strictMono : StrictMono t
  sign_pos_iff : ∀ q ∈ ⋃ i, range (d.rim i), ∀ s,
    0 < P.sign (f (q, s)) ↔ s < t 0 ∨ s ∈ Ioo (t 1) (t 2)
  sign_eq_zero_iff : ∀ q ∈ ⋃ i, range (d.rim i), ∀ s, P.sign (f (q, s)) = 0 ↔ s ∈ range t

namespace IsThickPlanar

variable {P : Piece N} {n : ℕ} {d : Discs 0 n} {f : d.body × I → N} {t : Fin 3 → I}

/-- The heights on an annulus where the piece is not negative. -/
private theorem sign_nonneg_iff (h : IsThickPlanar P d f t) {q : d.body}
    (hq : q ∈ ⋃ i, range (d.rim i)) (s : I) :
    0 ≤ P.sign (f (q, s)) ↔ s ≤ t 0 ∨ s ∈ Icc (t 1) (t 2) := by
  have h01 := h.strictMono (show (0 : Fin 3) < 1 by decide)
  have h12 := h.strictMono (show (1 : Fin 3) < 2 by decide)
  rw [le_iff_lt_or_eq, h.sign_pos_iff q hq, eq_comm, h.sign_eq_zero_iff q hq]
  constructor
  · rintro ((h | h) | ⟨m, rfl⟩)
    · exact .inl h.le
    · exact .inr (Ioo_subset_Icc_self h)
    · fin_cases m
      exacts [.inl le_rfl, .inr ⟨le_rfl, h12.le⟩, .inr ⟨h12.le, le_rfl⟩]
  · rintro (h | ⟨h, h'⟩)
    · exact h.lt_or_eq.imp .inl fun h => ⟨0, h.symm⟩
    · rcases h.eq_or_lt with h | h
      · exact .inr ⟨1, h⟩
      · exact h'.lt_or_eq.imp (fun h' => .inr ⟨h, h'⟩) fun h => ⟨2, h.symm⟩

/-- The positive part of the edge. -/
private theorem rPlus_eq (h : IsThickPlanar P d f t) : P.rPlus = f '' {p | p.2 = 0 ∨
    p.1 ∈ ⋃ i, range (d.rim i) ∧ (p.2 ≤ t 0 ∨ p.2 ∈ Icc (t 1) (t 2))} := by
  ext x
  constructor
  · rintro ⟨h0, hs⟩
    obtain ⟨⟨q, s⟩, rfl⟩ := h.range_eq.superset (show x ∈ P.side from h0.ge)
    refine ⟨(q, s), ?_, rfl⟩
    rcases (h.height_eq_zero_iff _).1 h0 with h1 | h1 | h1
    · exact .inl h1
    · obtain rfl : s = 1 := h1
      exact absurd (h.sign_one q) hs.not_gt
    · exact .inr ⟨h1, (h.sign_nonneg_iff h1 s).1 hs⟩
  · rintro ⟨⟨q, s⟩, h0 | h0, rfl⟩
    · obtain rfl : s = 0 := h0
      exact ⟨(h.height_eq_zero_iff _).2 (.inl rfl), (h.sign_zero q).le⟩
    · exact ⟨(h.height_eq_zero_iff _).2 (.inr (.inr h0.1)), (h.sign_nonneg_iff h0.1 s).2 h0.2⟩

/-- The negative part of the edge. -/
private theorem rMinus_eq (h : IsThickPlanar P d f t) : P.rMinus =
    (f ∘ Prod.map id σ) '' {p | p.2 = 0 ∨ p.1 ∈ ⋃ i, range (d.rim i) ∧
      (p.2 ≤ σ (t 2) ∨ p.2 ∈ Icc (σ (t 1)) (σ (t 0)))} := by
  have h01 := h.strictMono (show (0 : Fin 3) < 1 by decide)
  have h12 := h.strictMono (show (1 : Fin 3) < 2 by decide)
  have key : ∀ q ∈ ⋃ i, range (d.rim i), ∀ s, P.sign (f (q, σ s)) ≤ 0 ↔
      s ≤ σ (t 2) ∨ s ∈ Icc (σ (t 1)) (σ (t 0)) := fun q hq s => by
    rw [← not_lt, h.sign_pos_iff q hq, mem_Icc, unitInterval.le_symm_comm,
      unitInterval.symm_le_comm, unitInterval.le_symm_comm (i := s), not_or, not_lt, mem_Ioo,
      not_and, not_lt]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => h.elim
      (fun h => ⟨(h01.trans h12).le.trans h, fun _ => h⟩)
      fun h => ⟨h.2, fun h' => absurd h.1 h'.not_ge⟩⟩
    exact (le_or_gt (σ s) (t 1)).elim (fun h => .inr ⟨h, h1⟩) fun h => .inl (h2 h)
  ext x
  constructor
  · rintro ⟨h0, hs⟩
    obtain ⟨⟨q, s⟩, rfl⟩ := h.range_eq.superset (show x ∈ P.side from h0.ge)
    refine ⟨(q, σ s), ?_, by simp⟩
    rcases (h.height_eq_zero_iff _).1 h0 with h1 | h1 | h1
    · obtain rfl : s = 0 := h1
      exact absurd (h.sign_zero q) hs.not_gt
    · obtain rfl : s = 1 := h1
      exact .inl unitInterval.symm_one
    · exact .inr ⟨h1, (key q h1 _).1 (by rwa [unitInterval.symm_symm])⟩
  · rintro ⟨⟨q, s⟩, h0 | h0, rfl⟩
    · obtain rfl : s = 0 := h0
      exact ⟨(h.height_eq_zero_iff _).2 (.inr (.inl unitInterval.symm_zero)), by
        simpa using (h.sign_one q).le⟩
    · exact ⟨(h.height_eq_zero_iff _).2 (.inr (.inr h0.1)), (key q h0.1 s).2 h0.2⟩

variable [T2Space N]

/-- The side is embedded. -/
private theorem isEmbedding (h : IsThickPlanar P d f t) : IsEmbedding f :=
  have : CompactSpace d.body := isCompact_iff_compactSpace.1 d.isCompact_body
  (h.continuous.isClosedEmbedding h.injective).isEmbedding

/-- The Euler characteristics of the parts of the edge. -/
private theorem eulerCharacteristic_parts (h : IsThickPlanar P d f t) :
    eulerCharacteristic P.rPlus = 2 - n ∧ eulerCharacteristic P.rMinus = 2 - n := by
  have h01 := h.strictMono (show (0 : Fin 3) < 1 by decide)
  have h12 := h.strictMono (show (1 : Fin 3) < 2 by decide)
  refine ⟨HasEulerChar.eulerCharacteristic_eq ?_, HasEulerChar.eulerCharacteristic_eq ?_⟩
  · exact (hasEulerChar_face d h01 h12.le).of_homeomorph
      ((h.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h.rPlus_eq.symm))
  · exact (hasEulerChar_face d (unitInterval.symm_lt_symm.2 h12)
      (unitInterval.symm_le_symm.2 h01.le)).of_homeomorph
      (((h.isEmbedding.comp ((Homeomorph.refl _).prodCongr
        unitInterval.symmHomeomorph).isEmbedding).homeomorphImage _).trans
        (Homeomorph.setCongr h.rMinus_eq.symm))

variable [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- Spheres bound balls in a thick planar surface. -/
private theorem spheresBoundBalls (h : IsThickPlanar P d f t) (o : Manifold.Orientation (𝓡 3) N)
    (hn : 2 ≤ n) : Chartwise.SpheresBoundBalls {x | 0 < P.height x} := by
  let k₀ : Fin n := ⟨0, by omega⟩
  let k₁ : Fin n := ⟨1, by omega⟩
  obtain ⟨e, hes, het⟩ := exists_chart (d.disc k₀ 0)
  have hsymm : Continuous e.symm := continuousOn_univ.1 (het ▸ e.continuousOn_symm)
  have hsrc : ∀ q : d.body, (q : Surface.standard 0) ∈ e.source := fun q =>
    hes ▸ fun hq => d.mem_punctured.1 (d.body_subset_punctured q.2) k₀ hq.symm
  let D : Set (Surface.standard 0) := ⋃ i, d.disc i '' closedBall 0 1
  have hD : IsClosed D := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (d.isOpenEmbedding i).continuous).isClosed
  have hDb : ∀ q, q ∉ D → q ∈ d.body := fun q hq => d.mem_body.2 fun i u hu =>
    not_lt.1 fun hlt => hq (mem_iUnion.2 ⟨i, u, mem_closedBall_zero_iff.2 hlt.le, hu⟩)
  have hDr : ∀ q : d.body, (q : Surface.standard 0) ∈ D ↔ q ∈ ⋃ i, range (d.rim i) := fun q => by
    simp only [D, mem_iUnion]
    refine exists_congr fun i => ⟨fun ⟨u, hu, huq⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
    · have h1 : u ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
        ((mem_closedBall_zero_iff.1 hu).antisymm (d.mem_body.1 q.2 i u huq))
      exact ⟨⟨u, h1⟩, Subtype.ext ((coe_rim_eq d i _).trans huq)⟩
    · exact ⟨z, sphere_subset_closedBall z.2, (coe_rim_eq d i z).symm.trans (congrArg _ hz)⟩
  let V : Set (ℂ × ℝ) := (e.symm ⁻¹' D)ᶜ ×ˢ Ioo 0 1
  refine spheresBoundBalls_of_homeomorph o
    (isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous) (V := V)
    ((hD.preimage hsymm).isOpen_compl.prod isOpen_Ioo) ?_ (fun hc => ?_) ?_
  · have hV : ∀ w : ℂ × ℝ, w ∈ Vᶜ ↔ e.symm w.1 ∈ D ∨ w.2 ∉ Ioo 0 1 := fun w => by
      simp only [V, mem_compl_iff, mem_prod, mem_preimage]
      tauto
    have hD1 : d.disc k₁ 0 ∈ D := mem_iUnion.2 ⟨k₁, 0, by simp, rfl⟩
    have hs1 : d.disc k₁ 0 ∈ e.source := hes ▸ fun hq =>
      absurd (d.eq_of_disc_eq hq).1 (by simp [k₀, k₁])
    have hz1 : e.symm (e (d.disc k₁ 0)) ∈ D := by rwa [e.left_inv hs1]
    have hline : ∀ z, e.symm z ∈ D → IsPreconnected ({z} ×ˢ univ : Set (ℂ × ℝ)) ∧
        ({z} ×ˢ univ : Set (ℂ × ℝ)) ⊆ Vᶜ := fun z hz =>
      ⟨isPreconnected_singleton.prod isPreconnected_univ,
        fun w hw => (hV w).2 (.inl ((mem_singleton_iff.1 hw.1).symm ▸ hz))⟩
    have hlow : IsPreconnected (univ ×ˢ Iic 0 : Set (ℂ × ℝ)) ∧ univ ×ˢ Iic 0 ⊆ Vᶜ :=
      ⟨isPreconnected_univ.prod isPreconnected_Iic,
        fun w hw => (hV w).2 (.inr fun h => h.1.not_ge hw.2)⟩
    have hupp : IsPreconnected (univ ×ˢ Ici 1 : Set (ℂ × ℝ)) ∧ univ ×ˢ Ici 1 ⊆ Vᶜ :=
      ⟨isPreconnected_univ.prod isPreconnected_Ici,
        fun w hw => (hV w).2 (.inr fun h => h.2.not_ge hw.2)⟩
    refine isPreconnected_of_forall (e (d.disc k₁ 0), 0) fun w hw => ?_
    rcases (hV w).1 hw with h1 | h1
    · exact ⟨_, union_subset (hline _ h1).2 hlow.2, .inr ⟨trivial, self_mem_Iic⟩,
        .inl ⟨rfl, trivial⟩,
        (hline _ h1).1.union (w.1, 0) ⟨rfl, trivial⟩ ⟨trivial, self_mem_Iic⟩ hlow.1⟩
    · rcases le_or_gt w.2 0 with h2 | h2
      · exact ⟨_, hlow.2, ⟨trivial, self_mem_Iic⟩, ⟨trivial, h2⟩, hlow.1⟩
      · exact ⟨_, union_subset (hline _ hz1).2 hupp.2, .inl ⟨rfl, trivial⟩,
          .inr ⟨trivial, not_lt.1 fun h3 => h1 ⟨h2, h3⟩⟩,
          (hline _ hz1).1.union (_, 1) ⟨rfl, trivial⟩ ⟨trivial, self_mem_Ici⟩ hupp.1⟩
  · obtain ⟨b, hb⟩ := (hc.image continuous_snd).bddBelow
    have h1 := hb (mem_image_of_mem Prod.snd (show ((0, min b 0 - 1) : ℂ × ℝ) ∈ Vᶜ from fun h1 => by
      linarith [h1.2.1, min_le_right b 0]))
    linarith [min_le_left b 0]
  · let O : Set (d.body × I) := {p | p.1 ∉ ⋃ i, range (d.rim i) ∧ (p.2 : ℝ) ∈ Ioo 0 1}
    have hO : f '' O = {x | 0 < P.height x} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine lt_of_le_of_ne (show 0 ≤ P.height (f p) from h.range_eq.subset (mem_range_self p))
          fun h0 => ?_
        rcases (h.height_eq_zero_iff p).1 h0.symm with h1 | h1 | h1
        · exact hp.2.1.ne' (congrArg Subtype.val h1)
        · exact hp.2.2.ne (congrArg Subtype.val h1)
        · exact hp.1 h1
      · intro hx
        obtain ⟨p, rfl⟩ := h.range_eq.superset (show 0 ≤ P.height x from le_of_lt hx)
        have h0 := mt (h.height_eq_zero_iff p).2 (ne_of_gt hx)
        rw [not_or, not_or] at h0
        exact ⟨p, ⟨h0.2.2, unitInterval.pos_iff_ne_zero.2 h0.1,
          unitInterval.lt_one_iff_ne_one.2 h0.2.1⟩, rfl⟩
    refine (Homeomorph.setCongr hO.symm).trans ((h.isEmbedding.homeomorphImage O).symm.trans
      ⟨⟨fun p => ⟨(e p.1.1, p.1.2), ?_, p.2.2⟩, fun w => ⟨(⟨e.symm w.1.1, hDb _ w.2.1⟩,
        ⟨w.1.2, Ioo_subset_Icc_self w.2.2⟩), ?_, w.2.2⟩, fun p => ?_, fun w => ?_⟩, ?_, ?_⟩)
    · rw [mem_compl_iff, mem_preimage, e.left_inv (hsrc _), hDr]
      exact p.2.1
    · rw [← hDr]
      exact w.2.1
    · exact Subtype.ext (Prod.ext (Subtype.ext (e.left_inv (hsrc _))) rfl)
    · exact Subtype.ext (Prod.ext (e.right_inv (het ▸ mem_univ _)) rfl)
    · have := e.continuousOn.comp_continuous (f := fun p : O => (p.1.1 : Surface.standard 0))
        (by fun_prop) fun p => hsrc _
      exact (this.prodMk (by fun_prop)).subtype_mk _
    · fun_prop

/-- **A thick planar surface with three parallel sutures on each annulus is taut.** -/
theorem isTaut (h : IsThickPlanar P d f t) (o : Manifold.Orientation (𝓡 3) N) (hn : 2 ≤ n) :
    P.IsTaut := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation o.toOther
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : CompactSpace d.body := isCompact_iff_compactSpace.1 d.isCompact_body
  let j : Fin 3 → d.body → N := fun m q => f (q, t m)
  have hj : ∀ m, IsEmbedding (j m) := fun m =>
    ((h.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
      fun q q' hq => (Prod.mk.inj (h.injective hq)).1).isEmbedding
  let K : Fin n × Fin 3 → Set N := fun p => j p.2 '' range (d.rim p.1)
  have hK : ∀ p, IsCompact (K p) ∧ IsConnected (K p) := fun p =>
    ⟨(isCompact_range (d.rim p.1).continuous).image (hj _).continuous,
      (isConnected_range (d.rim p.1).continuous).image _ (hj _).continuous.continuousOn⟩
  refine isTaut_of_sutureClasses hN (h.spheresBoundBalls o hn) (K := K)
    (by simpa using h.eulerCharacteristic_parts.1) (by simpa using h.eulerCharacteristic_parts.2)
    (fun p => (hK p).2) (fun p => (hK p).1.isClosed) ?_ ?_
    (c := Prod.fst) (fun k => ?_) ⟨0, by omega⟩ fun k hk => ?_
  · rintro ⟨i, m⟩ ⟨i', m'⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ ⟨_, ⟨z', rfl⟩, h1⟩
    obtain ⟨h2, h3⟩ := Prod.mk.inj (h.injective h1)
    exact hne (Prod.ext (d.band_eq (by norm_num) (by norm_num) (congrArg Subtype.val h2)).1.symm
      (h.strictMono.injective h3).symm)
  · ext x
    constructor
    · rintro ⟨_, ⟨⟨i, m⟩, rfl⟩, q, hq, rfl⟩
      have hq' : q ∈ ⋃ i, range (d.rim i) := mem_iUnion_of_mem i hq
      exact ⟨(h.height_eq_zero_iff _).2 (.inr (.inr hq')),
        (h.sign_eq_zero_iff q hq' _).2 (mem_range_self m)⟩
    · rintro ⟨h0, hs⟩
      obtain ⟨⟨q, s⟩, rfl⟩ := h.range_eq.superset (show x ∈ P.side from h0.ge)
      rcases (h.height_eq_zero_iff _).1 h0 with h1 | h1 | h1
      · obtain rfl : s = 0 := h1
        exact absurd hs (h.sign_zero q).ne'
      · obtain rfl : s = 1 := h1
        exact absurd hs (h.sign_one q).ne
      · obtain ⟨m, rfl⟩ := (h.sign_eq_zero_iff q h1 s).1 hs
        obtain ⟨i, hi⟩ := mem_iUnion.1 h1
        exact mem_iUnion.2 ⟨(i, m), q, hi, rfl⟩
  · have h1 : {p : Fin n × Fin 3 | p.1 = k} = {k} ×ˢ univ := by
      ext p
      simp
    rw [h1, ncard_prod, ncard_singleton, ncard_univ, Nat.card_fin]
    decide
  · obtain ⟨a, ha, ha1, har⟩ := exists_map_of_discs d hk
    have hf := h.isEmbedding
    have hfa : extend f (fun p => a p.1) 1 ∘ f = fun p => a p.1 := extend_comp hf.injective _ _
    refine ⟨extend f (fun p => a p.1) 1, ?_, fun x hx => ?_, fun ⟨i, m⟩ => ?_⟩
    · rw [← h.range_eq, ← image_univ, hf.isInducing.continuousOn_image_iff, hfa]
      refine ha.comp (by fun_prop) fun p _ => ?_
      have h1 := d.mem_punctured.1 (d.body_subset_punctured p.1.2)
      exact fun h2 => h2.elim (fun h2 => h1 k h2.symm) fun h2 => h1 _ (mem_singleton_iff.1 h2).symm
    · obtain ⟨p, rfl⟩ := h.range_eq.superset hx
      rw [hf.injective.extend_apply, ha1]
    · have h1 : d.disc i '' sphere 0 1 = Subtype.val '' range (d.rim i) := by
        rw [← range_comp]
        ext x
        exact ⟨fun ⟨u, hu, hx⟩ => ⟨⟨u, hu⟩, (coe_rim_eq d i _).trans hx⟩,
          fun ⟨z, hx⟩ => ⟨z, z.2, (coe_rim_eq d i z).symm.trans hx⟩⟩
      have h2 : extend f (fun p => a p.1) 1 ∘ j m = a ∘ Subtype.val := by
        funext q
        exact congrFun hfa (q, t m)
      rw [← hasRootOn_comp_iff (hj m), h2, hasRootOn_comp_iff .subtypeVal, ← h1, har i 1 one_pos]
      tauto

end IsThickPlanar

end FurtherProofs.PropertyP

end
