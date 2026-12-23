/-
Dots pass through diagrams with radial collars.
-/
import Canon.Lemmas.FurtherNotions.Models.Discs.DottedCylinders
import Canon.Lemmas.FurtherNotions.Models.Twist.Shells.Core

/-!
# Dots pass through shells

A diagram with one centred ball, whose surface is a product with a segment near both ends, carries
the dot on a component of its inner link to the dot on a component of its outer link, if the two
components belong to one piece of the surface: both composites are the diagram with one dot, and
the dot slides.

## Main results

* `StatementNotions.totalMap_comp_dotMap_of_collars`: dots pass through a shell.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {K K' M : SphereLink} {r ρ : ℝ}

/-- The two parts of a diagram cut at a centred sphere are inserted into each other. -/
theorem isInsertion_of_cut {E : Diagram (fun _ : Unit => K) K'} {D₁ : Diagram (fun _ : Unit => K) M}
    {D₂ : Diagram (fun _ : Unit => M) K'} (hρ : 0 < ρ)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hb₁ : ∀ p ∈ closedBall (0 : E4) 1, (D₁.ball ()).toFun p = (r / ρ) • p)
    (hb₂ : ∀ p, (D₂.ball ()).toFun p = ρ • p)
    (hc₁ : (fun x : E4 => ρ • x) '' D₁.surface.carrier = {x | x ∈ E.surface.carrier ∧ ‖x‖ ≤ ρ})
    (hf₁ : Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => ρ • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => ρ • x) '' D₁.surface.frames =
        {q | q ∈ E.surface.frames ∧ ‖q.1.proj‖ ≤ ρ})
    (hn₁ : tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => ρ • x) '' D₁.surface.normal =
        {v | v ∈ E.surface.normal ∧ ‖v.proj‖ ≤ ρ})
    (hc₂ : D₂.surface.carrier = {x | x ∈ E.surface.carrier ∧ ρ ≤ ‖x‖})
    (hf₂ : D₂.surface.frames = {q | q ∈ E.surface.frames ∧ ρ ≤ ‖q.1.proj‖})
    (hn₂ : D₂.surface.normal = {v | v ∈ E.surface.normal ∧ ρ ≤ ‖v.proj‖}) :
    IsInsertion D₁ D₂.asOption.ball D₂.asOption.surface E.asSum.ball E.asSum.surface := by
  have hbf : (D₂.ball ()).toFun = fun x : E4 => ρ • x := funext hb₂
  have himg : ∀ x : E4, x ∈ (D₂.ball ()).image ↔ ‖x‖ ≤ ρ := fun x => by
    rw [Ball.image, hbf]
    refine ⟨?_, fun h => ⟨ρ⁻¹ • x, ?_, smul_inv_smul₀ hρ.ne' x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hy)
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
      exact (inv_mul_le_iff₀ hρ).2 (by simpa using h)
  have hopen : ∀ x : E4, x ∉ (D₂.ball ()).toFun '' Metric.ball 0 1 ↔ ρ ≤ ‖x‖ := fun x => by
    rw [hbf, ← not_lt, not_iff_not]
    refine ⟨?_, fun h => ⟨ρ⁻¹ • x, ?_, smul_inv_smul₀ hρ.ne' x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hy)
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
      exact (inv_mul_lt_iff₀ hρ).2 (by simpa using h)
  refine ⟨fun _ p hp => ?_, fun e => e.elim, Surface.isUnionAlong_of_cut (D₂.ball ()) ?_ ?_ ?_ ?_
    ?_ ?_⟩
  · refine (hb p hp).trans ?_
    show r • p = (D₂.ball ()).toFun ((D₁.ball ()).toFun p)
    rw [hb₁ p hp, hb₂, smul_smul, mul_div_cancel₀ _ hρ.ne']
  · exact hc₂.trans (Set.ext fun x => and_congr_right fun _ => (hopen x).symm)
  · exact hf₂.trans (Set.ext fun x => and_congr_right fun _ => (hopen _).symm)
  · exact hn₂.trans (Set.ext fun x => and_congr_right fun _ => (hopen _).symm)
  · rw [hbf, hc₁]
    exact Set.ext fun x => and_congr_right fun _ => (himg x).symm
  · rw [hbf, hf₁]
    exact Set.ext fun x => and_congr_right fun _ => (himg _).symm
  · rw [hbf, hn₁]
    exact Set.ext fun x => and_congr_right fun _ => (himg _).symm

/-- The points of a sphere have norm one. -/
private theorem norm_smul_sphere (p : sphere (0 : E4) 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖t • (p : E4)‖ = t := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht]

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N} {s t : ℝ}

/-- **A dot before a shell** is a dot on the inner collar of the shell, if the framing is radial at
the outer end of that collar. -/
theorem exists_dotMap_collar_in (hI : A.IgnoresFraming K) {E : Diagram (fun _ : Unit => K) K'}
    (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hin : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc r ρ,
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier)
    (hn : ∀ v ∈ K.framing,
      (⟨ρ • (v.proj : E4), ρ • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ E.surface.normal)
    (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => K) K}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = K.cone s)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (hF : C.IsDottedOn F)
    {q : sphere (0 : E4) 1} (hq : q ∈ K.carrier)
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q : E4)) (ht : t ∈ Ioo r ρ) :
    ∃ G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K', E.IsDottedOn G ∧
      (G.ball none).toFun 0 = t • (q : E4) ∧ ∀ {p : ℤ × ℤ} (x : A.space roundUnknot p),
        A.totalMap E ∘ₗ A.dotMap F x = A.dotMap G x := by
  have hρ0 : 0 < ρ := hr.trans hrρ
  have hM : E.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) K := by
    refine Surface.crosses_centred _ (fun p => hin p ρ ⟨hrρ.le, le_rfl⟩) (fun v hv => ?_) hn
    obtain ⟨a, ha, hfr⟩ := ((E.crosses' ()).exists_centred hr hb).1 v hv
    exact E.surface.cone_mem_frames hr hrρ (fun p hp t ht => (hin p t ht).2 hp) hv
      ⟨le_rfl, hrρ.le⟩ ha hfr ρ ⟨hrρ.le, le_rfl⟩
  obtain ⟨D₁, D₂, hmap, hb₁, hb₂, hc₁, hf₁, hn₁, hc₂, hf₂, hn₂⟩ :=
    E.exists_cut A hr hrρ hρ hb hM
  have hins := isInsertion_of_cut hρ0 hb hb₁ hb₂ hc₁ hf₁ hn₁ hc₂ hf₂ hn₂
  have hcar : D₁.surface.carrier = K.cone (r / ρ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxF, hxρ⟩ := hc₁.subset (mem_image_of_mem _ hx)
      have hrx := E.le_norm_of_mem_carrier hr hb hxF
      obtain ⟨p, hp⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hr.trans_le hrx).ne')
      refine ⟨p, (hin p _ ⟨hrx, hxρ⟩).1 (hp ▸ hxF), ‖ρ • x‖ / ρ,
        ⟨div_le_div_of_nonneg_right hrx hρ0.le, (div_le_one hρ0).2 hxρ⟩,
        smul_right_injective E4 hρ0.ne' ?_⟩
      simp only
      rw [smul_smul, mul_div_cancel₀ _ hρ0.ne', ← hp]
    · rintro ⟨p, hp, t, ht, rfl⟩
      have ht' : ρ * t ∈ Icc r ρ :=
        ⟨mul_comm t ρ ▸ (div_le_iff₀ hρ0).1 ht.1, mul_le_of_le_one_right hρ0.le ht.2⟩
      have hmem : ρ • t • (p : E4) ∈ {x | x ∈ E.surface.carrier ∧ ‖x‖ ≤ ρ} := by
        rw [smul_smul]
        exact ⟨(hin p _ ht').2 hp, (norm_smul_sphere p (hr.le.trans ht'.1)).trans_le ht'.2⟩
      obtain ⟨y, hy, he⟩ := hc₁.symm.subset hmem
      exact smul_right_injective E4 hρ0.ne' he ▸ hy
  have hr' : r / ρ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr hρ0, (div_lt_one hρ0).2 hrρ⟩
  have htρ : t / ρ ∈ Ioo (r / ρ) 1 :=
    ⟨div_lt_div_of_pos_right ht.1 hρ0, (div_lt_one hρ0).2 ht.2⟩
  obtain ⟨h1, h2⟩ := (mem_interior_iff hr'.1 hb₁ hcar (hr'.1.trans htρ.1) hq).2 htρ
  obtain ⟨G₁, hG₁, -, hG₁0, -⟩ := D₁.exists_isDottedOn h1 h2 isOpen_univ (mem_univ _)
  obtain ⟨G, hG, hGb, hGe⟩ := A.exists_dotMap_inner hins hG₁
  refine ⟨G, hG, ?_, fun {p} x => ?_⟩
  · rw [hGb (mem_closedBall_self zero_le_one), comp_apply, hG₁0, hb₂, smul_smul,
      mul_div_cancel₀ _ hρ0.ne']
  · obtain ⟨u, hu, e⟩ := h0
    rw [hmap, hI.totalMap_eq_id ⟨r / ρ, hr'.1, hr'.2, hb₁, hcar⟩, LinearMap.comp_id, ← hGe,
      dotMap_eq_of_cylinders A hI hs hr' hbC hb₁ hcC hcar hF hG₁ (W := {q}) isPreconnected_singleton
        (singleton_subset_iff.2 hq) ⟨u, hu, q, rfl, e⟩
        ⟨t / ρ, hr'.1.trans htρ.1, q, rfl, hG₁0⟩ x]

/-- **A dot after a shell** is a dot on the outer collar of the shell, if the framing is radial at
the inner end of that collar. -/
theorem exists_dotMap_collar_out (hI : A.IgnoresFraming K') {E : Diagram (fun _ : Unit => K) K'}
    (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hout : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc ρ 1,
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K'.carrier)
    (hn : ∀ v ∈ K'.framing,
      (⟨ρ • (v.proj : E4), ρ • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ E.surface.normal)
    (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => K') K'}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = K'.cone s)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'} (hF : C.IsDottedOn F)
    {q : sphere (0 : E4) 1} (hq : q ∈ K'.carrier)
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q : E4)) (ht : t ∈ Ioo ρ 1) :
    ∃ G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K', E.IsDottedOn G ∧
      (G.ball none).toFun 0 = t • (q : E4) ∧
        ∀ {p : ℤ × ℤ}, Even p.1 → ∀ x : A.space roundUnknot p,
          A.dotMap F x ∘ₗ A.totalMap E = A.dotMap G x := by
  have hρ0 : 0 < ρ := hr.trans hrρ
  have hM : E.surface.Crosses (Ball.affine 0 ρ (hr.trans hrρ)) K' := by
    refine Surface.crosses_centred _ (fun p => hout p ρ ⟨le_rfl, hρ.le⟩) (fun v hv => ?_) hn
    obtain ⟨a, ha, hfr⟩ := (E.crosses_standard'.exists_centred one_pos fun p _ =>
      (one_smul ℝ p).symm).1 v hv
    exact E.surface.cone_mem_frames hρ0 hρ (fun p hp t ht => (hout p t ht).2 hp) hv
      ⟨hρ.le, le_rfl⟩ ha hfr ρ ⟨le_rfl, hρ.le⟩
  obtain ⟨D₁, D₂, hmap, hb₁, hb₂, hc₁, hf₁, hn₁, hc₂, hf₂, hn₂⟩ :=
    E.exists_cut A hr hrρ hρ hb hM
  have hins := isInsertion_of_cut hρ0 hb hb₁ hb₂ hc₁ hf₁ hn₁ hc₂ hf₂ hn₂
  have hcar : D₂.surface.carrier = K'.cone ρ := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxE, hσx⟩ := hc₂.subset hx
      obtain ⟨p, hp⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hρ0.trans_le hσx).ne')
      have ht : ‖x‖ ∈ Icc ρ 1 := ⟨hσx, mem_closedBall_zero_iff.1 (E.carrier_subset' hxE)⟩
      exact ⟨p, (hout p _ ht).1 (hp ▸ hxE), _, ht, hp⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      refine hc₂.symm.subset ⟨(hout p t ht).2 hp, ?_⟩
      rw [norm_smul_sphere p (hρ0.le.trans ht.1)]
      exact ht.1
  have hr' : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ0, hρ⟩
  obtain ⟨h1, h2⟩ := (mem_interior_iff hρ0 (fun p _ => hb₂ p) hcar (hρ0.trans ht.1) hq).2 ht
  obtain ⟨G₂, hG₂, -, hG₂0, -⟩ := D₂.exists_isDottedOn h1 h2 isOpen_univ (mem_univ _)
  obtain ⟨G, hG, hGb, hGe⟩ := A.exists_dotMap_outer hins hG₂
  refine ⟨G, hG, hGb ▸ hG₂0, fun {p} hp x => ?_⟩
  obtain ⟨u, hu, e⟩ := h0
  rw [hmap, hI.totalMap_eq_id ⟨ρ, hρ0, hρ, fun p _ => hb₂ p, hcar⟩, LinearMap.id_comp, ← hGe hp,
    dotMap_eq_of_cylinders A hI hs hr' hbC (fun p _ => hb₂ p) hcC hcar hF hG₂ (W := {q})
      isPreconnected_singleton (singleton_subset_iff.2 hq) ⟨u, hu, q, rfl, e⟩
      ⟨t, hρ0.trans ht.1, q, rfl, hG₂0⟩ x]

/-- **Dots pass through shells.**  Let the surface of a diagram with one centred ball be a product
near both ends.  If a connected set of interior points of the surface goes along the ray over a
point of the inner link and along the ray over a point of the outer link, the map of the diagram
carries the dot at the first point to the dot at the second one. -/
theorem totalMap_comp_dotMap_of_collars (hI : A.IgnoresFraming K) (hI' : A.IgnoresFraming K')
    {E : Diagram (fun _ : Unit => K) K'} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p)
    (hin : ∃ δ > (0 : ℝ), ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc r (r + δ),
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K.carrier)
    (hout : ∃ δ > (0 : ℝ), ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc (1 - δ) 1,
      t • (p : E4) ∈ E.surface.carrier ↔ p ∈ K'.carrier)
    {Z : Set E4} (hZ : IsPreconnected Z) (hZE : Z ⊆ E.surface.carrier \ E.surface.boundary)
    {q q' : sphere (0 : E4) 1} (hq : q ∈ K.carrier) (hq' : q' ∈ K'.carrier)
    (hqZ : ∀ᶠ t in 𝓝[>] r, t • (q : E4) ∈ Z) (hqZ' : ∀ᶠ t in 𝓝[<] (1 : ℝ), t • (q' : E4) ∈ Z)
    {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    {C : Diagram (fun _ : Unit => K) K} {C' : Diagram (fun _ : Unit => K') K'}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hbC' : ∀ p ∈ closedBall (0 : E4) 1, (C'.ball ()).toFun p = s' • p)
    (hcC : C.surface.carrier = K.cone s) (hcC' : C'.surface.carrier = K'.cone s')
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    {F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'}
    (hF : C.IsDottedOn F) (hF' : C'.IsDottedOn F')
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q : E4))
    (h0' : ∃ t : ℝ, 0 < t ∧ (F'.ball none).toFun 0 = t • (q' : E4)) {p : ℤ × ℤ} (hp : Even p.1)
    (x : A.space roundUnknot p) :
    A.totalMap E ∘ₗ A.dotMap F x = A.dotMap F' x ∘ₗ A.totalMap E := by
  obtain ⟨δ₁, hδ₁, hin⟩ := hin
  obtain ⟨δ₂, hδ₂, hout⟩ := hout
  obtain ⟨δ, hδ, hδa, hδb, hδc⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ (1 - r) / 3 :=
    ⟨min (min δ₁ δ₂) ((1 - r) / 3), lt_min (lt_min hδ₁ hδ₂) (by linarith [hr.2]),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hr1 := hr.2
  obtain ⟨E₀, β, hβ, hβδ, hball, hc₀, hb₀, -, hiso, hn, hn'⟩ :=
    E.exists_radial_collars hr.1 hδ (by linarith) hb
      (fun p t ht => hin p t ⟨ht.1, by linarith [ht.2]⟩)
      fun p t ht => hout p t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨t, htZ, ht⟩ := (hqZ.and (Ioo_mem_nhdsGT (show r < r + β by linarith))).exists
  obtain ⟨t', htZ', ht'⟩ := (hqZ'.and (Ioo_mem_nhdsLT (show 1 - β < 1 by linarith))).exists
  have hbE : ∀ p ∈ closedBall (0 : E4) 1, (E₀.ball ()).toFun p = r • p := hball ▸ hb
  obtain ⟨G, hG, hG0, hGe⟩ := exists_dotMap_collar_in (E := E₀) hI hr.1
    (show r < r + β by linarith) (by linarith) hbE
    (fun p t ht => hc₀ ▸ hin p t ⟨ht.1, by linarith [ht.2]⟩)
    (fun v hv => hn v hv _ ⟨by linarith, le_rfl⟩) hs hbC hcC hF hq h0 ht
  obtain ⟨G', hG', hG0', hGe'⟩ := exists_dotMap_collar_out (E := E₀) hI' hr.1
    (show r < 1 - β by linarith) (by linarith) hbE
    (fun p t ht => hc₀ ▸ hout p t ⟨by linarith [ht.1], ht.2⟩)
    (fun v hv => hn' v hv _ ⟨le_rfl, by linarith⟩) hs' hbC' hcC' hF' hq' h0' ht'
  rw [A.totalMap_eq_of_isIsotopicRel hiso, hGe, hGe' hp]
  exact (A.dotMap_eq_of_slide hG hG' hZ (by rwa [hc₀, hb₀]) (hG0 ▸ htZ) (hG0' ▸ htZ') x).symm

end StatementNotions

end
