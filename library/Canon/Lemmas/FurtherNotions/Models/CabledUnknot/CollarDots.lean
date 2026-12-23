/-
Dots near the outer sphere of a diagram.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ChartBalls
import Canon.Lemmas.FurtherNotions.Models.Discs.DotPassage

/-!
# Dots on outer collars

If the surface of a diagram is a cylinder near the outer sphere, a dot there acts on the value of
the diagram by the map of the dotted cylinder over the outer link.

## Main results

* `StatementNotions.exists_collarDot`: the dot and its value.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {K : SphereLink} {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N} {ι : Type}
  [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}

/-- **A dot near the outer sphere** acts on the value of a diagram like that of a cylinder, if the
surface is a cylinder there, with radial framing at the inner end. -/
theorem exists_collarDot (hI : A.IgnoresFraming K) {D : Diagram L K} {ρ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hb : ∀ i, (D.ball i).image ⊆ Metric.ball 0 ρ)
    (hcol : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc ρ 1,
      t • (p : E4) ∈ D.surface.carrier ↔ p ∈ K.carrier)
    (hn : ∀ v ∈ K.framing,
      (⟨ρ • (v.proj : E4), ρ • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ D.surface.normal)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => K) K}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = K.cone s)
    {F₀ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (hF₀ : C.IsDottedOn F₀)
    {q : sphere (0 : E4) 1} (hq : q ∈ K.carrier)
    (h0 : ∃ t : ℝ, 0 < t ∧ (F₀.ball none).toFun 0 = t • (q : E4)) {t : ℝ} (ht : t ∈ Ioo ρ 1)
    {O : Set E4} (hO : IsOpen O) (hqO : t • (q : E4) ∈ O) :
    ∃ F : Diagram (fun b : Option ι => b.elim roundUnknot L) K, D.IsDottedOn F ∧
      (F.ball none).image ⊆ O ∧
      ∀ {p : ℤ × ℤ}, Even p.1 → ∀ (x : A.space roundUnknot p) (d : ι → ℤ × ℤ)
        (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun q => A.space K q) (F.surface.degree N fun b : Option ι => b.elim p d)
            (A.evaluate F (fun b : Option ι => b.elim p d) fun b => match b with
              | none => x
              | some i => v i) =
          A.dotMap F₀ x (DirectSum.of (fun q => A.space K q) (D.surface.degree N d)
            (A.evaluate D d v)) := by
  let := sumOrder ι Empty
  have hM : D.surface.Crosses (Ball.affine 0 ρ hρ.1) K := by
    refine Surface.crosses_centred _ (fun p => hcol p ρ ⟨le_rfl, hρ.2.le⟩) (fun v hv => ?_) hn
    obtain ⟨a, ha, hfr⟩ := (D.crosses_standard'.exists_centred one_pos fun p _ =>
      (one_smul ℝ p).symm).1 v hv
    exact D.surface.cone_mem_frames hρ.1 hρ.2 (fun p hp t ht => (hcol p t ht).2 hp) hv
      ⟨hρ.2.le, le_rfl⟩ ha hfr ρ ⟨le_rfl, hρ.2.le⟩
  obtain ⟨D', hD'b, hD'S⟩ := D.exists_rename (L' := Sum.elim L fun e : Empty => e.elim)
    (Equiv.sumEmpty ι Empty) (by rintro (i | e); exacts [rfl, e.elim])
  have hβ : (Ball.affine 0 ρ hρ.1).image = closedBall 0 ρ := Ball.image_affine _ _
  have hβo : (Ball.affine 0 ρ hρ.1).toFun '' Metric.ball 0 1 = Metric.ball 0 ρ := by
    rw [← smul_unitBall_of_pos hρ.1]
    exact image_congr fun y _ => zero_add _
  obtain ⟨D₁, D₂, hins, hnone, -, hc₂, -, -, -, -, -⟩ := D'.exists_insertion_of_crosses
    (Ball.affine 0 ρ hρ.1) K (by rw [hβ]; exact closedBall_subset_ball hρ.2)
    (fun j => by rw [hD'b, hβo]; exact hb j) (fun e => e.elim) (hD'S ▸ hM)
  obtain ⟨E, hEb, hES⟩ := D₂.exists_rename (L' := fun _ : Unit => K)
    (Equiv.ofUnique Unit (Option Empty)) fun _ => rfl
  have hE0 : ∀ p, (E.ball ()).toFun p = ρ • p := fun p => by
    rw [hEb, show Equiv.ofUnique Unit (Option Empty) () = none from rfl, hnone]
    exact zero_add _
  have hEc : E.surface.carrier = K.cone ρ := by
    rw [hES, hc₂, hD'S, hβo]
    ext x
    constructor
    · rintro ⟨hx, hxρ⟩
      have hρx : ρ ≤ ‖x‖ := not_lt.1 fun h => hxρ (mem_ball_zero_iff.2 h)
      obtain ⟨p, hp⟩ := exists_smul_sphere (norm_ne_zero_iff.1 (hρ.1.trans_le hρx).ne')
      have ht : ‖x‖ ∈ Icc ρ 1 := ⟨hρx, mem_closedBall_zero_iff.1 (D.carrier_subset' hx)⟩
      exact ⟨p, (hcol p _ ht).1 (hp ▸ hx), _, ht, hp⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      refine ⟨(hcol p t ht).2 hp, fun h => ?_⟩
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (hρ.1.le.trans ht.1)] at h
      exact h.not_ge ht.1
  have hE : E.IsCylinder := ⟨ρ, hρ.1, hρ.2, fun p _ => hE0 p, hEc⟩
  obtain ⟨h1, h2⟩ := (mem_interior_iff hρ.1 (fun p _ => hE0 p) hEc (hρ.1.trans ht.1) hq).2 ht
  rw [hES] at h1 h2
  obtain ⟨F₂, hF₂, hF₂O, hF₂0, -⟩ := D₂.exists_isDottedOn h1 h2 hO hqO
  obtain ⟨F₃, hF₃b, hF₃S⟩ := F₂.exists_rename
    (L' := fun b : Option Unit => b.elim roundUnknot fun _ => K)
    (Equiv.optionCongr (Equiv.ofUnique Unit (Option Empty))) (by rintro (_ | ⟨⟩) <;> rfl)
  have hF₃ : E.IsDottedOn F₃ := ⟨fun i => by
      rw [hF₃b, hEb]; exact hF₂.ball_eq none,
    by rw [hF₃b, hES]; exact hF₂.inter, by rw [hF₃S, hF₃b, hES]; exact hF₂.carrier,
    by rw [hF₃S, hF₃b, hES]; exact hF₂.frames, by rw [hF₃S, hF₃b, hES]; exact hF₂.normal⟩
  obtain ⟨G, hG, hGb⟩ := Diagram.exists_isDottedOn_outer hins hF₂
  obtain ⟨F, hFb, hFS⟩ := G.exists_rename (L' := fun b : Option ι => b.elim roundUnknot L)
    (Equiv.optionCongr (Equiv.sumEmpty ι Empty)).symm (by rintro (_ | _) <;> rfl)
  refine ⟨F, ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩, ?_, fun {p} hp x d v => ?_⟩
  · rw [hFb]; exact (hG.ball_eq (.inl i)).trans fun _ _ => by rw [hD'b]; rfl
  · rw [hFb, ← hD'S]; exact hG.inter
  · rw [hFS, hFb, ← hD'S]; exact hG.carrier
  · rw [hFS, hFb, ← hD'S]; exact hG.frames
  · rw [hFS, hFb, ← hD'S]; exact hG.normal
  · rw [hFb]; exact hGb ▸ hF₂O
  have : Subsingleton (Option Empty) := (Equiv.ofUnique (Option Empty) Unit).subsingleton
  -- the value of the inner part is that of the diagram
  have hD : DirectSum.of (fun q => A.space K q) (D₁.surface.degree N d) (A.evaluate D₁ d v) =
      DirectSum.of (fun q => A.space K q) (D.surface.degree N d) (A.evaluate D d v) := by
    have h1 := A.evaluate_comp' D₁ D₂ D' hins d (fun e : Empty => e.elim) v fun e => e.elim
    have h2 := LinearMap.congr_fun (hI.totalMap_eq_id hE)
      (DirectSum.of (fun q => A.space K q) (D₁.surface.degree N d) (A.evaluate D₁ d v))
    rw [Theory.totalMap_of, LinearMap.id_apply] at h2
    rw [← h2, A.of_evaluate_eq_of_renamed D' D (Equiv.sumEmpty ι Empty)
      (fun i y _ => by rw [hD'b]) ⟨by rw [hD'S], by rw [hD'S],
        by rw [hD'S]⟩ (by rintro (i | e); exacts [rfl, e.elim]) (d := Sum.elim d fun e => e.elim)
      (by rintro (i | e); exacts [rfl, e.elim]) (v := fun i => match i with
        | .inl j => v j
        | .inr e => e.elim) (by rintro (i | e); exacts [HEq.rfl, e.elim]),
      koszulSign_of_strictMono (by
        rintro (i | e) (j | e') h
        · exact Sum.lex_inl_inl.1 (DotSlide.sumOrder_lt_iff.1 h)
        all_goals first | exact e.elim | exact e'.elim)]
    rw [Units.val_one, one_smul]
    have h3 : DirectSum.of (fun q => A.space K q)
        (E.surface.degree N fun _ => D₁.surface.degree N d)
        (A.evaluate E (fun _ => D₁.surface.degree N d) fun _ => A.evaluate D₁ d v) = _ :=
      (A.of_evaluate_eq_of_same E D₂ (Equiv.ofUnique Unit (Option Empty))
        (by rintro (_ | e); exacts [rfl, e.elim]) hES.symm (hEb ()).symm _ _
        (d := fun i : Option Empty => i.elim (D₁.surface.degree N d) fun e => e.elim)
        (v := fun i => match i with
          | none => A.evaluate D₁ d v
          | some e => e.elim) rfl HEq.rfl).symm
    rw [h3]
    convert h1.symm using 2
    · congr 1
      funext i
      rcases i with _ | e
      exacts [rfl, e.elim]
    · congr 1
      funext i
      rcases i with i | e
      exacts [rfl, e.elim]
  have key := A.of_evaluate_eq_of_dot_outer hins hF₂ hG (fun y _ => by rw [hGb]) hp x v
    (d₂ := fun e : Empty => e.elim) fun e => e.elim
  rw [← hD, ← dotMap_eq_of_cylinders A hI hρ hs (fun p _ => hE0 p) hbC hEc hcC hF₃ hF₀ (W := {q})
    isPreconnected_singleton (singleton_subset_iff.2 hq)
    ⟨t, hρ.1.trans ht.1, q, rfl, by rw [hF₃b]; exact hF₂0⟩
    (let ⟨u, hu, e⟩ := h0; ⟨u, hu, q, rfl, e⟩) x, Theory.dotMap_of]
  refine ((A.of_evaluate_eq_of_renamed G F (Equiv.optionCongr (Equiv.sumEmpty ι Empty))
    (fun b y _ => by rw [hFb, Equiv.symm_apply_apply]) ⟨by rw [hFS], by rw [hFS], by rw [hFS]⟩
    ?_ ?_ ?_).trans (by rw [koszulSign_optionCongr_sumEmpty, Units.val_one, one_smul, key])).trans
      ?_
  · rintro (_ | (i | e)) <;> first | rfl | exact e.elim
  · rintro (_ | (i | e)) <;> first | rfl | exact e.elim
  · rintro (_ | (i | e)) <;> first | exact HEq.rfl | exact e.elim
  · refine ((A.of_evaluate_eq_of_renamed F₂ F₃
      (Equiv.optionCongr (Equiv.ofUnique (Option Empty) Unit))
      (fun b y _ => by rw [hF₃b]; rcases b with _ | _ | e; exacts [rfl, rfl, e.elim])
      ⟨by rw [hF₃S], by rw [hF₃S], by rw [hF₃S]⟩ ?_ ?_ ?_).trans
      (by rw [koszulSign_optionCongr_ofUnique, Units.val_one, one_smul])).symm
    · rintro (_ | _ | e) <;> first | rfl | exact e.elim
    · rintro (_ | _ | e) <;> first | rfl | exact e.elim
    · rintro (_ | _ | e) <;> first | exact HEq.rfl | exact e.elim

end StatementNotions

end
