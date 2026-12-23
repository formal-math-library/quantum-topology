/-
Marked bundles near a surface are products.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OddPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet

/-!
# Marked bundles near a surface

A closed surface in an orbifold of dimension three has a collar, and the curve about which the lift
of a bundle to the unit quaternions turns consists of lines in the collar.  Then near the surface
the bundle and its lift are products.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation_cylinder`
-/

open scoped Manifold Quaternion
open Set Filter Module

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open Official (IsFlatAt)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [OrbifoldSpace J S]

/-- The projection is injective near points over nonsingular ones. -/
private theorem exists_isOpen_injOn (hS : ∀ x, x ∉ singularSet J S) (y : Cover J S) :
    ∃ W, IsOpen W ∧ y ∈ W ∧ InjOn (proj : Cover J S → S) W := by
  have h1 := not_forall₂.1 (mt proj_mem_singularSet.2 (hS (proj y)))
  obtain ⟨W, hW, hi⟩ := h1
  obtain ⟨A, hAW, hA, hy⟩ := mem_nhds_iff.1 hW
  exact ⟨A, hA, hy, (not_not.1 hi).mono hAW⟩

/-- Surfaces without singular points. -/
private theorem isLocallyDouble (hS : ∀ x, x ∉ singularSet J S) : IsLocallyDouble J S := fun y => by
  obtain ⟨W, hW, hy, hi⟩ := exists_isOpen_injOn hS y
  refine ⟨W, hW.mem_nhds hy, fun u _ => (encard_le_one_iff.2 fun a b ha hb => ?_).trans one_le_two⟩
  exact hi ha.1 hb.1 (ha.2.trans hb.2.symm)

/-- Finitely many lines in the cylinder over a surface have codimension two. -/
private theorem isSlight_preimage [T1Space S] (hS : ∀ x, x ∉ singularSet J S)
    (hE : finrank ℝ E' = 2) {P : Set S} (hP : P.Finite) : IsSlight (𝓘(ℝ, ℝ).prod J)
      (proj ⁻¹' {q | q.2 ∉ P} : Set (Cover (𝓘(ℝ, ℝ).prod J) (ℝ × S)))ᶜ := by
  have h0 : finrank ℝ (ℝ × E') = 3 := by simp [hE]
  refine IsSlight.of_forall (I := 𝓘(ℝ, ℝ).prod J) (IsOpen.isClosed_compl
    ((hP.isClosed.isOpen_compl.preimage continuous_snd).preimage continuous_proj))
    (by rw [h0]; norm_num) fun x hx => ?_
  obtain ⟨W, hW, hy, hi⟩ := exists_isOpen_injOn hS x.2
  have h1 : IsOpen (W ∩ proj ⁻¹' (P \ {proj x.2})ᶜ) :=
    hW.inter ((hP.subset sdiff_subset).isClosed.isOpen_compl.preimage continuous_proj)
  refine ⟨_, (h1.preimage continuous_snd).mem_nhds ⟨hy, fun h => h.2 rfl⟩, univ,
    range fun t : ℝ => (t, (0 : E')), fun v => (v.1, x.2), isOpen_univ,
    subset_univ _, (contDiff_fst.contMDiff.prodMk contMDiff_const).contMDiffOn, ?_, ?_⟩
  · rintro z ⟨⟨hzW, hz⟩, hzP⟩
    refine ⟨_, ⟨z.1, rfl⟩, Prod.ext rfl (hi hy hzW ?_)⟩
    by_contra h2
    exact hz ⟨not_not.1 hzP, fun h => h2 h.symm⟩
  · have h2 : ContDiff ℝ 1 fun t : ℝ => (t, (0 : E')) := by fun_prop
    refine (add_le_add_left h2.dimH_range_le 2).trans ?_
    rw [h0]
    simp
    norm_num

variable [J.Boundaryless]

/-- Finitely many lines in the cylinder over a surface are flat. -/
private theorem isFlatAt [T1Space S] (hS : ∀ x, x ∉ singularSet J S) (hE : finrank ℝ E' = 2)
    {P : Set S} (hP : P.Finite) {q : ℝ × S} (hq : q.2 ∈ P) : IsFlatAt {q : ℝ × S | q.2 ∈ P} q := by
  obtain ⟨W, hW, hy, hi⟩ := exists_isOpen_injOn hS (lift q.2)
  have : Nonempty (Cover J S) := ⟨lift q.2⟩
  let a : OpenPartialHomeomorph (Cover J S) S := .ofContinuousOpen (hi.toPartialEquiv proj W)
    continuous_proj.continuousOn isOpenMap_proj hW
  let L : E' ≃L[ℝ] ℂ := .ofFinrankEq (hE.trans Complex.finrank_real_complex.symm)
  let b := a.symm.trans (chartAt H' (lift q.2 : Cover J S))
  let c : H' ≃ₜ ℂ := J.toHomeomorph.trans (L.toHomeomorph.trans (.subRight (L (J (b q.2)))))
  let φ := (b.trans c.toOpenPartialHomeomorph).restrOpen (P \ {q.2})ᶜ
    (hP.subset sdiff_subset).isClosed.isOpen_compl
  have h1 : a (lift q.2) = q.2 := proj_lift q.2
  have h2 : q.2 ∈ b.source := by
    refine ⟨h1 ▸ a.map_source hy, ?_⟩
    have h3 := a.left_inv hy
    rw [h1] at h3
    exact mem_preimage.2 (h3 ▸ mem_chart_source H' (lift q.2 : Cover J S))
  have h3 : c (b q.2) = 0 := sub_self (L (J (b q.2)))
  let ψ : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := .ofFinrankEq (by simp)
  refine ⟨1, (Homeomorph.prodComm ℝ S).toOpenPartialHomeomorph.trans
    (φ.prod ψ.toHomeomorph.toOpenPartialHomeomorph), ?_, fun y hy => ?_⟩
  · exact ⟨mem_univ _, ⟨⟨⟨h2, mem_univ _⟩, fun h => h.2 rfl⟩, mem_univ _⟩⟩
  · obtain ⟨-, ⟨⟨hy1, -⟩, hy2⟩, -⟩ := hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain h4 : y.2 = q.2 := by
        by_contra h4
        exact hy2 ⟨h, h4⟩
      exact (congrArg (fun z => c (b z)) h4).trans h3
    · have h4 : y.2 = q.2 := b.injOn hy1 h2 (c.injective (Eq.trans h h3.symm))
      exact mem_ofPred.2 (h4 ▸ hq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I Y] [CompactSpace S] [T2Space S] {T : MetricFrame I Y 3}
  {TS : MetricFrame J S 2}

/-- **Marked bundles near a surface** `S` are those of a bundle over `S`, which is framed by
constants off the finite set `P`. -/
theorem QuaternionBundle.exists_isConjugation_cylinder (hS : ∀ x, x ∉ singularSet J S)
    (hr : ∀ x : Cover J S, x ∈ regular) {P : Set S} (hP : P.Finite)
    {G : QuaternionBundle TS} (hG : ∀ x ∉ P, ∀ q, G.IsSmoothAt (fun _ => q) x)
    (ho : ∀ x ∈ P, G.IsOddAt (fun _ : Unit => Pᶜ) (fun _ _ => 1) x) {F : QuaternionBundle T}
    {u : OpenPartialHomeomorph (ℝ × S) Y} (hu : u.source = univ) (hu' : TS.cylinder.IsPositive T u)
    {κ : Type*} {V : Set Y} {O : κ → Set Y} {p : κ → Y → ℍ[ℝ]} (hF : F.IsUnitLift V O p)
    (hV : ∀ q, u q ∈ V ↔ q.2 ∉ P) (hF' : ∀ q, q.2 ∈ P → F.IsOddAt O p (u q)) :
    ∃ f : ℝ × S → ℍ[ℝ], G.cylinder.IsConjugation F
        (u.restrOpen (Ioo (-1) 1 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)) {q | q.2 ∉ P} f ∧
      ∀ k, ContinuousOn (fun q => (p k (u q))⁻¹ * f q) {q | |q.1| < 1 ∧ q.2 ∉ P ∧ u q ∈ O k} := by
  cases isEmpty_or_nonempty S
  · exact ⟨fun _ => 1, ⟨by simp, fun _ => .refl ℝ ℍ[ℝ], fun q => isEmptyElim q, fun _ _ _ => rfl,
      fun q => isEmptyElim q⟩, fun _ q => isEmptyElim q⟩
  have hus (q : ℝ × S) : q ∈ u.source := hu ▸ mem_univ q
  have huc : Continuous u := continuousOn_univ.1 (hu ▸ u.continuousOn)
  have hp0 (k : κ) (y : Y) : p k y ≠ 0 := norm_ne_zero_iff.1 (by simp [(hF.isUnitFrame k).1])
  have hPo : IsOpen {q : ℝ × S | q.2 ∉ P} := hP.isClosed.isOpen_compl.preimage continuous_snd
  have hG' (q : ℝ × S) (hq : q.2 ∉ P) (v) : G.cylinder.IsSmoothAt (fun _ => v) q :=
    (hG q.2 hq v).comp_snd
  -- isomorphisms near the points
  have h1 (q : ℝ × S) : ∃ (A : Set (ℝ × S)) (hA : IsOpen A) (g : ℝ × S → ℍ[ℝ]), q ∈ A ∧
      G.cylinder.IsConjugation F (u.restrOpen A hA) {q | q.2 ∉ P} g ∧
        ∀ k, ContinuousOn (fun y => (p k (u y))⁻¹ * g y) {y ∈ A | y.2 ∉ P ∧ u y ∈ O k} := by
    obtain ⟨d, hd, -⟩ := hu' q (hus q)
    by_cases hq : q.2 ∈ P
    · refine exists_isConjugation_of_isOddAt (w := {q | q.2 ∈ P}) (hus q) ⟨d, hd⟩ ?_ hq
        (isFlatAt hS TS.finrank_eq hP hq) (.of_forall hG') (fun A hA hqA g hg => ?_) hF
        (.of_forall hV) (hF' q hq)
      · rw [singularSet_prod]
        exact fun h => hS _ h.2
      · obtain ⟨k, hk⟩ := ho q.2 hq _ (hA.preimage (Continuous.prodMk_right q.1)) hqA
          (fun y => g (q.1, y)) ⟨fun y => hg.1 _, fun y hy v => (hg.2 _ hy v).slice⟩
        exact ⟨k, fun h => hk (h.comp (Continuous.prodMk_right q.1).continuousOn fun y hy => hy)⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hF.iUnion_eq.ge ((hV q).2 hq))
      obtain ⟨A, hA, hqA, h2⟩ := exists_isConjugation_of_mem G.cylinder F (hus q) ⟨d, hd⟩
        ((hPo.eventually_mem hq).mono hG') (hF.isUnitFrame k).1
        (((hF.isOpen k).eventually_mem hk).mono (hF.isUnitFrame k).2) {q | q.2 ∉ P}
      refine ⟨A ∩ u ⁻¹' O k, hA.inter ((hF.isOpen k).preimage huc), _, ⟨hqA, hk⟩,
        h2.of_eqOn (fun y hy => ⟨hy.1, hy.2.1⟩) fun _ _ => rfl, fun l => ?_⟩
      exact (hF.continuousOn l k).comp huc.continuousOn fun y hy => ⟨hy.2.2, hy.1.2⟩
  choose A hA g hqA hg hgp using h1
  have hg0 (q y) : g q y ≠ 0 := (hg q).ne_zero y
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ (univ : Set S)) := isCompact_Icc.prod isCompact_univ
  have h2 {q : ℝ × S} {k : κ} {y : ℝ × S} (hy : y ∈ A q) (hyP : y.2 ∉ P) (hk : u y ∈ O k) :
      ContinuousAt (fun y => (p k (u y))⁻¹ * g q y) y :=
    (hgp q k).continuousAt (inter_mem ((hA q).mem_nhds hy) (inter_mem (hPo.mem_nhds hyP)
      (((hF.isOpen k).preimage huc).mem_nhds hk)))
  have hgg (q r : ℝ × S) :
      ContinuousOn (fun y => (g q y)⁻¹ * g r y) (A q ∩ A r ∩ {y | y.2 ∉ P}) := fun y hy => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hF.iUnion_eq.ge ((hV y).2 hy.2))
    refine (((h2 hy.1.1 hy.2 hk).inv₀ (mul_ne_zero (inv_ne_zero (hp0 _ _)) (hg0 _ _))).mul
      (h2 hy.1.2 hy.2 hk)).continuousWithinAt.congr (fun z _ => ?_) ?_ <;> simp [hp0, mul_assoc]
  obtain ⟨B, hB, f, hKB, -, hf, hfg⟩ := exists_isConjugation_of_forall
    (isLocallyDouble hS).prod G.cylinder F (j := u) (V := {q | q.2 ∉ P})
    (isSlight_preimage hS TS.finrank_eq hP).isNonseparating (fun y _ => ⟨mem_univ _, hr _⟩)
    (fun q hq => hG' q hq.2) hA hg0 hgg hK (fun q _ => hus q) fun q _ =>
      ⟨q, hqA q, A q, hA q, g q, hqA q, hg q, by simpa [hg0] using continuousOn_const⟩
  refine ⟨f, hf.of_eqOn (fun q hq => ⟨hq.1, hKB ⟨Ioo_subset_Icc_self hq.2.1, hq.2.2⟩⟩)
    fun _ _ => rfl, fun k q hq => ?_⟩
  have h3 := (hfg q).continuousAt (inter_mem (inter_mem ((hA q).mem_nhds (hqA q))
    (hB.mem_nhds (hKB ⟨abs_le.1 hq.1.le, mem_univ _⟩))) (hPo.mem_nhds hq.2.1))
  refine ((h2 (hqA q) hq.2.1 hq.2.2).mul h3).continuousWithinAt.congr (fun z _ => ?_) ?_ <;>
    simp [hg0, mul_assoc]

end FurtherProofs.Orbifold
