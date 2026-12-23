/-
The four-manifold of a triangle, cut along a level, as a sum with complex conjugation.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphSymm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LatitudeOrientation
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutCircuit

/-!
# The sum of a cylinder and the plane, with complex conjugation

Let a 3-manifold have an involution which turns the core of a tube.  The closed four-manifold of the
triangle of surgeries, cut along one level, is the sum of the cylinder over the 3-manifold and of
the projective plane.  Complex conjugation acts on both sides.

## Main results

* `FurtherProofs.SkeinTriangle.exists_preserves_cutCircuit`
* `FurtherProofs.SkeinTriangle.exists_cutSum`
* `FurtherProofs.SkeinTriangle.exists_isCompact_circleSum`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Manifold Kirby
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (Remodel SmoothInvolution)

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] {σ : Circle × ℂ → Y} (hσ : IsTube σ)
  {ι : SmoothInvolution (𝓡 3) Y} (hι : ∀ z w, ι.toFun (σ (z, w)) = σ (z⁻¹, conj w))
  {o : Manifold.Orientation (𝓡 3) Y} {oC : Manifold.Orientation (𝓡 4) (Circuit hσ)}

/-- The inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cutCircuit :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ fun x : CutCircuit hσ => x.1 := fun x =>
  ((Remodel.diffeomorph fourChange (offLevel hσ)).isLocalDiffeomorph x).comp _ _
    (isLocalDiffeomorph_subtype_val (offLevel hσ) _)

/-- The orientation of the manifold less one level. -/
theorem exists_preserves_cutCircuit (oC : Manifold.Orientation (𝓡 4) (Circuit hσ)) :
    ∃ o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ),
      o'.Preserves oC fun x => x.1 := by
  obtain ⟨o', ho', -⟩ := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    (oC.restrictOpens (offLevel hσ)) (Remodel.diffeomorph fourChange (offLevel hσ)).symm
  exact ⟨o', fun x => Orientation.PreservesAt.comp (M' := offLevel hσ) (g := Subtype.val)
    (f := Remodel.diffeomorph fourChange (offLevel hσ)) (oC.restrictOpens_preserves (offLevel hσ) x)
    (Orientation.Preserves.diffeomorph_symm ho' x)
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    ((Remodel.diffeomorph fourChange (offLevel hσ)).contMDiff.mdifferentiableAt (by simp))⟩

/-- Diffeomorphisms onto parts of the closed manifold, off the level. -/
private theorem isPositive_trans_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L]
    [ChartedSpace H L] [IsManifold I ∞ L] {o₁ : Manifold.Orientation I L}
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ)}
    (ho' : o'.Preserves oC fun x => x.1) {e : PartialDiffeomorph I (𝓡 4) L (Circuit hσ) ∞}
    (he : ∀ p ∈ e.source, o₁.PreservesAt oC e p)
    {a : OpenPartialHomeomorph (CutCircuit hσ) (Circuit hσ)} (ha : ∀ x, a x = x.1)
    {T₁ : MetricFrame I L 4} (hT₁ : T₁.IsOriented o₁)
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ) 4} (hT : T.IsOriented o') :
    T₁.IsPositive T (e.toOpenPartialHomeomorph.trans a.symm) := by
  have h1 : ContMDiffOn (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ a.symm a.target :=
    contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ =>
      (funext ha : ⇑a = _) ▸ isLocalDiffeomorph_cutCircuit hσ x
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ a :=
    (funext ha : ⇑a = _) ▸ (isLocalDiffeomorph_cutCircuit hσ).contMDiff
  have h3 := h1.comp' e.contMDiffOn_toFun
  refine hT₁.isPositive hT h3 (e.contMDiffOn_invFun.comp' h2.contMDiffOn) fun p hp => ?_
  have h4 := (e.toOpenPartialHomeomorph.trans a.symm).open_source.mem_nhds hp
  refine (ho' _).of_comp_left ((he p hp.1).congr_of_eventuallyEq ?_)
    ((isLocalDiffeomorph_cutCircuit hσ).contMDiff.mdifferentiableAt (by simp))
    ((h3.contMDiffAt h4).mdifferentiableAt (by simp))
  filter_upwards [h4] with q hq using ((ha _).symm.trans (a.right_inv hq.2)).symm

/-- **The sum of the cylinder and the plane**, with complex conjugation. -/
theorem exists_cutSum
    (hP : ((-Kirby.ProjectivePlane.orientation).restrictOpens planePart).Preserves oC (plane hσ))
    (hC : (Surface.circleOrientation.prod (o.restrictOpens hσ.exterior)).Preserves oC (outer hσ))
    {o' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ)}
    (ho' : o'.Preserves oC fun x => x.1) {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y ∞}
    (h : IsFilling 0 σ χ σ) (hχ : ∀ y, χ y = y) {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}
    (hc : c.source = univ) (hc' : c.target = {-1}ᶜ)
    (hco : Manifold3.realLine.Preserves Surface.circleOrientation c) {ρ : Fin 3 → ℝ}
    (hρ₀ : 0 < ρ 0) (hρ₁ : ρ 0 < ρ 1) (hρ₂ : 2 * ρ 1 ≤ ρ 2) (hρ : ρ 2 < 1 / 16) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S : CircleSum Y ProjectivePlane (CutCircuit hσ) (latitudeMap (1 / 2)) Real.pi,
      S.tube = σ ∧ S.radius = ρ ∧ S.size 2 = ε ∧ IsLevelSum hσ χ 0 c (fun x => x.1) S ∧
      (∀ {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (CutCircuit hσ) 4}, T.IsOriented o' →
        latitudeFrame.IsPositive T S.inner ∧ ∀ {T' : MetricFrame (𝓡 3) Y 3}, T'.IsOriented o →
          T'.cylinder.IsPositive T S.outer) ∧
      (∀ p ∈ S.inner.source,
        (cutInvolution hσ hι).toFun (S.inner p) = S.inner (conjugate p)) ∧
      ∀ q ∈ S.outer.source,
        (cutInvolution hσ hι).toFun (S.outer q) = S.outer (q.1, ι.toFun q.2) := by
  have hroot : -root 0 = -1 := by simp [root]
  have : Nonempty (offLevel hσ) := ⟨outer hσ (c 0, ⟨σ (1, 1), fun ⟨a, ha⟩ => one_ne_zero
    (congrArg Prod.snd (hσ.injective ha)).symm⟩), (height_outer hσ _).trans_ne
      (hc'.le (c.map_source (hc ▸ mem_univ _)))⟩
  let a : OpenPartialHomeomorph (CutCircuit hσ) (Circuit hσ) :=
    (offLevel hσ).openPartialHomeomorphSubtypeCoe this
  obtain ⟨J, Φ, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := exists_circleSum hσ (a := a) hC h
    (o' := o) (fun y _ => (o.preservesAt_id y).congr_of_eventuallyEq
      (.of_forall fun y => (hχ y).symm)) hco hP hc (hroot ▸ hc') rfl
        (((offLevel hσ).openPartialHomeomorphSubtypeCoe_target this).trans (by rw [hroot]; rfl))
          hρ₀ hρ₁ hρ₂ hρ hε
  have h11 : IsConjugation hσ χ S.tube ι.toFun (fun x : CutCircuit hσ => x.1)
      (cutInvolution hσ hι).toFun := by
    rw [h1]
    exact isConjugation_cutInvolution hσ hι hχ
  refine ⟨S, h1, h2, h3, h8, fun {T} hT => ⟨?_, fun {T'} hT' => ?_⟩, fun p hp => ?_, fun q hq => ?_⟩
  · exact h4 ▸ isPositive_trans_symm hσ ho' h9 (a := a) (fun _ => rfl) isOriented_latitudeFrame hT
  · exact h6 ▸ isPositive_trans_symm hσ ho' h10 (a := a) (fun _ => rfl) hT'.cylinder hT
  · exact (h11.apply_inner h8 Subtype.val_injective (by rw [h2]; linarith) hp).2
  · exact (h11.apply_outer h8 Subtype.val_injective (by rwa [h1]) hq).2

/-- **What is not late is compact** in the sum of a plane and a cylinder. -/
theorem exists_isCompact_circleSum {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {M : Type*} [TopologicalSpace M]
    (S : CircleSum Y ProjectivePlane M (latitudeMap (1 / 2)) Real.pi) (hS : S.radius 1 < 1 / 8)
    (r : ℝ) : ∃ K, IsCompact K ∧ (S.outer '' {q | r < |q.1|})ᶜ ⊆ K := by
  have h1 := S.strictMono_size (by decide : (0 : Fin 3) < 1)
  have h2 := S.strictMono_radius (by decide : (0 : Fin 3) < 1)
  have h3 := S.radius_pos
  let A : Set (ℝ × Y) := {q | |q.1| < S.size 1 ∧ ∃ p : Circle × ℂ, ‖p.2‖ < S.size 1 ∧
    S.tube p = q.2}ᶜ
  have hA : IsClosed A := (((isOpen_lt continuous_abs continuous_const).preimage
    continuous_fst).inter ((S.isTube.isLocalDiffeomorph.isOpenMap _ (isOpen_lt continuous_snd.norm
      continuous_const)).preimage continuous_snd)).isClosed_compl
  have hA' : IsCompact (Icc (-r) r ×ˢ univ ∩ A) :=
    (isCompact_Icc.prod isCompact_univ).inter_right hA
  let B : Set ProjectivePlane := {p | S.radius 1 ^ 2 ≤ (1 / 2 - share 1 p) ^ 2 + share 2 p}
  have hB : IsCompact B := (isClosed_le continuous_const (((continuous_const.sub
    (continuous_share 1)).pow 2).add (continuous_share 2))).isCompact
  refine ⟨_, (hA'.image_of_continuousOn (S.outer.continuousOn.mono fun q hq => ?_)).union
    (hB.image_of_continuousOn (S.inner.continuousOn.mono fun p hp => ?_)), fun x hx => ?_⟩
  · rw [S.source_outer]
    exact fun h => hq.2 ⟨h.1.trans_lt h1, h.2.imp fun p hp => hp.imp_left fun h => h.trans_lt h1⟩
  · rw [S.source_inner, latitudeMap_image_eq h3.le (h2.trans hS)]
    exact not_le.2 ((pow_lt_pow_left₀ h2 h3.le two_ne_zero).trans_le hp)
  · obtain ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩ := S.exists_eq x
    · refine .inl ⟨q, ⟨⟨abs_le.1 (not_lt.1 fun h => hx ⟨q, h, rfl⟩), trivial⟩, fun h => hq ?_⟩, rfl⟩
      exact ⟨h.1.le, h.2.imp fun p hp => hp.imp_left le_of_lt⟩
    · rw [latitudeMap_image_eq (h3.le.trans h2.le) hS, mem_ofPred_eq, not_le] at hp
      exact .inr ⟨p, hp.le, rfl⟩

end FurtherProofs.SkeinTriangle
