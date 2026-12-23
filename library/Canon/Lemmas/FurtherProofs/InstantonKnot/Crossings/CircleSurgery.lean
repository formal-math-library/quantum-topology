import Canon.Clasper.FramedSurgery
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingSurgery

/-!
# The surgery along a crossing circle

A map of three-manifolds which off a knot is an oriented diffeomorphism onto the complement of a
knot and exchanges the two angles of a solid torus is a framed surgery.  The surgery along the
parallel of a crossing circle is such a map, and it is read in the whole twist tube.

## Main results

* `FurtherProofs.InstantonKnot.isFramedSurgery_of_exchange`: maps that exchange the angles.
* `FurtherProofs.InstantonKnot.exists_circleSurgery`: the surgery along a crossing circle.
-/

open scoped Manifold ContDiff
open Set Knot Kirby.CrossingCircle SeibergWitten.TorsionSide

noncomputable section

namespace FurtherProofs.InstantonKnot

section Exchange

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {Y : Type} [TopologicalSpace Y]
  [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ} {L : Link (𝓡 3) M n}

/-- **A map that exchanges the two angles of a solid torus is a framed surgery.** -/
theorem isFramedSurgery_of_exchange (T : Tube L) (hT : T.PreservesOrientation o) (i : Fin n)
    {G : M → Y} {K : Link (𝓡 3) Y 1} (τ : Tube K) (hinj : InjOn G (range (L i))ᶜ)
    (hloc : ∀ x ∉ range (L i), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hor : ∀ x ∉ range (L i), o.PreservesAt oY G x)
    (hGC : G '' (range (L i))ᶜ = (K.complement : Set Y))
    (h : ∀ t φ r : ℝ, 0 < r → G (T i (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      τ 0 (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :
    Clasper.IsFramedSurgery o (fun _ : Unit => T i) oY G fun _ => τ 0 := by
  have hoff : ∀ (t : ℝ) {w : ℂ}, w ≠ 0 → T i (t, w) ∉ range (L i) := by
    rintro t w hw ⟨a, e⟩
    rw [← T.core] at e
    exact hw (T.injective e).2.1.symm
  -- the new solid torus preserves orientation
  have hcoord : ∀ x : ℝ × ℂ, G (T i (Manifold3.expCoord x)) =
      τ 0 (Manifold3.expCoord (Manifold3.angleChange 0 (-1) 1 0 x)) := fun x => by
    have e : Complex.exp x.2 =
        (Real.exp x.2.re : ℂ) * Complex.exp ((x.2.im : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [Manifold3.expCoord, e, h _ _ _ (Real.exp_pos _), Manifold3.expCoord,
      Manifold3.angleChange_apply, Complex.exp_add, Complex.ofReal_exp]
    simp
  have hτ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves oY (τ 0) := by
    have hE : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) Manifold3.expCoord z := fun z =>
      (Manifold3.hasFDerivAt_expCoord z).differentiableAt.mdifferentiableAt
    have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (Manifold3.angleChange 0 (-1) 1 0) 0 :=
      (Manifold3.angleChange 0 (-1) 1 0).differentiableAt.mdifferentiableAt
    have hT' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Manifold3.expCoord 0) :=
      (T.contMDiff_self i).mdifferentiableAt (by simp)
    have hx : T i (Manifold3.expCoord 0) ∉ range (L i) := hoff _ (Complex.exp_ne_zero _)
    have h1 := Manifold.Orientation.PreservesAt.comp (f := T i ∘ Manifold3.expCoord) (hor _ hx)
      (Manifold.Orientation.PreservesAt.comp (hT i _) (Manifold3.preservesAt_expCoord 0) hT' (hE 0))
      ((hloc _ hx).mdifferentiableAt (by simp)) (hT'.comp _ (hE 0))
    have h2 := Manifold.Orientation.PreservesAt.comp
      (Manifold3.preservesAt_expCoord (Manifold3.angleChange 0 (-1) 1 0 0))
      (Manifold3.preservesAt_angleChange (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) 0)
      (hE _) hA
    refine τ.preserves_of_preservesAt 0 (Manifold.Orientation.PreservesAt.of_comp_right
      (j := Manifold3.expCoord ∘ Manifold3.angleChange 0 (-1) 1 0) h2 ?_
      ((τ.contMDiff_self 0).mdifferentiableAt (by simp)) ((hE _).comp _ hA))
    rw [show τ 0 ∘ Manifold3.expCoord ∘ Manifold3.angleChange 0 (-1) 1 0 =
      G ∘ T i ∘ Manifold3.expCoord from funext fun x => (hcoord x).symm]
    exact h1
  have hcores : Clasper.GraphClasper.tubeCores (fun _ : Unit => T i) = range (L i) :=
    (iUnion_const _).trans (congrArg range (funext (T.core i)))
  have hfT := T.isFramedTubes hT
  have hfτ := τ.isFramedTubes (o := oY) fun j => Subsingleton.elim j 0 ▸ hτ
  have hball : univ ×ˢ Metric.ball (0 : ℂ) 1 ⊆ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 :=
    prod_mono_right Metric.ball_subset_closedBall
  refine ⟨⟨inferInstance, fun _ => hfT.2.1 i, fun _ => hfT.2.2.1 i, fun x x' q hq q' hq' => ?_⟩, ?_⟩
  · simpa using hfT.2.2.2 i i q hq q' hq'
  refine ⟨?_, ?_, ?_, fun _ => (hfτ.2.1 0).mono hball, fun _ => hfτ.2.2.1 0,
    fun x x' q hq q' hq' => ?_, fun _ s => ?_, ?_, fun _ t φ r hr => h t φ r hr.1⟩
  · rw [hcores]
    exact fun x hx => (hloc x hx).contMDiffAt.contMDiffWithinAt
  · rwa [hcores]
  · rw [hcores]
    exact hor
  · simpa using hfτ.2.2.2 0 0 q (hball hq) q' (hball hq')
  · rw [hcores, hGC, SetLike.mem_coe, K.mem_complement]
    exact fun h => h 0 s (τ.core 0 s).symm
  · rw [hcores, hGC]
    refine eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun hy => ?_
    rw [SetLike.mem_coe, K.mem_complement] at hy
    push Not at hy
    obtain ⟨j, s, rfl⟩ := hy
    rw [Subsingleton.elim j 0, ← τ.core]
    exact mem_iUnion.2 ⟨(), (s, 0), ⟨mem_univ _, by simp⟩, rfl⟩

end Exchange

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **The surgery along the parallel of a crossing circle**, read in the whole twist tube. -/
theorem exists_circleSurgery {m n : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}
    (hbox : IsBox L a b Φ) {LS : Link (𝓡 3) S3 (n + 1)} {T : Tube LS}
    (hT : T.PreservesOrientation o3) {q : ℤ} {ε : ℝ} (hε : 0 < ε)
    (htube : ∀ t w, T (Fin.last n) (t, w) = stereoInv (Φ (tubeCoord
      (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w))))) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : SecondCountableTopology Y)
      (_ : CompactSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (oY : Manifold.Orientation (𝓡 3) Y) (G : S3 → Y)
      (μ : ℝ × ℂ → Y) (K : Link (𝓡 3) Y 1) (τ : Tube K) (s₁ s₂ : ℤˣ),
      Clasper.IsFramedSurgery o3 (fun _ : Unit => T (Fin.last n)) oY G (fun _ => μ) ∧
      InjOn G (range (LS (Fin.last n)))ᶜ ∧
      (∀ x ∉ range (LS (Fin.last n)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) ∧
      (∀ x ∉ range (LS (Fin.last n)), o3.PreservesAt oY G x) ∧
      G '' (range (LS (Fin.last n)))ᶜ = (K.complement : Set Y) ∧
      ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (stereoInv (Φ (tubeCoord (t, w)))) =
        τ 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
          ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I)) := by
  obtain ⟨C, τ₀, hC, hτ₀, -, -, -⟩ := hbox.toSphere.exists_twistTube
  obtain ⟨c, hcp⟩ := τ₀.exists_conjOn_preserves o3
  set τc := τ₀.conjOn c with hτc
  -- the solid torus of the circle is a thinning of `τc`
  have hlast : ∀ t w, T (Fin.last n) (t, w) = τc 0 (t, ε • Clasper.discShrink w) := by
    let b' : Bool := if q = 1 then false else true
    have he : ∀ t w, T (Fin.last n) (t, w) =
        τ₀.conjOn (fun _ => b') 0 (t, ε • Clasper.discShrink w) := fun t w => by
      rw [htube, Tube.conjOn_apply, hτ₀]
      refine congrArg (fun v => stereoInv (Φ (tubeCoord v))) ?_
      by_cases hq : q = 1
      · simp [b', hq, Tube.discConjIf]
      · simp only [b', if_neg hq]
        rw [show ∀ v, Tube.discConjIf true (t, v) = (t, (starRingEnd ℂ) v) from fun v => rfl]
        simp [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul]
    have hb := preserves_of_thinTube T _ hε he (hT _)
    suffices hcb : c 0 = b' by
      intro t w
      rw [he, hτc, Tube.conjOn_apply, Tube.conjOn_apply, hcb]
    by_contra hne
    refine (τ₀.conjOn fun _ => b').not_preserves_neg 0 hb ?_
    have hconj : (τ₀.conjOn (fun _ => b') 0 : ℝ × ℂ → S3) =
        fun p => τc 0 (Tube.discConj p) := funext fun ⟨t, w⟩ => by
      rcases Bool.eq_false_or_eq_true b' with hb' | hb' <;>
        rcases Bool.eq_false_or_eq_true (c 0) with hc' | hc' <;>
        first
          | exact absurd (hc'.trans hb'.symm) hne
          | simp [hτc, Tube.conjOn_apply, hb', hc', Tube.discConjIf]
    rw [hconj]
    exact τc.preserves_comp_discConj 0 (by rw [Manifold.Orientation.neg_neg]; exact hcp 0)
  have hrange : range (C 0) = range (LS (Fin.last n)) := congrArg range (funext fun t => by
    rw [← T.core, hlast, Clasper.discShrink_zero, smul_zero, τc.core])
  obtain ⟨Y, _, _, _, _, _, _, oY, G, K, τ, s₁, s₂, hs, hinj, hloc, hor, hGC, hformula⟩ :=
    exists_longitudinalMap τc fun j => Subsingleton.elim j 0 ▸ hcp 0
  rw [hrange] at hinj hloc hor hGC
  -- the formula on the whole twist tube
  let σ₁ : ℤˣ := if c 0 then -s₁ else s₁
  have hwhole : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (stereoInv (Φ (tubeCoord (t, w)))) =
      τ 0 (((σ₁ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I)) := fun t w hw => by
    have h0 : stereoInv (Φ (tubeCoord (t, w))) = τc 0 (Tube.discConjIf (c 0) (t, w)) := by
      rw [hτc, Tube.conjOn_apply, Tube.discConjIf_discConjIf, hτ₀]
      rfl
    rw [h0]
    cases hc0 : c 0 with
    | false =>
      rw [show Tube.discConjIf false (t, w) = (t, w) from rfl, hformula t w hw]
      simp [σ₁, hc0]
    | true =>
      rw [show Tube.discConjIf true (t, w) = (t, (starRingEnd ℂ) w) from rfl,
        hformula t _ ((map_ne_zero (starRingEnd ℂ)).2 hw), Complex.norm_conj, Complex.arg_conj]
      refine τ.apply_eq_iff.2 ⟨rfl, rfl, ?_⟩
      by_cases hπ : Complex.arg w = Real.pi
      · exact ⟨(s₁ : ℤ), by simp [σ₁, hc0, hπ]; ring⟩
      · exact ⟨0, by simp [σ₁, hc0, hπ]⟩
  obtain ⟨τ', hτ', -⟩ := exists_thinTube τ hε
  have hform : ∀ t φ r : ℝ, 0 < r →
      G (T (Fin.last n) (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      τ' 0 (((s₁ : ℤ) : ℝ) * φ, (r : ℂ) * Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I)) :=
    fun t φ r hr => by
    have hn : ∀ (ρ x : ℝ), 0 < ρ → ‖(ρ : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ = ρ :=
      fun ρ x hρ => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hρ.le]
    obtain ⟨ρ, hρ, hd⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℝ,
        ε • Clasper.discShrink ((r : ℂ) * Complex.exp ((x : ℂ) * Complex.I)) =
          (ρ : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
      refine ⟨ε * (√(1 + r ^ 2))⁻¹ * r, by positivity, fun x => ?_⟩
      rw [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, hn r x hr]
      simp only [Complex.real_smul]
      push_cast
      ring
    have harg : Circle.exp (Complex.arg ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        Circle.exp φ := by
      rw [Complex.arg_real_mul _ hρ, ← Circle.coe_exp, Circle.exp_arg]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 harg
    rw [hlast, hd, hformula _ _ (norm_pos_iff.1 ((hn ρ φ hρ).symm ▸ hρ)), hτ', hd, hn ρ φ hρ,
      Complex.real_smul, hk]
    exact τ.apply_eq_iff.2 ⟨rfl, rfl, (s₁ : ℤ) * k, by push_cast; ring⟩
  have hfs : ∃ μ : ℝ × ℂ → Y,
      Clasper.IsFramedSurgery o3 (fun _ : Unit => T (Fin.last n)) oY G fun _ => μ := by
    rcases Int.units_eq_one_or s₁ with rfl | rfl
    · obtain rfl : s₂ = -1 := by simpa using hs
      refine ⟨τ'.rev 0, isFramedSurgery_of_exchange T hT (Fin.last n) τ'.rev hinj hloc hor ?_
        fun t φ r hr => ?_⟩
      · rw [hGC]
        exact congrArg (fun s : Set Y => sᶜ) K.carrier_reverse.symm
      · rw [hform t φ r hr, Tube.rev_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp
    · obtain rfl : s₂ = 1 := by simpa using hs
      refine ⟨τ' 0, isFramedSurgery_of_exchange T hT (Fin.last n) τ' hinj hloc hor hGC
        fun t φ r hr => ?_⟩
      rw [hform t φ r hr]
      simp
  obtain ⟨μ, hμ⟩ := hfs
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oY, G, μ, K, τ, σ₁, s₂, hμ, hinj, hloc, hor, hGC, hwhole⟩

end FurtherProofs.InstantonKnot

end
