/-
Gauges that stand still at the ends of the strip, joined for two pieces at the common end.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.FlatSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Base
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Sides
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GaugedPiece
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PieceScaling

/-!
# Gauges still at the neck

A representative that stands still at the ends of the strip, and at the middle vertex in the frame
of the mixed abscissa, has a gauge along its move to the complex family that stands still at the
two ends, and a turn at the two ends keeps this.  Two such gauges of pieces with the same map and
frame at the common end, where they have the same limit, are joined there.

## Main results

* `FloerTheory.RectangleSigns.exists_endStatic_gauge`: the gauge.
* `FloerTheory.RectangleSigns.exists_turned_gauge`: turned at the two ends, with the same sign.
* `FloerTheory.RectangleSigns.isJoinedBeyond_gauges`: one value at the common end.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (endHeight)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip cornerPoint frameStructure IsOverTriangle
  IsTriangleStatic triangleSections triangleTargets triangleForms triangleOperator)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A point of the strip away from the height zero is on the triangle. -/
theorem mem_triangle_of_ne {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) (h : p.2 ≠ 0) :
    p ∈ triangleStrip :=
  ⟨⟨hp, mem_univ _⟩, fun e => h (congrArg Prod.snd (mem_singleton_iff.1 e))⟩

/-- The field `G` on the strip depends on the abscissa alone beyond the height `R` at either
end. -/
def IsStillBeyond {V : Type*} (R : ℝ) (G : ℝ × ℝ → V) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (R ≤ t → G (s, t) = G (s, R)) ∧ (t ≤ -R → G (s, t) = G (s, -R))

/-- Beyond a greater height the field still stands still. -/
theorem IsStillBeyond.mono {V : Type*} {R R' : ℝ} {G : ℝ × ℝ → V} (h : IsStillBeyond R G)
    (hR : R ≤ R') : IsStillBeyond R' G := fun s hs t =>
  ⟨fun ht => ((h s hs t).1 (hR.trans ht)).trans ((h s hs R').1 hR).symm,
    fun ht => ((h s hs t).2 (ht.trans (neg_le_neg hR))).trans
      ((h s hs (-R')).2 (neg_le_neg hR)).symm⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y w z v : X}
  {r r' r₁ r₂ : StripRep d X} {K K₁ K₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {F : FramedTriple (d := d) Ta Tb Tc} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A gauge read in another frame along the same map is a gauge. -/
theorem isTriangleGauge_reframe (hr : IsFramedOn r triangleStrip)
    (hr' : IsFramedOn r' triangleStrip) (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p)
    (hG : IsTriangleGauge F r x y v k G) :
    IsTriangleGauge F r' x y v k fun p => (r'.coframe p).comp (r.frame p) * G p := by
  set P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => (r'.coframe p).comp (r.frame p)
  have hfr : ∀ p ∈ triangleStrip, ∀ u, r'.frame p ((P p * G p) u) = r.frame p (G p u) :=
    fun p hp u => hr'.frame_coframe hp _
  have hu : ∀ p ∈ triangleStrip, IsUnit (P p) := fun p hp => by
    refine ⟨⟨P p, (r.coframe p).comp (r'.frame p), ?_, ?_⟩, rfl⟩ <;> ext1 u
    · show r'.coframe p (r.frame p (r.coframe p (r'.frame p u))) = u
      rw [hr.frame_coframe hp, hr'.coframe_frame hp]
    · show r.coframe p (r'.frame p (r'.coframe p (r.frame p u))) = u
      rw [hr'.frame_coframe hp, hr.coframe_frame hp]
  have hchart : ∀ (z : X), ∀ p ∈ triangleStrip,
      (r'.frameInChart z p).comp (P p * G p) = (r.frameInChart z p).comp (G p) := fun z p hp => by
    ext1 u
    rw [frameInChart_eq, frameInChart_eq, hm p hp]
    show chartDeriv z (r.map p) (r'.frame p ((P p * G p) u)) = _
    rw [hfr p hp]
    rfl
  have h1 : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ triangleStrip := fun t =>
    ⟨⟨by simp, mem_univ _⟩, fun h => by simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩
  refine ⟨(contDiffOn_coframe_comp_frame hr hr' hm).mul hG.contDiffOn,
    fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1 ((hu p hp).mul (hG.isUnit hp)),
    fun p hp u => ?_, fun t u => ?_, fun t ht u => ?_, fun t ht u => ?_, ?_, ?_, ?_⟩
  · rw [hfr p hp, hfr p hp, hG.map_smul_I p hp]
  · rw [hfr _ (h1 t), hG.edge_one, hm _ (h1 t)]
  · rw [hfr _ (edge_mem_triangleStrip ht.ne).1, hG.edge_lower t ht,
      hm _ (edge_mem_triangleStrip ht.ne).1]
  · rw [hfr _ (edge_mem_triangleStrip ht.ne').1, hG.edge_upper t ht,
      hm _ (edge_mem_triangleStrip ht.ne').1]
  · refine convergesAtEnd_congr_tail (R₀ := 1) hG.left fun p hp h => hchart x p
      (mem_triangle_of_ne hp.1 fun e => ?_)
    simp [e] at h
    linarith
  · refine convergesAtEnd_congr_tail (R₀ := 1) hG.corner fun q hq h => hchart y _
      (cornerPoint_mem hq ?_).1
    simp at h
    linarith
  · refine convergesAtEnd_congr_tail (R₀ := 1) hG.right fun p hp h => hchart v p
      (mem_triangle_of_ne hp.1 fun e => ?_)
    simp [e] at h
    linarith

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {N S : ℝ}
  {ψ : FloerAnalysis.TriangleClass Ta Tb Tc x y v}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **A gauge still at the two ends of the strip**, for a representative that, moved to the complex
family, stands still there and at the middle vertex in the frame of the mixed abscissa. -/
theorem exists_endStatic_gauge (hF : F.ExtendsLocally) (hK : IsSettledTriangleFamily Ta Tb Tc K)
    (hr : IsOverTriangle r K ψ) (hflat : IsCornerFlat r K y N)
    (hst : IsTriangleStatic (scaledTriangleRep (cornerStill r K N) K 0)
      (FarFloer.Signs.scaledFamily 0 K) Jab Jbc Jac S) :
    ∃ (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R' : ℝ),
      IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G ∧ IsStillBeyond R' G := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set q := cornerStill r K N
  have hq : IsOverTriangle q K ψ := isOverTriangle_cornerStill hr hflat
  have hr₀ := hK.isOverTriangle_scaled hr m0
  have hq₀ := hK.isOverTriangle_scaled hq m0
  obtain ⟨k, G, hG, hGst⟩ := exists_triangle_gauge (Jab := Jab) (Jbc := Jbc) (Jac := Jac) hF hq₀
    (isComplexFamily_scaledFamily_zero K)
  obtain ⟨R', hGs⟩ := hGst _ hst
  have hGr := isTriangleGauge_reframe (isFramedOn_triangle hq₀) (isFramedOn_triangle hr₀)
    (fun p _ => rfl) hG
  refine ⟨k, _, max R' N, hGr, ?_⟩
  set M := max R' N
  have hM : R' ≤ M ∧ N ≤ M := ⟨le_max_left _ _, le_max_right _ _⟩
  have hid : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → N ≤ |p.2| →
      ((scaledTriangleRep r K 0).coframe p).comp ((scaledTriangleRep q K 0).frame p) * G p =
        G p := fun p hp hpN => by
    have hnm : p ∉ cornerZone N := fun hz => by
      linarith [(cornerZone_subset hflat.one_le hz).2, hflat.one_le]
    have hpT : p ∈ triangleStrip := mem_triangle_of_ne hp fun e => by
      simp [e] at hpN
      linarith [hflat.one_le]
    show (r.coframe p).comp (q.frame p) * G p = G p
    rw [(cornerStill_of_notMem (r := r) (K := K) hnm).2.1, (hr.2.1 p hpT).2]
    exact one_mul _
  intro s hs t
  refine ⟨fun ht => ?_, fun ht => ?_⟩ <;> beta_reduce
  · rw [hid _ hs ((hM.2.trans ht).trans (le_abs_self t)),
      hid _ hs (hM.2.trans (le_abs_self M))]
    have a := (hGs s hs (-t) (by linarith)).2.1
    have b := (hGs s hs (-M) (by linarith)).2.1
    rw [neg_neg] at a b
    exact a.trans b.symm
  · rw [hid _ hs (show N ≤ |t| from (show N ≤ -t by linarith).trans (neg_le_abs t)),
      hid _ hs (show N ≤ |(-M)| by rw [abs_neg]; exact hM.2.trans (le_abs_self M))]
    exact (hGs s hs t (by linarith)).1.trans (hGs s hs (-M) (by linarith)).1.symm

/-- A gauge turned at the two ends by the phase still stands still there. -/
theorem IsStillBeyond.mul_sidePhase {R : ℝ} (h : IsStillBeyond R G) (k' : ℤ) :
    IsStillBeyond (max R 1) fun p => G p * phaseField (d := d) sidePhase k' p := by
  intro s hs t
  have h1 : R ≤ max R 1 ∧ 1 ≤ max R 1 := ⟨le_max_left _ _, le_max_right _ _⟩
  have ht' : ∀ u : ℝ, 1 ≤ |u| → phaseField (d := d) sidePhase k' (s, u) =
      phaseField sidePhase k' (s, max R 1) := fun u hu => by
    simp only [phaseField, sidePhase_tail s hu,
      sidePhase_tail s (h1.2.trans (le_abs_self _))]
  constructor <;> intro ht <;> simp only
  · rw [(h.mono h1.1 s hs t).1 ht, ht' t ((h1.2.trans ht).trans (le_abs_self _))]
  · rw [(h.mono h1.1 s hs t).2 ht, ht' t ((show (1 : ℝ) ≤ -t by linarith).trans (neg_le_abs t)),
      ht' (-max R 1) (by rw [abs_neg]; exact h1.2.trans (le_abs_self _))]

/-- **The gauge turned at the two ends** has the shifted angles and gives the same orientation. -/
theorem exists_turned_gauge {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (hsgn : IsTriangleSignSystem s sgn) (hF : F.ExtendsLocally)
    (hK : IsSettledTriangleFamily Ta Tb Tc K) (hr : IsOverTriangle r K ψ)
    (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G) {R : ℝ}
    (hGs : IsStillBeyond R G) (k' : ℤ) :
    ∃ H, IsTriangleGauge (F.turnFirst k') (scaledTriangleRep r K 0) x y v (k + k') H ∧
      IsStillBeyond (max R 1) H ∧ ∀ b : StripBorder d,
        b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
          (triangleForms d) →
        triangleOrientationSign sgn (F.turnFirst k') x y v K r b =
          triangleOrientationSign sgn F x y v K r b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr₀ := hK.isOverTriangle_scaled hr m0
  have hK₀ := isComplexFamily_scaledFamily_zero K
  have hH := hG.turn_sides hr₀ hK₀ k'
  refine ⟨_, hH, hGs.mul_sidePhase k', fun b hb => ?_⟩
  have hL : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1) :=
    ⟨_, continuousOn_scaledPieceMap hK hr hG hF, fun τ hτ =>
      ⟨realises_scaledPieceMap hK hr hG hF hτ, isFredholm_scaledPieceMap hK hr hG hF hτ⟩⟩
  obtain ⟨f, hf⟩ := hL.exists_framing m0
  obtain ⟨σ, hσ⟩ := hL.exists_transportSign f b
  rw [triangleOrientationSign_eq hr₀ hL hsgn.isModelSign hH hf hσ,
    triangleOrientationSign_eq hr₀ hL hsgn.isModelSign hG hf hσ,
    hG.triangleGaugeSign_turn_sides hsgn hr₀ hK₀ k' hf]

variable {F₁ : FramedTriple (d := d) Ta Tb Tc} {F₂ : FramedTriple (d := d) Ta Tc Td}
  {ψ₁ : FloerAnalysis.TriangleClass Ta Tb Tc x y w}
  {ψ₂ : FloerAnalysis.TriangleClass Ta Tc Td w z v} {k₁ k₂ : ℤ}
  {G₁ G₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **One value at the common end.** Gauges of two pieces with the same representative at the
common end, still there with the same limit, have one value there. -/
theorem isJoinedBeyond_gauges (hK₁ : IsSettledTriangleFamily Ta Tb Tc K₁)
    (hK₂ : IsSettledTriangleFamily Ta Tc Td K₂) (hr₁ : IsOverTriangle r₁ K₁ ψ₁)
    (hr₂ : IsOverTriangle r₂ K₂ ψ₂)
    (hG₁ : IsTriangleGauge F₁ (scaledTriangleRep r₁ K₁ 0) x y w k₁ G₁)
    (hG₂ : IsTriangleGauge F₂ (scaledTriangleRep r₂ K₂ 0) w z v k₂ G₂)
    (hw : F₂.ab.frameβ w = F₁.ac.frameβ w)
    (hφ : F₂.ab.angle w = shiftEnd k₁ (F₁.ac.angle w)) (hR : 0 < R)
    (hGs₁ : IsStillBeyond R G₁) (hGs₂ : IsStillBeyond R G₂)
    (htop : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ t → r₁.map (s, t) = r₁.map (s, R) ∧
      r₁.frame (s, t) = r₁.frame (s, R))
    (hbot : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -R → r₂.map (s, t) = r₁.map (s, R) ∧
      r₂.frame (s, t) = r₁.frame (s, R)) :
    IsJoinedBeyond R G₁ G₂ := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h₁ := hK₁.isOverTriangle_scaled hr₁ m0
  have h₂ := hK₂.isOverTriangle_scaled hr₂ m0
  intro s hs t t' ht ht'
  refine ⟨(hGs₁ s hs t).1 ht, ((hGs₂ s hs t').2 ht').trans ?_⟩
  obtain ⟨m₁, g₁⟩ := IsGauge.mul_eq_of_static h₁.2.2.2.2.2.2.1 hG₁.right (R := R) hs
    (t := R) (by simp) fun t' ht' => by
      replace ht' : R ≤ t' := by simpa using ht'
      exact ⟨(htop s hs t' ht').1, (htop s hs t' ht').2, (hGs₁ s hs t').1 ht'⟩
  obtain ⟨m₂, g₂⟩ := IsGauge.mul_eq_of_static h₂.2.2.2.2.2.1 hG₂.left (R := R) hs
    (t := -R) (by simp) fun t' ht' => by
      replace ht' : t' ≤ -R := by simp at ht'; linarith
      exact ⟨(hbot s hs t' ht').1.trans (hbot s hs _ le_rfl).1.symm,
        (hbot s hs t' ht').2.trans (hbot s hs _ le_rfl).2.symm, (hGs₂ s hs t').2 ht'⟩
  have hp : ((s, R) : ℝ × ℝ) ∈ triangleStrip := mem_triangle_of_ne hs hR.ne'
  have hu : IsUnit ((scaledTriangleRep r₁ K₁ 0).frameInChart w (s, R)) :=
    frameInChart_inverse (h₁.2.1 _ hp) (m₁.symm ▸ mem_extChartAt_source w)
  have efc : (scaledTriangleRep r₂ K₂ 0).frameInChart w (s, -R) =
      (scaledTriangleRep r₁ K₁ 0).frameInChart w (s, R) := by
    rw [frameInChart_eq, frameInChart_eq, m₁, m₂]
    exact congrArg _ (hbot s hs _ le_rfl).2
  rw [efc, hw, hφ] at g₂
  exact hu.mul_left_cancel (g₂.trans g₁.symm)

end FloerTheory.RectangleSigns

end
