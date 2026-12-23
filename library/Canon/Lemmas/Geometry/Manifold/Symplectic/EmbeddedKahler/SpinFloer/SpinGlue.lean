/-
The signs of framings along glued strips between submanifolds with spin structures.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GlueBase
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.MovingEnds
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ScalingGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.StaticGauge
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Edges
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SpinSign
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.StillStrip

/-!
# Signs from spin structures and gluing

Static spin frames along two strips that meet glue, the second one with the full turns of the first,
to a spin frame along the glued strip.  So the signs of framings multiply under gluing.

## Main results

* `SpinFloer.IsSpinFrame.glue`: glued spin frames.
* `SpinFloer.exists_spinSign_glue`: the law of gluing.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open SeidelSmith (IsStraightPair)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M} {A₀ : SpinSubmanifold d T₀}
  {A₁ : SpinSubmanifold d T₁} {c : Caps A₀ A₁} {x y z : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {φ' : WhitneyClass T₀ T₁ (y : M) z} {k k' : ℤ}
  {r r' : StripRep d M} {R R' : ℝ} {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Static spin frames glue**, the second one with the full turns of the first. -/
theorem IsSpinFrame.glue (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hG : IsSpinFrame c r x y k G) (hG' : IsSpinFrame c r' y z k' G')
    (h : ∀ p ∈ strip, R' ≤ p.2 →
      r.frameInChart y p * G p = c.base y * TR.endRotation (shiftEnd k (c.angle y)) p.1)
    (h' : ∀ p ∈ strip, p.2 ≤ -R' →
      r'.frameInChart y p * G' p = c.base y * TR.endRotation (c.angle y) p.1) :
    ∃ T₂ : ℝ, ∀ T ≥ T₂,
      IsSpinFrame c (r.glue r' T) x z (k + k') (glueField G (fun p => G' p *
        TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T) ∧
      EqOn (gaugePotential (r.glue r' T) (glueField G (fun p => G' p *
          TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T))
        (glueField (gaugePotential r G) (turnPotential k (gaugePotential r' G')) T) strip := by
  obtain ⟨m, hM⟩ := exists_eq_at_seam hr hr' hst hst' hseam h h'
  set H := fun p : ℝ × ℝ => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 with hH
  have hu : ∀ p ∈ strip, IsUnit (G' p) := (hG'.isStripGauge hr').isUnit
  have hHs : ContDiffOn ℝ ∞ H strip :=
    hG'.contDiffOn.clm_comp ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  have hsh {p : ℝ × ℝ} (hp : p ∈ strip) (t : ℝ) : (p.1, t) ∈ strip := ⟨hp.1, mem_univ _⟩
  refine ⟨m + 1, fun T hT => ?_⟩
  have hag (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : |t| < 1) :
      G (s, t + T) = H (s, t - T) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    exact (hM s hs _ (by linarith) _ (by linarith)).2.2.2.2
  have hedge {s : ℝ} (he : s = 0 ∨ s = 1) (t : ℝ) (v : Fin d → ℂ) : H (s, t) v = G' (s, t) v :=
    congrArg (G' (s, t)) (endRotation_shiftEnd_edge k he v)
  set K := glueField G H T
  have hmap (p : ℝ × ℝ) : (r.glue r' T).map p =
      if p.2 ≤ 0 then r.map (p.1, p.2 + T) else r'.map (p.1, p.2 - T) := rfl
  have hfr (p : ℝ × ℝ) : (r.glue r' T).frame p =
      if p.2 ≤ 0 then r.frame (p.1, p.2 + T) else r'.frame (p.1, p.2 - T) := rfl
  have hKp (p : ℝ × ℝ) : K p = if p.2 ≤ 0 then G (p.1, p.2 + T) else H (p.1, p.2 - T) := rfl
  have hframe (p : ℝ × ℝ) (v : Fin d → ℂ) : (r.glue r' T).frame p (K p v) =
      if p.2 ≤ 0 then r.frame (p.1, p.2 + T) (G (p.1, p.2 + T) v)
      else r'.frame (p.1, p.2 - T) (H (p.1, p.2 - T) v) := by
    rw [hfr, hKp]
    split_ifs <;> rfl
  have hspin {S : Set M} {A : SpinSubmanifold d S} {f g h : A.Frame} {s : ℝ} (hs : s = 0 ∨ s = 1)
      (hg : A.incl g.1.1 = y)
      (hgv : ∀ θ v, (c.base y * TR.endRotation (shiftEnd θ (c.angle y)) s) v = A.complexFrame g v)
      (h1 : A.IsSpinEdge f g (fun t => r.map (s, t)) fun t v => r.frame (s, t) (G (s, t) v))
      (h2 : A.IsSpinEdge g h (fun t => r'.map (s, t)) fun t v => r'.frame (s, t) (G' (s, t) v)) :
      A.IsSpinEdge f h (fun t => (r.glue r' T).map (s, t)) fun t v =>
        (r.glue r' T).frame (s, t) (K (s, t) v) := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    have hv {A' B' C' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : A' * B' = C') (v) : A' (B' v) = C' v :=
      DFunLike.congr_fun h v
    have h3 (t : ℝ) (ht : t ≥ T) : r.map (s, t) = A.incl g.1.1 ∧
        ∀ v, r.frame (s, t) (G (s, t) v) = A.complexFrame g v := by
      obtain ⟨e1, -, e2, -⟩ := hM s hs' t (by linarith) (-m) le_rfl
      exact ⟨e1.trans hg.symm, fun v => by rw [hv e2, hgv]⟩
    have h4 (t : ℝ) (ht : t ≤ -T) : r'.map (s, t) = A.incl g.1.1 ∧
        ∀ v, r'.frame (s, t) (G' (s, t) v) = A.complexFrame g v := by
      obtain ⟨-, e1, -, e2, -⟩ := hM s hs' m le_rfl t (by linarith)
      exact ⟨e1.trans hg.symm, fun v => by rw [hv e2, ← hgv 0, shiftEnd_zero]⟩
    obtain ⟨γ, hγ, hγ'⟩ := h1.glue h2 h3 h4
    refine ⟨γ, hγ, fun t => ⟨(hγ' t).1, fun v => ?_⟩⟩
    rw [← (hγ' t).2]
    refine (hframe (s, t) v).trans ?_
    dsimp only
    split_ifs
    · rfl
    · rw [hedge hs]
  refine ⟨⟨contDiffOn_glueField hG.contDiffOn hHs one_pos hag, fun p hp => ?_, fun p hp v => ?_,
    hspin (.inr rfl) (c.incl_fst y) (c.base_endRotation_one y) hG.edge_fst hG'.edge_fst,
    hspin (.inl rfl) (c.incl_snd y) (fun _ => c.base_endRotation_zero y _) hG.edge_snd
      hG'.edge_snd, ?_, ?_⟩, fun p hp => ?_⟩
  · rw [hKp]
    split_ifs
    exacts [hG.bijective _ (hsh hp _), ContinuousLinearMap.isUnit_iff_bijective.1
      ((hu _ (hsh hp _)).mul (isUnit_endRotation _ _))]
  · rw [hframe, hframe]
    split_ifs
    · exact hG.map_smul_I _ (hsh hp _) v
    · simp only [hH, mul_apply_eq_comp, TR.endRotation_smul_I]
      exact hG'.map_smul_I _ (hsh hp _) _
  · refine convergesAtEnd_congr_tail (R₀ := 0) (convergesAtEnd_translate hG.left (-T))
      fun q _ hq => ?_
    replace hq : q.2 ≤ 0 := by simp at hq; linarith
    simp only [frameInChart_eq, hfr, hmap, hKp, if_pos hq, sub_neg_eq_add]
  · have hl := ((hG'.isStripGauge hr').right.mul (EndLimit.of_fst
      (TR.contDiff_endRotation (shiftEnd k (0 : Fin d → ℝ))).contDiffOn 1)).congr_limit
      (m := fun s => c.base z * TR.endRotation (shiftEnd (k + k') (c.angle z)) s) fun s _ => by
        dsimp only
        rw [mul_assoc, endRotation_mul_endRotation, shiftEnd_add_turn]
    refine convergesAtEnd_congr_tail (R₀ := 0) (convergesAtEnd_translate hl.convergesAtEnd T)
      fun q _ hq => ?_
    replace hq : ¬q.2 ≤ 0 := by simp at hq; linarith
    simp only [frameInChart_eq, hfr, hmap, hKp, if_neg hq, hH]
    rw [mul_assoc]
    rfl
  · rw [gaugePotential_glue hag hp]
    simp only [glueField]
    split_ifs
    · rfl
    · exact gaugePotential_mul_turn r' hG'.contDiffOn k (hsh hp _) (hu _ (hsh hp _))

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {b b' : StripBorder d}

/-- At framings seen in windows the signs multiply under gluing. -/
theorem exists_framing_spinSign_glue (hT : IsStraightPair (d := d) T₀ T₁)
    (hI : IsTamedPath T₀ T₁ (complexPath d M)) (hs : IsSignSystem fun _ _ => sgn) (hd : 2 ≤ d)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) :
    ∃ f f' : StripBorder d,
      f.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      f'.IsFraming (r'.operator (complexPath d M)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      ∃ T₂ : ℝ, ∀ T ≥ T₂, ∀ ψ : WhitneyClass T₀ T₁ (x : M) z, (r.glue r' T).IsOver ψ →
        (gluedBorder f f' T).IsFraming ((r.glue r' T).operator (complexPath d M)) (stripSections d)
          (stripTargets d) (stripForms d) →
        spinSign c sgn x z (r.glue r' T) (gluedBorder f f' T) =
          (-1) ^ (f.m * (f'.m + f'.n)) * (spinSign c sgn x y r f * spinSign c sgn y z r' f') := by
  obtain ⟨k, G, hG, hGs⟩ := exists_isSpinFrame hI c hd hr
  obtain ⟨k', G', hG', hGs'⟩ := exists_isSpinFrame hI c hd hr'
  obtain ⟨R₁, h₁⟩ := hGs R hst
  obtain ⟨R₂, h₂⟩ := hGs' R hst'
  obtain ⟨f, ρ, hf, hfw⟩ := exists_framing_windowed (hT.realises_operator hI.1 hI hr).1
    (hT.realises_operator hI.1 hI hr).2
  obtain ⟨f', ρ', hf', hfw'⟩ := exists_framing_windowed (hT.realises_operator hI.1 hI hr').1
    (hT.realises_operator hI.1 hI hr').2
  obtain ⟨M₁, hM₁⟩ := exists_static_gauge hr hst (l := fun s => c.base x *
    TR.endRotation (c.angle x) s) (l' := fun s => c.base y *
      TR.endRotation (shiftEnd k (c.angle y)) s) h₁
  obtain ⟨M₂, hM₂⟩ := exists_static_gauge hr' hst' (l := fun s => c.base y *
    TR.endRotation (c.angle y) s) (l' := fun s => c.base z *
      TR.endRotation (shiftEnd k' (c.angle z)) s) h₂
  have hn := hG.isNormalStrip hI hr
  have hn' := hG'.isNormalStrip hI hr'
  obtain ⟨Ra, S, hSe, hS, hSs⟩ := exists_static_gaugePotential hr hn.isPotential hst hM₁
  obtain ⟨Rb, S', hSe', hS', hSs'⟩ := exists_static_gaugePotential hr' hn'.isPotential hst' hM₂
  obtain ⟨T₁, hT₁⟩ := hG.glue hr hr' hst hst' hseam hG' (R' := max R₁ R₂)
    (fun p hp h => (h₁ p hp).2 ((le_max_left _ _).trans h))
    fun p hp h => (h₂ p hp).1 (h.trans (neg_le_neg (le_max_right _ _)))
  have ha := c.isGeneric x
  have hb₀ := c.isGeneric y
  have hc := (c.isGeneric z).shiftEnd k'
  set g := changeBorder G (fun p => Ring.inverse (G p)) f
  set g' := changeBorder G' (fun p => Ring.inverse (G' p)) f'
  have hg : IsModelFraming g (gaugePotential r G) := hG.isModelFraming hI hr hf
  have hg' : IsModelFraming g' (gaugePotential r' G') := hG'.isModelFraming hI hr' hf'
  have hgS : IsModelFraming g S := by
    rw [IsModelFraming, modelOperator_congr hSe]
    exact hg
  have hgS' : IsModelFraming g' S' := by
    rw [IsModelFraming, modelOperator_congr hSe']
    exact hg'
  set R₃ := max Ra Rb
  obtain ⟨T₂, hT₂⟩ := hs.glue _ _ _ ha (hb₀.shiftEnd k) (hc.shiftEnd k) R₃ S (turnPotential k S') g
    (g'.transport (turnSection k) (turnSection (-k))) hS (hSs.mono (le_max_left _ _))
    (hS'.turn k) ((hSs'.mono (le_max_right _ _)).turn k) hgS (hgS'.turn hb₀ hc hS' k)
  refine ⟨f, f', hf, hf', max (max T₁ T₂) (max (max ρ ρ') (|R₃| + 1)), fun T hT ψ hψ hfr => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hT
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hT
  obtain ⟨hK, hKp⟩ := hT₁ T h1
  obtain ⟨hframe, hval⟩ := hT₂ T h2
  have hpot : IsPotential (c.angle x) (shiftEnd k (shiftEnd k' (c.angle z)))
      (glueField S (turnPotential k S') T) :=
    hS.glue (hSs.mono (le_max_left _ _)) (hS'.turn k) ((hSs'.mono (le_max_right _ _)).turn k)
      (show |R₃| < T by linarith)
  have heq : EqOn (gaugePotential (r.glue r' T) (glueField G
      (fun p => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T))
      (glueField S (turnPotential k S') T) strip := by
    intro p hp
    rw [hKp hp]
    simp only [glueField]
    split
    · exact (hSe (show (p.1, p.2 + T) ∈ strip from ⟨hp.1, mem_univ _⟩)).symm
    · simp only [turnPotential, hSe' (show (p.1, p.2 - T) ∈ strip from ⟨hp.1, mem_univ _⟩)]
  have e1 : sgn S g = sgn (gaugePotential r G) g :=
    (hs.isModelSign _ _ ha (hb₀.shiftEnd k)).congr ha (hb₀.shiftEnd k) hn.isPotential hSe hg
  have e2 : sgn S' g' = sgn (gaugePotential r' G') g' :=
    (hs.isModelSign _ _ hb₀ hc).congr hb₀ hc hn'.isPotential hSe' hg'
  rw [spinSign_eq hI hψ hs hK hfr, spinSign_eq hI hr hs hG hf, spinSign_eq hI hr' hs hG' hf',
    changeBorder_gluedBorder (hG'.isStripGauge hr').isUnit k hfw hfw' hf'.1 h3 h4,
    (hs.isModelSign _ _ ha (hc.shiftEnd k)).congr ha (hc.shiftEnd k) hpot heq hframe, hval,
    hs.turn _ _ hb₀ hc S' g' k hS' hgS', e1, e2, (changeBorder_level G _ f).1]
  congr 2

/-- The signs of the framings of one operator are transported. -/
theorem spinSign_eq_of_transportSign (hI : IsTamedPath T₀ T₁ (complexPath d M))
    (hs : IsSignSystem fun _ _ => sgn) (hd : 2 ≤ d) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb' : b'.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d)) {σ : ℤ}
    (hσ : TransportSign (scalingOperator r (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d) b b' σ) :
    spinSign c sgn x y r b' = σ * spinSign c sgn x y r b := by
  have h (t : ℝ) : scalingOperator r (complexPath d M) t = r.operator (complexPath d M) := by
    have : Scaling.scaledPath (fun _ _ => t) (complexPath d M) = complexPath d M :=
      funext fun s => funext fun q => ContinuousLinearMap.ext fun v =>
        (Scaling.scaledPath_apply_of_eq (fun v => complexPath_apply s q v) v).trans
          (complexPath_apply s q v).symm
    rw [scalingOperator, this]
  refine value_eq_mul_of_transportSign (val := fun _ => spinSign c sgn x y r)
    (fun t _ f g hf hg => ?_) (fun _ _ _ _ => .of_forall fun _ => rfl) ((h 0).symm ▸ hb)
    ((h 1).symm ▸ hb') hσ
  rw [h t] at hf hg ⊢
  exact spinSign_mul_relSign hI hr hs hd hf hg

/-- **The law of gluing.** -/
theorem exists_spinSign_glue [T2Space M] (hT : IsStraightPair (d := d) T₀ T₁)
    (hI : IsTamedPath T₀ T₁ (complexPath d M)) (hs : IsSignSystem fun _ _ => sgn) (hd : 2 ≤ d)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hb : b.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb' : b'.IsFraming (r'.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ T₂ : ℝ, ∀ T ≥ T₂, ∀ ψ : WhitneyClass T₀ T₁ (x : M) z, (r.glue r' T).IsOver ψ →
      spinSign c sgn x z (r.glue r' T) (gluedBorder b b' T) =
        StripRep.gluingSign b b' (spinSign c sgn x y r b * spinSign c sgn y z r' b') := by
  obtain ⟨f, f', hf, hf', T₁, hT₁⟩ :=
    exists_framing_spinSign_glue (c := c) hT hI hs hd hr hr' hst hst' hseam
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaled hT hI hr f b
  obtain ⟨σ', hσ'⟩ := exists_transportSign_scaled hT hI hr' f' b'
  obtain ⟨T₂, hT₂⟩ := exists_transportSign_scalingGlue hT hI hr hr' hst hst' hseam hf hf' hb hb'
    hσ hσ'
  refine ⟨max T₁ T₂, fun T hT ψ hψ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT₂ T ((le_max_right _ _).trans hT)
  rw [spinSign_eq_of_transportSign hI hs hd hψ h1 h2 h3, hT₁ T ((le_max_left _ _).trans hT) ψ hψ h1,
    spinSign_eq_of_transportSign hI hs hd hr hf hb hσ,
    spinSign_eq_of_transportSign hI hs hd hr' hf' hb' hσ',
    gluingSign_eq_pow fun h => by omega, gluingSign_eq_pow fun h => by omega,
    gluingSign_eq_pow fun h => by omega]
  rcases neg_one_pow_eq_or ℤ (f.m * (f'.m + f'.n)) with h | h <;> rw [h] <;> ring

end SpinFloer
