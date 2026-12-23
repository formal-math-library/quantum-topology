/-
A slide over a dotted circle changes the diagram read on a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.CoreFrame
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.DottedFamily
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.MiddleCores
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideShifts
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SplitTubes
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores

/-!
# Slides over dotted circles

Surgery on the dotted circles but the one which moves turns the middle loop of a slide over one
of them into cores through the new core.  Shifted to the two sides these cores are the two links
of the slide, so they form a family which changes the diagram read.

## Main results

* `HandleCalculus.exists_reading_of_exchange_dotted`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {G : ℝ → ℂ → E3} {W W' : SpatialFramedLink}
  {E : Fin W.numComponents ≃ Fin W'.numComponents} {σ : ℝ}

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {o' : Manifold.Orientation (𝓡 4) M'}
  {N : Cerf.Node M} {N' : Cerf.Node M'} {D D' : KirbyDiagram}
  {e : Fin D.numComponents ≃ Fin D'.numComponents} {k l : Fin D.numComponents}
  {q : Fin D.numComponents ≃ Fin W.numComponents}

/-- **A slide over a dotted circle changes the diagram read.** -/
theorem exists_reading_of_exchange_dotted [T2Space M] (hN : N.IsRegular) (hD : IsReading N o D)
    (hD' : IsReading N' o' D') (hde : ∀ x, e x ∈ D'.dotted ↔ x ∈ D.dotted)
    (hl : l ∈ D.dotted) (hex : SpatialFramedLink.IsTubeExchangeVia G W W' E (q k) (q l) σ)
    (hm : HasModel D.link W q) (hm' : HasModel D'.link W' ((e.symm.trans q).trans E)) :
    ∃ X : Cerf.Node M, X.IsRegular ∧ HaveSameHandles N X ∧ IsReading X o D' := by
  classical
  -- the surgered part: the dots but the one which moves
  obtain ⟨K, R, hKR, P, hP, hs⟩ :=
    exists_join_of_set W {x | q.symm x ∈ D.dotted ∧ x ≠ q k}
  set j : Fin R.numComponents ↪ Fin W.numComponents :=
    (Fin.natAddEmb K.numComponents).trans P.toEmbedding
  have hKne : ∀ x, P (Fin.castAdd R.numComponents x) ≠ q k := fun x =>
    ((hs _).2 x.isLt).2
  have hnj : ∀ y, y ∉ range j → ∃ x, P (Fin.castAdd R.numComponents x) = y := fun y hy => by
    obtain ⟨z, rfl⟩ := P.surjective y
    induction z using Fin.addCases with
    | left x => exact ⟨x, rfl⟩
    | right x => exact absurd ⟨x, rfl⟩ hy
  have hout : ∀ x, P (Fin.castAdd R.numComponents x) ∉ range j := fun x ⟨y, hy⟩ => by
    have := congrArg Fin.val (P.injective hy)
    simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hKc : ∀ x, K.curve x = W.curve (P (Fin.castAdd R.numComponents x)) ∧
      K.framing x = W.framing (P (Fin.castAdd R.numComponents x)) := fun x =>
    ⟨(SpatialFramedLink.join_curve_left hKR x).symm.trans (hP _).1,
      (SpatialFramedLink.join_framing_left hKR x).symm.trans (hP _).2⟩
  obtain ⟨i₀, hi₀⟩ : q k ∈ range j := by
    by_contra h
    obtain ⟨x, hx⟩ := hnj _ h
    exact hKne x hx
  have hlj : q l ∉ range j := fun ⟨y, hy⟩ => by
    have h1 : j y ∈ {x | q.symm x ∈ D.dotted ∧ x ≠ q k} :=
      hy ▸ ⟨by simpa using hl, hex.ne.symm⟩
    have := (hs _).1 h1
    simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at this
    omega
  obtain ⟨b, hb⟩ := hnj _ hlj
  -- surgery on it, the tube slid over in the coordinates of the exchange
  obtain ⟨τ, hτ, hτb⟩ := exists_hasTubeFramings_frame K b hex.isFrameMap hex.embedded
    (by rw [(hKc b).1, hb, hex.axis]) (by rw [(hKc b).1, (hKc b).2, hb]; exact hex.axis_framing)
    (fun x hx t u w hw => by
      rw [(hKc x).1]
      exact hex.avoids _ (hKne x)
        (fun h => hx (Fin.castAdd_injective _ _ (P.injective (h.trans hb.symm)))) t u w hw)
  obtain ⟨Z, ψ, ρ, g⟩ := hτ.1.exists_isSurgeryGluing
  set χ : E3 → Z.carrier := ψ ∘ toSphereThree
  set U : Set E3 := {x | ∀ y, y ∉ range j → x ∉ range (W.curve y)}
  have hUK : U ⊆ K.toLink.imageᶜ := fun x hx hm => by
    obtain ⟨y, t, ht⟩ := mem_iUnion.1 hm
    exact hx _ (hout y) ⟨t, by rw [← (hKc y).1]; exact ht⟩
  have hρ := g.isTubeSystem_solid
  have hT : Cerf.IsTubes fun _ : Fin 1 => coreFrame (ρ b) :=
    isTubes_coreFrame (θ := fun _ : Fin 1 => ρ b) ⟨fun _ => hρ.isLocalDiffeomorph b,
      fun _ => hρ.periodic b, fun x y p p' e => ⟨Subsingleton.elim x y, (hρ.eq_imp b b p p' e).2⟩⟩
  obtain ⟨Γ, ee, r, hC⟩ := exists_middleCores hex j hi₀ (Z := Z) (χ := χ) (U := U) rfl
    (fun x hx => isLocalDiffeomorphAt_gluing g (hUK hx)) ((injOn_gluing g).mono hUK) hT
    (fun θ h => core_notMem_exteriorImage g b (θ / (2 * π)) (image_mono hUK (by
      rwa [coreFrame, mul_zero] at h)))
    fun h z hz hz' => coreFrame_polar (χ := χ) (fun t u s hs' => by
      rw [g.gluing b t u s hs', hτb]
      rfl) hz hz'
  -- the shifts to the two sides
  set c : ℝ → ℝ := fun u => (2 * u - 1) * r
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, |c u| ≤ r := fun u hu => by
    rw [abs_mul, abs_of_pos hC.radius_pos]
    exact mul_le_of_le_one_left hC.radius_pos.le (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  set S : ℝ → Fin R.numComponents → ℝ × ℂ → Z.carrier :=
    fun u => shiftGerm Γ i₀ fun s => c u * middleShift s
  set δ : Fin R.numComponents → ℝ := fun x => if x = i₀ then π / 2 else 0
  have hS : ∀ u ∈ Icc (0 : ℝ) 1, Cerf.IsCores (S u) := fun u hu =>
    hC.isCores _ (isMiddleShift_middleShift (hc u hu))
  have hΓ₀ : Cerf.IsCores Γ := by
    have h := hC.isCores _ (isMiddleShift_middleShift (c := 0)
      (by simpa using hC.radius_pos.le))
    rwa [show shiftGerm Γ i₀ (fun s => 0 * middleShift s) = Γ from
      funext₂ fun x p => by simp [shiftGerm]] at h
  have hΓ := hΓ₀.contMDiff
  have hΓp := hΓ₀.periodic
  have hH : ∀ x, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun v : ℝ × ℝ × ℂ => S v.1 x (v.2.1 - δ x, v.2.2) := fun x => by
    refine (hΓ x).comp (f := fun v : ℝ × ℝ × ℂ => (v.2.1 - δ x,
      v.2.2 + ((if x = i₀ then c v.1 * middleShift (v.2.1 - δ x) else 0 : ℝ) : ℂ))) ?_
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞
        fun v : ℝ × ℝ × ℂ => v.2.1 - δ x :=
      (contDiff_id.sub contDiff_const).contMDiff.comp (contMDiff_fst.comp contMDiff_snd)
    have hn : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℂ =>
        v.2 + ((if x = i₀ then c v.1.1 * middleShift v.1.2 else 0 : ℝ) : ℂ) := by
      have hd : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℂ =>
          if x = i₀ then c v.1.1 * middleShift v.1.2 else 0 := by
        split_ifs
        · exact (((contDiff_const (c := (2 : ℝ))).mul (contDiff_fst.comp contDiff_fst)).sub
            contDiff_const |>.mul contDiff_const).mul
              (contDiff_middleShift.comp (contDiff_snd.comp contDiff_fst))
        · exact contDiff_const
      exact contDiff_snd.add (Complex.ofRealCLM.contDiff.comp hd)
    exact hs.prodMk (hn.contMDiff.comp
      ((contMDiff_fst.prodMk_space hs).prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  -- the two links
  have hside : ∀ u, u ∈ Icc (0 : ℝ) 1 → c u ≠ 0 →
      ∃ hp : IsArc (shiftArc fun s => c u * middleShift s),
      ∀ x t, tangentMap (𝓡 3) (𝓡 3) χ (⟨(arcLink hex hp 1).curve (j x) t,
        (arcLink hex hp 1).framing (j x) t⟩ : TangentBundle (𝓡 3) E3) =
          coreBand (fun x p => S u x (p.1 - δ x, p.2)) x t := fun u hu hne => by
    obtain ⟨hp, hband⟩ := hC.band _ (isMiddleShift_middleShift (hc u hu))
      (by simpa [middleShift_zero] using hne)
    refine ⟨hp, fun x t => ?_⟩
    have ht : loopTime i₀ x (2 * π * t - δ x) = t := loopTime_retime i₀ x t
    have h := hband x (2 * π * t - δ x)
    rw [ht] at h
    exact h.trans (coreBand_retime (fun y => (hS u hu).contMDiff y) δ x t).symm
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hr0 : c 0 = -r ∧ c 1 = r := by constructor <;> simp [c]; ring
  obtain ⟨hp₀, hb₀⟩ := hside 0 h01.1 (by rw [hr0.1]; exact neg_ne_zero.2 hC.radius_pos.ne')
  obtain ⟨hp₁, hb₁⟩ := hside 1 h01.2 (by rw [hr0.2]; exact hC.radius_pos.ne')
  have hre : ∀ u, ((shiftArc fun s => c u * middleShift s) 0).re = -(4 / π) * c u := fun u => by
    simp [shiftArc, middleShift_zero, Cerf.bump_eq_one]
  have hAK : ∀ {p₀ : ℝ → ℂ} (hp : IsArc p₀) x,
      (arcLink hex hp 1).curve (P (Fin.castAdd R.numComponents x)) = K.curve x ∧
        (arcLink hex hp 1).framing (P (Fin.castAdd R.numComponents x)) = K.framing x :=
    fun hp x => ⟨(Function.update_of_ne (hKne x) _ _).trans (hKc x).1.symm,
      (Function.update_of_ne (hKne x) _ _).trans (hKc x).2.symm⟩
  have hs₀ : 0 < ((shiftArc fun s => c 0 * middleShift s) 0).re := by
    rw [hre, hr0.1, neg_mul_neg]
    exact mul_pos (by positivity) hC.radius_pos
  have hs₁ : ((shiftArc fun s => c 1 * middleShift s) 0).re < 0 := by
    rw [hre, hr0.2]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hC.radius_pos
  obtain ⟨hap₀, hm₀⟩ := exists_model_split (A := arcLink hex hp₀ 1) P j (fun _ => rfl) (hAK hp₀) hm
    (isIsotopicVia_arcLink_near hex hp₀ hs₀ 1)
  obtain ⟨hap₁, hm₁⟩ := exists_model_split (A := arcLink hex hp₁ 1) P j (fun _ => rfl) (hAK hp₁) hm'
    (isIsotopicVia_arcLink_far hex hp₁ hs₁ 1)
  refine exists_reading_of_coresFamily hN hD hD' hm₀ hm₁ (Equiv.refl _) (fun x hx => ?_)
    (fun x hx => ?_) (fun x => ?_) hτ g (H := fun u x p => S u x (p.1 - δ x, p.2)) hH
    (fun u x t w => ?_) (fun u hu => isCores_retime (hS u hu) δ)
    ((arcLink hex hp₀ 1).selectComponents j).isFraming
    ((arcLink hex hp₁ 1).selectComponents j).isFraming (fun _ => rfl) (fun _ => rfl) hb₀ hb₁
  · have h := ((hs _).2 hx).1
    erw [P.apply_symm_apply] at h
    have h' : q.symm (q x) ∈ D.dotted := h
    rwa [q.symm_apply_apply] at h'
  · have h := (hde _).2 ((hs _).2 hx).1
    erw [P.apply_symm_apply] at h
    have h' : e (q.symm (E.symm (E (q (e.symm x))))) ∈ D'.dotted := h
    rwa [E.symm_apply_apply, q.symm_apply_apply, e.apply_symm_apply] at h'
  · refine (hde _).symm.trans (iff_of_eq (congrArg (· ∈ D'.dotted) ?_))
    show e (q.symm (P (Fin.natAdd K.numComponents x))) =
      e (q.symm (E.symm (E (P (Fin.natAdd K.numComponents x)))))
    rw [E.symm_apply_apply]
  · simp only [S, shiftGerm]
    rw [add_sub_right_comm, periodic_middleShift]
    exact hΓp x (t - δ x) _

end HandleCalculus

end
