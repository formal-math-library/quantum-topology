/-
Lemmas only: a gauge along the image of a representative that extends one of the representative.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledSigns
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.EdgeRatio
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.EndEquation
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.ImageEnds

/-!
# Triangular gauges along an image

Let a map of complex manifolds carry framed tori to framed tori of one dimension more, with the
frames on all coordinates but the last, and let one representative be the image of another.  If the
operator of the image splits, a gauge of the first representative extends to a gauge of the image
that is triangular and whose lower corner is, up to a positive function, a solution of the equation
on the last coordinate that does not depend on the time.

## Main results

* `FurtherProofs.ContactClass.exists_triangularGauge`: the gauge.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open FarFloer.ContactIndependence (extendCoord)
open Supplements.ContactIndependence

noncomputable section

namespace FurtherProofs.ContactClass

section Gauge

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ : Set X} {F : FramedTori (d := d) Tα Tβ} {x y z : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}

/-- The limits at an end of the frame and of a gauge along it. -/
theorem exists_gaugeEnd (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (he : r.HasEnd z σ)
    (hz : z ∈ Tβ) {θ : Fin d → ℝ}
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => ((F.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ s)) σ) :
    ∃ l m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) ∧
      IsUnit (m s) ∧ l s * m s = (F.frameβ z).restrictScalars ℝ * TR.endRotation θ s) ∧
      EndLimit (r.frameInChart z) l σ ∧ EndLimit G m σ ∧
      EndLimit (gaugedPotential G r.potential) (fun _ => diagI θ) σ := by
  have hB : IsUnit ((F.frameβ z).restrictScalars ℝ) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β z hz)
  have hH : ContDiffOn ℝ ∞ (fun s => (F.frameβ z).restrictScalars ℝ * TR.endRotation θ s)
      (Icc 0 1) := contDiffOn_const.mul (contDiffOn_rotation θ)
  obtain ⟨-, l, -, hlu, -, hl, -⟩ := exists_rep_end hr he
  obtain ⟨l₀, hl₀, -, -, hm, -⟩ := hG.exists_endLimit hr he hH hlim
  refine ⟨l, _, fun s hs => ⟨hlu s hs, (hl₀ s hs).ringInverse.mul (hB.mul (isUnit_endRotation θ s)),
    eqOn_of_endLimit (hl.mul hm) (hG.endLimit_frameInChart_mul hr he hH hlim) hs⟩, hl, hm,
    (hG.endLimit_gaugePotential hr he hB hlim).congr (T₀ := 0) fun p hp _ =>
      hG.gaugedPotential_eq hr hp⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A gauge for the complex structure. -/
theorem isStructureGauge_complexPath (hr : r.IsOver φ) (hG : IsGauge F r x y k G) :
    IsStructureGauge F r (complexPath d X) x y k G where
  contDiffOn := hG.contDiffOn
  bijective := hG.bijective
  intertwines := fun _ hp => hG.frameStructure_mul hr hp
  exists_time := ⟨0, fun _ _ _ => rfl⟩
  edge_zero := hG.edge_zero
  edge_one := hG.edge_one
  left := hG.left
  right := hG.right

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A field with the edges of a gauge that carries `i` to the complex structure in the frame and has
the limits of a gauge is a gauge. -/
theorem isGauge_of_edges (hr : r.IsOver φ) (hG : IsGauge F r x y k G) {k' : ℤ}
    {Γ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hΓ : ContDiffOn ℝ ∞ Γ strip)
    (hu : ∀ p ∈ strip, IsUnit (Γ p))
    (hj : ∀ p ∈ strip, frameStructure r p * Γ p = Γ p * Gauge.mulI d)
    (hedge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → Γ p = G p)
    {l γ l' γ' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hl : EndLimit (r.frameInChart x) l (-1))
    (hγ : EndLimit Γ γ (-1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, l s * γ s =
      (F.frameβ x).restrictScalars ℝ * TR.endRotation (F.angle x) s)
    (hl' : EndLimit (r.frameInChart y) l' 1) (hγ' : EndLimit Γ γ' 1)
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, l' s * γ' s =
      (F.frameβ y).restrictScalars ℝ * TR.endRotation (shiftEnd k' (F.angle y)) s) :
    IsGauge F r x y k' Γ where
  contDiffOn := hΓ
  bijective := fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1 (hu p hp)
  map_smul_I := fun p hp v => by
    rw [show Γ p (Complex.I • v) = frameStructure r p (Γ p v) from
      (DFunLike.congr_fun (hj p hp) v).symm, frame_frameStructure hr hp]
  edge_zero := fun t v => by
    rw [hedge (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inl rfl)]
    exact hG.edge_zero t v
  edge_one := fun t v => by
    rw [hedge (1, t) ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inr rfl)]
    exact hG.edge_one t v
  left := ((hl.mul hγ).congr_limit fun s hs => (h s hs).symm).convergesAtEnd
  right := ((hl'.mul hγ').congr_limit fun s hs => (h' s hs).symm).convergesAtEnd

end Gauge

/-- At an end a gauge of an image is on the first summand the gauge of the first representative. -/
theorem end_inl {d m : ℕ} {f e : FibreSplitting d 1 m} {l L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l' L' : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} (hl' : IsUnit l') {δ : (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)}
    (hδ : ∀ v, l' (f.inl v) = δ (l v)) {B R : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B' R' : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} (hB : ∀ v, B' (e.inl v) = δ (B v))
    (hR : ∀ v, R' (e.inl v) = e.inl (R v)) (h : l * L = B * R) (h' : l' * L' = B' * R')
    (v : Fin d → ℂ) : L' (e.inl v) = f.inl (L v) := by
  refine (ContinuousLinearMap.isUnit_iff_bijective.1 hl').1 ?_
  calc l' (L' (e.inl v)) = B' (R' (e.inl v)) := DFunLike.congr_fun h' _
    _ = δ (l (L v)) := by
        rw [hR, hB]
        exact congrArg δ (DFunLike.congr_fun h v).symm
    _ = l' (f.inl (L v)) := (hδ _).symm

variable {d : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y]
  {Tα Tβ : Set X} {Tα' Tβ' : Set Y} {F : FramedTori (d := d) Tα Tβ}
  {F' : FramedTori (d := d + 1) Tα' Tβ'} {Φ : X → Y} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {φ' : WhitneyClass Tα' Tβ' (Φ x) (Φ y)} {r : StripRep d X} {r' : StripRep (d + 1) Y}
  {κ : Fin d ↪ Fin (d + 1)} {ϑ : ℝ}
  {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
    (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y] in
/-- On the edges a gauge of an image is on the first summand the gauge of the first
representative. -/
theorem edge_inl (hr : r.IsOver φ) (hr' : r'.IsOver φ') {k k' : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {G' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} (hG : IsGauge F r x y k G)
    (hG' : IsGauge F' r' (Φ x) (Φ y) k' G') (himg : IsBorderImage Φ κ r r')
    {f e : FibreSplitting d 1 (d + 1)} (hf : ∀ v, f.inl v = extendCoord κ v)
    (hα : ∀ z ∈ Tα, ∀ v, F'.frameα (Φ z) (e.inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameα z v)))
    (hβ : ∀ z ∈ Tβ, ∀ v, F'.frameβ (Φ z) (e.inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameβ z v)))
    {p : ℝ × ℝ} (hp : p ∈ strip) (he : p.1 = 0 ∨ p.1 = 1) (v : Fin d → ℂ) :
    G' p (e.inl v) = f.inl (G p v) := by
  have hinj : Function.Injective (r'.frame p) := fun a b hab => by
    have := congrArg (r'.coframe p) hab
    rwa [← ContinuousLinearMap.comp_apply, (hr'.2.1 p hp).2, ← ContinuousLinearMap.comp_apply,
      (hr'.2.1 p hp).2] at this
  refine hinj ?_
  obtain ⟨s, t⟩ := p
  rcases he with rfl | rfl
  · rw [hf, (himg.1 t).1.2, hG'.edge_zero, (himg.1 t).1.1, hβ _ (map_edge_mem hr t).2, hG.edge_zero]
  · rw [hf, (himg.1 t).2.2, hG'.edge_one, (himg.1 t).2.1, hα _ (map_edge_mem hr t).1, hG.edge_one]

/-- The two gauges at one end: the first and the corners of the second form a triangular map with
the limit that a gauge has, and the lower corner solves the equation of the lower blocks. -/
theorem exists_cornerEnd (hr : r.IsOver φ) (hr' : r'.IsOver φ') {k k' : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {G' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} (hG : IsGauge F r x y k G)
    (hG' : IsGauge F' r' (Φ x) (Φ y) k' G') (himg : IsBorderImage Φ κ r r')
    {f : FibreSplitting d 1 (d + 1)} (hf : ∀ v, f.inl v = extendCoord κ v) {z : X} {σ : ℤˣ}
    (he : r.HasEnd z σ) (he' : r'.HasEnd (Φ z) σ) (hz : z ∈ Tβ) (hz' : Φ z ∈ Tβ')
    (hΦ : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Φ z)
    (hβ : ∀ v, F'.frameβ (Φ z) ((lastSplitting d).inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameβ z v)))
    {θ θ' : Fin d → ℝ} (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => ((F.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ s)) σ)
    (hlim' : ConvergesAtEnd (fun p => (r'.frameInChart (Φ z) p).comp (G' p))
      (fun s => ((F'.frameβ (Φ z)).restrictScalars ℝ).comp
        (TR.endRotation (withAngle ϑ θ') s)) σ)
    {c β : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hc : ∀ p ∈ strip, ∀ z, f.snd (frameStructure r' p z) = c p.1 (f.snd z))
    (hb : ∀ p ∈ strip, ∀ z, f.snd (r'.potential p z) = β p.1 (f.snd z)) :
    ∃ (m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (m' l' : ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)),
      EndLimit G m σ ∧ EndLimit G' m' σ ∧ EndLimit (r'.frameInChart (Φ z)) l' σ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s) ∧ IsUnit (lowerCorner f (lastSplitting d) (m' s)) ∧
        c s * lowerCorner f (lastSplitting d) (m' s) =
          lowerCorner f (lastSplitting d) (m' s) * Gauge.mulI 1 ∧
        derivWithin (fun s => lowerCorner f (lastSplitting d) (m' s)) (Icc 0 1) s +
            β s * lowerCorner f (lastSplitting d) (m' s) =
          lowerCorner f (lastSplitting d) (m' s) * diagI (fun _ => ϑ) ∧
        l' s * triMap f (lastSplitting d) (m s) (upperCorner f (lastSplitting d) (m' s))
            (lowerCorner f (lastSplitting d) (m' s)) =
          (F'.frameβ (Φ z)).restrictScalars ℝ * TR.endRotation (withAngle ϑ θ) s := by
  set e := lastSplitting d
  obtain ⟨l, m, hlm, hl, hm, -⟩ := exists_gaugeEnd hr hG he hz hlim
  obtain ⟨l', m', hlm', hl', hm', hS'⟩ := exists_gaugeEnd hr' hG' he' hz' hlim'
  have hrot : ∀ (θ : Fin d → ℝ) (s : ℝ) v, TR.endRotation (withAngle ϑ θ) s (e.inl v) =
      e.inl (TR.endRotation θ s v) := fun θ s v => by
    rw [endRotation_withAngle, blockMap_inl]
  have hrot' : ∀ (θ : Fin d → ℝ) (s : ℝ) w, TR.endRotation (withAngle ϑ θ) s (e.inr w) =
      e.inr (TR.endRotation (fun _ => ϑ) s w) := fun θ s w => by
    rw [endRotation_withAngle, blockMap_inr]
  set δ : (Fin d → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z
  have hδ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, l' s (f.inl v) = δ (l s v) := fun s hs v => by
    rw [hf]
    exact endLimit_frame_image hr he hΦ himg hl hl' hs v
  set B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (F.frameβ z).restrictScalars ℝ
  set B' : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) := (F'.frameβ (Φ z)).restrictScalars ℝ
  have hBB : ∀ v, B' (e.inl v) = δ (B v) := hβ
  have hBu : IsUnit B := ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β z hz)
  set N : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s =>
    Ring.inverse (l s) * (B * TR.endRotation θ' s)
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (N s) ∧ ∀ v, m' s (e.inl v) = f.inl (N s v) := fun s hs =>
    ⟨(hlm s hs).1.ringInverse.mul (hBu.mul (isUnit_endRotation _ s)),
      end_inl (hlm' s hs).1 (hδ s hs) hBB (hrot θ' s)
        (Ring.mul_inverse_cancel_left _ _ (hlm s hs).1) (hlm' s hs).2.2⟩
  refine ⟨m, m', l', hm, hm', hl', fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := lowerCorner_equation (f := f) (e := e) (c := c) (β := β)
    (fun p hp => hG'.isUnit hp) (fun p hp => hG'.frameStructure_mul hr' hp) hm' hS'
    (δ := diagI (fun _ => ϑ)) (fun w => by rw [diagI_withAngle, blockMap_inr]) hc hb hs
  refine ⟨(hlm s hs).2.1, isUnit_lowerCorner (hlm' s hs).2.1 (hN s hs).1 (hN s hs).2, h1, h2,
    ContinuousLinearMap.ext fun w => ?_⟩
  have e1 : l' s (f.inl (m s (e.fst w))) =
      B' (TR.endRotation (withAngle ϑ θ) s (e.inl (e.fst w))) := by
    rw [hδ s hs, hrot, hBB]
    exact congrArg δ (DFunLike.congr_fun (hlm s hs).2.2 (e.fst w))
  have e2 : l' s (f.inl (upperCorner f e (m' s) (e.snd w)) +
      f.inr (lowerCorner f e (m' s) (e.snd w))) =
        B' (TR.endRotation (withAngle ϑ θ) s (e.inr (e.snd w))) := by
    rw [hrot', ← hrot' θ']
    refine Eq.trans (congrArg (l' s) (f.inl_add_inr (m' s (e.inr (e.snd w))))) ?_
    exact DFunLike.congr_fun (hlm' s hs).2.2 _
  show l' s (triMap f e (m s) (upperCorner f e (m' s)) (lowerCorner f e (m' s)) w) =
    B' (TR.endRotation (withAngle ϑ θ) s w)
  conv_lhs => rw [← e.inl_add_inr w, map_add, triMap_inl, triMap_inr, map_add, e1, e2]
  conv_rhs => rw [← e.inl_add_inr w, map_add, map_add]

/-- A nonzero real multiple of an invertible map is invertible. -/
theorem isUnit_real_smul {n : ℕ} {A : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (hA : IsUnit A) {t : ℝ}
    (ht : t ≠ 0) : IsUnit (t • A) := by
  have h : t • A = (t : ℂ) • A := ContinuousLinearMap.ext fun v => (Complex.coe_smul t (A v)).symm
  rw [h]
  exact FarFloer.ContactIndependence.isUnit_smul_clm hA (Complex.ofReal_ne_zero.2 ht)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y] in
/-- A triangular field made of a gauge of one representative and the corners of a gauge of another
is a gauge of the latter, if the complex structure there is block diagonal and the edges and limits
are right. -/
theorem isGauge_triMap {x' y' : Y} {ψ : WhitneyClass Tα' Tβ' x' y'} (hr : r.IsOver φ)
    (hr' : r'.IsOver ψ) {k k' k'' : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {G' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} (hG : IsGauge F r x y k G)
    (hG' : IsGauge F' r' x' y' k' G') {f e : FibreSplitting d 1 (d + 1)}
    {c Z : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {ρ : ℝ × ℝ → ℝ} {μ : ℝ}
    (hc : ∀ p ∈ strip, frameStructure r' p = blockMap f (frameStructure r p) (c p.1))
    (hZ : ContDiffOn ℝ ∞ Z (Icc 0 1)) (hZu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Z s))
    (hcZ : ∀ s ∈ Icc (0 : ℝ) 1, c s * Z s = Z s * Gauge.mulI 1) (hρ : ContDiffOn ℝ ∞ ρ strip)
    (hρ0 : ∀ p ∈ strip, 0 < ρ p) (hρl : EndLimit ρ (fun _ => 1) (-1))
    (hρr : EndLimit ρ (fun _ => μ) 1)
    (hedge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
      triMap f e (G p) (upperCorner f e (G' p)) (ρ p • Z p.1) = G' p)
    {m n : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {m' n' l j : ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} (hm : EndLimit G m (-1))
    (hm' : EndLimit G' m' (-1)) (hl : EndLimit (r'.frameInChart x') l (-1))
    (hleft : ∀ s ∈ Icc (0 : ℝ) 1, l s * triMap f e (m s) (upperCorner f e (m' s)) (Z s) =
      (F'.frameβ x').restrictScalars ℝ * TR.endRotation (F'.angle x') s)
    (hn : EndLimit G n 1) (hn' : EndLimit G' n' 1) (hj : EndLimit (r'.frameInChart y') j 1)
    (hright : ∀ s ∈ Icc (0 : ℝ) 1, j s * triMap f e (n s) (upperCorner f e (n' s)) (μ • Z s) =
      (F'.frameβ y').restrictScalars ℝ * TR.endRotation (shiftEnd k'' (F'.angle y')) s) :
    IsGauge F' r' x' y' k''
      fun p => triMap f e (G p) (upperCorner f e (G' p)) (ρ p • Z p.1) := by
  have hmI : ∀ w, Gauge.mulI (d + 1) (e.inr w) = e.inr (Gauge.mulI 1 w) := fun w =>
    (e.inr_smul_I w).symm
  have hZc : ∀ σ : ℤˣ, EndLimit (fun p : ℝ × ℝ => Z p.1) Z σ := fun σ => EndLimit.of_fst hZ σ
  have hsm : ContDiff ℝ ∞ fun a : ℝ × ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) => a.1 • a.2 :=
    contDiff_fst.smul contDiff_snd
  have hΓl : EndLimit (fun p => triMap f e (G p) (upperCorner f e (G' p)) (ρ p • Z p.1))
      (fun s => triMap f e (m s) (upperCorner f e (m' s)) ((1 : ℝ) • Z s)) (-1) :=
    (hm.prodMk ((hm'.comp_contDiff (upperCorner f e).contDiff).prodMk
      ((hρl.prodMk (hZc (-1))).comp_contDiff hsm))).comp_contDiff (contDiff_triMap f e)
  have hΓr : EndLimit (fun p => triMap f e (G p) (upperCorner f e (G' p)) (ρ p • Z p.1))
      (fun s => triMap f e (n s) (upperCorner f e (n' s)) (μ • Z s)) 1 :=
    (hn.prodMk ((hn'.comp_contDiff (upperCorner f e).contDiff).prodMk
      ((hρr.prodMk (hZc 1)).comp_contDiff hsm))).comp_contDiff (contDiff_triMap f e)
  have hus : ContDiffOn ℝ ∞ (fun p => upperCorner f e (G' p)) strip :=
    (upperCorner f e).contDiff.comp_contDiffOn hG'.contDiffOn
  have hZs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Z p.1) strip :=
    hZ.comp contDiff_fst.contDiffOn fun p hp => hp.1
  have hρZ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ρ p • Z p.1) strip :=
    hsm.comp_contDiffOn (hρ.prodMk hZs)
  have hΓs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      triMap f e (G p) (upperCorner f e (G' p)) (ρ p • Z p.1)) strip :=
    contDiffOn_triMap f e hG.contDiffOn hus hρZ
  have hu : ∀ p ∈ strip, IsUnit (triMap f e (G p) (upperCorner f e (G' p)) (ρ p • Z p.1)) :=
    fun p hp => isUnit_triMap f e _ _ _ (hG.isUnit hp)
      (isUnit_real_smul (hZu p.1 hp.1) (hρ0 p hp).ne')
  have hj' : ∀ p ∈ strip, frameStructure r' p *
      triMap f e (G p) (upperCorner f e (G' p)) (ρ p • Z p.1) =
      triMap f e (G p) (upperCorner f e (G' p)) (ρ p • Z p.1) * Gauge.mulI (d + 1) :=
    fun p hp => by
    have h1 : (frameStructure r p).comp (upperCorner f e (G' p)) =
        (upperCorner f e (G' p)).comp (Gauge.mulI 1) := ContinuousLinearMap.ext fun w => by
      have h2 : blockMap f (frameStructure r p) (c p.1) (G' p (e.inr w)) =
          G' p (Gauge.mulI (d + 1) (e.inr w)) := by
        rw [← hc p hp]
        exact DFunLike.congr_fun (hG'.frameStructure_mul hr' hp) (e.inr w)
      show frameStructure r p (f.fst (G' p (e.inr w))) = f.fst (G' p (e.inr (Gauge.mulI 1 w)))
      rw [← fst_blockMap f _ (c p.1), h2, hmI]
    have h3 : c p.1 * (ρ p • Z p.1) = (ρ p • Z p.1) * Gauge.mulI 1 :=
      ContinuousLinearMap.ext fun w => (map_smul (c p.1) (ρ p) (Z p.1 w)).trans
        (congrArg (ρ p • ·) (DFunLike.congr_fun (hcZ p.1 hp.1) w))
    rw [hc p hp, blockMap_eq_triMap, triMap_mul, ← blockMap_mulI e, blockMap_eq_triMap, triMap_mul,
      hG.frameStructure_mul hr hp, h1, h3, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, add_zero, zero_add]
  have hleft' : ∀ s ∈ Icc (0 : ℝ) 1, l s * triMap f e (m s) (upperCorner f e (m' s))
      ((1 : ℝ) • Z s) = (F'.frameβ x').restrictScalars ℝ * TR.endRotation (F'.angle x') s :=
    fun s hs => by
    rw [show (1 : ℝ) • Z s = Z s from ContinuousLinearMap.ext fun w => one_smul ℝ (Z s w)]
    exact hleft s hs
  exact isGauge_of_edges hr' hG' hΓs hu hj' hedge hl hΓl hleft' hj hΓr hright

/-- **A triangular gauge.** Along an image whose operator splits off that of the first
representative, a gauge of the latter extends to a triangular one whose lower corner is a positive
multiple of a solution that does not depend on the time. -/
theorem exists_triangularGauge (hd : 0 < d) (hF' : F'.ExtendsLocally) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : IsGauge F r x y k G) (himg : IsBorderImage Φ κ r r')
    {f : FibreSplitting d 1 (d + 1)} (hf : ∀ v, f.inl v = extendCoord κ v)
    (hΦ : ∀ z ∈ Tα ∩ Tβ, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Φ z)
    (hangle : ∀ z ∈ Tα ∩ Tβ, F'.angle (Φ z) = withAngle ϑ (F.angle z))
    (hα : ∀ z ∈ Tα, ∀ v, F'.frameα (Φ z) ((lastSplitting d).inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameα z v)))
    (hβ : ∀ z ∈ Tβ, ∀ v, F'.frameβ (Φ z) ((lastSplitting d).inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameβ z v)))
    {c β : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hc : ∀ p ∈ strip, frameStructure r' p = blockMap f (frameStructure r p) (c p.1))
    (hb : ∀ p ∈ strip, r'.potential p = blockMap f (r.potential p) (β p.1)) :
    ∃ (Z : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (u : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin d → ℂ))
      (a b : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin d → ℂ)) (ρ : ℝ × ℝ → ℝ) (μ : ℝ),
      ContDiffOn ℝ ∞ Z (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Z s) ∧
        c s * Z s = Z s * Gauge.mulI 1 ∧
        derivWithin Z (Icc 0 1) s + β s * Z s = Z s * diagI (fun _ => ϑ)) ∧
      (∀ s : ℝ, s = 0 ∨ s = 1 → ∀ v ∈ realVectors 1, Z s v ∈ realVectors 1) ∧
      (∀ p ∈ strip, 0 < ρ p) ∧ 0 < μ ∧ EndLimit ρ (fun _ => 1) (-1) ∧ EndLimit ρ (fun _ => μ) 1 ∧
      EndLimit u a (-1) ∧ EndLimit u b 1 ∧
      IsGauge F' r' (Φ x) (Φ y) k
        fun p => triMap f (lastSplitting d) (G p) (u p) (ρ p • Z p.1) := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  obtain ⟨hxI', hyI'⟩ := mem_inter_of_isOver hr'
  obtain ⟨k', G', hG', -⟩ := exists_gauge hF' hr'
  have hcs : ∀ p ∈ strip, ∀ z, f.snd (frameStructure r' p z) = c p.1 (f.snd z) := fun p hp z => by
    rw [hc p hp, snd_blockMap]
  have hbs : ∀ p ∈ strip, ∀ z, f.snd (r'.potential p z) = β p.1 (f.snd z) := fun p hp z => by
    rw [hb p hp, snd_blockMap]
  have hlx := hG'.left
  have hly := hG'.right
  rw [hangle x hxI] at hlx
  rw [hangle y hyI, shiftEnd_withAngle hd] at hly
  obtain ⟨m, m', l', hm, hm', hl', hends⟩ := exists_cornerEnd hr hr' hG hG' himg hf hr.2.2.2.2.2.1
    hr'.2.2.2.2.2.1 hxI.2 hxI'.2 (hΦ x hxI) (hβ x hxI.2) hG.left hlx hcs hbs
  obtain ⟨n, n', j', hn, hn', hj', hends'⟩ := exists_cornerEnd hr hr' hG hG' himg hf hr.2.2.2.2.2.2
    hr'.2.2.2.2.2.2 hyI.2 hyI'.2 (hΦ y hyI) (hβ y hyI.2) hG.right hly hcs hbs
  set e := lastSplitting d
  have hedge := fun p (hp : p ∈ strip) hpe => edge_inl hr hr' hG hG' himg hf hα hβ hp hpe
  have hmI : ∀ w, Gauge.mulI (d + 1) (e.inr w) = e.inr (Gauge.mulI 1 w) := fun w =>
    (e.inr_smul_I w).symm
  have hreal : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors 1,
      lowerCorner f e (G' p) v ∈ realVectors 1 := fun p hp hpe v hv =>
    (f.fst_snd_mem_realVectors (hG'.mem_realVectors hr' hp hpe (e.inr_mem_realVectors hv)).1).2
  have hZl := hm'.comp_contDiff (lowerCorner f e).contDiff
  obtain ⟨ρ, μ, hρ, hρ0, hμ0, hρl, hρr, hρe, hρW⟩ := exists_edgeRatio
    ((lowerCorner f e).contDiff.comp_contDiffOn hG'.contDiffOn) hZl
    (hn'.comp_contDiff (lowerCorner f e).contDiff) (fun s hs => (hends s hs).2.1)
    (fun s hs => (hends' s hs).2.1) (fun s hs => (hends s hs).2.2.1)
    (fun s hs => (hends' s hs).2.2.1) (fun s hs => (hends s hs).2.2.2.1)
    (fun s hs => (hends' s hs).2.2.2.1) (fun p hp _ => by
      show c p.1 * lowerCorner f e (G' p) = lowerCorner f e (G' p) * Gauge.mulI 1
      rw [← lowerCorner_mul_left (hcs p hp), hG'.frameStructure_mul hr' hp,
        lowerCorner_mul_right hmI])
    fun p hp hpe => ⟨isUnit_lowerCorner (hG'.isUnit hp) (hG.isUnit hp) (hedge p hp hpe),
      hreal p hp hpe⟩
  have hedge' : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
      triMap f e (G p) (upperCorner f e (G' p)) (ρ p • lowerCorner f e (m' p.1)) = G' p :=
    fun p hp hpe => by
    rw [← hρe p hp hpe]
    exact eq_triMap (hedge p hp hpe)
  have hleft : ∀ s ∈ Icc (0 : ℝ) 1, l' s * triMap f e (m s) (upperCorner f e (m' s))
      (lowerCorner f e (m' s)) =
      (F'.frameβ (Φ x)).restrictScalars ℝ * TR.endRotation (F'.angle (Φ x)) s := fun s hs => by
    rw [hangle x hxI]
    exact (hends s hs).2.2.2.2
  have hright : ∀ s ∈ Icc (0 : ℝ) 1, j' s * triMap f e (n s) (upperCorner f e (n' s))
      (μ • lowerCorner f e (m' s)) =
      (F'.frameβ (Φ y)).restrictScalars ℝ * TR.endRotation (shiftEnd k (F'.angle (Φ y))) s :=
    fun s hs => by
    rw [hangle y hyI, shiftEnd_withAngle hd, ← hρW s hs]
    exact (hends' s hs).2.2.2.2
  refine ⟨fun s => lowerCorner f e (m' s), fun p => upperCorner f e (G' p),
    fun s => upperCorner f e (m' s), fun s => upperCorner f e (n' s), ρ, μ, hZl.contDiffOn_limit,
    fun s hs => ⟨(hends s hs).2.1, (hends s hs).2.2.1, (hends s hs).2.2.2.1⟩, fun s hs v hv => ?_,
    hρ0, hμ0, hρl, hρr, hm'.comp_contDiff (upperCorner f e).contDiff,
    hn'.comp_contDiff (upperCorner f e).contDiff, ?_⟩
  · have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rcases hs with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    exact endLimit_mem_realVectors hZl hs' fun t => hreal (s, t) ⟨hs', mem_univ _⟩ hs v hv
  exact isGauge_triMap (Z := fun s => lowerCorner f e (m' s)) (μ := μ) hr hr' hG hG' hc
    hZl.contDiffOn_limit (fun s hs => (hends s hs).2.1) (fun s hs => (hends s hs).2.2.1)
    hρ hρ0 hρl hρr hedge' hm hm' hl' hleft hn hn' hj' hright

end FurtherProofs.ContactClass
end
