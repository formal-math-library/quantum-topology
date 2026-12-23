/-
Spin frames exist along every strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeEdges
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.EdgeExists
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.StillStrip
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.StaticFrames

/-!
# Spin frames exist

Along every strip between two Lagrangian submanifolds with spin structures there is a spin frame,
and over every class there is a strip that stands still at both ends together with its spin frame.

## Main results

* `SpinFloer.exists_isSpinFrame`
* `SpinFloer.exists_isStillStrip_of_isTamedPath`
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open SeidelSmith.StripIndex (IsEndBasis)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T T₀ T₁ : Set M}

/-- **A frame is invertible** where a form that tames `i` vanishes on the tangent space. -/
theorem SpinSubmanifold.bijective_complexFrame (A : SpinSubmanifold d T) (f : A.Frame)
    {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (hβ : IsTamingForm β)
    (h : ∀ v ∈ tangentVectors T (A.incl f.1.1), ∀ w ∈ tangentVectors T (A.incl f.1.1), β v w = 0) :
    Bijective (A.complexFrame f) := by
  have hm (r : Fin d → ℝ) :
      A.complexFrame f (fun k => (r k : ℂ)) ∈ tangentVectors T (A.incl f.1.1) :=
    A.image_complexFrame f ▸ mem_image_of_mem _ fun k => Complex.ofReal_im _
  have h0 (r : Fin d → ℝ) (hr : A.complexFrame f (fun k => (r k : ℂ)) = 0) : r = 0 := by
    rw [A.complexFrame_ofReal, map_eq_zero_iff _ (A.injective_deriv _)] at hr
    exact funext fun k => Fintype.linearIndependent_iff.1 (A.basis f).linearIndependent r hr k
  have hi : Injective (A.complexFrame f) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : Complex.I • A.complexFrame f (fun k => ((v k).im : ℂ)) =
        A.complexFrame f (fun k => ((-(v k).re : ℝ) : ℂ)) := by
      rw [← map_smul, ← sub_eq_zero, ← map_sub, ← hv]
      congr 1
      funext k
      simp [mul_comm Complex.I, add_comm]
    have h2 := h0 (fun k => (v k).im) (by_contra fun h' => (hβ.pos _ h').ne' (by
      rw [h1]
      exact h _ (hm _) _ (hm _)))
    have h3 := h0 _ (h1.symm.trans (by
      rw [show (fun k => ((v k).im : ℂ)) = 0 from
        funext fun k => congrArg Complex.ofReal (congrFun h2 k), map_zero, smul_zero]))
    exact funext fun k => Complex.ext (neg_eq_zero.1 (congrFun h3 k)) (congrFun h2 k)
  exact ⟨hi, (A.complexFrame f : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).surjective_of_injective hi⟩

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsTamedPath T₀ T₁ J)
include hJ

/-- The frames of the two submanifolds are invertible. -/
theorem bijective_complexFrame (hT : T = T₀ ∨ T = T₁) {A : SpinSubmanifold d T}
    (f : A.Frame) : Bijective (A.complexFrame f) := by
  obtain ⟨β, hβ, -, h0, h1⟩ := hJ.2 (A.incl f.1.1)
  have hm : A.incl f.1.1 ∈ T := A.range_eq.subset (mem_range_self _)
  obtain rfl | rfl := hT
  · exact A.bijective_complexFrame f hβ (h0 hm)
  · exact A.bijective_complexFrame f hβ (h1 hm)

variable {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁)

/-- The frames at the common points are complex bases. -/
theorem isEndBasis_base (z : ↥(T₀ ∩ T₁)) :
    IsEndBasis (d := d) T₀ T₁ z (c.base z) (c.angle z) where
  isUnit := ContinuousLinearMap.isUnit_iff_bijective.2 (bijective_complexFrame hJ (.inr rfl) _)
  commute := ContinuousLinearMap.ext fun v => map_smul (A₁.complexFrame (c.snd z)) Complex.I v
  isGeneric := c.isGeneric z
  snd _ hv := c.incl_snd z ▸ A₁.image_complexFrame (c.snd z) ▸ mem_image_of_mem _ hv
  fst v hv := c.rotation z v ▸ c.incl_fst z ▸ A₀.image_complexFrame (c.fst z) ▸
    mem_image_of_mem _ hv

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {x y : ↥(T₀ ∩ T₁)} {φ : WhitneyClass T₀ T₁ (x : M) y}
  {r : StripRep d M}

/-- **Spin frames exist** along every strip.  If the strip stands still at the ends, so do they in
the charts at the common points. -/
theorem exists_isSpinFrame (hd : 2 ≤ d) (hr : r.IsOver φ) :
    ∃ k G, IsSpinFrame c r x y k G ∧ ∀ R, r.IsStaticBeyond R → ∃ R', ∀ p ∈ strip,
      (p.2 ≤ -R' → r.frameInChart x p * G p = c.base x * TR.endRotation (c.angle x) p.1) ∧
      (R' ≤ p.2 → r.frameInChart y p * G p =
        c.base y * TR.endRotation (shiftEnd k (c.angle y)) p.1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨a, ha, hau, hae, hax, hay, hast⟩ := exists_isSpinEdge hd hr h0
    (fun t => ⟨(map_edge_mem hr t).2, (hr.2.2.2.2.1 t).2⟩) (bijective_complexFrame hJ (.inr rfl))
    (c.incl_snd x) (c.incl_snd y)
  obtain ⟨b, hbs, hbu, hbe, hbx, hby, hbst⟩ := exists_isSpinEdge hd hr h1
    (fun t => ⟨(map_edge_mem hr t).1, (hr.2.2.2.2.1 t).1⟩) (bijective_complexFrame hJ (.inl rfl))
    (c.incl_fst x) (c.incl_fst y)
  -- the limits of the frames of the edges
  have hz (z : ↥(T₀ ∩ T₁)) : (A₁.complexFrame (c.snd z)).restrictScalars ℝ =
      c.base z * TR.endRotation (c.angle z) 0 := by rw [TR.endRotation_zero, mul_one]
  have ho (z : ↥(T₀ ∩ T₁)) : (A₀.complexFrame (c.fst z)).restrictScalars ℝ =
      c.base z * TR.endRotation (c.angle z) 1 := ContinuousLinearMap.ext fun v => c.rotation z v
  rw [hz] at hax hay
  simp only [ho] at hbx hby hbst
  have hB (z : ↥(T₀ ∩ T₁)) : IsUnit (c.base z) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (bijective_complexFrame hJ (.inr rfl) _)
  let e (s : ℝ) : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := if s = 0 then a else b
  have he0 : e 0 = a := if_pos rfl
  have he1 : e 1 = b := if_neg one_ne_zero
  obtain ⟨k, G, hGs, hGu, hGe, hGx, hGy, hGst⟩ := exists_frame_of_edges hr (e := e)
    (hB x) (hB y) (θ := c.angle x) (η := c.angle y) (by
      rintro s (rfl | rfl)
      · rw [he0]
        exact ⟨ha, hau, hax, hay⟩
      · rw [he1]
        exact ⟨hbs, hbu, hbx, hby⟩)
  have hGa (t : ℝ) : G (0, t) = a t := (hGe 0 (by simp) t).trans (congrFun he0 t)
  have hGb (t : ℝ) : G (1, t) = b t := (hGe 1 (by simp) t).trans (congrFun he1 t)
  refine ⟨k, G, ⟨hGs, fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1 (hGu p hp).1,
    fun p hp v => ?_, ?_, ?_, hGx.convergesAtEnd, hGy.convergesAtEnd⟩, fun R hR => ?_⟩
  · rw [← frame_frameStructure hr hp]
    exact congrArg (r.frame p) (DFunLike.congr_fun (hGu p hp).2 v).symm
  · simpa only [hGb] using hbe
  · simpa only [hGa] using hae
  · refine hGst (max R 1) ?_
    rintro s (rfl | rfl) t
    · rw [he0]
      exact ⟨fun ht => ((hast R hR t).1 (by linarith)).trans (hz x),
        fun ht => ((hast R hR t).2 ht).trans (hz y)⟩
    · rw [he1]
      exact ⟨fun ht => (hbst R hR t).1 (by linarith), fun ht => (hbst R hR t).2 ht⟩

/-- **Over every class there is a strip that stands still** at both ends with its spin frame. -/
theorem exists_isStillStrip_of_isTamedPath [T2Space M] (hd : 2 ≤ d)
    (hT : SeidelSmith.IsStraightPair (d := d) T₀ T₁) (h₀ : IsClosed T₀) (h₁ : IsClosed T₁)
    (φ : WhitneyClass T₀ T₁ (x : M) y) :
    ∃ k R r, IsStillStrip c φ k R r := by
  obtain ⟨r₀, R, hR, hr₀, he⟩ := hT.exists_isOver_still h₀ h₁ hJ x.2 y.2 φ
  have hB (z : ↥(T₀ ∩ T₁)) := isEndBasis_base hJ c z
  obtain ⟨r, hr, hst, -⟩ := SeidelSmith.exists_isStaticBeyond hr₀ hR he
    (l := fun s => c.base x * TR.endRotation (c.angle x) s)
    (contDiffOn_const.clm_comp (contDiffOn_rotation _))
    (fun s _ => (hB x).isUnit.mul (isUnit_endRotation _ s))
    (by rw [TR.endRotation_zero, mul_one, ← c.incl_snd x]; exact A₁.image_complexFrame _)
    (by
      rw [← c.incl_fst x, ← A₀.image_complexFrame]
      exact image_congr fun v _ => (c.rotation x v).symm)
  obtain ⟨k, G, hG, hGst⟩ := exists_isSpinFrame hJ c hd hr
  obtain ⟨R', hR'⟩ := hGst _ hst
  obtain ⟨u, hu, -, hmap⟩ := hr.1
  have hm (p) (hp : p ∈ strip) : r.map p = stripForm u p :=
    (hmap p hp).trans (diskExtension_stripPoint_eq u p)
  refine ⟨k, exists_isStillStrip (R := max R' |R + 1|) (fun z hz => ⟨_, _, hB ⟨z, hz⟩⟩) hr hG
    (fun p hp ht => ?_) fun p hp ht => ?_⟩
  · have h1 : r.map p = x := (hm p hp).trans (stripForm_eq_of_le_neg hu hm hst hp.1
      (by linarith [le_max_right R' |R + 1|]))
    have h2 := (hR' p hp).1 (by linarith [le_max_left R' |R + 1|])
    rw [frameInChart_eq, h1, chartDeriv_self] at h2
    exact ⟨h1, h2⟩
  · have h1 : r.map p = y := (hm p hp).trans (stripForm_eq_of_le hu hm hst hp.1
      ((le_max_right R' |R + 1|).trans ht))
    have h2 := (hR' p hp).2 ((le_max_left R' |R + 1|).trans ht)
    rw [frameInChart_eq, h1, chartDeriv_self] at h2
    exact ⟨h1, h2⟩

end SpinFloer
