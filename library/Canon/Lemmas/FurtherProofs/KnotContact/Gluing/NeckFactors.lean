/-
The factors of the covectors of discs that hang at punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AllPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GrowingCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckLimits

/-!
# Factors at necks

Let maps converge, each time after symmetries, to a disc and to another one that hangs at a puncture
of it.  The covectors are multiplied by factors, and their quotient tends to infinity or to zero, as
the action at the puncture is positive or negative.

## Main results

* `KnotContact.Gluing.tendsto_factor_of_moved`
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Gluing

open Compactness

/-- **The factors of the covectors of a disc that hangs at a puncture** tend to infinity if the
action there is positive, and to zero if it is negative. -/
theorem tendsto_factor_of_moved {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ν : Type*}
    {V : Cylinders ν} (hV : IsSetting 𝒯 L R V) {T₀ T T' : Target} (hT₀ : T₀ ∈ 𝒯) {k K : ℕ} {c : ν}
    {e : Fin K → ν} {e₀ : Fin k → ν} {f : Fin K → Fin k} {p : Fin k → ℝ} {p' : Fin K → ℝ}
    {i : Fin k} {w w' : ℂ → Phase} (hw : T ∈ 𝒯 ∧ IsEndDisc T L R V p c e₀ w)
    (hw' : T' ∈ 𝒯 ∧ IsEndDisc T' L R V (fun x : {x // f x = i} => p' x) (e₀ i) (fun x => e x) w')
    (hfree : ∀ j ≠ i, ∃! x, f x = j) (hend : ∀ x, f x ≠ i → e x = e₀ (f x))
    (hord : ∀ x y, (p (f x) < p (f y) ∨ f x = f y ∧ p' x < p' y) → x < y)
    {v : ℕ → HalfMap} (hv : ∀ m, v m ∈ cylinderMaps T₀ L R V c e) {a b s a' b' r : ℕ → ℝ}
    (hT : TendstoTarget (fun m => T₀.scale (Real.exp (s m))⁻¹) T)
    (hT' : TendstoTarget (fun m => T₀.scale (Real.exp (s m + r m))⁻¹) T')
    (hD : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m) (b m) (s m)) w atTop {z | 0 < z.im})
    (ha' : Tendsto a' atTop atBot) (hb' : Tendsto b' atTop (𝓝 (p i)))
    (hE : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m + a' m) (Real.exp (a m) * b' m + b m)
      (s m + r m)) w' atTop {z | 0 < z.im}) :
    (0 < V.action (e₀ i) → Tendsto r atTop atTop) ∧
      (V.action (e₀ i) < 0 → Tendsto r atTop atBot) := by
  choose d u hd hu hvu using hv
  obtain ⟨q, ρ, -, hq⟩ := hV.exists_tendstoStar (T := fun m => T₀.scale (Real.exp (s m))⁻¹)
    (f := f) (A := {i}) (b' := p') (a := fun m x => (d m x - b m) / Real.exp (a m))
    (u := fun m z => scaleFibre (Real.exp (s m)) (u m (b m + Real.exp (a m) * z)))
    (w' := fun _ => w') (T'' := fun _ => T') (q := fun m _ => b' m)
    (t := fun m _ => Real.exp (a' m)) (s := fun m _ => Real.exp (r m))
    (fun m => ⟨hV.isFamily.scale_mem _ hT₀ _ (by positivity),
      (hu m).comp_affine hV hT₀ (Real.exp_pos _) _ (Real.exp_pos _)⟩) hw hT
    (by rintro _ rfl; exact hw')
    (fun _ _ => by simpa only [Target.scale_scale, ← mul_inv, ← Real.exp_add] using hT') hfree hend
    (fun m x y hxy => div_lt_div_of_pos_right (sub_lt_sub_right (hd m (hord x y hxy)) _)
      (Real.exp_pos _)) (hD.congr fun m z hz => moved_eq (hvu m) _ _ _ hz)
    (fun m i _ => ⟨Real.exp_pos _, Real.exp_pos _⟩) (by rintro _ rfl; exact hb')
    (fun i _ => Real.tendsto_exp_atBot.comp ha') fun _ _ => hE.congr fun m z hz => by
      rw [moved_eq (hvu m) _ _ _ hz]
      simp only [scaleFibre_scaleFibre, Real.exp_add, mul_comm (Real.exp (r m))]
      congr 2
      push_cast
      ring
  obtain ⟨κ, hκ, hκ'⟩ := hV.exists_exponent_pos (e₀ i)
  have hI := hV.map_snd_ne_zero (e₀ i) (w := Complex.I) (by simp [upperHalf]) Complex.I_ne_zero
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := hq.tendsto_factor (T'' := fun _ => T') (e := e) hw.2 (mem_singleton _) hw'.2
      (pos_of_mul_pos_left hκ h.le) hκ' hI
    simpa [Function.comp_def] using Real.tendsto_log_atTop.comp h1
  · have h1 := hq.tendsto_factor_zero (T'' := fun _ => T') (e := e) hw.2 (mem_singleton _) hw'.2
      (neg_of_mul_pos_left hκ h.le) hκ' hI
    simpa [Function.comp_def] using Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun m => Real.exp_pos _⟩)

end KnotContact.Gluing
