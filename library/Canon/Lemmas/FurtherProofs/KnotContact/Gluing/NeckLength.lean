/-
The length of the neck of discs near a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NormalDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Star

/-!
# The length of the neck

Discs that converge to a building are normalised near each of its discs by small symmetries, and
then they have a neck of some length.  Along an arc of discs this length is smooth.

## Main results

* `KnotContact.Gluing.IsStar.exists_hasNeck`: discs near a building have a length of the neck.
* `KnotContact.Gluing.IsStar.eventually_velocity`: its derivative along arcs.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting cylinderMaps)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type*} {V : Cylinders ν}
  {N : Phase → Phase} {ρ : ℝ} {k n : ℕ} {D : MarkedDisc k n} {c c' : ν} {K : ℕ} {e : Fin k → ν}
  {e' : Fin K → ν}

/-- The lower discs have one scaling: there is none, or there is one disc. -/
private theorem exists_forall_eq {X : Type*} {P : X → Prop} {S : Subgroup ℝˣ}
    (h : S = ⊥ ∨ Nat.card ι = 1) {x : X} (hx : S = ⊥ → P x) {f : ι → X} (hf : ∀ i, P (f i))
    (hfx : S = ⊥ → ∀ i, f i = x) : ∃ x, P x ∧ ∀ i, f i = x := by
  obtain h | h := h
  · exact ⟨x, hx h, hfx h⟩
  · obtain ⟨h1, ⟨i⟩⟩ := Nat.card_eq_one_iff_unique.1 h
    exact ⟨f i, hf i, fun j => congrArg f (Subsingleton.elim j i)⟩

variable [Finite ι] {δ : ℝ} {k' n' : ι → ℕ} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k}
  {e₁ : ∀ i, Fin (k' i) → ν} {T : ℝ → Target} {S₀ S₁ : Subgroup ℝˣ} {T₀ : Target}

/-- **Maps that converge to a building are near it**, with necks of some lengths. -/
theorem IsStar.exists_hasNeck (h : IsStar 𝒯 L R V N δ D E p c e e₁ T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hD : D.IsSlice N S₀) (hE : ∀ i, (E i).IsSlice N S₁)
    (hS : S₁ = ⊥ ∨ Nat.card ι = 1) (hT₀ : T₀ ∈ 𝒯) {v : ℕ → HalfMap}
    (hv : ∀ m, v m ∈ cylinderMaps T₀ L R V c' e')
    (hlim : TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) v) (hρ : 0 < ρ) :
    ∃ R' : ℕ → ℝ, ∀ ε > 0, ∀ᶠ m in atTop, HasNeck N ρ D E p S₀ S₁ ε (v m) (R' m) := by
  obtain ⟨R', a, b, s, a', b', hR', h₀, h₁, hlim, hlim'⟩ := hlim
  obtain ⟨α, β, χ, hα, hβ, hχ, hχ0, hn⟩ := hD.exists_isNormal_moved hV hN h.isSpread.1
    h.isEndDisc.1 h.isEndDisc.2 hT₀ hv hlim
  choose α' β' χ' hα' hβ' hχ' hχ0' hn' using fun i => (hE i).exists_isNormal_moved hV hN
    (h.isSpread_lower i).1 (h.isEndDisc_lower i).1 (h.isEndDisc_lower i).2 hT₀ hv (hlim' i).2.2
  obtain ⟨χ₁, ⟨hχ₁, hχ₁0⟩, hχχ₁⟩ := exists_forall_eq (f := χ') (x := 0)
    (P := fun x => Tendsto x atTop (𝓝 0) ∧ (S₁ = ⊥ → ∀ m, x m = 0)) hS
    (fun _ => ⟨tendsto_const_nhds, fun _ _ => rfl⟩) (fun i => ⟨hχ' i, hχ0' i⟩)
    fun h i => funext (hχ0' i h)
  refine ⟨fun m => R' m + χ₁ m - χ m, fun ε hε => ?_⟩
  have ha i : Tendsto (fun m => a' m i + α' i m - α m) atTop atBot := by
    have := (hlim' i).1.atBot_add ((hα' i).sub hα)
    simpa only [add_sub_assoc] using this
  have hb i : Tendsto (fun m => |Real.exp (-α m) * (Real.exp (a' m i) * β' i m + b' m i - β m) -
      D.point (p i)|) atTop (𝓝 0) := by
    have h1 := (Real.continuous_exp.tendsto _).comp hα.neg
    have h2 := (((Real.tendsto_exp_atBot.comp (hlim' i).1).mul (hβ' i)).add (hlim' i).2.1).sub hβ
    simpa using ((h1.mul h2).sub_const (D.point (p i))).abs
  have hR : Tendsto (fun m => R' m + χ₁ m - χ m) atTop atTop := by
    simpa only [add_sub_assoc] using hR'.atTop_add (hχ₁.sub hχ)
  filter_upwards [hR.eventually_gt_atTop ε⁻¹, eventually_all.2 fun i =>
    (ha i).eventually_lt_atBot (-ε⁻¹), eventually_all.2 fun i => (hb i).eventually_lt_const hε,
    hn ρ hρ ε hε, eventually_all.2 fun i => hn' i ρ hρ ε hε] with m h1 h2 h3 h4 h5
  refine ⟨_, _, _, _, _, hasNeckAt_add (fun h => ?_) (fun h => ?_) h1 h2 h3 h4 fun i => ?_⟩
  · rw [h₀ h, hχ0 h, add_zero]
  · rw [h₁ h, hχ₁0 h, add_zero]
  · rw [← hχχ₁ i]
    exact h5 i

/-- **The length of the neck is smooth along arcs**, with the velocity of the neck as derivative. -/
theorem IsStar.eventually_velocity (h : IsStar 𝒯 L R V N δ D E p c e e₁ T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hD : D.IsSlice N S₀) (hE : ∀ i, (E i).IsSlice N S₁)
    (hS : S₁ = ⊥ ∨ Nat.card ι = 1) (hT₀ : T₀ ∈ 𝒯) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ ε in 𝓝[>] 0, ∀ (γ : ℝ → HalfMap) (t₀ R' a b s : ℝ) (a' b' : ι → ℝ),
      IsSmoothArcAt γ t₀ → γ t₀ ∈ cylinderMaps T₀ L R V c' e' →
        HasNeckAt N ρ D E p S₀ S₁ ε (γ t₀) R' a b s a' b' →
          ∃ (r : ℝ → ℝ) (r' : ℝ), r t₀ = R' ∧ HasStrictDerivAt r r' t₀ ∧
            (∀ᶠ t in 𝓝 t₀, HasNeck N ρ D E p S₀ S₁ ε (γ t) (r t)) ∧
              IsNeckVelocity N ρ D E S₀ S₁ γ t₀ R' a b s a' b' r' := by
  filter_upwards [hD.eventually_exists_velocity (c := c') (e := e') hV hN h.isSpread.1
    h.isEndDisc.1 h.isEndDisc.2 hT₀, eventually_all.2 fun i =>
      (hE i).eventually_exists_velocity (c := c') (e := e') hV hN (h.isSpread_lower i).1
        (h.isEndDisc_lower i).1 (h.isEndDisc_lower i).2 hT₀] with ρ H H'
  filter_upwards [H, eventually_all.2 H'] with ε H H' γ t₀ R' a b s a' b' hγ hγ' hn
  obtain ⟨fa, fb, fc, da, db, dc, ⟨hfa, hfb, hfc⟩, ⟨hda, hdb, hdc⟩, hfc0, hfn, hft⟩ :=
    H γ t₀ a b s hγ hγ' hn.isNormal
  choose ga gb gc ea eb ec hg₀ hg₁ hgc0 hgn hgt using fun i =>
    H' i γ t₀ (a + a' i) (Real.exp a * b' i + b) (s + R') hγ hγ' (hn.isNormal_lower i)
  have hder {f : ℝ → ℝ} {f' : ℝ} (h : ∀ t, f t = 0) (h' : HasStrictDerivAt f f' t₀) : f' = 0 := by
    rw [funext h] at h'
    exact h'.hasDerivAt.unique (hasDerivAt_const t₀ 0)
  obtain ⟨g, ⟨hg, hg', hg0⟩, hgg⟩ := exists_forall_eq (f := fun i => (gc i, ec i))
    (x := ((0 : ℝ → ℝ), (0 : ℝ)))
    (P := fun x => x.1 t₀ = 0 ∧ HasStrictDerivAt x.1 x.2 t₀ ∧ (S₁ = ⊥ → ∀ t, x.1 t = 0)) hS
    (fun _ => ⟨rfl, hasStrictDerivAt_const _ _, fun _ _ => rfl⟩)
    (fun i => ⟨(hg₀ i).2.2, (hg₁ i).2.2, hgc0 i⟩) fun h i => Prod.ext (funext (hgc0 i h))
      (hder (hgc0 i h) (hg₁ i).2.2)
  refine ⟨fun t => R' + g.1 t - fc t, g.2 - dc, by simp [hfc, hg], (hg'.const_add R').sub hdc, ?_,
    da, db, dc, ea, eb, fun h => hder (hfc0 h) hdc, fun h => ?_, hft, fun i => ?_⟩
  · have h7 := ((hg'.const_add R').sub hdc).hasDerivAt.continuousAt.tendsto
    have h8 i := (((hg₁ i).1.const_add (a' i)).sub hda).hasDerivAt.continuousAt.tendsto
    have h9 i : ContinuousAt (fun t =>
        |Real.exp (-fa t) * (Real.exp (a' i) * gb i t + b' i - fb t) - D.point (p i)|) t₀ := by
      have h1 := hda.hasDerivAt.continuousAt
      have h2 := hdb.hasDerivAt.continuousAt
      have h3 := (hg₁ i).2.1.hasDerivAt.continuousAt
      fun_prop
    filter_upwards [h7.eventually_const_lt (by simpa [hg, hfc] using hn.inv_lt),
      eventually_all.2 fun i => (h8 i).eventually_lt_const
        (by simpa [(hg₀ i).1, hfa] using hn.lt_neg_inv i),
      eventually_all.2 fun i => (h9 i).tendsto.eventually_lt_const
        (by simpa [hfa, hfb, (hg₀ i).2.1] using hn.abs_lt i), hfn, eventually_all.2 hgn]
      with t h1 h2 h3 h4 h5
    refine ⟨_, _, _, _, _, hasNeckAt_add (fun h => ?_) (fun h => ?_) h1 h2 h3 h4 fun i => ?_⟩
    · rw [hn.eq_zero h, hfc0 h, add_zero]
    · rw [hn.add_eq_zero h, hg0 h, add_zero]
    · rw [← hgg i]
      exact h5 i
  · rw [add_sub_cancel, hder (hg0 h) hg']
  · rw [add_sub_cancel, ← hgg i]
    exact hgt i

end KnotContact.Gluing

end
