/-
Layered data over orbifolds in the given frames and for ends in another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.FormerData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LayeredData

/-!
# Layered data in the former frames over orbifolds

The metric of a four-orbifold with ends is changed before the start of the ends.  Data whose terms
only depend on the slices of layers are such data in the given frames.  The order of the ends does
not matter.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.mem_layeredData_of_stretch`: the given frames.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.layeredData_subset`: ends in another
  order.
-/

open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {R : ℝ}

/-- Terms along the slices for other functions which are the times on the products. -/
theorem QuaternionBundle.IsSliced.congr {η : Type*} {Ω : Set M} {t t' : η → M → ℝ} {N : η → Set M}
    {Q : (M → FormSpace) → M → FormSpace} (h : F.IsSliced Ω t N Q)
    (ht : ∀ k, EqOn (t' k) (t k) (N k)) : F.IsSliced Ω t' N Q :=
  ⟨h.eq_zero, fun k _ _ _ hA hB hx hAB => h.eq_of_slice k hA hB hx fun y hy hyt =>
    hAB y hy ((ht k hy).trans (hyt.trans (ht k hx).symm))⟩

namespace QuaternionBundle.Ends

/-- **Layered data in the given frames.** -/
theorem mem_layeredData_of_stretch [I.Boundaryless] {G G₂ : T.Stretch}
    {G₁ : (T.stretch G).Stretch} {hG : ∀ x, 0 < W.time x → G.toFun x = 1}
    {τ τ' : (M → FormSpace) → M → FormSpace}
    (h : (G₁, τ) ∈ (W.stretch le_rfl hG).layeredData R)
    (hG₂ : ∀ x, G₂.toFun x = G₁.toFun x * G.toFun x) (hτ : ∀ A, τ' A = τ (G.components A)) :
    (G₂, τ') ∈ W.layeredData R := by
  have h0 (x : M) : (W.stretch le_rfl hG).time x = W.time x := sub_zero _
  obtain ⟨h1, η, Ω, t, N', J', h2, h3⟩ := h
  have h4 (k : κ) : ((W.stretch le_rfl hG).endAt k).map.target = (W.endAt k).map.target := by
    rw [W.target_stretch le_rfl hG k]
    exact sep_eq_self_iff_mem_true.2 fun x hx =>
      W.isEndSystem.iUnion_target.subset (mem_iUnion_of_mem k hx)
  have h5 : Sum.elim (fun k => ((W.stretch le_rfl hG).endAt k).map.target) N' =
      Sum.elim (fun k => (W.endAt k).map.target) N' := by simp only [h4]
  have h6 (k : κ ⊕ η) : EqOn (Sum.elim (fun k x => ((W.endAt k).map.symm x).1) t k)
      (Sum.elim (fun k x => (((W.stretch le_rfl hG).endAt k).map.symm x).1) t k)
      (Sum.elim (fun k => (W.endAt k).map.target) N' k) := by
    obtain k | i := k
    · intro x hx
      have h7 := congrArg Prod.fst (W.symm_stretch le_rfl hG ((h4 k).superset hx)).2.2
      rwa [mul_zero, add_zero] at h7
    · exact eqOn_refl _ _
  refine ⟨fun x hx => ?_, η, Ω, t, N', J', ⟨?_, ?_, ?_⟩, ?_⟩
  · show G₂.toFun x = 1
    rw [hG₂, show G₁.toFun x = 1 from h1 x ((h0 x).symm ▸ hx), hG x hx, mul_one]
  · exact (h5 ▸ (MetricFrame.isLayered_stretch G).1 h2.isLayered).congr h6
  · exact fun {x} hx => h0 x ▸ h2.time_lt hx
  · exact fun {i x} hx => h0 x ▸ h2.time_lt_of_mem hx
  · exact funext hτ ▸ (h5 ▸ h3.of_stretch).congr h6

/-- **Layered data for ends in another order.** -/
theorem IsReindexed.layeredData_subset {κ' : Type} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
    {W' : F.Ends N' ε'} {e : κ' ≃ κ} (h : W'.IsReindexed W e) :
    W.layeredData R ⊆ W'.layeredData R := by
  refine h.elim (motive := fun W' => W.layeredData R ⊆ W'.layeredData R) ?_
  rintro z ⟨h0, η, Ω, t, O, J', h1, h2⟩
  refine ⟨h0, η, Ω, t, O, J', ⟨?_, h1.time_lt, h1.time_lt_of_mem⟩, h2.eq_zero, fun k => ?_⟩
  · convert h1.isLayered.comp (f := Sum.map e id) fun k x hx => ?_ using 1
    · exact funext fun k => k.casesOn (fun _ => rfl) fun _ => rfl
    · exact funext fun k => k.casesOn (fun _ => rfl) fun _ => rfl
    · exact funext fun k => k.casesOn (fun _ => rfl) fun _ => rfl
    · obtain k | i := k
      · exact ⟨.inl (e.symm k), by simpa using hx⟩
      · exact ⟨.inr i, hx⟩
  · exact k.casesOn (fun k => h2.eq_of_slice (.inl (e k))) fun i => h2.eq_of_slice (.inr i)

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
