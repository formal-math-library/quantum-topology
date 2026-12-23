/-
Stable curves which converge by maps.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Limits
import Canon.Lemmas.GromovWitten.Hodge.IsoLimit
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Converge

/-!
# Curves which converge by maps

Curves tend to a stable curve by maps when these are nearly conformal off smaller and smaller discs
at the special points.  Then their classes converge, and isomorphisms between converging curves
converge along a subsequence together with their inverses.

## Main definitions

* `GromovWitten.IsNearLimit`.

## Main results

* `GromovWitten.IsNearLimit.isCurveLimit`, `GromovWitten.IsNearLimit.tendsto_mk`.
* `GromovWitten.IsNearLimit.exists_subseq`, `GromovWitten.IsNearLimit.exists_subseq_symm`.
* `GromovWitten.IsNearLimit.tendsToForm_regularMap`.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C C' : StableNodalCurve g n} {D D' : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier} {h' : ∀ k, C'.carrier → (D' k).carrier}

/-- The curves `D k` tend to the stable curve `C` by the maps `h k`: these are nearly conformal off
smaller and smaller discs at the special points. -/
def IsNearLimit (C : StableNodalCurve g n) (D : ℕ → StableNodalCurve g n)
    (h : ∀ k, C.carrier → (D k).carrier) : Prop :=
  ∃ z, IsCoordinateSystem (specialPoint C) z ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
    ∀ᶠ k in atTop, IsNearlyWithinBy z r ε (D k) (h k)

namespace IsNearLimit

/-- A subsequence converges by its maps. -/
theorem comp (H : IsNearLimit C D h) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsNearLimit C (fun k => D (φ k)) fun k => h (φ k) :=
  H.imp fun _ hz => ⟨hz.1, fun r hr ε hε => hφ.tendsto_atTop.eventually (hz.2 r hr ε hε)⟩

/-- Curves which tend to a stable curve converge to it. -/
theorem isCurveLimit (H : IsNearLimit C D h) :
    IsCurveLimit atTop C.node (fun k => (D k).node) h (range (specialPoint C)) := by
  obtain ⟨z, hz, hev⟩ := H
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity⟩
  obtain ⟨m, hm, hmev⟩ := exists_nat_tendsto_atTop h0 fun M : ℕ =>
    hev (1 / ((M : ℝ) + 1)) ⟨by positivity, div_le_one_of_le₀ (by linarith [M.cast_nonneg (α := ℝ)])
      (by positivity)⟩ (1 / ((M : ℝ) + 1)) (by positivity)
  have := C.compactSpace
  exact isCurveLimit_of_isNearlyWithinBy hz (h0.comp hm)
    (tendsto_nhds_of_tendsto_nhdsWithin (h0.comp hm)) hmev

/-- The classes of the curves converge. -/
theorem tendsto_mk (H : IsNearLimit C D h) : Tendsto (fun k => StableNodalCurve.Moduli.mk (D k))
    atTop (𝓝 (StableNodalCurve.Moduli.mk C)) := by
  obtain ⟨z, hz, hev⟩ := H
  exact tendsto_mk_of_isNearlyWithin C z hz (atTop.map D) fun r hr ε hε =>
    (hev r hr ε hε).mono fun k hk => ⟨h k, hk⟩

/-- **Isomorphisms between converging curves tend to an isomorphism** along a subsequence, and
their inverses to its inverse. -/
theorem exists_subseq (H : IsNearLimit C D h) (H' : IsNearLimit C' D' h')
    (e : ∀ k, Biholomorph (D k).carrier (D' k).carrier)
    (he : ∀ k, IsNodalIso (D k) (D' k) (e k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ, IsNodalIso C C' γ ∧
      TendsToIsoBy (fun k => h (φ k)) (fun k => h' (φ k)) (fun k => ⇑(e (φ k)).toEquiv)
        ⇑γ.toEquiv := by
  obtain ⟨z, hz, hn⟩ := H
  obtain ⟨z', hz', hn'⟩ := H'
  exact exists_subseq_tendsto_nodalIso hz hz' hn hn' e he

/-- The inverses of converging isomorphisms converge along a subsequence. -/
theorem exists_subseq_symm (H : IsNearLimit C D h) (H' : IsNearLimit C' D' h')
    {e : ∀ k, Biholomorph (D k).carrier (D' k).carrier}
    (he : ∀ k, IsNodalIso (D k) (D' k) (e k))
    {γ : Biholomorph C.carrier C'.carrier} (hγ : IsNodalIso C C' γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendsToIsoBy (fun k => h' (φ k)) (fun k => h (φ k))
      (fun k => ⇑(e (φ k)).toEquiv.symm) ⇑γ.toEquiv.symm := by
  obtain ⟨φ, hφ, δ, hδ, hlim⟩ := H'.exists_subseq H (fun k => biholSymm (e k)) fun k => (he k).symm
  refine ⟨φ, hφ, fun x hx V hV => hlim x hx V ?_⟩
  have h1 := (hl.comp_strictMono hφ).trans hγ hlim
  have hx₀ : γ.toEquiv.symm x ∉ C.branchSet ∪ range C.mark := fun h => hx (by
    rw [← hγ.image_special]
    exact ⟨_, h, γ.toEquiv.apply_symm_apply _⟩)
  have h2 : δ.toEquiv (γ.toEquiv (γ.toEquiv.symm x)) = γ.toEquiv.symm x :=
    h1.eq_of_notMem (γ' := id) (fun y _ V hV => ⟨V, hV, Eventually.of_forall fun k v hv =>
      ⟨v, hv, ((e (φ k)).toEquiv.symm_apply_apply _).symm⟩⟩) (fun K hK hKd =>
        ((H.comp hφ).isCurveLimit.eventually_injOn K hK (by rwa [range_specialPoint])).mono
          fun k hk => hk.1) hx₀ (by
        rw [γ.toEquiv.apply_symm_apply, ← hδ.image_special, δ.toEquiv.injective.mem_set_image]
        exact hx) hx₀
  rw [γ.toEquiv.apply_symm_apply] at h2
  rwa [h2]

/-- **Converging isomorphisms with converging inverses carry converging differentials to converging
differentials.** -/
theorem tendsToForm_regularMap (H' : IsNearLimit C' D' h')
    {e : ∀ k, Biholomorph (D k).carrier (D' k).carrier}
    (he : ∀ k, IsNodalIso (D k) (D' k) (e k))
    {γ : Biholomorph C.carrier C'.carrier} (hγ : IsNodalIso C C' γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv)
    (hl' : TendsToIsoBy h' h (fun k => ⇑(e k).toEquiv.symm) ⇑γ.toEquiv.symm)
    {θ : ∀ k, regularOneForms (D k).node} {θ₀ : regularOneForms C.node}
    (hθ : TendsToForm atTop h (range (specialPoint C))
      (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀) :
    TendsToForm atTop h' (range (specialPoint C'))
      (fun k => (regularMap (e k) (he k) (θ k) : atlas ℂ (D' k).carrier → ℂ → ℂ))
      (regularMap γ hγ θ₀ : atlas ℂ C'.carrier → ℂ → ℂ) := by
  rw [range_specialPoint] at hθ ⊢
  refine hl.tendsToForm_regularMap hl' he hγ (fun K hK hKd => ?_) hθ
  filter_upwards [H'.isCurveLimit.eventually_injOn K hK (by rwa [range_specialPoint])] with k hk
  refine disjoint_right.2 ?_
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
  exacts [(hk.2 j).1, (hk.2 j).2]

end IsNearLimit

end GromovWitten
