/-
Isomorphisms of stable curves to the curves of a chart.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Cocycle
import Canon.Lemmas.GromovWitten.Hodge.Total
import Canon.Lemmas.GromovWitten.Tangent.Basic
import Canon.Lemmas.GromovWitten.Tangent.PointLimit

/-!
# Lifts of curves to a chart

A lift of a stable curve to a chart of curves is an isomorphism to a curve of the chart.  The lifts
of a curve form a torsor under the group of the chart.  Lifts of converging curves converge along a
subsequence, with all their translates.

## Main definitions

* `GromovWitten.ChartLift`: the lifts; `GromovWitten.ChartLift.translate`: the action of the group.
* `GromovWitten.TendsToLift`: convergence.

## Main results

* `GromovWitten.exists_tendsToLift`, `GromovWitten.TendsToLift.exists_translate`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {K : CurveChart c}
  {C : StableNodalCurve g n}

/-- An isomorphism of the curve `C` to a curve of a chart. -/
structure ChartLift (K : CurveChart c) (C : StableNodalCurve g n) where
  /-- The point of the chart. -/
  point : Fin d → ℂ
  mem_source : point ∈ c.source
  /-- The isomorphism. -/
  iso : Biholomorph C.carrier (K.curve point).carrier
  isNodalIso : IsNodalIso C (K.curve point) iso

namespace ChartLift

/-- The element of the group between two lifts. -/
def cls (p q : ChartLift K C) : c.G :=
  K.cls p.point q.point (biholTrans (biholSymm p.iso) q.iso)

/-- The lifts form a torsor. -/
theorem bijective_cls (p : ChartLift K C) : Bijective p.cls := by
  refine ⟨fun q q' h => ?_, fun γ => ?_⟩
  · obtain ⟨v, hv, e, he⟩ := q
    obtain ⟨v', hv', e', he'⟩ := q'
    obtain rfl : v = v' := (K.act_cls _ p.mem_source v hv _ (p.isNodalIso.symm.trans he)).symm.trans
      ((congrArg (fun γ => c.act γ p.point) h).trans
        (K.act_cls _ p.mem_source v' hv' _ (p.isNodalIso.symm.trans he')))
    have h₁ := K.eq_of_cls_eq _ p.mem_source v hv _ _ (p.isNodalIso.symm.trans he)
      (p.isNodalIso.symm.trans he') h
    obtain rfl : e = e' := biholomorph_toEquiv_injective <| Equiv.ext fun x => by
      have := congrArg (fun f : Biholomorph _ _ => f.toEquiv (p.iso.toEquiv x)) h₁
      simpa [biholTrans, biholSymm] using this
    rfl
  · obtain ⟨e, he, hce⟩ := K.exists_iso γ p.point p.mem_source
    refine ⟨⟨_, c.act_mem γ _ p.mem_source, biholTrans p.iso e, p.isNodalIso.trans he⟩, ?_⟩
    refine (congrArg (K.cls _ _) (biholomorph_toEquiv_injective ?_)).trans hce
    ext x
    simp [biholTrans, biholSymm]

instance : Finite (ChartLift K C) := by
  by_cases h : Nonempty (ChartLift K C)
  · exact Finite.of_injective _ h.some.bijective_cls.injective
  · have := not_nonempty_iff.1 h
    infer_instance

/-- The lift which differs by an element of the group. -/
def translate (p : ChartLift K C) (γ : c.G) : ChartLift K C :=
  (Equiv.ofBijective _ p.bijective_cls).symm γ

@[simp]
theorem cls_translate (p : ChartLift K C) (γ : c.G) : p.cls (p.translate γ) = γ :=
  (Equiv.ofBijective _ p.bijective_cls).apply_symm_apply γ

theorem bijective_translate (p : ChartLift K C) : Bijective p.translate :=
  (Equiv.ofBijective _ p.bijective_cls).symm.bijective

/-- The group acts on the points. -/
theorem point_translate (p : ChartLift K C) (γ : c.G) :
    (p.translate γ).point = c.act γ p.point := by
  rw [← K.act_cls _ p.mem_source _ (p.translate γ).mem_source _
    (p.isNodalIso.symm.trans (p.translate γ).isNodalIso)]
  exact congrArg (fun γ => c.act γ p.point) (p.cls_translate γ)

/-- Lifts exist over the chart. -/
theorem nonempty_iff : Nonempty (ChartLift K C) ↔ StableNodalCurve.Moduli.mk C ∈ c.target := by
  refine ⟨fun ⟨p⟩ => ⟨_, p.mem_source, ?_⟩, fun ⟨v, hv, h⟩ => ?_⟩
  · rw [K.apply_eq _ p.mem_source]
    exact (mk_eq_mk_iff.2 ⟨_, p.isNodalIso⟩).symm
  · obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (h.symm.trans (K.apply_eq v hv))
    exact ⟨⟨v, hv, e, he⟩⟩

end ChartLift

/-! ### Convergence -/

variable {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}

/-- Lifts `p k` of converging curves tend to the lift `q` of the limit, with their inverses. -/
structure TendsToLift (h : ∀ k, C.carrier → (D k).carrier) (p : ∀ k, ChartLift K (D k))
    (q : ChartLift K C) (H : ∀ k, (K.curve q.point).carrier → (K.curve (p k).point).carrier) :
    Prop where
  tendsto_point : Tendsto (fun k => (p k).point) atTop (𝓝 q.point)
  isModelLimit :
    IsModelLimit K.discs K.normalises (K.param q.point) (fun k => K.param (p k).point) H
  tendsToIsoBy : TendsToIsoBy h H (fun k => ⇑(p k).iso.toEquiv) ⇑q.iso.toEquiv
  symm : TendsToIsoBy H h (fun k => ⇑(biholSymm (p k).iso).toEquiv) ⇑(biholSymm q.iso).toEquiv

/-- A subsequence converges. -/
theorem TendsToLift.comp {p : ∀ k, ChartLift K (D k)} {q : ChartLift K C} {H}
    (hp : TendsToLift h p q H) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendsToLift (fun k => h (φ k)) (fun k => p (φ k)) q fun k => H (φ k) :=
  ⟨hp.1.comp hφ.tendsto_atTop, hp.2.comp hφ, hp.3.comp_strictMono hφ, hp.4.comp_strictMono hφ⟩

/-- **Lifts of converging curves** which converge, along a subsequence. -/
theorem exists_tendsToLift (hD : IsNearLimit C D h) (q₀ : ChartLift K C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (p : ∀ k, ChartLift K (D (φ k))) (q : ChartLift K C) (H : _),
      TendsToLift (fun k => h (φ k)) p q H := by
  have h₀ : StableNodalCurve.Moduli.mk C = c.toFun q₀.point := by
    rw [K.apply_eq _ q₀.mem_source]
    exact mk_eq_mk_iff.2 ⟨_, q₀.isNodalIso⟩
  obtain ⟨φ, v, e, hφ, hv, hvs, he⟩ := K.exists_subseq_of_tendsto q₀.mem_source (h₀ ▸ hD.tendsto_mk)
  obtain ⟨H, HF⟩ := K.exists_isModelLimit q₀.mem_source hv
  obtain ⟨ψ, hψ, γ, hγ, hl⟩ := (hD.comp hφ).exists_subseq HF.isNearLimit e he
  obtain ⟨χ, hχ, hl'⟩ := ((hD.comp hφ).comp hψ).exists_subseq_symm (HF.comp hψ).isNearLimit
    (fun k => he _) hγ hl
  exact ⟨fun k => φ (ψ (χ k)), hφ.comp (hψ.comp hχ), fun k => ⟨_, hvs _, _, he (ψ (χ k))⟩,
    ⟨_, q₀.mem_source, γ, hγ⟩, fun k => H (ψ (χ k)), hv.comp (hψ.comp hχ).tendsto_atTop,
    HF.comp (hψ.comp hχ), hl.comp_strictMono hχ, hl'⟩

/-- **Translates converge** to the translate, along a subsequence. -/
theorem TendsToLift.exists_translate (hD : IsNearLimit C D h) {p : ∀ k, ChartLift K (D k)}
    {q : ChartLift K C} {H} (hp : TendsToLift h p q H) (γ : c.G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H',
      TendsToLift (fun k => h (φ k)) (fun k => (p (φ k)).translate γ) (q.translate γ) H' := by
  have hv : Tendsto (fun k => ((p k).translate γ).point) atTop (𝓝 (q.translate γ).point) := by
    simp only [ChartLift.point_translate]
    exact ((c.act γ).continuous.tendsto _).comp hp.tendsto_point
  obtain ⟨H', HF⟩ := K.exists_isModelLimit (q.translate γ).mem_source hv
  obtain ⟨φ, hφ, hl⟩ := K.exists_subseq q.mem_source (q.translate γ).mem_source
    (fun k => (p k).mem_source) (fun k => ((p k).translate γ).mem_source) hp.isModelLimit HF
    (fun k => biholTrans (biholSymm (p k).iso) ((p k).translate γ).iso)
    (fun k => (p k).isNodalIso.symm.trans ((p k).translate γ).isNodalIso)
    (q.isNodalIso.symm.trans (q.translate γ).isNodalIso)
    fun k => ((p k).cls_translate γ).trans (q.cls_translate γ).symm
  have hl₁ : TendsToIsoBy (fun k => h (φ k)) (fun k => H' (φ k))
      (fun k => ⇑((p (φ k)).translate γ).iso.toEquiv) ⇑(q.translate γ).iso.toEquiv := by
    have := (hp.tendsToIsoBy.comp_strictMono hφ).trans q.isNodalIso hl
    refine (congrArg₂ (TendsToIsoBy _ _) (funext fun k => funext fun x => ?_)
      (funext fun x => ?_)).mp this
    all_goals simp [biholTrans, biholSymm]
  obtain ⟨ψ, hψ, hl'⟩ := (hD.comp hφ).exists_subseq_symm (HF.comp hφ).isNearLimit
    (fun k => ((p (φ k)).translate γ).isNodalIso) (q.translate γ).isNodalIso hl₁
  exact ⟨fun k => φ (ψ k), hφ.comp hψ, fun k => H' (φ (ψ k)), hv.comp (hφ.comp hψ).tendsto_atTop,
    HF.comp (hφ.comp hψ), hl₁.comp_strictMono hψ, hl'⟩

end GromovWitten
