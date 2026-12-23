/-
An atlas of the moduli space made of the curves of model families.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.ClassChart
import Canon.Lemmas.GromovWitten.CurveBundle.FamilyLift
import Canon.Lemmas.GromovWitten.CurveBundle.Limits

/-!
# The atlas of curves

At every point of the moduli space there is a chart whose points are curves of a model family and
whose group elements are the isomorphisms between them: each isomorphism has a class in the group,
continuously.  These charts form an orbifold atlas, over which curve bundles have charts.  Ball
families of every dimension through the curve at the centre lift into the chart.

## Main definitions

* `GromovWitten.CurveChart`: a chart of curves.

## Main results

* `GromovWitten.exists_curveChart_of_isSliceData`, `GromovWitten.exists_curveChart`.
-/

open Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

variable {g n d : ℕ}

/-- A chart of the moduli space with the curves of a model family as points and the isomorphisms
between them as elements of the group. -/
structure CurveChart (c : OrbifoldChart d (StableNodalCurve.Moduli g n)) where
  /-- The curve at the centre. -/
  centre : StableNodalCurve g n
  /-- The discs which define the family. -/
  discs : CoverDiscs centre
  normalises : ∃ f P r, discs.Normalises f P r
  /-- The parameters of the curves of the chart. -/
  param : (Fin d → ℂ) → Fin discs.paramDim → ℂ
  /-- The class of an isomorphism. -/
  cls : ∀ v v', RiemannSurface.Biholomorph (discs.curveFamily normalises (param v)).carrier
    (discs.curveFamily normalises (param v')).carrier → c.G
  param_zero : param 0 = 0
  continuousOn_param : ContinuousOn param c.source
  norm_param_lt : ∀ v ∈ c.source, ‖discs.paramEquiv (param v)‖ < 1 / 8
  apply_eq : ∀ v ∈ c.source,
    c.toFun v = StableNodalCurve.Moduli.mk (discs.curveFamily normalises (param v))
  cls_trans : ∀ v ∈ c.source, ∀ v' ∈ c.source, ∀ v'' ∈ c.source, ∀ e e', IsNodalIso _ _ e →
    IsNodalIso _ _ e' → cls v v'' (biholTrans e e') = cls v' v'' e' * cls v v' e
  act_cls : ∀ v ∈ c.source, ∀ v' ∈ c.source, ∀ e, IsNodalIso _ _ e → c.act (cls v v' e) v = v'
  exists_iso : ∀ γ, ∀ v ∈ c.source, ∃ e, IsNodalIso _ _ e ∧ cls v (c.act γ v) e = γ
  eq_of_cls_eq : ∀ v ∈ c.source, ∀ v' ∈ c.source, ∀ e e', IsNodalIso _ _ e → IsNodalIso _ _ e' →
    cls v v' e = cls v v' e' → e = e'
  eventually_cls_eq : ∀ v ∈ c.source, ∀ v' ∈ c.source, ∀ p p' : ℕ → Fin d → ℂ,
    (∀ k, p k ∈ c.source) → (∀ k, p' k ∈ c.source) → ∀ h h',
    IsModelLimit discs normalises (param v) (fun k => param (p k)) h →
    IsModelLimit discs normalises (param v') (fun k => param (p' k)) h' →
    ∀ (e : ∀ k, RiemannSurface.Biholomorph (discs.curveFamily normalises (param (p k))).carrier
      (discs.curveFamily normalises (param (p' k))).carrier) (γ), (∀ k, IsNodalIso _ _ (e k)) →
    IsNodalIso _ _ γ → TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv →
      ∀ᶠ k in atTop, cls (p k) (p' k) (e k) = cls v v' γ
  /-- A ball family through the curve at the centre lifts into the chart, by isomorphisms `i b` into
  its total space which are continuous at the test points. -/
  exists_lift : ∀ {k : ℕ} (B : BallFamilyData g n k) (e₀ : RiemannSurface.Biholomorph
      (discs.curveFamily normalises 0).carrier (B.curve (ballCentre k)).carrier),
    IsNodalIso (discs.curveFamily normalises 0) (B.curve (ballCentre k)) e₀ →
    ∃ (ψ : (Fin k → ℂ) → Fin d → ℂ)
      (i : ∀ b, (discs.curveFamily normalises (param (ψ b))).carrier → B.total), ψ 0 = 0 ∧
      (∀ᶠ b in 𝓝 0, DifferentiableAt ℂ ψ b ∧ ψ b ∈ c.source ∧ ∃ hb e,
        IsNodalIso (discs.curveFamily normalises (param (ψ b))) (B.curve ⟨b, hb⟩) e ∧
          ∀ y, i b y = B.incl ⟨b, hb⟩ (e.toEquiv y)) ∧
      ∀ x ∈ discs.testSet (3 / 2), Tendsto (fun q : (Fin k → ℂ) × centre.carrier =>
          i q.1 (discs.corePoint (discs.familyParam (param (ψ q.1))) (discs.norm_familyParam_lt _)
            q.2)) (𝓝 (0, x))
        (𝓝 (B.incl _ (e₀.toEquiv
          (discs.corePoint (discs.familyParam 0) (discs.norm_familyParam_lt 0) x))))

/-- A test point of the model family is not special on a curve. -/
theorem corePoint_notMem_special {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ) {x : C.carrier}
    (hx : x ∈ F.testSet (3 / 2)) : F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x ∉
      (F.curveFamily hN a).branchSet ∪ range (F.curveFamily hN a).mark := by
  rw [F.corePoint_eq _ (F.testSet_subset_core (by norm_num) hx)]
  exact F.ofCore_notMem_special _ hN hx _

/-- Open sets of test points give open sets on the curves of the model family. -/
theorem image_corePoint_mem_nhds {C : StableNodalCurve g n} (F : CoverDiscs C)
    (a : Fin F.paramDim → ℂ) {x : C.carrier} {V : Set C.carrier} (hV : V ∈ 𝓝 x)
    (hVs : V ⊆ F.testSet (3 / 2)) :
    F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) '' V ∈
      𝓝 (F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x) := by
  have hc : ∀ y ∈ V, y ∈ F.core := fun y hy => F.testSet_subset_core (by norm_num) (hVs hy)
  have h := (F.corePatch (F.familyParam a) (F.norm_familyParam_lt a)).image_mem_nhds
    (x := x) (by rw [F.source_corePatch]; exact hc x (mem_of_mem_nhds hV)) hV
  have heq : ∀ y ∈ V, F.corePatch (F.familyParam a) (F.norm_familyParam_lt a) y =
      F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) y := fun y hy => by
    rw [F.corePatch_apply _ _ (hc y hy), F.corePoint_eq _ (hc y hy)]
  rwa [heq x (mem_of_mem_nhds hV), image_congr heq] at h

/-- **A model family with the data of a chart** at `C` gives a chart of curves with centre `C` and
the discs of the family. -/
theorem exists_curveChart_of_isSliceData {C : StableNodalCurve g n} {F : CoverDiscs C}
    {hN : ∃ f P r, F.Normalises f P r} {k : ℕ}
    {h : ∀ a, C.carrier → (F.curveFamily hN a).carrier}
    {Λ : (Fin F.paramDim → ℂ) × (Fin k → ℂ) → Fin F.paramDim → ℂ} {U : Set (Fin F.paramDim → ℂ)}
    (H : IsSliceData d C (F.curveFamily hN) h (F.testSet (3 / 2)) Λ F.smoothing U)
    (hh : ∀ a, ∀ x ∈ F.testSet (3 / 2),
      h a x = F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x)
    (hU : ∀ a ∈ U, ‖F.paramEquiv a‖ < 1 / 8) {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}
    (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (hdim : hF.HasExpectedDimension (F.familyParam 0) (F.norm_familyParam_lt 0)) :
    ∃ c : OrbifoldChart d (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧
      ∃ K : CurveChart c,
        (⟨K.centre, K.discs⟩ : Σ C : StableNodalCurve g n, CoverDiscs C) = ⟨C, F⟩ := by
  have := t2Space g n
  obtain ⟨cls, T, c, σ, ρ, ⟨h0, hcard, hfam, hlift⟩, ⟨hσ0, hσd, hσU, hσ⟩, hT, hmul, htest, hex,
    hinj, ⟨O, lift, ⟨hO, h0O, hliftd, hlift0, hliftS⟩, hretract⟩, hone⟩ := H.exists_classChart
  refine ⟨c, h0, hcard, hfam, hlift, ⟨{
    centre := C
    discs := F
    normalises := hN
    param := σ
    cls := fun v v' e => ρ.symm (cls _ _ e)
    param_zero := hσ0
    continuousOn_param := hσd.continuousOn
    norm_param_lt := fun v hv => hU _ (hσU hv)
    apply_eq := hσ
    cls_trans := fun v hv v' hv' v'' hv'' e e' he he' => by
      rw [hmul v hv v' hv' v'' hv'' e e' he he', map_mul]
    act_cls := fun v hv v' hv' e he => (htest v hv v' hv' e he).2.2
    exists_iso := fun γ v hv => (hex γ v hv).imp fun e he => ⟨he.1, by
      rw [he.2, ρ.symm_apply_apply]⟩
    eq_of_cls_eq := fun v hv v' hv' e e' he he' hc =>
      hinj v hv v' hv' e e' he he' (ρ.symm.injective hc)
    eventually_cls_eq := ?_
    exists_lift := fun B e₀ he₀ => hF.exists_lift_slice hf0 hN hdim hh H.test_subset hone hO h0O
      (hσd.continuousOn.continuousAt (c.isOpen_source.mem_nhds c.zero_mem)) hσ0 hliftd hlift0
      hliftS hretract B he₀ }, rfl⟩⟩
  intro v hv v' hv' p p' hp hp' m m' hm hm' e γ he hγ hl
  have hcarry := (htest v hv v' hv' γ hγ).1
  have hev : ∀ t ∈ T (cls _ _ γ), ∀ᶠ k in atTop, Carries h (e k) t.1 t.2.2 := fun t ht => by
    obtain ⟨h₁, -, h₂, h₃⟩ := hT _ t ht
    obtain ⟨y, hy, hyγ⟩ := hcarry t ht
    have hyE := h₃ (interior_subset (h₂ hy))
    rw [hh _ _ h₁, hh _ _ hyE] at hyγ
    have hV := image_corePoint_mem_nhds F (σ v') (isOpen_interior.mem_nhds (h₂ hy))
      (interior_subset.trans h₃)
    rw [hyγ] at hV
    obtain ⟨N, hN', hk⟩ := hl _ (corePoint_notMem_special F hN (σ v) h₁) _ hV
    filter_upwards [hk, hm.apply_corePoint, hm'.apply_corePoint] with k hk h₄ h₅
    obtain ⟨_, ⟨y', hy', rfl⟩, hyk⟩ := hk (mem_of_mem_nhds hN')
    refine ⟨y', interior_subset hy', ?_⟩
    have hy'E := h₃ (interior_subset hy')
    rw [hh _ _ h₁, hh _ _ hy'E, ← h₅ y' hy'E]
    refine hyk.trans ?_
    simp only [h₄ _ h₁]
  filter_upwards [(eventually_all_finset _).2 hev] with k hk
  exact congrArg ρ.symm ((htest _ (hp k) _ (hp' k) (e k) (he k)).2.1 _ hk)

/-- **Every stable curve is the centre of a chart of curves**, with the automorphism groups as
stabilisers, which has families and lifts them. -/
theorem exists_curveChart (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧ Nonempty (CurveChart c) := by
  obtain ⟨F, hN, k, h, Λ, U, H, hh, hU, f, P, r, hF, hf0, hdim⟩ := exists_modelSliceData hg C
  obtain ⟨c, h0, hcard, hfam, hlift, K, -⟩ :=
    exists_curveChart_of_isSliceData H hh hU hF hf0 hdim
  exact ⟨c, h0, hcard, hfam, hlift, ⟨K⟩⟩

end GromovWitten
