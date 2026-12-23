/-
Forgetting a marked point on the Hodge bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Homotopy
import Canon.Lemmas.GromovWitten.Forget.NearLimit
import Canon.Lemmas.GromovWitten.Hodge.Forget
import Canon.Lemmas.GromovWitten.Hodge.PullbackLimit
import Canon.Lemmas.GromovWitten.Hodge.SmoothLimit
import Canon.Lemmas.GromovWitten.Orbibundle.Extension

/-!
# Forgetting a marked point on the Hodge bundles

Restriction of regular differentials to the stabilised curve is a continuous map from the total
space of the Hodge bundle with `n + 1` marked points to that with `n`, an isomorphism on fibres.

## Main definitions

* `GromovWitten.forgetTotal`: the map of total spaces.

## Main results

* `GromovWitten.continuous_forgetTotal`.
-/

open Filter Function Set Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten

open CurveBundle

variable {g n : ℕ} (hg : 2 < 2 * g + n)

include hg in
/-- Every stable curve has a stabilisation, with a map that exhibits it. -/
theorem exists_isStabilisationMap (C' : StableNodalCurve g (n + 1)) :
    ∃ (C : StableNodalCurve g n) (i : C.carrier → C'.carrier), IsStabilisationMap C' C i :=
  exists_isStabilisation hg C'

/-- **Forgetting the last marked point** on the total spaces of the Hodge bundles: a differential is
restricted to the stabilised curve. -/
def forgetTotal : (hodgeBundle g (n + 1)).Total → (hodgeBundle g n).Total :=
  Quotient.lift (fun p => Total.mk (V := hodgeBundle g n)
      (forgetForms (exists_isStabilisationMap hg p.1).choose_spec.choose_spec p.2)) fun p q h => by
    obtain ⟨e, he, h⟩ := h
    obtain ⟨f, hf, hfi⟩ := (exists_isStabilisationMap hg p.1).choose_spec.choose_spec
      |>.exists_isNodalIso (exists_isStabilisationMap hg q.1).choose_spec.choose_spec he
    exact Total.mk_eq_mk_iff.2 ⟨f, hf, by
      rw [← h]
      exact (forgetForms_regularMap _ _ he hf hfi p.2).symm⟩

variable {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n} {i : C.carrier → C'.carrier}

/-- It may be read on any stabilisation. -/
theorem forgetTotal_mk (hi : IsStabilisationMap C' C i) (θ : regularOneForms C'.node) :
    forgetTotal hg (Total.mk (V := hodgeBundle g (n + 1)) θ) =
      Total.mk (V := hodgeBundle g n) (forgetForms hi θ) := by
  obtain ⟨f, hf, hfi⟩ := (exists_isStabilisationMap hg C').choose_spec.choose_spec
    |>.exists_isNodalIso hi (isNodalIso_refl C')
  refine Total.mk_eq_mk_iff.2 ⟨f, hf, ?_⟩
  refine (forgetForms_regularMap _ hi (isNodalIso_refl C') hf hfi θ).symm.trans ?_
  exact congrArg _ ((hodgeBundle g (n + 1)).map_refl C' θ)

/-- It lies over the map which forgets the last marked point. -/
theorem proj_forgetTotal (x : (hodgeBundle g (n + 1)).Total) :
    (forgetTotal hg x).proj = forgetClass hg x.proj := by
  obtain ⟨C', θ, rfl⟩ := Total.exists_mk x
  obtain ⟨C, i, hi⟩ := exists_isStabilisationMap hg C'
  rw [forgetTotal_mk hg hi θ]
  exact (forgetClass_eq hg ⟨i, hi⟩).symm

/-- It is compatible with the scalars. -/
theorem forgetTotal_smul (t : ℂ) (x : (hodgeBundle g (n + 1)).Total) :
    forgetTotal hg (t • x) = t • forgetTotal hg x := by
  obtain ⟨C', θ, rfl⟩ := Total.exists_mk x
  obtain ⟨C, i, hi⟩ := exists_isStabilisationMap hg C'
  rw [forgetTotal_mk hg hi θ]
  exact (forgetTotal_mk hg hi (t • θ)).trans (congrArg _ (map_smul (forgetForms hi) t θ))

/-- Only zero differentials are restricted to zero. -/
theorem forgetTotal_mem_range_zeroSection {x : (hodgeBundle g (n + 1)).Total}
    (hx : forgetTotal hg x ∈ range (hodgeBundle g n).zeroSection) :
    x ∈ range (hodgeBundle g (n + 1)).zeroSection := by
  obtain ⟨C', θ, rfl⟩ := Total.exists_mk x
  obtain ⟨C, i, hi⟩ := exists_isStabilisationMap hg C'
  rw [forgetTotal_mk hg hi θ] at hx
  exact Total.mk_mem_range_zeroSection.2
    ((forgetForms hi).map_eq_zero_iff.1 (Total.mk_mem_range_zeroSection.1 hx))

/-- **Forgetting the last marked point is continuous** on the Hodge bundles. -/
theorem continuous_forgetTotal : Continuous (forgetTotal hg) := by
  have := t2Space g n
  have : T2Space (hodgeBundle g n).Total :=
    ((hodgeBundle g n).orbibundle (fun _ => one_pos) hg).t2Space
  have : LocallyCompactSpace (hodgeBundle g n).Total :=
    ((hodgeBundle g n).orbibundle (fun _ => one_pos) hg).locallyCompactSpace
  refine continuous_hodgeBundle_of_smooth fun {C' D' h'} θ θ₀ H' hs hθ => ?_
  obtain ⟨C, i, hi⟩ := exists_isStabilisationMap hg C'
  choose D d hd0 hdm _ using fun k => exists_forget_smooth hg (hs k)
  let e : ∀ k, Biholomorph (D k).carrier (D' k).carrier := fun k => biholSymm (d k)
  have he : ∀ k, Sym2.map (e k).toEquiv '' (D k).nodePairs = (D' k).nodePairs := fun k => by
    rw [nodePairs_eq_empty (hd0 k), nodePairs_eq_empty (hs k), image_empty]
  have hem : ∀ k j, (D' k).mark (Fin.castSucc j) = (e k).toEquiv ((D k).mark j) := fun k j =>
    (((d k).toEquiv.symm_apply_eq).2 (hdm k j)).symm
  have hst : ∀ k, IsStabilisationMap (D' k) (D k) (e k).toEquiv := fun k =>
    ⟨(e k).mdifferentiable_toFun, (biholHomeomorph (e k)).isOpenEmbedding,
      .inl ⟨(e k).toEquiv.surjective, (he k).symm, hem k⟩⟩
  obtain ⟨φ, hφ, h, H₁, H₂, -⟩ := exists_isNearLimit_forget hg hi e he hem H'.tendsto_mk
  -- the given maps and the new ones differ by an automorphism, along a subsequence
  have hrefl := fun k => isNodalIso_refl (D' k)
  obtain ⟨ψ, hψ, γ, hγ, hl⟩ := (H'.comp hφ).exists_subseq H₁ _ fun k => hrefl (φ k)
  obtain ⟨χ, hχ, hl'⟩ := ((H'.comp hφ).comp hψ).exists_subseq_symm (H₁.comp hψ)
    (fun k => hrefl (φ (ψ k))) hγ hl
  have hψχ : StrictMono fun k => ψ (χ k) := hψ.comp hχ
  have h1 := (H₁.comp hψχ).tendsToForm_regularMap (fun k => hrefl (φ (ψ (χ k)))) hγ
    (hl.comp_strictMono hχ) hl' (hθ.comp_tendsto H'.isCurveLimit (hφ.comp hψχ).tendsto_atTop)
  have h2 := tendsToForm_of_isPullbackAt (H₂.comp hψχ).isCurveLimit (finite_range _) hi.1 hi.2.1
    (fun k => (e _).mdifferentiable_toFun) (fun k => (biholHomeomorph (e _)).isOpenEmbedding)
    (fun k x => ((e (φ (ψ (χ k)))).toEquiv.apply_symm_apply (h (ψ (χ k)) (i x))).symm) h1
    (η := fun k => forgetForms (hst (φ (ψ (χ k)))) _) (η₀ := forgetForms hi _)
    (fun x _ => .of_forall fun k => isPullbackAt_forgetForms (hst _) _ fun hb =>
      let ⟨_, hz, _⟩ := mem_branchSet_iff.1 hb
      (nodePairs_eq_empty (hs _)).subset hz)
    fun x hx => isPullbackAt_forgetForms hi _ fun hb => hx (range_specialPoint C' ▸ .inl hb)
  have hmk : ∀ {A B : StableNodalCurve g (n + 1)} {f : Biholomorph A.carrier B.carrier}
      (hf : IsNodalIso A B f) (η : regularOneForms A.node),
      Total.mk (V := hodgeBundle g (n + 1)) (regularMap f hf η) = Total.mk η := fun hf η =>
    (Total.mk_eq_mk_iff.2 ⟨_, hf, rfl⟩).symm
  have h3 := (H₂.comp hψχ).tendsto_total_mk h2
  rw [← forgetTotal_mk hg hi, hmk] at h3
  exact ⟨fun k => φ (ψ (χ k)), h3.congr fun k => by rw [← forgetTotal_mk hg (hst _), hmk]⟩

end GromovWitten
