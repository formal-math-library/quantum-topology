/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.BorelFrames

/-!
# Local sections of the bundle of frames of a twisting

A universal free space of a topological group has an equivariant map to Milnor's join, whose
projection has local sections.  So the projection from `EG × X` to `EG ×_G X` has local sections,
and so has the bundle of frames of a twisting over `EG ×_G X`.  Two of these sections differ locally
by a continuous family of unitary operators.

## Main results

* `Supplements.exists_localSection_borelBase`: local sections of `EG × X → EG ×_G X`.
* `Supplements.exists_localSection_borelProjection`: local sections of the bundle of frames.
* `Supplements.exists_borelAct_eq_near`: they differ by unitary operators.
-/

open Filter KTheory Set Topology TopGSpace

noncomputable section

namespace Supplements

section Orbits

variable {F : Type*} [Group F] {E B E' B' : Type*} [TopologicalSpace F] [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B'] [MulAction F E] [MulAction F E']
  [ContinuousSMul F E]

/-- **Orbit maps have local sections** when the space has an equivariant map to the total space of a
map with local sections and continuous differences. -/
theorem exists_localSection_of_equivariantMap {p : C(E, B)} (hp : IsOpenQuotientMap p)
    (horb : ∀ e e', p e = p e' ↔ ∃ g : F, g • e = e') {p' : C(E', B')} (hp' : IsSimplexTorsor F p')
    (hs : ∀ b : B', ∃ U : Set B', IsOpen U ∧ b ∈ U ∧ ∃ s : B' → E', ContinuousOn s U ∧
      ∀ b' ∈ U, p' (s b') = b') (f : C(E, E')) (hf : ∀ (g : F) e, f (g • e) = g • f e) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ s : B → E, ContinuousOn s U ∧ ∀ b' ∈ U, p (s b') = b' := by
  obtain ⟨d, hd⟩ := hp'.exists_difference
  have hff : ∀ {e e'}, p e = p e' → p' (f e) = p' (f e') := fun {e e'} h => by
    obtain ⟨g, rfl⟩ := (horb e e').1 h
    rw [hf, hp'.proj_smul]
  have huniq : ∀ {a c : F} {e : E'}, a • e = c • e → a = c := fun {a c e} h =>
    (inv_mul_eq_one.1 (hp'.free (c⁻¹ * a) e (by rw [mul_smul, h, inv_smul_smul]))).symm
  obtain ⟨r, hr⟩ := hp.surjective.hasRightInverse
  obtain ⟨U', hU', hb', s, hsc, hps⟩ := hs (p' (f (r b)))
  let U : Set B := p '' {e | p' (f e) ∈ U'}
  have hU : ∀ e, p e ∈ U ↔ p' (f e) ∈ U' := fun e =>
    ⟨fun ⟨e', he', h⟩ => hff h ▸ he', fun h => ⟨e, h, rfl⟩⟩
  have hUo : IsOpen U := hp.isOpenMap _ (hU'.preimage (p'.comp f).continuous)
  -- the point over the orbit whose image lies in the local section
  let m : {e // p' (f e) ∈ U'} → E := fun e => d ⟨(f e.1, s (p' (f e.1))), (hps _ e.2).symm⟩ • e.1
  have hm : Continuous m := by
    refine (d.continuous.comp (Continuous.subtype_mk ?_ _)).smul continuous_subtype_val
    refine (f.continuous.comp continuous_subtype_val).prodMk ?_
    exact hsc.comp_continuous (p'.continuous.comp (f.continuous.comp continuous_subtype_val))
      fun e => e.2
  have hmf : ∀ e, f (m e) = s (p' (f e.1)) := fun e =>
    (hf _ _).trans (hd ⟨(f e.1, s (p' (f e.1))), _⟩)
  have hpm : ∀ e, p (m e) = p e.1 := fun e => ((horb _ _).2 ⟨_, rfl⟩).symm
  have hmm : ∀ e e', p e.1 = p e'.1 → m e = m e' := fun e e' h => by
    obtain ⟨g, hg⟩ := (horb (m e) (m e')).1 (by rw [hpm, hpm, h])
    have h₁ : g • f (m e) = (1 : F) • f (m e) := by
      rw [← hf, hg, hmf, hmf, hff h, one_smul]
    rw [← hg, huniq h₁, one_smul]
  have hru : ∀ b' ∈ U, p' (f (r b')) ∈ U' := fun b' h => (hU _).1 (by rwa [hr])
  classical
  let S : B → E := fun b' => if h : b' ∈ U then m ⟨r b', hru b' h⟩ else r b
  have hS : ∀ e (h : p' (f e) ∈ U'), S (p e) = m ⟨e, h⟩ := fun e h =>
    (dif_pos ((hU e).2 h)).trans (hmm _ _ (hr _))
  refine ⟨U, hUo, ⟨r b, hb', hr b⟩, S, fun b' h => ContinuousAt.continuousWithinAt ?_,
    fun b' h => ?_⟩
  · obtain ⟨e, he, rfl⟩ := h
    have h₁ : ContinuousOn (S ∘ p) {e | p' (f e) ∈ U'} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hm.congr fun e' => (hS e'.1 e'.2).symm
    exact Tendsto.mono_left (tendsto_map'_iff.2 (h₁.continuousAt
      ((hU'.preimage (p'.comp f).continuous).mem_nhds he))) (hp.isOpenMap.nhds_le e)
  · obtain ⟨e, he, rfl⟩ := h
    rw [hS e he, hpm]

end Orbits

section Borel

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : TopGSpace G}

attribute [local instance] pointAction continuousSMul_point

/-- **The projection from `EG × X` to `EG ×_G X` has local sections.** -/
theorem exists_localSection_borelBase (hEG : IsUniversalFree G EG) (A : TopGSpace G)
    (b : (borelConstruction EG).obj A) : ∃ U : Set ((borelConstruction EG).obj A), IsOpen U ∧
      b ∈ U ∧ ∃ s : (borelConstruction EG).obj A → EG.obj.V × A.obj.V, ContinuousOn s U ∧
        ∀ b' ∈ U, borelBase EG A (s b') = b' := by
  obtain ⟨f, hf⟩ := exists_equivariantMap_milnorJoin hEG
  exact exists_localSection_of_equivariantMap (isOpenQuotientMap_diagonalOrbit EG A)
    (fun _ _ => borelBase_eq_iff EG A) isSimplexTorsor_milnorJoin exists_localSection_milnorJoin
    (f.comp ⟨Prod.fst, continuous_fst⟩) (fun g e => hf g e.1) b

end Borel

section Frames

/-- A family of unitary operators is continuous on a set when it is continuous at each vector. -/
theorem StrongUnitary.continuousOn_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Z : Type*} [TopologicalSpace Z] {u : Z → StrongUnitary H} {O : Set Z} :
    ContinuousOn u O ↔ ∀ x : H, ContinuousOn (fun z => ((u z).out : H →L[ℂ] H) x) O := by
  simp only [continuousOn_iff_continuous_domRestrict]
  exact StrongUnitary.continuous_iff

variable {G X H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  [IsTopologicalGroup G] {EG : TopGSpace G}

attribute [local instance] pointAction continuousSMul_point

/-- **The bundle of frames of a twisting has local sections** over the Borel construction. -/
theorem exists_localSection_borelProjection (hEG : IsUniversalFree G EG)
    (b : (borelConstruction EG).obj (gSpace G X continuous_smul)) :
    ∃ U : Set ((borelConstruction EG).obj (gSpace G X continuous_smul)), IsOpen U ∧ b ∈ U ∧
      ∃ s : (borelConstruction EG).obj (gSpace G X continuous_smul) →
          (borelConstruction EG).obj (gSpace G P τ.continuous_smul), ContinuousOn s U ∧
        ∀ b' ∈ U, borelProjection τ EG (s b') = b' := by
  obtain ⟨U, hU, hb, t, ht, hbt⟩ := exists_localSection_borelBase hEG (gSpace G X continuous_smul) b
  obtain ⟨V, hV, hx, σ, hσ, hσp⟩ := τ.exists_section (t b).2
  have ht₂ : ContinuousOn (fun b => ((t b).2 : X)) U := continuous_snd.comp_continuousOn ht
  refine ⟨U ∩ (fun b => ((t b).2 : X)) ⁻¹' V, ht₂.isOpen_inter_preimage hU hV, ⟨hb, hx⟩,
    fun b => borelBase EG (gSpace G P τ.continuous_smul) ((t b).1, σ (t b).2), ?_, fun b' hb' => ?_⟩
  · refine (borelBase EG _).continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact (continuous_fst.comp_continuousOn ht).mono inter_subset_left
    · exact hσ.comp (ht₂.mono inter_subset_left) fun b hb => hb.2
  · refine Eq.trans ?_ (hbt b' hb'.1)
    exact congrArg (Quot.mk _) (Prod.ext rfl (hσp _ hb'.2))

/-- **Two families of frames over the same points differ locally** by a continuous family of unitary
operators. -/
theorem exists_borelAct_eq_near (hEG : IsUniversalFree G EG) {Z : Type} [TopologicalSpace Z]
    {s s' : Z → (borelConstruction EG).obj (gSpace G P τ.continuous_smul)} {O : Set Z}
    (hO : IsOpen O) (hs : ContinuousOn s O) (hs' : ContinuousOn s' O)
    (h : ∀ z ∈ O, borelProjection τ EG (s z) = borelProjection τ EG (s' z)) {z₀ : Z}
    (hz₀ : z₀ ∈ O) :
    ∃ N : Set Z, IsOpen N ∧ z₀ ∈ N ∧ N ⊆ O ∧ ∃ u : Z → StrongUnitary H, ContinuousOn u N ∧
      ∀ z ∈ N, borelAct τ EG (s z, u z) = s' z := by
  have hloc : ∀ {s : Z → (borelConstruction EG).obj (gSpace G P τ.continuous_smul)},
      ContinuousOn s O → ∃ N : Set Z, IsOpen N ∧ z₀ ∈ N ∧ N ⊆ O ∧ ∃ t : Z → EG.obj.V × P,
        ContinuousOn t N ∧
          ∀ z ∈ N, borelBase EG (gSpace G P τ.continuous_smul) (t z) = s z := fun {s} hs => by
    obtain ⟨U, hU, hb, t, ht, hbt⟩ :=
      exists_localSection_borelBase hEG (gSpace G P τ.continuous_smul) (s z₀)
    exact ⟨O ∩ s ⁻¹' U, hs.isOpen_inter_preimage hO hU, ⟨hz₀, hb⟩, inter_subset_left, t ∘ s,
      ht.comp (hs.mono inter_subset_left) fun z hz => hz.2, fun z hz => hbt _ hz.2⟩
  obtain ⟨N, hN, hzN, hNO, t, ht, hbt⟩ := hloc hs
  obtain ⟨N', hN', hzN', -, t', ht', hbt'⟩ := hloc hs'
  -- bring both families to the same points of `EG`
  obtain ⟨d, hd⟩ := (isSimplexTorsor_borelBase hEG (gSpace G X continuous_smul)).exists_difference
  let π : C(EG.obj.V × P, EG.obj.V × X) := .prodMap (.id _) ⟨τ.proj, τ.continuous_proj⟩
  have hπ : ∀ z ∈ N ∩ N', borelBase EG (gSpace G X continuous_smul) (π (t z)) =
      borelBase EG (gSpace G X continuous_smul) (π (t' z)) := fun z hz => by
    have h₁ := h z (hNO hz.1)
    rwa [← hbt z hz.1, ← hbt' z hz.2] at h₁
  classical
  let g : Z → G := fun z => if hz : z ∈ N ∩ N' then d ⟨(π (t z), π (t' z)), hπ z hz⟩ else 1
  have hg : ∀ z (hz : z ∈ N ∩ N'), g z = d ⟨(π (t z), π (t' z)), hπ z hz⟩ := fun z hz => dif_pos hz
  have hgπ : ∀ z ∈ N ∩ N', g z • π (t z) = π (t' z) := fun z hz => by
    rw [hg z hz]
    exact hd ⟨(π (t z), π (t' z)), hπ z hz⟩
  have hgc : ContinuousOn g (N ∩ N') := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun z : ↥(N ∩ N') => d ⟨(π (t z), π (t' z)), hπ z z.2⟩) ?_
      fun z => (hg z z.2).symm
    refine d.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (π.continuous.comp (ht.comp_continuous continuous_subtype_val fun z => z.2.1)).prodMk
      (π.continuous.comp (ht'.comp_continuous continuous_subtype_val fun z => z.2.2))
  obtain ⟨O', hO', hzO', hO'N, u, hu, hut⟩ := τ.exists_act_lift_near (hN.inter hN')
    (f := fun z => (t' z).2) (g := fun z => g z • (t z).2)
    (continuous_snd.comp_continuousOn (ht'.mono inter_subset_right))
    (τ.continuous_smul.comp_continuousOn
      (hgc.prodMk (continuous_snd.comp_continuousOn (ht.mono inter_subset_left))))
    (fun z hz => ((τ.proj_smul _ _).trans (congrArg Prod.snd (hgπ z hz))).symm) ⟨hzN, hzN'⟩
  refine ⟨O', hO', hzO', fun z hz => hNO (hO'N hz).1, fun z => StrongUnitary.mk (u z),
    StrongUnitary.continuousOn_iff.2 hu, fun z hz => ?_⟩
  have hz' := hO'N hz
  have e₁ : borelBase EG (gSpace G P τ.continuous_smul) (g z • t z) = s z :=
    ((borelBase_eq_iff _ _).2 ⟨_, rfl⟩).symm.trans (hbt z hz'.1)
  have e₂ : g z • (t z).1 = (t' z).1 := congrArg Prod.fst (hgπ z hz')
  refine (congrArg (fun w => borelAct τ EG (w, StrongUnitary.mk (u z))) e₁.symm).trans ?_
  exact (congrArg (Quot.mk _) (Prod.ext e₂ (hut z hz))).trans (hbt' z hz'.2)

end Frames

end Supplements
