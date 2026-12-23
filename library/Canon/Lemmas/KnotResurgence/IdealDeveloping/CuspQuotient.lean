/-
A cusp torus as a quotient of the plane.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspCollar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Covering.Quotient

/-!
# A cusp torus as a quotient of the plane

Coordinates of the truncation triangles of a cusp modulo a discrete group, which agree at glued
points, separate the points of the torus and take every value, make the torus the quotient of the
plane by the group.

## Main results

* `TuraevViro.IdealDeveloping.exists_cuspQuotient`: the covering.
-/

noncomputable section

open Set Topology

namespace TuraevViro.IdealDeveloping

open GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The torus of a cusp from coordinates of its triangles.** -/
theorem exists_cuspQuotient (hI : ∀ t a, T.ideal t a) (h : T.Cusp) {Λ : AddSubgroup ℂ}
    [DiscreteTopology Λ] (Φ : T.Tet → Fin 4 → (Fin 4 → ℝ) → ℂ)
    (hcont : ∀ t a, T.cuspAt t a = h →
      ContinuousOn (Φ t a) {p | p ∈ truncatedTetrahedron (T.ideal t) ∧ p a = 2 / 3})
    (hsurj : ∀ w : ℂ, ∃ t a p, T.cuspAt t a = h ∧
      p ∈ {p | p ∈ truncatedTetrahedron (T.ideal t) ∧ p a = 2 / 3} ∧ w - Φ t a p ∈ Λ)
    (hstep : ∀ r s : Σ t : T.Tet, truncatedTetrahedron (T.ideal t),
      GlueStep T.side T.perm T.ideal r s → ∀ a b, (r.2 : Fin 4 → ℝ) a = 2 / 3 →
        (s.2 : Fin 4 → ℝ) b = 2 / 3 → T.cuspAt r.1 a = h → T.cuspAt s.1 b = h →
          Φ r.1 a r.2 - Φ s.1 b s.2 ∈ Λ)
    (hinj : ∀ (t t' : T.Tet) (a a' : Fin 4) (p : truncatedTetrahedron (T.ideal t))
      (p' : truncatedTetrahedron (T.ideal t')), (p : Fin 4 → ℝ) a = 2 / 3 →
      (p' : Fin 4 → ℝ) a' = 2 / 3 → T.cuspAt t a = h → T.cuspAt t' a' = h →
      Φ t' a' p' - Φ t a p ∈ Λ →
      T.homeo (Quot.mk _ ⟨t', p'⟩) = T.homeo (Quot.mk _ ⟨t, p⟩)) :
    ∃ q : C(ℂ, ↥(T.cuspTorus h)), IsCoveringMap q ∧ Function.Surjective q ∧
      (∀ w w', q w = q w' ↔ w - w' ∈ Λ) ∧
      ∀ t a (p : truncatedTetrahedron (T.ideal t)), T.cuspAt t a = h →
        (p : Fin 4 → ℝ) a = 2 / 3 → (q (Φ t a p) : M) = T.homeo (Quot.mk _ ⟨t, p⟩) := by
  classical
  have huniq : ∀ {t : T.Tet} (p : truncatedTetrahedron (T.ideal t)) {a b : Fin 4},
      (p : Fin 4 → ℝ) a = 2 / 3 → (p : Fin 4 → ℝ) b = 2 / 3 → a = b := fun p a b ha hb =>
    by_contra fun e => by
      have h1 : (p : Fin 4 → ℝ) a + (p : Fin 4 → ℝ) b ≤ ∑ x, (p : Fin 4 → ℝ) x :=
        (Finset.sum_pair e).ge.trans
          (Finset.sum_le_univ_sum_of_nonneg fun x => p.2.1.1 x)
      rw [p.2.1.2, ha, hb] at h1
      norm_num at h1
  have hwell : ∀ r s : Σ t : T.Tet, truncatedTetrahedron (T.ideal t),
      Relation.EqvGen (GlueStep T.side T.perm T.ideal) r s → ∀ a b,
        (r.2 : Fin 4 → ℝ) a = 2 / 3 → (s.2 : Fin 4 → ℝ) b = 2 / 3 →
        T.cuspAt r.1 a = h → T.cuspAt s.1 b = h → Φ r.1 a r.2 - Φ s.1 b s.2 ∈ Λ := by
    intro r s hrs
    induction hrs with
    | rel r s hst => exact hstep r s hst
    | refl r =>
      intro a b ha hb _ _
      obtain rfl := huniq r.2 ha hb
      simp
    | symm r s _ ih =>
      intro a b ha hb hca hcb
      simpa using Λ.neg_mem (ih b a hb ha hcb hca)
    | trans r s u hrs _ ih ih' =>
      intro a b ha hb hca hcb
      obtain ⟨d, hd, hcd⟩ := (glueStep_cusp_iff hrs h).1 ⟨a, ha, hca⟩
      simpa using Λ.add_mem (ih a d ha hd hca hcd) (ih' d b hd hb hcd hcb)
  -- the torus as a quotient of the triangles
  let mk : ℂ → ℂ ⧸ Λ := QuotientAddGroup.mk
  let I := {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h}
  let Tri : I → Type := fun i => {p : truncatedTetrahedron (T.ideal i.1.1) //
    (p : Fin 4 → ℝ) i.1.2 = 2 / 3}
  let incl : (Σ i : I, Tri i) → Σ t : T.Tet, truncatedTetrahedron (T.ideal t) :=
    fun y => ⟨y.1.1.1, y.2.1⟩
  have hincl : Continuous incl := continuous_sigma fun i =>
    (continuous_sigmaMk (σ := fun t : T.Tet => truncatedTetrahedron (T.ideal t))
      (i := i.1.1)).comp continuous_subtype_val
  have hcompact : CompactSpace (Σ i : I, Tri i) := by
    have : ∀ i, CompactSpace (Tri i) := fun i => by
      have : CompactSpace (truncatedTetrahedron (T.ideal i.1.1)) :=
        isCompact_iff_compactSpace.1 <| (isCompact_stdSimplex ℝ (Fin 4)).inter_right
          (show IsClosed {p : Fin 4 → ℝ | ∀ a, T.ideal i.1.1 a → p a ≤ 2 / 3} by
            simp only [Set.ofPred_forall]
            exact isClosed_iInter fun a => isClosed_iInter fun _ =>
              isClosed_le (continuous_apply a) continuous_const)
      exact isCompact_iff_compactSpace.1 (IsClosed.isCompact
        (isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const))
    infer_instance
  let π : (Σ i : I, Tri i) → ↥(T.cuspTorus h) := fun y => ⟨T.homeo (Quot.mk _ (incl y)),
    ⟨y.1.1.1, y.2.1, y.1.1.2, hI _ _, y.1.2, y.2.2, rfl⟩⟩
  have hπc : Continuous π :=
    (T.homeo.continuous.comp (continuous_quot_mk.comp hincl)).subtype_mk _
  have hπs : Function.Surjective π := fun ⟨y, t, p, a, _, hca, ha, e⟩ =>
    ⟨⟨⟨(t, a), hca⟩, ⟨p, ha⟩⟩, Subtype.ext e⟩
  have hπq : IsQuotientMap π := by
    refine isQuotientMap_iff_isClosed.2 ⟨hπs, fun s => ⟨fun hs => hs.preimage hπc, fun hs => ?_⟩⟩
    have hcl : IsCompact (incl '' (π ⁻¹' s)) := hs.isCompact.image hincl
    have e : (fun r : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) =>
        T.homeo (Quot.mk _ r)) ⁻¹' (Subtype.val '' s) = incl '' (π ⁻¹' s) := by
      ext r
      constructor
      · rintro ⟨y, hy, e⟩
        obtain ⟨a, ha, hca⟩ : r ∈ {p : Σ t : T.Tet, truncatedTetrahedron (T.ideal t) |
            ∃ a, (p.2 : Fin 4 → ℝ) a = 2 / 3 ∧ T.cuspAt p.1 a = h} :=
          (preimage_cuspTorus hI h).subset (show T.homeo (Quot.mk _ r) ∈ T.cuspTorus h by
            simp only at e; rw [← e]; exact y.2)
        refine ⟨⟨⟨(r.1, a), hca⟩, ⟨r.2, ha⟩⟩, ?_, rfl⟩
        show π _ ∈ s
        exact (show π ⟨⟨(r.1, a), hca⟩, ⟨r.2, ha⟩⟩ = y from Subtype.ext e.symm) ▸ hy
      · rintro ⟨y, hy, rfl⟩
        exact ⟨π y, hy, rfl⟩
    have hM : IsClosed (Subtype.val '' s) := by
      rw [← (isQuotientMap_homeo_mk T).isClosed_preimage, e]
      exact hcl.isClosed
    have := hM.preimage (continuous_subtype_val (p := fun y => y ∈ T.cuspTorus h))
    rwa [preimage_image_eq _ Subtype.val_injective] at this
  let Θ : (Σ i : I, Tri i) → ℂ ⧸ Λ := fun y => mk (Φ y.1.1.1 y.1.1.2 y.2.1)
  have hΘc : Continuous Θ := continuous_quot_mk.comp <| continuous_sigma fun i =>
    (hcont _ _ i.2).comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun p => ⟨p.1.2, p.2⟩
  have hiff : ∀ y y', π y = π y' ↔ Θ y = Θ y' := fun y y' => by
    simp only [Θ, mk, QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨fun e => hwell _ _ (Quot.eq.1 (T.homeo.injective (congrArg Subtype.val e))) _ _
      y.2.2 y'.2.2 y.1.2 y'.1.2, fun e => Subtype.ext ?_⟩
    exact hinj y'.1.1.1 y.1.1.1 y'.1.1.2 y.1.1.2 y'.2.1 y.2.1 y'.2.2 y.2.2 y'.1.2 y.1.2 e
  have hΘs : Function.Surjective Θ := fun v => by
    induction v using QuotientAddGroup.induction_on with
    | H w =>
      obtain ⟨t, a, p, hca, hp, hl⟩ := hsurj w
      exact ⟨⟨⟨(t, a), hca⟩, ⟨⟨p, hp.1⟩, hp.2⟩⟩, (QuotientAddGroup.eq_iff_sub_mem.2 hl).symm⟩
  let πm : C((Σ i : I, Tri i), ↥(T.cuspTorus h)) := ⟨π, hπc⟩
  have hπm : IsQuotientMap πm := hπq
  let ψ : C(↥(T.cuspTorus h), ℂ ⧸ Λ) :=
    hπm.lift ⟨Θ, hΘc⟩ fun y y' e => (hiff y y').1 e
  have hψ : ∀ y, ψ (π y) = Θ y := fun y =>
    congrFun (congrArg DFunLike.coe (hπm.lift_comp ⟨Θ, hΘc⟩ fun y y' e => (hiff y y').1 e)) y
  have hψb : Function.Bijective ψ := by
    refine ⟨fun u v e => ?_, fun v => ?_⟩
    · obtain ⟨y, rfl⟩ := hπs u
      obtain ⟨y', rfl⟩ := hπs v
      rw [hψ, hψ] at e
      exact (hiff y y').2 e
    · obtain ⟨y, rfl⟩ := hΘs v
      exact ⟨π y, hψ y⟩
  have hcT : CompactSpace ↥(T.cuspTorus h) := hπs.compactSpace hπc
  let Ψ : ↥(T.cuspTorus h) ≃ₜ ℂ ⧸ Λ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψb) ψ.continuous
  have hcov : IsCoveringMap mk :=
    (AddSubgroup.isAddQuotientCoveringMap Λ
      (isDiscrete_iff_discreteTopology.2 inferInstance)).isCoveringMap
  refine ⟨⟨Ψ.symm ∘ mk, Ψ.symm.continuous.comp continuous_quot_mk⟩,
    hcov.homeomorph_comp Ψ.symm, Ψ.symm.surjective.comp QuotientAddGroup.mk_surjective,
    fun w w' => ?_, fun t a p hca hp => ?_⟩
  · show Ψ.symm (mk w) = Ψ.symm (mk w') ↔ _
    rw [Ψ.symm.injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem]
  · let y : Σ i : I, Tri i := ⟨⟨(t, a), hca⟩, ⟨p, hp⟩⟩
    show ((Ψ.symm (Θ y) : ↥(T.cuspTorus h)) : M) = _
    rw [Ψ.symm_apply_eq.2 (hψ y).symm]

end TuraevViro.IdealDeveloping

end
