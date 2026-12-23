/-
Smooth maps of principal bundles from their values on sections.
-/
import Canon.Lemmas.Gauge.SectionCoordinate

/-!
# Maps of principal bundles from sections

Let `s a` and `t a` be smooth sections of two principal bundles over the members of a family of open
sets.  If the sections `t a` differ as the sections `s a` do, there is exactly one equivariant map
that takes `s a` to `t a`, and it is smooth.

## Main definition

* `PrincipalBundle.IsMapOver`: a smooth map of principal bundles over a part of the base.

## Main results

* `PrincipalBundle.exists_isMapOver`: the map exists.
* `PrincipalBundle.IsMapOver.eqOn`: it is determined by one value in every fibre.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe u u'

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {P : PrincipalBundle.{u} G M} [ChartedSpace H₁ P.E]
  [IsManifold I₁ ∞ P.E]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {Q : PrincipalBundle.{u'} G M} [ChartedSpace H₂ Q.E]
  [IsManifold I₂ ∞ Q.E]

variable (I₁ I₂) in
/-- A smooth map of principal bundles over the subset `U` of the base: it covers the identity of `U`
and commutes with the action of the group. -/
structure IsMapOver (φ : P.E → Q.E) (U : Set M) : Prop where
  /-- The map is smooth over `U`. -/
  contMDiffOn : ContMDiffOn I₁ I₂ ∞ φ (P.proj ⁻¹' U)
  /-- The map covers the identity of `U`. -/
  proj_eq : ∀ p, P.proj p ∈ U → Q.proj (φ p) = P.proj p
  /-- The map is equivariant. -/
  map_smul : ∀ p, P.proj p ∈ U → ∀ g : G, φ (op g • p) = op g • φ p

/-- Smooth sections `t a` of the bundle `Q` that differ as the sections `s a` of the bundle `P` do
are their images under a map of principal bundles. -/
theorem exists_isMapOver (hP : P.IsSmooth IM I I₁) (hQ : Q.IsSmooth IM I I₂) {κ : Type*}
    {V : κ → Set M} (hV : ∀ a, IsOpen (V a)) {s : κ → M → P.E} {t : κ → M → Q.E}
    (hs : ∀ a, ContMDiffOn IM I₁ ∞ (s a) (V a)) (hsp : ∀ a, ∀ x ∈ V a, P.proj (s a x) = x)
    (ht : ∀ a, ContMDiffOn IM I₂ ∞ (t a) (V a)) (htp : ∀ a, ∀ x ∈ V a, Q.proj (t a x) = x)
    (h : ∀ a b, ∀ x ∈ V a ∩ V b, ∀ g : G, s b x = op g • s a x → t b x = op g • t a x) :
    ∃ φ : P.E → Q.E, IsMapOver I₁ I₂ φ (⋃ a, V a) ∧ ∀ a, ∀ x ∈ V a, φ (s a x) = t a x := by
  choose τ hτ hτs using fun a => exists_contMDiffOn_coord hP (hV a) (hs a) (hsp a)
  have hc (p : P.E) : ∃ q : Q.E, ∀ a, P.proj p ∈ V a → q = op (τ a p) • t a (P.proj p) := by
    by_cases hp : ∃ a, P.proj p ∈ V a
    · obtain ⟨a, ha⟩ := hp
      refine ⟨op (τ a p) • t a (P.proj p), fun b hb => ?_⟩
      obtain ⟨g, hg⟩ := P.exists_smul_eq ((hsp a _ ha).trans (hsp b _ hb).symm)
      rw [h a b _ ⟨ha, hb⟩ g hg.symm, smul_smul, ← op_mul, ← (hτs a p ha (g * τ b p)).1]
      rw [op_mul, mul_smul, hg, (hτs b p hb _).2 rfl]
    · exact ⟨(Q.surjective_proj (P.proj p)).choose, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose φ hφ using hc
  refine ⟨φ, ⟨fun p hp => ?_, fun p hp => ?_, fun p hp g => ?_⟩, fun a x hx => ?_⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    have hU := ((hV a).preimage P.continuous_proj).mem_nhds ha
    have h1 : ContMDiffAt I₁ I₂ ∞ (fun q => op (τ a q) • t a (P.proj q)) p :=
      hQ.contMDiff_smul.contMDiffAt.comp p ((((ht a).contMDiffAt ((hV a).mem_nhds ha)).comp p
        hP.contMDiff_proj.contMDiffAt).prodMk ((hτ a).contMDiffAt hU))
    refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hU] with q hq
    exact hφ q a hq
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    rw [hφ p a ha, Q.proj_smul, htp a _ ha]
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    have ha' : P.proj (op g • p) ∈ V a := by rwa [P.proj_smul]
    have h1 : τ a p * g = τ a (op g • p) := by
      rw [← hτs a _ ha', P.proj_smul, op_mul, mul_smul, (hτs a p ha _).2 rfl]
    rw [hφ p a ha, hφ _ a ha', P.proj_smul, ← h1, op_mul, mul_smul]
  · have ha : P.proj (s a x) ∈ V a := by rwa [hsp a x hx]
    have h1 : 1 = τ a (s a x) := by rw [← hτs a _ ha, hsp a x hx, op_one, one_smul]
    rw [hφ _ a ha, ← h1, hsp a x hx, op_one, one_smul]

omit [IsManifold IM ∞ M] [IsManifold I₁ ∞ P.E] [IsManifold I₂ ∞ Q.E] [LieGroup I ∞ G] in
/-- Two maps of principal bundles that agree at a point of every fibre are equal. -/
theorem IsMapOver.eqOn {φ ψ : P.E → Q.E} {U : Set M} (hφ : IsMapOver I₁ I₂ φ U)
    (hψ : IsMapOver I₁ I₂ ψ U) (h : ∀ x ∈ U, ∃ p, P.proj p = x ∧ φ p = ψ p) :
    EqOn φ ψ (P.proj ⁻¹' U) := by
  intro p hp
  obtain ⟨q, hq, hqe⟩ := h _ hp
  obtain ⟨g, hg⟩ := P.exists_smul_eq hq
  rw [← hg, hφ.map_smul q (hq ▸ hp), hψ.map_smul q (hq ▸ hp), hqe]

end PrincipalBundle
