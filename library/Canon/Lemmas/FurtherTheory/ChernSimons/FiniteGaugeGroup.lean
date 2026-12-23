/-
Universal data of a finite gauge group with a prescribed cocycle.
-/
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.ChernSimons.Universal.FormDescent
import Canon.Lemmas.ChernSimons.Universal.LevelCochain
import Canon.Lemmas.ChernSimons.Universal.StableForm
import Canon.Lemmas.Topology.ClassifyingMap

/-!
# Universal data of a finite gauge group

The Lie algebra of a discrete group is zero, so its invariant forms and Chern–Weil forms vanish and
every smooth equivariant map pulls the universal connection back.  For a finite group `Γ` a cocycle
`α` on `BΓ` with values in `ℝ/ℤ` gives universal data: the level is the Bockstein class of `α`, and
the universal cochain is a real lift of the pullback of `α`.

## Main results

* `FurtherTheory.ChernSimons.FiniteGaugeGroup.subsingleton_model`: the model space of a discrete
  group is zero.
* `FurtherTheory.ChernSimons.FiniteGaugeGroup.chernWeilForm_eq_zero`: so is the Chern–Weil form of
  the universal data.
* `FurtherTheory.ChernSimons.FiniteGaugeGroup.exists_universalData`: universal data with the
  prescribed cocycle.
* `FurtherTheory.ChernSimons.FiniteGaugeGroup.coe_cochain_eq_pairing`: on a cycle their cochain has
  the value of `α`, whichever equivariant map is taken.
-/

open CategoryTheory Simplicial AlgebraicTopology Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ChernSimons.FiniteGaugeGroup

open _root_.ChernSimons

section Cochain

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {Y : Type} [TopologicalSpace Y] {A : Type} [AddCommGroup A] {k : ℕ}

/-- The value of a singular cochain, pulled back along a continuous map, on smooth chains. -/
abbrev pairing (I : ModelWithCorners ℝ E H) (γ : C(M, Y)) (α : singularCochain Y A k) :
    (Manifold.SmoothSimplex I M k →₀ ℤ) →ₗ[ℤ] A :=
  Finsupp.linearCombination ℤ fun σ => singularCochainMap ℤ A k γ α σ.toSingular

/-- A homomorphism of coefficients can be applied to the values of the cochain. -/
theorem map_pairing {B : Type} [AddCommGroup B] (f : A →+ B) (γ : C(M, Y))
    (α : singularCochain Y A k) (z : Manifold.SmoothSimplex I M k →₀ ℤ) :
    f (pairing I γ α z) = pairing I γ (fun σ => f (α σ)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ n =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_zsmul]
    rfl

/-- The coboundary of a cochain has on a chain the value of the cochain on its boundary. -/
theorem pairing_coboundary [IsManifold I ∞ M] (γ : C(M, Y)) (α : singularCochain Y A k)
    (z : Manifold.SmoothSimplex I M (k + 1) →₀ ℤ) :
    pairing I γ (singularCoboundary ℤ Y A k α) z =
      pairing I γ α (Manifold.chainBoundary k z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ n =>
    rw [← Finsupp.smul_single_one σ n, map_smul, map_smul, map_smul, Manifold.chainBoundary_single,
      map_sum, Finsupp.linearCombination_single, one_smul, singularCochainMap_singularCoboundary]
    simp [singularCoboundary, Manifold.SmoothSimplex.δ_toSingular]

/-- Homotopic maps pull a cocycle back to cochains with equal values on cycles. -/
theorem pairing_eq_of_homotopic [IsManifold I ∞ M] {γ γ' : C(M, Y)} (h : γ.Homotopic γ')
    (α : singularCocyclesB ℤ Y A (k + 1)) {z : Manifold.SmoothSimplex I M (k + 1) →₀ ℤ}
    (hz : Manifold.chainBoundary k z = 0) : pairing I γ α.1 z = pairing I γ' α.1 z := by
  obtain ⟨H⟩ := h
  obtain ⟨b, hb⟩ := singularCochainMap_sub_mem_singularCoboundaries ℤ A (k + 1) H α
  have h := pairing_coboundary (I := I) (ContinuousMap.id M) b z
  rw [hz, map_zero, hb] at h
  rw [← sub_eq_zero, ← h]
  simp [Finsupp.linearCombination_apply, smul_sub, Finsupp.sum_sub, singularCochainMap]

/-- Pulling back along a composite with a smooth map is pulling back on pushed chains. -/
theorem pairing_pushChain {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
    [ChartedSpace H' N] {f : M → N} (hf : ContMDiff I J ∞ f) (γ : C(N, Y))
    (α : singularCochain Y A k) (z : Manifold.SmoothSimplex I M k →₀ ℤ) :
    pairing J γ α (Manifold.pushChain hf k z) =
      pairing I (γ.comp ⟨f, hf.continuous⟩) α z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ n =>
    rw [Manifold.pushChain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    rfl

end Cochain

/-- The model space of a discrete group is zero. -/
theorem subsingleton_model {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace G] [ChartedSpace H G]
    [DiscreteTopology G] (g : G) : Subsingleton E := by
  by_contra h
  rw [not_subsingleton_iff_nontrivial] at h
  have ho : IsOpen ({chartAt H g g} : Set H) := by
    simpa using (chartAt H g).isOpen_image_of_subset_source (isOpen_discrete {g})
      (singleton_subset_iff.2 (mem_chart_source H g))
  have hs : I.symm ⁻¹' {chartAt H g g} ∩ range I = {I (chartAt H g g)} := by
    ext x
    constructor
    · rintro ⟨hx, y, rfl⟩
      rw [mem_preimage, I.left_inv, mem_singleton_iff] at hx
      rw [hx, mem_singleton_iff]
    · rintro rfl
      exact ⟨by simp, mem_range_self _⟩
  have ha := (I.uniqueDiffOn_preimage ho _ (hs ▸ mem_singleton _)).accPt
  rw [hs, accPt_principal_iff_nhdsWithin, sdiff_self, nhdsWithin_empty] at ha
  exact ha.ne rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- For a discrete group the Chern–Weil form of universal data is zero. -/
theorem chernWeilForm_eq_zero [DiscreteTopology G] (D : UniversalData I G ξ lam) :
    D.chernWeilForm = 0 := by
  have : Subsingleton E := subsingleton_model I (1 : G)
  have h0 : D.form = 0 := Subtype.ext (MultilinearMap.ext fun v => by
    rw [Subsingleton.elim (α := Fin 2 → E) v 0]
    exact D.form.1.map_zero)
  refine Universal.eq_of_pullback_proj_eq (I := I) D.isSmooth ?_
  have h := LieGroup.chernWeilForm_smul (J := D.IP) (0 : ℝ) D.form D.connection
  rw [zero_smul, zero_smul, ← h0] at h
  rw [D.pullback_chernWeilForm, h, Manifold.pullback_zero]

/-- A cocycle with values in `ℝ/ℤ` has a real lift, and the coboundary of the lift is an integral
cocycle: its negative is `c`. -/
theorem exists_lift {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (α : singularCocyclesB ℤ Y (AddCircle (1 : ℝ)) k) :
    ∃ (a : singularCochain Y ℝ k) (c : singularCocyclesB ℤ Y ℤ (k + 1)),
      (∀ σ, (a σ : AddCircle (1 : ℝ)) = α.1 σ) ∧
        ∀ τ, singularCoboundary ℤ Y ℝ k a τ = -(c.1 τ : ℝ) := by
  choose a ha using fun σ => QuotientAddGroup.mk_surjective (α.1 σ)
  have hint : ∀ τ, ∃ m : ℤ, singularCoboundary ℤ Y ℝ k a τ = -(m : ℝ) := fun τ => by
    have h0 : ((singularCoboundary ℤ Y ℝ k a τ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have h := congrFun (show singularCoboundary ℤ Y (AddCircle (1 : ℝ)) k α.1 = 0 from α.2) τ
      rw [singularCoboundary_apply_eq_sum] at h ⊢
      refine Eq.trans ?_ h
      show QuotientAddGroup.mk' _ _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, ← ha]; rfl
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
    exact ⟨-m, by simpa using hm.symm⟩
  choose c hc using hint
  refine ⟨a, ⟨c, mem_singularCocycles_iff.2 (funext fun τ => ?_)⟩, ha, hc⟩
  have h := congrFun (singularCoboundary_sq_apply ℤ Y ℝ k a) τ
  rw [funext hc, singularCoboundary_apply_eq_sum] at h
  rw [singularCoboundary_apply_eq_sum]
  have h' : (((∑ i : Fin (k + 1 + 2), ((-1) ^ (i : ℕ) : ℤ) •
      c ((TopCat.toSSet.obj (TopCat.of Y)).δ i τ) : ℤ)) : ℝ) = 0 := by
    push_cast
    simpa using h
  exact_mod_cast h'

variable (I) in
/-- **Universal data of a finite group.** For a finite group and a cocycle `α` on the classifying
space with values in `ℝ/ℤ` there are universal data, at a level that `α` determines, whose cochain
is modulo the integers the pullback of `α` along a classifying map. -/
theorem exists_universalData [Finite G] [T2Space G] (hξ : IsUniversalPrincipalBundle G ξ)
    (α : singularCocyclesB ℤ BG (AddCircle (1 : ℝ)) 3) :
    ∃ (lam : singularCohomologyB ℤ BG ℤ 4) (D : UniversalData I G ξ lam) (γ : C(D.B, BG)),
      (letI : MulAction G D.bundle.E :=
        MulAction.compHom D.bundle.E (MulEquiv.inv' G).toMonoidHom
       IsPrincipalBundle.IsClassifyingMap G ξ D.bundle.proj γ) ∧
      ∀ C, ((D.cochain C : ℝ) : AddCircle (1 : ℝ)) = pairing D.IB γ α.1 C := by
  obtain ⟨a, c, ha, hc⟩ := exists_lift α
  obtain ⟨lam, hlam⟩ : ∃ lam : singularCohomologyB ℤ BG ℤ 4, Submodule.Quotient.mk c = lam :=
    ⟨_, rfl⟩
  obtain ⟨D₁⟩ := Universal.nonempty_universalData I hξ lam
  obtain ⟨γ, hγ, -⟩ := D₁.cocycle_class
  refine ⟨lam, { D₁ with
    cocycle := ⟨Manifold.pulledCochain D₁.IB γ c.1, Manifold.pulledCochain_mem_smoothCocycles γ c⟩
    cocycle_class := ⟨γ, hγ, c, hlam, by
      show Manifold.pulledCochain D₁.IB γ c.1 - Manifold.pulledCochain D₁.IB γ c.1 ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _⟩
    cochain := (pairing D₁.IB γ a).toAddMonoidHom
    cochain_boundary := fun C => ?_ }, γ, hγ, fun C => ?_⟩
  · rw [chernWeilForm_eq_zero D₁, Manifold.chainIntegral_zero]
    refine (pairing_coboundary γ a C).symm.trans ?_
    rw [funext hc]
    exact (map_pairing (-Int.castAddHom ℝ) γ c.1 C).symm.trans (zero_sub _).symm
  · refine (map_pairing (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) γ a C).trans ?_
    exact congrArg (fun b => pairing D₁.IB γ b C) (funext ha)

/-- On a cycle the pullback of the cochain of such data, along any map of bases of a smooth
equivariant map, has the value of the cocycle under any classifying map. -/
theorem coe_cochain_eq_pairing {D : UniversalData I G ξ lam} {γ : C(D.B, BG)}
    (hγ : letI : MulAction G D.bundle.E :=
        MulAction.compHom D.bundle.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ D.bundle.proj γ)
    {α : singularCocyclesB ℤ BG (AddCircle (1 : ℝ)) 3}
    (hα : ∀ C, ((D.cochain C : ℝ) : AddCircle (1 : ℝ)) = pairing D.IB γ α.1 C)
    {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [NormalSpace X]
    [ParacompactSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X] {P : PrincipalBundle.{0} G X}
    {F : P.E → D.bundle.E} (hF : Continuous F) (hFG : ∀ (g : G) p, F (op g • p) = op g • F p)
    {f : X → D.B} (hf : ContMDiff IX D.IB ∞ f) (hfF : ∀ p, f (P.proj p) = D.bundle.proj (F p))
    {γX : C(X, BG)}
    (hγX : letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ P.proj γX)
    {z : Manifold.SmoothSimplex IX X 3 →₀ ℤ} (hz : Manifold.chainBoundary 2 z = 0) :
    ((D.cochain (Manifold.pushChain hf 3 z) : ℝ) : AddCircle (1 : ℝ)) = pairing IX γX α.1 z := by
  rw [hα, pairing_pushChain]
  let _ : MulAction G D.bundle.E := MulAction.compHom D.bundle.E (MulEquiv.inv' G).toMonoidHom
  let _ : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
  have h : IsPrincipalBundle.IsClassifyingMap G ξ P.proj (γ.comp ⟨f, hf.continuous⟩) :=
    hγ.comp P.isPrincipalBundle_inv ⟨F, hF⟩ (fun g q => hFG g⁻¹ q) ⟨f, hf.continuous⟩
      fun q => (hfF q).symm
  exact pairing_eq_of_homotopic (h.homotopic hγX) α hz

end FurtherTheory.ChernSimons.FiniteGaugeGroup
