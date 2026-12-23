/-
The characters of centralisers are the invariant sums of characters of the torus.
-/
import Canon.Lemmas.Lie.CompactStrata.DominantWeights
import Canon.Lemmas.Lie.CompactStrata.WeightVectors
import Canon.Lemmas.WittenVolume.Differential

/-!
# Invariant sums of characters are characters

Let `x` be a point of the coordinates of the torus and `K` the component of the centraliser of
its torus point.  A weight `y` dominant for the roots of `K` is, by an element of the Weyl group,
a translate of the highest weight of a representation of `G`, so it is a weight of that
representation, killed by the positive root vectors of `K` as `y` is longest.  The subspace it
generates is a representation of `K` whose other dominant weights are shorter.  By induction on
the norm every invariant sum of characters of the torus is a virtual character of `K`.

## Main results

* `LieStrata.IsCompactFrame.mem_torusCharacters`: the statement above.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι : Type*} [Fintype ι]

/-- The function on the coordinates of the torus of a finite sum of weights. -/
def weightSum (g : (ι → ℤ) →₀ ℤ) (z : ι → ℝ) : ℂ :=
  g.sum fun c a => (a : ℂ) * weightCharacter c z

/-- The function of a difference. -/
theorem weightSum_sub (g g' : (ι → ℤ) →₀ ℤ) (z : ι → ℝ) :
    weightSum (g - g') z = weightSum g z - weightSum g' z :=
  Finsupp.sum_sub_index fun c a a' => by push_cast; ring

/-- The function of a multiple. -/
theorem weightSum_smul (a : ℤ) (g : (ι → ℤ) →₀ ℤ) (z : ι → ℝ) :
    weightSum (a • g) z = (a : ℂ) * weightSum g z := by
  rw [weightSum, weightSum, Finsupp.sum_smul_index' (fun c => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [smul_eq_mul]
  push_cast
  ring

/-- The function of the multiset of the values of a finite family. -/
theorem weightSum_sum_single {d : ℕ} (w : Fin d → ι → ℤ) (z : ι → ℝ) :
    weightSum (∑ i, Finsupp.single (w i) 1) z = ∑ i, weightCharacter (w i) z := by
  rw [weightSum, ← Finsupp.sum_finsetSum_index (fun c => by simp)
    fun c a a' => by push_cast; ring]
  simp

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H} {k : ℕ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}

/-- A weight vector in the span of independent weight vectors has the weight of one of them. -/
theorem exists_weight_eq_of_mem_span {d : ℕ} {vs : Fin d → Fin k → ℂ} {ws : Fin d → ι → ℤ}
    (hind : LinearIndependent ℂ vs)
    (hws : ∀ i, IsWeightVector b ρ (fun j => (ws i j : ℂ)) (vs i)) {c : ι → ℤ} {w : Fin k → ℂ}
    (hw : IsWeightVector b ρ (fun j => (c j : ℂ)) w) (hmem : w ∈ Submodule.span ℂ (Set.range vs))
    (h0 : w ≠ 0) : ∃ i, ws i = c := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact h0 (by simp [h])
  refine ⟨i, funext fun j => ?_⟩
  have h1 := hw j
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hws _ j, Finset.smul_sum, smul_smul] at h1
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
  simp only [← sub_smul] at h1
  have h2 := Fintype.linearIndependent_iff.1 hind _ h1 i
  have h3 : (ws i j : ℂ) = c j := mul_left_cancel₀ hi (by linear_combination h2)
  exact_mod_cast h3

/-- Adding an element of the root lattice moves the weight. -/
theorem shiftWeight_intCast (y δ : ι → ℤ) :
    shiftWeight b (fun j => (y j : ℂ)) δ = fun j => ((y + rootWeight b δ) j : ℂ) := by
  funext j
  simp [shiftWeight, rootWeight]

namespace IsCompactFrame

variable [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] {n : Type*} [Fintype n]
  [DecidableEq n] {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {τ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame G φ b τ)

/-- A torus point as an element of the component of the centraliser of a torus point. -/
def componentPoint (x z : ι → ℝ) : centralizerComponent φ τ (torusPoint b φ x) :=
  ⟨torusPoint b φ z, hF.torusPoint_mem_centralizerComponent x z⟩

/-- The restrictions to the torus of the virtual characters of a component. -/
def torusCharacters (x : ι → ℝ) : AddSubgroup ((ι → ℝ) → ℂ) :=
  AddSubgroup.closure {f | ∃ (d : ℕ)
    (θ : centralizerComponent φ τ (torusPoint b φ x) →* Matrix (Fin d) (Fin d) ℂ),
    Continuous θ ∧ f = fun z => Matrix.trace (θ (hF.componentPoint x z))}

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The exponential of a torus direction acts on a weight vector by its character. -/
theorem mulVec_torusPoint {π : G →* Matrix (Fin k) (Fin k) ℂ}
    (hexp : ∀ w (hw : τ w = w), π ⟨exp (φ w), hF.exp_mem hw⟩ = exp (ρ w))
    {c : ι → ℤ} {v : Fin k → ℂ} (hv : IsWeightVector b ρ (fun j => (c j : ℂ)) v) (z : ι → ℝ) :
    π ⟨torusPoint b φ z, hF.torusPoint_mem z⟩ *ᵥ v = weightCharacter c z • v := by
  set y := (((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b z with hy
  have h1 : (⟨torusPoint b φ z, hF.torusPoint_mem z⟩ : G) =
      ⟨exp (φ y), hF.exp_mem (hF.conj_smul_cartanVec _ z)⟩ :=
    Subtype.ext (congrArg exp (torusDir_eq z))
  rw [h1, hexp _ (hF.conj_smul_cartanVec _ z)]
  refine Matrix.exp_mulVec_of_mulVec_eq_smul ?_
  have h2 : ∀ j, ρ (b.h j) *ᵥ v = (c j : ℂ) • v := hv
  simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, map_sum, map_smul,
    Matrix.sum_mulVec, Matrix.smul_mulVec, h2, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [weightForm_apply]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The element of `W` of an element of a component carries the character to itself. -/
theorem trace_componentPoint_apply {x : ι → ℝ} {d : ℕ}
    (θ : centralizerComponent φ τ (torusPoint b φ x) →* Matrix (Fin d) (Fin d) ℂ)
    {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ hF.alcoveSystem.stabilizerGroup x) (z : ι → ℝ) :
    Matrix.trace (θ (hF.componentPoint x (A z))) = Matrix.trace (θ (hF.componentPoint x z)) := by
  obtain ⟨q, hq, hqA⟩ := hF.exists_mem_centralizerComponent_of_mem_stabilizerGroup hA
  have hqG := hF.centralizerComponent_le _ hq
  set Q : centralizerComponent φ τ (torusPoint b φ x) := ⟨q, hq⟩
  set Q' : centralizerComponent φ τ (torusPoint b φ x) :=
    ⟨q.adjugate, hF.adjugate_mem_centralizerComponent hq⟩
  have h1 : hF.componentPoint x (A z) = Q * hF.componentPoint x z * Q' :=
    Subtype.ext (hF.conj_torusPoint hqG hqA z).symm
  have h2 : Q' * Q = 1 := Subtype.ext (hF.adjugate_mul hqG)
  rw [h1, map_mul, map_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, h2, map_one,
    Matrix.one_mul]

/-- An invariant sum of weights has equal coefficients on an orbit. -/
theorem apply_eq_of_weightSum_invariant {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : A ∈ hF.alcoveSystem.weyl) {g : (ι → ℤ) →₀ ℤ}
    (hg : ∀ z, weightSum g (A z) = weightSum g z) {c d : ι → ℤ}
    (hd : weightForm d = (weightForm c).comp A.toLinearMap) : g d = g c := by
  choose σ hσ using fun c => hF.exists_weight_comp hA c
  have hinj : Function.Injective σ := fun c c' h => weightForm_injective (LinearMap.ext fun z => by
    have h1 := LinearMap.congr_fun ((hσ c).symm.trans ((congrArg weightForm h).trans (hσ c')))
      (A.symm z)
    simpa using h1)
  have heq : Finsupp.mapDomain σ g = g := eq_of_weightCharacter_sum_eq fun z => by
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring]
    refine Eq.trans ?_ (hg z)
    refine Finsupp.sum_congr fun c _ => ?_
    rw [weightCharacter, weightCharacter, hσ]
    rfl
  rw [show d = σ c from weightForm_injective (hd.trans (hσ c).symm)]
  conv_lhs => rw [← heq]
  rw [Finsupp.mapDomain_apply hinj]

omit [DecidableEq ι] [IsKilling ℂ L] in
/-- **The representation of a component generated by a highest weight vector.** -/
theorem exists_subrepresentation {x u : ι → ℝ} (hu : ∀ α ∈ rootForms b, α u ≠ 0)
    {π : G →* Matrix (Fin k) (Fin k) ℂ} (hπ : Continuous π)
    (hρ : ∀ a c, ρ ⁅a, c⁆ = ρ a * ρ c - ρ c * ρ a)
    (hexp : ∀ w (hw : τ w = w), π ⟨exp (φ w), hF.exp_mem hw⟩ = exp (ρ w))
    {y : ι → ℤ} {v : Fin k → ℂ} (hv : IsWeightVector b ρ (fun j => (y j : ℂ)) v) (hv0 : v ≠ 0)
    (hkill : ∀ β ∈ integralRoots b x, 0 < rootHeight b u β →
      ∀ e ∈ b.weightSpace β, ρ e *ᵥ v = 0) :
    ∃ (d : ℕ) (θ : centralizerComponent φ τ (torusPoint b φ x) →* Matrix (Fin d) (Fin d) ℂ)
      (vs : Fin d → Fin k → ℂ) (ws : Fin d → ι → ℤ) (i₀ : Fin d), Continuous θ ∧
      LinearIndependent ℂ vs ∧ ws i₀ = y ∧
      (∀ i, IsWeightVector b ρ (fun j => (ws i j : ℂ)) (vs i)) ∧
      (∀ i, i ≠ i₀ → ∃ δ ∈ AddSubmonoid.closure
        {β | β ∈ integralRoots b x ∧ rootHeight b u β < 0}, δ ≠ 0 ∧ ws i = y + rootWeight b δ) ∧
      (∀ z, Matrix.trace (θ (hF.componentPoint x z)) = ∑ i, weightCharacter (ws i) z) ∧
      ∀ β, (β = 0 ∨ β ∈ integralRoots b x) → ∀ e ∈ b.weightSpace β, ∀ i,
        ρ e *ᵥ vs i ∈ Submodule.span ℂ (Set.range vs) := by
  classical
  obtain ⟨T, hvT, hT, hTst⟩ := exists_cyclic_submodule hρ (rootHeight b u)
    (fun β hβ => hu _ (rootForm_mem_rootForms_of_mem hβ))
    (fun β hβ γ hγ => add_mem_integralRoots hβ hγ) hv hkill
  obtain ⟨B, hBT, hvB, hTB, hBind⟩ := exists_linearIndepOn_id_extension
    (K := ℂ) (s := {v}) (LinearIndepOn.singleton (v := id) (i := v) hv0) (Set.singleton_subset_iff.2 hvT)
  have : Fintype B := hBind.setFinite.fintype
  let e := (Fintype.equivFin B).symm
  let vs : Fin (Fintype.card B) → Fin k → ℂ := fun i => e i
  have hind : LinearIndependent ℂ vs := hBind.linearIndependent.comp e e.injective
  have hrange : Set.range vs = B := by
    ext w
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hw => ⟨e.symm ⟨w, hw⟩, by simp [vs]⟩⟩
  set i₀ := e.symm ⟨v, hvB rfl⟩ with hi₀
  have hvi₀ : vs i₀ = v := by simp [vs, hi₀]
  have hchoice : ∀ i, ∃ c : ι → ℤ, IsWeightVector b ρ (fun j => (c j : ℂ)) (vs i) ∧
      (i = i₀ → c = y) ∧ (i ≠ i₀ → ∃ δ ∈ AddSubmonoid.closure
        {β | β ∈ integralRoots b x ∧ rootHeight b u β < 0}, δ ≠ 0 ∧ c = y + rootWeight b δ) := by
    intro i
    by_cases hi : i = i₀
    · exact ⟨y, by rwa [hi, hvi₀], fun _ => rfl, fun h => absurd hi h⟩
    · rcases hT _ (hBT (e i).2) with h | ⟨δ, hδ, hδu, hw⟩
      · exact absurd (hind.injective (h.trans hvi₀.symm)) hi
      · refine ⟨y + rootWeight b δ, ?_, fun h => absurd h hi, fun _ => ⟨δ, hδ, ?_, rfl⟩⟩
        · rwa [shiftWeight_intCast] at hw
        · rintro rfl
          simp at hδu
  choose ws hws hws₀ hws₁ using hchoice
  set U := Submodule.span ℂ (Set.range vs) with hU
  have hUT : U = Submodule.span ℂ T := by
    rw [hU, hrange]
    exact le_antisymm (Submodule.span_mono hBT) (Submodule.span_le.2 hTB)
  -- the subspace is stable under the component
  have hUy : ∀ a : L, Commute (torusPoint b φ x) (φ a) → ∀ w ∈ U, ρ a *ᵥ w ∈ U := by
    intro a ha w hw
    have ha' := hF.mem_biSup_weightSpace_of_commute ha
    rw [iSup_subtype'] at ha'
    clear ha
    induction ha' using Submodule.iSup_induction' with
    | mem β a ha =>
      rw [hUT] at hw ⊢
      rcases eq_or_ne (β : ι → ℤ) 0 with h0 | h0
      · exact hTst _ (Or.inl h0) a ha w hw
      by_cases hb : b.weightSpace β = ⊥
      · rw [(Submodule.eq_bot_iff _).1 hb a ha, map_zero, Matrix.zero_mulVec]
        exact zero_mem _
      · exact hTst _ (Or.inr ⟨h0, hb, β.2⟩) a ha w hw
    | zero => rw [map_zero, Matrix.zero_mulVec]; exact zero_mem _
    | add a a' _ _ h h' => rw [map_add, Matrix.add_mulVec]; exact add_mem h h'
  set K := centralizerComponent φ τ (torusPoint b φ x)
  let incl : K →* G := Submonoid.inclusion (hF.centralizerComponent_le _)
  let S : Submonoid (Matrix n n ℂ) :=
    { carrier := {g | ∃ hg : g ∈ G, ∀ w ∈ U, π ⟨g, hg⟩ *ᵥ w ∈ U}
      one_mem' := ⟨one_mem G, fun w hw => by
        rw [show (⟨1, one_mem G⟩ : G) = 1 from rfl, map_one, Matrix.one_mulVec]
        exact hw⟩
      mul_mem' := by
        rintro g g' ⟨hg, h⟩ ⟨hg', h'⟩
        refine ⟨mul_mem hg hg', fun w hw => ?_⟩
        rw [show (⟨g * g', mul_mem hg hg'⟩ : G) = ⟨g, hg⟩ * ⟨g', hg'⟩ from rfl, map_mul,
          ← Matrix.mulVec_mulVec]
        exact h _ (h' w hw) }
  have hScl : IsClosed (S : Set (Matrix n n ℂ)) := by
    have h : (S : Set (Matrix n n ℂ)) =
        Subtype.val '' (⋂ w ∈ U, (fun g : G => π g *ᵥ w) ⁻¹' (U : Set (Fin k → ℂ))) := by
      ext g
      simp only [Set.mem_image, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun ⟨hg, h⟩ => ⟨⟨g, hg⟩, h, rfl⟩, fun ⟨g', h, hg'⟩ => hg' ▸ ⟨g'.2, h⟩⟩
    rw [h]
    exact hF.isCompactForm.isCompact.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_biInter fun w _ => U.closed_of_finiteDimensional.preimage
        (hπ.matrix_mulVec continuous_const))
  have hKS : K ≤ S := by
    refine Submonoid.topologicalClosure_minimal _ ((Submonoid.closure_le).2 ?_) hScl
    rintro _ ⟨a, ha, hc, rfl⟩
    refine ⟨hF.exp_mem ha, fun w hw => ?_⟩
    rw [hexp a ha]
    exact WittenVolume.exp_mulVec_mem (hUy a hc) hw
  have hstab : ∀ g : K, ∀ w ∈ U, (π (incl g)).mulVecLin w ∈ U := fun g w hw => by
    obtain ⟨hg, h⟩ := hKS g.2
    exact h w hw
  let bas : Module.Basis (Fin (Fintype.card B)) ℂ U := Module.Basis.span hind
  have hbas : ∀ i, (bas i : Fin k → ℂ) = vs i := fun i =>
    Module.Basis.coe_span_apply hind i
  let θ : K →* Matrix (Fin (Fintype.card B)) (Fin (Fintype.card B)) ℂ :=
    { toFun := fun g => LinearMap.toMatrix bas bas ((π (incl g)).mulVecLin.restrict (hstab g))
      map_one' := by
        refine Eq.trans (congrArg _ ?_) (LinearMap.toMatrix_one bas)
        ext w
        simp [LinearMap.restrict_apply]
      map_mul' := fun g g' => by
        refine Eq.trans (congrArg _ ?_) (LinearMap.toMatrix_mul bas _ _)
        ext w
        simp [LinearMap.restrict_apply, Matrix.mulVec_mulVec] }
  have hθc : Continuous θ := continuous_matrix fun i j => by
    have hl : Continuous fun w : U => bas.repr w i :=
      (bas.coord i).continuous_of_finiteDimensional
    refine (hl.comp (((hπ.comp (continuous_inclusion
      (hF.centralizerComponent_le _))).matrix_mulVec
        (continuous_const (y := (bas j : Fin k → ℂ)))).subtype_mk fun g => ?_)).congr fun g => ?_
    · exact hstab g _ (bas j).2
    · simp only [θ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply, Function.comp_apply,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply]
      rfl
  refine ⟨_, θ, vs, ws, i₀, hθc, hind, hws₀ i₀ rfl, hws, hws₁, fun z => ?_, fun β hβ a ha i => ?_⟩
  · simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [θ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply]
    have h1 : (π (incl (hF.componentPoint x z))).mulVecLin.restrict
        (hstab (hF.componentPoint x z)) (bas i) = weightCharacter (ws i) z • bas i := by
      refine Subtype.ext ?_
      rw [Submodule.coe_smul, hbas, LinearMap.restrict_apply]
      show π (incl (hF.componentPoint x z)) *ᵥ (bas i : Fin k → ℂ) = _
      rw [hbas]
      exact hF.mulVec_torusPoint hexp (hws i) z
    rw [h1, map_smul, Finsupp.smul_apply, bas.repr_self, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
  · rw [← hU, hUT]
    refine hTst β hβ a ha _ ?_
    rw [← hUT]
    exact Submodule.subset_span ⟨i, rfl⟩

include hF in
/-- **A representation of the group in which a given weight is longest.** -/
theorem exists_representation_longest (y : ι → ℤ) :
    ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ) (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
      (v : Fin k → ℂ), Continuous π ∧ (∀ a c, ρ ⁅a, c⁆ = ρ a * ρ c - ρ c * ρ a) ∧
      (∀ w (hw : τ w = w), π ⟨exp (φ w), hF.exp_mem hw⟩ = exp (ρ w)) ∧
      IsWeightVector b ρ (fun j => (y j : ℂ)) v ∧ v ≠ 0 ∧
      ∀ (β : ι → ℤ), b.weightSpace β ≠ ⊥ → ∀ a ∈ b.weightSpace β, ρ a *ᵥ v ≠ 0 →
        hF.weightNorm (y + rootWeight b β) ≤ hF.weightNorm y := by
  classical
  obtain ⟨u, hu⟩ := hF.alcoveSystem.exists_simple_eq fun _ => 1
  have hu' : ∀ α ∈ rootForms b, α u ≠ 0 := fun α hα =>
    hF.alcoveSystem.apply_ne_zero_of_pos (fun i => by rw [hu]; norm_num) hα
  have hheight : ∀ β : ι → ℤ, rootHeight b u β = ∑ i, (β i : ℝ) := fun β => by
    have h1 : β = ∑ i, β i • (Pi.single i 1 : ι → ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul, rootHeight_apply,
      show rootForm b (Pi.single i 1) u = hF.alcoveSystem.simple i u from rfl, hu, mul_one]
  obtain ⟨A, hA, lam, hlam, hdom⟩ := hF.exists_isDominantAt 0 u y
  have hA' : A ∈ hF.alcoveSystem.weyl := hF.alcoveSystem.stabilizerGroup_le 0 hA
  have hnat : ∀ j, 0 ≤ lam j := fun j => by
    have hj : (Pi.single j 1 : ι → ℤ) ∈ integralRoots b 0 :=
      ⟨by simp, (Submodule.ne_bot_iff _).2 ⟨_, b.e_mem_weightSpace j, (b.sl2 j).e_ne_zero⟩,
        0, by simp⟩
    have h := hdom _ hj (by
      rw [show rootForm b (Pi.single j 1) u = hF.alcoveSystem.simple j u from rfl, hu]
      exact one_pos)
    rw [show hF.alcoveSystem.coroot (rootForm b (Pi.single j 1)) = Pi.single j 1 from
      hF.alcoveSystem.coroot_simple j, weightForm_single] at h
    exact_mod_cast h
  obtain ⟨k, ρ, v, hv0, hρ, hv, hkill⟩ := exists_highest_matrix b fun j => (lam j).toNat
  have hv' : IsWeightVector b ρ (fun j => (lam j : ℂ)) v := fun j => by
    have hj : ((lam j).toNat : ℂ) = (lam j : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (hnat j)
    have h2 := hv j
    simp only [hj] at h2
    exact h2
  have hG := hF.isCompactForm
  have := hG.simplyConnectedSpace
  obtain ⟨ψ, hψ⟩ := hG.exists_clm ρ
  obtain ⟨π, hπ, hπexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv ψ
    fun X hX Y hY => by
      obtain ⟨a, -, rfl⟩ := (hF.mem_lieAlgebra X).1 hX
      obtain ⟨c, -, rfl⟩ := (hF.mem_lieAlgebra Y).1 hY
      rw [← hG.map_lie, hψ, hψ, hψ, hρ]
  have hexp : ∀ w (hw : τ w = w), π ⟨exp (φ w), hF.exp_mem hw⟩ = exp (ρ w) := fun w hw => by
    have h := hπexp (φ w) ((hF.mem_lieAlgebra _).2 ⟨w, hw, rfl⟩) 1
    simp only [one_smul, hψ] at h
    exact h
  have hpos : ∀ β ∈ integralRoots b 0, 0 < rootHeight b u β → 0 ≤ β := fun β hβ h => by
    rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot hβ.2.1 with h' | h'
    · exact h'
    · rw [hheight] at h
      exact absurd h (not_lt.2 (Finset.sum_nonpos fun i _ => by exact_mod_cast h' i))
  obtain ⟨d, θ, vs, ws, i₀, -, hind, hws₀, hws, hws₁, htr, hst⟩ :=
    hF.exists_subrepresentation hu' hπ hρ hexp hv' hv0
      fun β hβ h e he => hkill β (hpos β hβ h) hβ.1 e he
  set g : (ι → ℤ) →₀ ℤ := ∑ i, Finsupp.single (ws i) 1 with hg
  have hgapp : ∀ c, g c = ((Finset.univ.filter fun i => ws i = c).card : ℤ) := fun c => by
    rw [hg, Finsupp.finsetSum_apply, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
  have hginv : ∀ A' ∈ hF.alcoveSystem.stabilizerGroup 0, ∀ z,
      weightSum g (A' z) = weightSum g z := fun A' hA' z => by
    rw [hg, weightSum_sum_single, weightSum_sum_single, ← htr, ← htr,
      hF.trace_componentPoint_apply θ hA']
  have hlamy : weightForm y = (weightForm lam).comp A.symm.toLinearMap :=
    LinearMap.ext fun z => by simp [hlam]
  -- `y` is a weight
  obtain ⟨i₁, hi₁⟩ : ∃ i, ws i = y := by
    have h := hF.apply_eq_of_weightSum_invariant (g := g)
      (A := A.symm) (inv_mem hA') (hginv _ (inv_mem hA)) hlamy
    rw [hgapp, hgapp] at h
    have h2 : 0 < (Finset.univ.filter fun i => ws i = lam).card :=
      Finset.card_pos.2 ⟨i₀, by simp [hws₀]⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.1
      (show 0 < (Finset.univ.filter fun i => ws i = y).card by omega)
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  -- the weights are at most as long as `y`
  have hbound : ∀ i, hF.weightNorm (ws i) ≤ hF.weightNorm y := by
    intro i
    rw [← (hF.weightNorm_comp hA' hlam).2]
    obtain ⟨B, hB, c, hc, hcdom⟩ := hF.exists_isDominantAt 0 u (ws i)
    have hB' := hF.alcoveSystem.stabilizerGroup_le 0 hB
    rw [← (hF.weightNorm_comp hB' hc).2]
    have h := hF.apply_eq_of_weightSum_invariant hB' (hginv _ hB) hc
    rw [hgapp, hgapp] at h
    have h2 : 0 < (Finset.univ.filter fun i' => ws i' = ws i).card :=
      Finset.card_pos.2 ⟨i, by simp⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.1
      (show 0 < (Finset.univ.filter fun i' => ws i' = c).card by omega)
    have hj' : ws j = c := (Finset.mem_filter.1 hj).2
    rcases eq_or_ne j i₀ with rfl | hne
    · rw [← hj', hws₀]
    · obtain ⟨δ, hδ, hδ0, hδw⟩ := hws₁ j hne
      rw [← hj', hδw] at hcdom ⊢
      exact (hF.weightNorm_lt_of_isDominantAt hcdom hδ hδ0).le
  refine ⟨k, π, ρ, vs i₁, hπ, hρ, hexp, hi₁ ▸ hws i₁, hind.ne_zero i₁, fun β hβ a ha hne => ?_⟩
  have hw : IsWeightVector b ρ (fun j => ((y + rootWeight b β) j : ℂ)) (ρ a *ᵥ vs i₁) := by
    rw [← shiftWeight_intCast]
    exact (hi₁ ▸ hws i₁ : IsWeightVector b ρ (fun j => (y j : ℂ)) (vs i₁)).map hρ ha
  have hmem : ρ a *ᵥ vs i₁ ∈ Submodule.span ℂ (Set.range vs) := by
    rcases eq_or_ne β 0 with h0 | h0
    · exact hst β (Or.inl h0) a ha i₁
    · exact hst β (Or.inr ⟨h0, hβ, 0, by simp⟩) a ha i₁
  obtain ⟨i, hi⟩ := exists_weight_eq_of_mem_span hind hws hw hmem hne
  exact hi ▸ hbound i

/-- **A virtual character with a given longest weight.** -/
theorem exists_character_of_isDominantAt {x u : ι → ℝ} (hu : ∀ α ∈ rootForms b, α u ≠ 0)
    {y : ι → ℤ} (hy : hF.IsDominantAt x u y) :
    ∃ m : (ι → ℤ) →₀ ℤ, (fun z => weightSum m z) ∈ hF.torusCharacters x ∧ m y = 1 ∧
      (∀ A ∈ hF.alcoveSystem.stabilizerGroup x, ∀ z, weightSum m (A z) = weightSum m z) ∧
      ∀ c, m c ≠ 0 → hF.weightNorm c < hF.weightNorm y ∨ (hF.weightNorm c = hF.weightNorm y ∧
        ∃ A ∈ hF.alcoveSystem.stabilizerGroup x,
          weightForm c = (weightForm y).comp A.toLinearMap) := by
  classical
  obtain ⟨k, π, ρ, v, hπ, hρ, hexp, hv, hv0, hlong⟩ := hF.exists_representation_longest y
  obtain ⟨d, θ, vs, ws, i₀, hθ, -, hws₀, -, hws₁, htr, -⟩ :=
    hF.exists_subrepresentation (x := x) hu hπ hρ hexp hv hv0 fun β hβ h e he => by
      by_contra hne
      exact absurd (hlong β hβ.2.1 e he hne)
        (not_le.2 (hF.weightNorm_lt_add_rootWeight hy hβ h))
  set m : (ι → ℤ) →₀ ℤ := ∑ i, Finsupp.single (ws i) 1 with hm
  have hfun : (fun z => weightSum m z) = fun z => Matrix.trace (θ (hF.componentPoint x z)) :=
    funext fun z => by rw [hm, weightSum_sum_single, htr]
  have hinv : ∀ A ∈ hF.alcoveSystem.stabilizerGroup x, ∀ z,
      weightSum m (A z) = weightSum m z := fun A hA z => by
    rw [congrFun hfun (A z), congrFun hfun z, hF.trace_componentPoint_apply θ hA]
  have hmapp : ∀ c, m c = ((Finset.univ.filter fun i => ws i = c).card : ℤ) := fun c => by
    rw [hm, Finsupp.finsetSum_apply, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
  refine ⟨m, AddSubgroup.subset_closure ⟨d, θ, hθ, hfun⟩, ?_, hinv, fun c hc => ?_⟩
  · rw [hmapp, show (Finset.univ.filter fun i => ws i = y) = {i₀} from ?_]
    · simp
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ hws₀⟩
    by_contra hne
    obtain ⟨δ, -, hδ0, hδw⟩ := hws₁ i hne
    rw [hδw, add_eq_left] at h
    refine hδ0 (rootForm_injective (b := b) ?_)
    rw [← weightForm_rootWeight, ← weightForm_rootWeight, h]
    ext z
    simp [weightForm_apply, rootWeight]
  · obtain ⟨B, hB, c', hc', hdom⟩ := hF.exists_isDominantAt x u c
    have hB' := hF.alcoveSystem.stabilizerGroup_le x hB
    have hN := (hF.weightNorm_comp hB' hc').2
    have h := hF.apply_eq_of_weightSum_invariant hB' (hinv _ hB) hc'
    have hne : m c' ≠ 0 := by rwa [h]
    rw [hmapp] at hne
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 (by exact_mod_cast hne :
      (Finset.univ.filter fun i => ws i = c').card ≠ 0)
    have hj' : ws j = c' := (Finset.mem_filter.1 hj).2
    rcases eq_or_ne j i₀ with rfl | hji
    · right
      rw [hws₀] at hj'
      subst hj'
      exact ⟨hN.symm, B.symm, inv_mem hB, LinearMap.ext fun z => by simp [hc']⟩
    · left
      obtain ⟨δ, hδ, hδ0, hδw⟩ := hws₁ j hji
      rw [← hj', hδw] at hdom hN
      rw [← hN]
      exact hF.weightNorm_lt_of_isDominantAt hdom hδ hδ0

/-- **Every invariant sum of characters of the torus is a virtual character of the component.** -/
theorem mem_torusCharacters (x : ι → ℝ) {g : (ι → ℤ) →₀ ℤ}
    (hg : ∀ A ∈ hF.alcoveSystem.stabilizerGroup x, ∀ z, weightSum g (A z) = weightSum g z) :
    (fun z => weightSum g z) ∈ hF.torusCharacters x := by
  classical
  obtain ⟨u, hu₁⟩ := hF.alcoveSystem.exists_simple_eq fun _ => 1
  have hu : ∀ α ∈ rootForms b, α u ≠ 0 := fun α hα =>
    hF.alcoveSystem.apply_ne_zero_of_pos (fun i => by rw [hu₁]; norm_num) hα
  -- the weights that are in the support or shorter than one in it
  have hfin : ∀ g : (ι → ℤ) →₀ ℤ, {c | c ∈ g.support ∨
      ∃ c' ∈ g.support, hF.weightNorm c < hF.weightNorm c'}.Finite := fun g =>
    (g.support.finite_toSet.union
      (g.support.finite_toSet.biUnion fun c' _ => hF.finite_weightNorm_le (hF.weightNorm c'))).subset
      fun c hc => hc.imp id fun ⟨c', hc', h⟩ => Set.mem_biUnion hc' h.le
  induction hN : (hfin g).toFinset.card using Nat.strong_induction_on generalizing g with
  | _ N ih =>
    rcases g.support.eq_empty_or_nonempty with h0 | hne
    · rw [Finsupp.support_eq_empty.1 h0,
        show (fun z => weightSum (0 : (ι → ℤ) →₀ ℤ) z) = 0 from funext fun z => by simp [weightSum]]
      exact zero_mem _
    obtain ⟨c, hc, hmax⟩ := g.support.exists_max_image hF.weightNorm hne
    obtain ⟨A, hA, y, hy, hdom⟩ := hF.exists_isDominantAt x u c
    have hA' := hF.alcoveSystem.stabilizerGroup_le x hA
    have hgy : g y = g c := hF.apply_eq_of_weightSum_invariant hA' (hg A hA) hy
    have hyN : hF.weightNorm y = hF.weightNorm c := (hF.weightNorm_comp hA' hy).2
    have hys : y ∈ g.support := by
      rw [Finsupp.mem_support_iff, hgy]
      exact Finsupp.mem_support_iff.1 hc
    obtain ⟨m, hm, hmy, hminv, hmsupp⟩ := hF.exists_character_of_isDominantAt hu hdom
    set g' := g - g y • m with hg'
    have hg'inv : ∀ A ∈ hF.alcoveSystem.stabilizerGroup x, ∀ z,
        weightSum g' (A z) = weightSum g' z := fun A hA z => by
      rw [hg', weightSum_sub, weightSum_sub, weightSum_smul, weightSum_smul, hg A hA, hminv A hA]
    have hsupp : ∀ d ∈ g'.support, d ≠ y ∧ hF.weightNorm d ≤ hF.weightNorm y ∧
        (d ∈ g.support ∨ hF.weightNorm d < hF.weightNorm y) := by
      intro d hd
      rw [Finsupp.mem_support_iff, hg', Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hd
      refine ⟨fun h => hd (by rw [h, hmy, mul_one, sub_self]), ?_⟩
      by_cases hdg : d ∈ g.support
      · exact ⟨(hmax d hdg).trans_eq hyN.symm, Or.inl hdg⟩
      rw [Finsupp.notMem_support_iff.1 hdg] at hd
      rcases hmsupp d (fun h => hd (by rw [h, mul_zero, sub_zero])) with h | ⟨h, B, hB, hBd⟩
      · exact ⟨h.le, Or.inr h⟩
      · have h1 := hF.apply_eq_of_weightSum_invariant (hF.alcoveSystem.stabilizerGroup_le x hB)
          (hg B hB) hBd
        exact absurd (h1.trans hgy ▸ Finsupp.notMem_support_iff.1 hdg)
          (Finsupp.mem_support_iff.1 hc)
    have hlt : (hfin g').toFinset.card < N := by
      rw [← hN]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨y, ?_, ?_⟩)
      · intro d hd
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hd ⊢
        rcases hd with hd | ⟨d', hd', hdd'⟩
        · exact (hsupp d hd).2.2.imp id fun h => ⟨y, hys, h⟩
        · exact Or.inr ⟨y, hys, hdd'.trans_le (hsupp d' hd').2.1⟩
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact Or.inl hys
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt]
        exact ⟨fun h => (hsupp y h).1 rfl, fun d hd => (hsupp d hd).2.1⟩
    have h1 := ih _ hlt hg'inv rfl
    have h2 : (fun z => weightSum g z) = (fun z => weightSum g' z) + g y • fun z => weightSum m z :=
      funext fun z => by
        simp only [hg', Pi.add_apply, weightSum_sub, weightSum_smul, zsmul_eq_mul, Pi.mul_apply,
          Pi.intCast_apply]
        ring
    rw [h2]
    exact add_mem h1 (zsmul_mem hm _)

end IsCompactFrame

end LieStrata
