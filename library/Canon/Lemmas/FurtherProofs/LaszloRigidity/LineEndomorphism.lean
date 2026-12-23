/-
Endomorphisms of monomial flat bundles with the polar parts of a line.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusPair
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Modification
import Canon.Lemmas.FurtherProofs.LaszloRigidity.PermutedFunctions
import Canon.Lemmas.FurtherProofs.LaszloSection.Periods

/-!
# Endomorphisms that obstruct a line

The entries of an endomorphism of a monomial flat bundle are functions on the half-plane that the
surface group permutes, up to phases.  If they have the polar parts of a line they are constant on
the diagonal, and the phases of the others are among finitely many.

## Main results

* `LaszloRigidity.isPermutedSystem_entry`: the entries of an endomorphism.
* `LaszloRigidity.exists_finite_hasNoLineEndomorphism`: for general monomial representations no
  endomorphism obstructs the lines.
-/

open Complex Set Filter Topology Metric FlatConnection Matrix QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open FurtherProofs.LaszloSection LaszloRoute
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace LaszloRigidity

/-- Near every point of the half-plane the other points are off the orbit of `i`. -/
theorem eventually_mem_offMarked {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
    (h : IsProperCocompact ι) (hfree : ∀ γ, moebius (ι γ) I = I → γ = 1) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : ∀ᶠ w in 𝓝[≠] z, w ∈ offMarked ι := by
  by_cases hn : ∃ γ, moebius (ι γ) z = I
  · obtain ⟨γ, hγ⟩ := hn
    obtain ⟨r, hr⟩ := (eventually_isMarkedDisc h hfree).exists
    have h1 := tendsto_moebius_nhdsNE (ι γ) hz
    rw [hγ] at h1
    have h2 : ∀ᶠ w in 𝓝[≠] I, w ∈ offMarked ι := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds I hr.pos), self_mem_nhdsWithin]
        with w hw hw' using hr.sdiff_subset ⟨hw, hw'⟩
    filter_upwards [h1.eventually h2, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)]
      with w hw hwU
    have h3 := moebius_mem_offMarked γ⁻¹ hw
    rwa [map_inv, moebius_inv_moebius _ hwU] at h3
  · exact nhdsWithin_le_nhds ((isOpen_offMarked h).mem_nhds ⟨hz, not_exists.1 hn⟩)

variable {g N : ℕ} {p : {p : Fin N × Fin N // p.1 ≠ p.2}}

/-- The bound for the order of an entry of a polar part of the line with the root `p`. -/
def lineOrder (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (r c : Fin N) : ℤ :=
  -((if r = p.1.1 then 1 else 0) + if c = p.1.2 then 1 else 0)

/-- The entries of a polar part. -/
theorem IsLinePolar.exists_eq {X : ℂ → Matrix (Fin N) (Fin N) ℂ} (h : IsLinePolar p X)
    (r c : Fin N) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), X s r c = s ^ lineOrder p r c * G s := by
  obtain ⟨a, y, Z, hZ, hX⟩ := h
  obtain ⟨⟨i, k⟩, hik⟩ := p
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), X s r c = Z s r c +
      ((if r = i then if c = k then a * s ^ (-2 : ℤ) else 0 else 0) +
        s⁻¹ * ((if r = i then y k c else 0) - if c = k then y r i else 0)) := by
    filter_upwards [hX] with s hs
    rw [← hs]
    simp [Matrix.single_apply, Matrix.mul_apply, eq_comm, ite_and, Finset.sum_ite_irrel]
  have h2 := hZ r c
  have key : ∀ G : ℂ → ℂ, AnalyticAt ℂ G 0 → (∀ s, s ≠ 0 → Z s r c +
      ((if r = i then if c = k then a * s ^ (-2 : ℤ) else 0 else 0) +
        s⁻¹ * ((if r = i then y k c else 0) - if c = k then y r i else 0)) =
          s ^ lineOrder ⟨(i, k), hik⟩ r c * G s) → ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), X s r c = s ^ lineOrder ⟨(i, k), hik⟩ r c * G s := fun G hG he =>
    ⟨G, hG, by filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0 using hs.trans (he s hs0)⟩
  by_cases hr : r = i <;> by_cases hc : c = k
  · refine key (fun s => s ^ 2 * Z s r c + (a + s * (y k c - y r i))) (by fun_prop) fun s hs => ?_
    simp [hr, hc, lineOrder]
    field_simp
  · refine key (fun s => s * Z s r c + y k c) (by fun_prop) fun s hs => ?_
    simp [hr, hc, lineOrder]
    field_simp
  · refine key (fun s => s * Z s r c - y r i) (by fun_prop) fun s hs => ?_
    simp [hr, hc, lineOrder]
    field_simp
    ring
  · refine key (fun s => Z s r c) h2 fun s hs => ?_
    simp [hr, hc, lineOrder]

/-- An entry of a function with a polar part of the line. -/
theorem IsLinePolar.le_order {Y : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (h : IsLinePolar p fun s => Y (I + s)) (r c : Fin N) :
    MeromorphicAt (fun z => Y z r c) I ∧
      lineOrder p r c ≤ meromorphicOrderAt (fun z => Y z r c) I := by
  obtain ⟨G, hG, he⟩ := h.exists_eq r c
  have h1 : Tendsto (fun z : ℂ => z - I) (𝓝[≠] I) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right I).tendsto' _ _ (sub_self I)).mono_left
      nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.2 hz⟩
  have h2 : (fun z => Y z r c) =ᶠ[𝓝[≠] I] fun z => (z - I) ^ lineOrder p r c * G (z - I) := by
    filter_upwards [h1.eventually he] with z hz
    simpa using hz
  have h3 : AnalyticAt ℂ (fun z => G (z - I)) I :=
    AnalyticAt.comp (by rwa [sub_self]) (by fun_prop)
  have h4 : MeromorphicAt (fun z : ℂ => (z - I) ^ lineOrder p r c) I := by fun_prop
  refine ⟨(h4.mul h3.meromorphicAt).congr h2.symm, ?_⟩
  rw [meromorphicOrderAt_congr h2]
  refine le_trans ?_ (meromorphicOrderAt_mul h4 h3.meromorphicAt).ge
  rw [fun_meromorphicOrderAt_zpow_id_sub_const]
  exact le_add_of_nonneg_right h3.meromorphicOrderAt_nonneg

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {σ : RelatorGroup g →* Equiv.Perm (Fin N)}
  {d : ZMod N} {ρ : IrreducibleRep g N d}

/-- The factor of an entry of a matrix under a monomial representation. -/
def entryFactor (ρ : IrreducibleRep g N d) (σ : RelatorGroup g →* Equiv.Perm (Fin N))
    (γ : RelatorGroup g) (r c : Fin N) : ℂ :=
  adjointRep ρ γ (toVec (single r c 1)) (σ γ r, σ γ c)

/-- The factor in terms of the entries of the representation. -/
theorem entryFactor_mk (hρ : IsMonomial ρ σ) (w : FreeGroup (Fin g × Fin 2)) (r c : Fin N) :
    entryFactor ρ σ (PresentedGroup.mk _ w) r c =
      ρ.holonomy w (σ (PresentedGroup.mk _ w) r) r *
        conj (ρ.holonomy w (σ (PresentedGroup.mk _ w) c) c) := by
  rw [entryFactor, adjointRep_mk, toVec_apply, hρ.conj_apply, single_apply_same, mul_one]

/-- A monomial representation permutes the entries, up to the factors. -/
theorem adjointRep_apply_entry (hρ : IsMonomial ρ σ) (γ : RelatorGroup g)
    (A : Matrix (Fin N) (Fin N) ℂ) (r c : Fin N) :
    adjointRep ρ γ (toVec A) (σ γ r, σ γ c) = entryFactor ρ σ γ r c * A r c := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  rw [entryFactor_mk hρ, adjointRep_mk, toVec_apply, hρ.conj_apply]

/-- The entries of a monomial representation are phases. -/
theorem holonomy_mul_conj_self (hρ : IsMonomial ρ σ) (w : FreeGroup (Fin g × Fin 2)) (r : Fin N) :
    ρ.holonomy w (σ (PresentedGroup.mk _ w) r) r *
      conj (ρ.holonomy w (σ (PresentedGroup.mk _ w) r) r) = 1 := by
  have h1 := hρ.conj_apply w 1 r r
  rw [mul_one, ρ.holonomy_mul_star, one_apply_eq, one_apply_eq, mul_one] at h1
  exact h1.symm

/-- The factors of the entries are phases. -/
theorem norm_entryFactor (hρ : IsMonomial ρ σ) (γ : RelatorGroup g) (r c : Fin N) :
    ‖entryFactor ρ σ γ r c‖ = 1 := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  have h1 : ∀ r, ‖ρ.holonomy w (σ (PresentedGroup.mk _ w) r) r‖ = 1 := fun r => by
    have h2 := congrArg norm (holonomy_mul_conj_self hρ w r)
    rw [norm_mul, RCLike.norm_conj, norm_one, ← sq] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  rw [entryFactor_mk hρ, norm_mul, RCLike.norm_conj, h1, h1, one_mul]

/-- **The entries of an endomorphism** of a monomial flat bundle with a polar part of a line are
permuted. -/
theorem isPermutedSystem_entry (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hρ : IsMonomial ρ σ)
    {π : Equiv.Perm (Fin N)} (hπ : ∀ γ r, σ γ (π r) = π (σ γ r))
    {Y : ℂ → Matrix (Fin N) (Fin N) ℂ} (hY : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x))
      (fun x => (0 : ρ.tangentCocycles).1 (FreeGroup.of x)) Y)
    (hp : IsLinePolar p fun s => Y (I + s)) :
    IsPermutedSystem (mirrorHom h) σ (fun γ r => entryFactor ρ σ γ r (π r)) I
      (fun r => lineOrder p r (π r)) fun r z => Y z r (π r) := by
  have hc := isProperCocompact_mirrorHom hg hh
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hfree : ∀ γ, moebius (mirrorHom h γ) I = I → γ = 1 := fun _ hγ =>
    eq_one_of_moebius_eq_self hc (fun _ => isOfFinOrder_relatorGroup hg) hI hγ
  have hO := isOpen_offMarked hc
  have ha : ∀ z ∈ offMarked (mirrorHom h), ∀ r c, AnalyticAt ℂ (fun z => Y z r c) z :=
    fun z hz r c => by
      refine DifferentiableOn.analyticAt ?_ (hO.mem_nhds hz)
      rw [offMarked_mirrorHom hg hh]
      exact hY.isHolomorphicOffOrbit r c
  have hm : ∀ γ, ∀ z ∈ offMarked (mirrorHom h), ∀ r c,
      Y (moebius (mirrorHom h γ) z) (σ γ r) (σ γ c) = entryFactor ρ σ γ r c * Y z r c :=
    fun γ z hz r c => by
      have h1 := congrArg (fun v => v (σ γ r, σ γ c)) (hY.apply_moebius hg hh γ hz)
      have h2 : surfaceCocycle (0 : ρ.tangentCocycles).1 γ = 0 := map_zero toVec
      simp only [h2, zero_add, adjointRep_apply_entry hρ] at h1
      exact h1
  refine ⟨fun r z hz => ?_, fun γ r z hz => ?_, fun γ r => ?_, fun γ => ?_, fun r z hz hn => ?_,
    fun r => (hp.le_order r (π r)).2⟩
  · by_cases hn : ∃ γ, moebius (mirrorHom h γ) z = I
    · obtain ⟨γ, hγ⟩ := hn
      have h1 := (hp.le_order (σ γ r) (σ γ (π r))).1
      rw [← hγ] at h1
      refine ((h1.comp_analyticAt (analyticAt_moebius _ hz).1).const_smul
        (entryFactor ρ σ γ r (π r))⁻¹).congr ?_
      filter_upwards [eventually_mem_offMarked hc hfree hz] with w hw
      change (entryFactor ρ σ γ r (π r))⁻¹ *
        Y (moebius (mirrorHom h γ) w) (σ γ r) (σ γ (π r)) = Y w r (π r)
      rw [hm γ w hw, inv_mul_cancel_left₀ fun h0 => ?_]
      simpa [h0] using norm_entryFactor hρ γ r (π r)
    · exact (ha z ⟨hz, not_exists.1 hn⟩ r (π r)).meromorphicAt
  · filter_upwards [eventually_mem_offMarked hc hfree hz] with w hw
    rw [← hπ, hm γ w hw]
  · exact norm_entryFactor hρ γ r (π r)
  · obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    simp only [entryFactor_mk hρ, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp π fun r => conj (ρ.holonomy w (σ (PresentedGroup.mk _ w) r) r),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ => holonomy_mul_conj_self hρ w r
  · exact (ha z ⟨hz, fun γ hγ => hn ⟨γ⁻¹, by
      rw [← hγ, map_inv, moebius_inv_moebius _ hz]⟩⟩ r (π r)).meromorphicOrderAt_nonneg

/-- The character of an entry of a monomial representation on the kernel of the permutations. -/
def kerPhase (hρ : IsMonomial ρ σ) (i j : Fin N) : σ.ker →* Circle :=
  hρ.entryPhase (i := i) (j := j) (fun γ hγ => by rw [MonoidHom.mem_ker.1 hγ, Equiv.Perm.one_apply])
    fun γ hγ => by rw [MonoidHom.mem_ker.1 hγ, Equiv.Perm.one_apply]

/-- The character is given by the factors of the entry. -/
theorem coe_kerPhase (hρ : IsMonomial ρ σ) (i j : Fin N) (γ : σ.ker) :
    (kerPhase hρ i j γ : ℂ) = entryFactor ρ σ γ i j := by
  rw [entryFactor, MonoidHom.mem_ker.1 γ.2]
  rfl

/-- The poles of a permuted system of entries have at most the order two. -/
theorem sum_lineOrder (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (π : Equiv.Perm (Fin N)) :
    ∑ r, lineOrder p r (π r) = -2 := by
  have h1 : ∑ r, (if π r = p.1.2 then (1 : ℤ) else 0) = 1 := by
    rw [Equiv.sum_comp π fun r => if r = p.1.2 then (1 : ℤ) else 0]
    simp
  simp only [lineOrder, Finset.sum_neg_distrib, Finset.sum_add_distrib, h1]
  simp

/-- **For general monomial representations no endomorphism obstructs the lines.** -/
theorem exists_finite_hasNoLineEndomorphism (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hσ : ∀ r s, ∃ γ, σ γ r = s)
    (hπ : ∀ r s, ∃ π : Equiv.Perm (Fin N), (∀ γ t, σ γ (π t) = π (σ γ t)) ∧ π r = s)
    {ω : differentials (mirrorHom h)} (hω : meromorphicOrderAt ω.1 I = 1)
    {ω' : differentials (mirrorHom h)} (hω' : ω'.1 I ≠ 0) :
    ∃ S : Set (σ.ker →* Circle), S.Finite ∧ ∀ (ρ : IrreducibleRep g N d) (hρ : IsMonomial ρ σ),
      (∀ i j, i ≠ j → kerPhase hρ i j ∉ S) →
        ∀ p, HasNoLineEndomorphism (mirrorMarking h) (values (tuple ρ)) p := by
  have hc := isProperCocompact_mirrorHom hg hh
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hfree : ∀ γ, moebius (mirrorHom h γ) I = I → γ = 1 := fun _ hγ =>
    eq_one_of_moebius_eq_self hc (fun _ => isOfFinOrder_relatorGroup hg) hI hγ
  have hO := isOpen_offMarked hc
  refine ⟨⋃ p, ⋃ π : Equiv.Perm (Fin N), ⋃ r₀, {F | ∃ θ y, IsPermutedSystem (mirrorHom h) σ θ I
    (fun r => lineOrder p r (π r)) y ∧ (∀ γ : σ.ker, θ γ r₀ = F γ) ∧
      ∃ z ∈ upperHalfPlaneSet, meromorphicOrderAt (y r₀) z ≠ ⊤},
    Set.finite_iUnion fun p => Set.finite_iUnion fun π => Set.finite_iUnion fun r₀ =>
      finite_setOf_isPermutedSystem hc hσ hI hfree hω hω' (sum_lineOrder p π).ge r₀,
    fun ρ hρ hS p Y hYd htr hYm hYp => ?_⟩
  have hY : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x))
      (fun x => (0 : ρ.tangentCocycles).1 (FreeGroup.of x)) Y := ⟨hYd, fun x z hz => by
    have h2 := hYm x z hz
    rw [values_tuple] at h2
    rw [← h2, mul_assoc, ρ.holonomy_mul_star, mul_one]
    exact (zero_add _).symm⟩
  have ha : ∀ z ∈ offMarked (mirrorHom h), ∀ r c, AnalyticAt ℂ (fun z => Y z r c) z :=
    fun z hz r c => by
      refine DifferentiableOn.analyticAt ?_ (hO.mem_nhds hz)
      rw [offMarked_mirrorHom hg hh]
      exact hYd r c
  have hoff : ∀ z ∈ offMarked (mirrorHom h), ∀ r c, r ≠ c → Y z r c = 0 := fun z hz r c hrc => by
    by_contra h0
    obtain ⟨π, hπ, rfl⟩ := hπ r c
    refine hS r (π r) hrc (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨π, mem_iUnion.2 ⟨r, _, _,
      isPermutedSystem_entry hg hh hρ hπ hY hYp, fun γ => (coe_kerPhase hρ r (π r) γ).symm, z, hz.1,
        fun htop => h0 ?_⟩⟩⟩)
    exact tendsto_nhds_unique ((ha z hz r (π r)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.1 htop).mono fun w hw => hw.symm))
  have h1 : (fun γ r => entryFactor ρ σ γ r r) = fun _ _ => 1 := funext₂ fun γ r => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [entryFactor_mk hρ, holonomy_mul_conj_self hρ]
  have h2 : IsPermutedSystem (mirrorHom h) σ (fun _ _ => 1) I (fun r => lineOrder p r r)
      fun r z => Y z r r :=
    h1 ▸ isPermutedSystem_entry (π := 1) hg hh hρ (fun _ _ => rfl) hY hYp
  intro z hz
  replace hz : (z : ℂ) ∈ offMarked (mirrorHom h) := by
    rw [offMarked_mirrorHom hg hh]
    exact ⟨z.2, hz⟩
  have h3 : ∀ r, ∀ z' ∈ offMarked (mirrorHom h), Y z' r r = Y z r r := fun r z' hz' =>
    tendsto_nhds_unique ((ha z' hz' r r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ((h2.eventually_eq hc hσ hI hfree hω hω' (sum_lineOrder p 1).ge
        (fun r => by rw [lineOrder]; split_ifs <;> simp) r hz.1 (fun ⟨γ, hγ⟩ => hz.2 γ⁻¹ (by
          rw [← hγ, map_inv, moebius_inv_moebius _ hI])) (ha z hz r r) hz'.1).mono
            fun w hw => hw.symm))
  have h4 : ∀ r s, Y z s s = Y z r r := fun r s => by
    obtain ⟨γ, rfl⟩ := hσ r s
    obtain ⟨w, hw, hw'⟩ := ((h2.apply_moebius γ r z hz.1).and
      (eventually_mem_offMarked hc hfree hz.1)).exists
    rw [h3 _ _ (moebius_mem_offMarked γ hw'), h3 _ _ hw', one_mul] at hw
    exact hw
  ext r c
  rcases eq_or_ne r c with rfl | hrc
  · have h5 := htr z (by rw [offMarked_mirrorHom hg hh] at hz; exact hz.2)
    have : NeZero N := ⟨by rintro rfl; exact r.elim0⟩
    change ∑ s, Y z s s = 0 at h5
    rw [Finset.sum_congr rfl fun s _ => h4 r s] at h5
    simpa [NeZero.ne N] using h5
  · exact hoff z hz r c hrc

end LaszloRigidity
