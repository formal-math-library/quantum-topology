/-
The basic construction of a subfactor, by its properties and as an algebra on `L²`.
-/
import Canon.Lemmas.Subfactor.BasicConstruction
import Canon.Lemmas.Subfactor.BasicConstructionFactor
import Canon.Lemmas.Subfactor.BasicConstructionOnSpace
import Canon.Lemmas.Subfactor.Transport.Image
import Canon.Lemmas.Subfactor.Transport.Index
import Canon.Lemmas.Subfactor.Transport.Normality
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs
import Canon.Published.Subfactor.BasicConstruction
import Canon.Subfactor.Witnesses.InfiniteIndex

/-!
# The basic construction and its properties

For factors `N ⊆ M` of type II₁, `Published.Subfactor.IsBasicConstruction N M P e` says that the von
Neumann algebra `P` with the operator `e` is isomorphic to the algebra generated on `L²(M)` by `M`
and the projection onto `L²(N)`.  `Subfactor.IsBasicConstruction N M P e` lists properties instead:
`P` is a factor of type II₁ with `[P : M] = [M : N]`, it is spanned by the products `x e y`, the
projection `e` implements the conditional expectation of `M` onto `N`, and the trace of `P` has the
Markov property.

## Main statements

* `Published.Links.BasicConstruction.isBasicConstruction_iff`: the properties hold exactly for the
  basic constructions of the subfactors of finite index.
* `Published.Links.BasicConstruction.exists_published_forall_not_isBasicConstruction`: a subfactor
  of infinite index that has a basic construction, and no algebra with these properties.

## Implementation notes

The algebra on `L²(M)` has the properties at finite index, and they pass along isomorphisms.
Conversely the properties determine the algebra: an isomorphism between subfactors extends to the
algebras with these properties (`Subfactor.BasicConstruction.exists_starAlgEquiv_of_span`), and
every subfactor is isomorphic to one that acts on `L²`.
-/

open VonNeumannAlgebra TracialVector
open scoped InnerProductSpace

universe u v

namespace Published.Links.BasicConstruction

open Published.Subfactor (IsGeneratedByJonesProjection)

section StandardForm

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M C : VonNeumannAlgebra K} {Ω : K} {e : K →L[ℂ] K}

/-- The double commutant of `M` and the projection onto the closure of `N Ω` is the von Neumann
algebra that they generate. -/
theorem isGeneratedBy_basicConstruction :
    (basicConstruction N M Ω).IsGeneratedBy (insert (expProj N Ω) (M : Set (K →L[ℂ] K))) := by
  refine ⟨Set.insert_subset expProj_mem_basicConstruction fun _ hx => le_basicConstruction hx,
    fun Q hQ x hx => ?_⟩
  rw [← Q.commutant_commutant, mem_commutant_iff]
  refine fun g hg => mem_commutant_iff.1 hx g (mem_rightAction_iff.2 ⟨?_, ?_⟩)
  · exact mem_commutant_iff.2 fun y hy =>
      mem_commutant_iff.1 hg y (hQ (Set.mem_insert_of_mem _ hy))
  · exact mem_commutant_iff.1 hg _ (hQ (Set.mem_insert _ _))

/-- If `M` acts on `L²(M)`, the double commutant of `M` and the projection onto the closure of `N Ω`
is the algebra `⟨M, e⟩`. -/
theorem isGeneratedByJonesProjection_basicConstruction (hNM : N ≤ M)
    (hcyc : Dense {v : K | ∃ x ∈ M, x Ω = v}) (hτ : M.IsTrace fun x => ⟪Ω, x Ω⟫_ℂ) :
    IsGeneratedByJonesProjection N M (basicConstruction N M Ω) Ω (expProj N Ω) :=
  ⟨hNM, hcyc, hτ, isStarProjection_expProj N Ω, range_expProj N Ω, isGeneratedBy_basicConstruction⟩

/-- The von Neumann algebra `⟨M, e⟩` on `L²(M)` is the double commutant of `M` and the projection
`e` onto the closure of `N Ω`. -/
theorem eq_basicConstruction (h : IsGeneratedByJonesProjection N M C Ω e) :
    C = basicConstruction N M Ω ∧ e = expProj N Ω := by
  obtain ⟨-, -, -, he, hr, hC⟩ := h
  obtain rfl := eq_expProj_of_range_eq he hr
  exact ⟨hC.unique isGeneratedBy_basicConstruction, rfl⟩

/-- At finite index the algebra `⟨M, e⟩` on `L²(M)` has the properties of the basic construction. -/
theorem isBasicConstruction_of_isGeneratedByJonesProjection (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hfin : jonesIndex N M ≠ ⊤)
    (h : IsGeneratedByJonesProjection N M C Ω e) :
    _root_.Subfactor.IsBasicConstruction N M C e := by
  obtain ⟨rfl, rfl⟩ := eq_basicConstruction h
  obtain ⟨hNM, hcyc, hτ, -⟩ := h
  have htr : IsTracial M Ω := fun _ hx _ hy => hτ.mul_comm hx hy
  have hE := hτ.isExpectation_traceExpectation hNM
  have hEΩ := fun x (hx : x ∈ M) => hτ.traceExpectation_trace hNM hx
  obtain ⟨-, hfac, hidx⟩ := isIIOneFactor_basicConstruction_of_jonesIndex_ne_top hN.1 hM hτ hNM
    hcyc (fun _ _ => rfl) hfin
  obtain ⟨n, b, r, hr0, hb, hr, hidx'⟩ :=
    Subfactor.exists_isQuasiBasis_sum_mul_star_eq hN.1 hM.1 hNM hτ hfin
  refine ⟨le_basicConstruction, hfac, hidx, isStarProjection_expProj N Ω, fun τ hτ' x hx => ?_,
    SetLike.ext fun S => (forall_mul_rmul_comm_iff_mem_span hcyc htr hE hEΩ hb).symm.trans
      (mem_basicConstruction_iff hcyc htr hE hEΩ).symm, fun σ hσ x hx => ?_⟩
  · have hEx := hE.map_mem hx
    refine ⟨_, hEx, fun z hz => ?_, expProj_mul_mul_expProj hE hEΩ hx⟩
    rw [hτ.eq_of_isFactor hM.1 hτ' (mul_mem (hNM hEx) (hNM hz)),
      hτ.eq_of_isFactor hM.1 hτ' (mul_mem hx (hNM hz)), hτ.traceExpectation_mul hNM hx hz]
  · have hΩ : ‖Ω‖ = 1 := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), show ⟪Ω, Ω⟫_ℂ = 1 from hτ.map_one, RCLike.one_re,
        Real.sqrt_one]
    have hxC := le_basicConstruction (N := N) (Ω := Ω) hx
    have hσ' := isTrace_basicConstruction hΩ hcyc htr hE hEΩ hb hr hr0
    rw [hσ'.eq_of_isFactor hfac.1 hσ (mul_mem hxC expProj_mem_basicConstruction),
      hσ'.eq_of_isFactor hfac.1 hσ hxC, hidx', ENNReal.toReal_ofReal hr0.le,
      sum_inner_mul_expProj_apply htr hE hEΩ hb hx, sum_inner_apply_of_mem htr hb hr hx,
      Complex.ofReal_inv, inv_mul_cancel_left₀ (by exact_mod_cast hr0.ne')]

end StandardForm

section Transport

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M P : VonNeumannAlgebra H} {e : H →L[ℂ] H}
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N' M' C : VonNeumannAlgebra K} {e' : K →L[ℂ] K}

/-- An isomorphism that carries `N ⊆ M ⊆ P` onto `N' ⊆ M' ⊆ C` and `e` to `e'` carries the
properties of the basic construction from the second algebra to the first. -/
theorem isBasicConstruction_of_starAlgEquiv (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hMP : M ≤ P) (hNM' : N' ≤ M')
    (h : _root_.Subfactor.IsBasicConstruction N' M' C e')
    (θ : P.toStarSubalgebra ≃⋆ₐ[ℂ] C.toStarSubalgebra)
    (hθ : ∀ x : P.toStarSubalgebra, ((θ x : K →L[ℂ] K) ∈ N' ↔ (x : H →L[ℂ] H) ∈ N) ∧
      ((θ x : K →L[ℂ] K) ∈ M' ↔ (x : H →L[ℂ] H) ∈ M) ∧
      ((θ x : K →L[ℂ] K) = e' ↔ (x : H →L[ℂ] H) = e)) :
    _root_.Subfactor.IsBasicConstruction N M P e := by
  obtain ⟨⟨e₀, he⟩, (hq : θ _ = _)⟩ := θ.surjective
    ⟨e', Subfactor.BasicConstruction.e_mem_of_span (A := M'.toStarSubalgebra) h.span_eq⟩
  obtain rfl : e₀ = e := (hθ _).2.2.1 (congrArg Subtype.val hq)
  have hinj : ∀ {x y : P.toStarSubalgebra}, (θ x : K →L[ℂ] K) = θ y → (x : H →L[ℂ] H) = y :=
    fun hxy => congrArg Subtype.val (θ.injective (Subtype.ext hxy))
  have hsurj : ∀ {y : K →L[ℂ] K}, y ∈ C →
      ∃ (x : H →L[ℂ] H) (hx : x ∈ P), (θ ⟨x, hx⟩ : K →L[ℂ] K) = y :=
    fun {y} hy => (θ.surjective ⟨y, hy⟩).elim fun x hx => ⟨x, x.2, congrArg Subtype.val hx⟩
  obtain ⟨φ, hφ⟩ := Subfactor.BasicConstruction.exists_starAlgEquiv_restrict
    (U := P.toStarSubalgebra) (V := M.toStarSubalgebra) (U' := C.toStarSubalgebra)
    (V' := M'.toStarSubalgebra) hMP h.le θ fun x => (hθ x).2.1
  have hM' : M'.IsIIOneFactor := hM.of_starAlgEquiv φ
  have hP : P.IsIIOneFactor := h.isIIOneFactor.of_starAlgEquiv θ.symm
  have hidx : jonesIndex N' M' = jonesIndex N M := jonesIndex_eq_of_starAlgEquiv hM hM' φ hNM hNM'
    (fun x => by rw [hφ]; exact (hθ ⟨x, hMP x.2⟩).1) hN
  have hidx' : jonesIndex M' C = jonesIndex M P := jonesIndex_eq_of_starAlgEquiv hP h.isIIOneFactor
    θ hMP h.le (fun x => (hθ x).2.1) hM
  refine ⟨hMP, hP, by rw [← hidx, ← hidx', h.jonesIndex_eq], ⟨?_, ?_⟩, fun τ hτ x hx => ?_,
    le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_, fun σ hσ x hx => ?_⟩
  · exact hinj (x := ⟨e₀, he⟩ * ⟨e₀, he⟩) (y := ⟨e₀, he⟩) (by
      rw [map_mul, hq]
      exact h.isStarProjection.isIdempotentElem)
  · exact hinj (x := star ⟨e₀, he⟩) (y := ⟨e₀, he⟩) (by
      rw [map_star, hq]
      exact h.isStarProjection.isSelfAdjoint)
  · obtain ⟨τ', hτ'⟩ := hM'.2.2
    obtain ⟨y', hy', hτy, hey⟩ := h.mul_mul_eq τ' hτ' _ ((hθ ⟨x, hMP hx⟩).2.1.2 hx)
    obtain ⟨y, hyP, rfl⟩ := hsurj (h.le (hNM' hy'))
    have hyN : y ∈ N := (hθ _).1.1 hy'
    refine ⟨y, hyN, fun z hz => ?_, hinj (x := ⟨e₀, he⟩ * ⟨x, hMP hx⟩ * ⟨e₀, he⟩)
      (y := ⟨y, hyP⟩ * ⟨e₀, he⟩) ?_⟩
    · have h1 : ∀ w (hw : w ∈ M), τ w = τ' (θ ⟨w, hMP hw⟩) := fun w hw => by
        rw [← hφ ⟨w, hw⟩]
        exact (hτ.apply_starAlgEquiv hM.1 hτ' φ ⟨w, hw⟩).symm
      have h2 := hτy (θ ⟨z, hMP (hNM hz)⟩) ((hθ _).1.2 hz)
      rw [h1 _ (mul_mem (hNM hyN) (hNM hz)), h1 _ (mul_mem hx (hNM hz))]
      have h3 : ∀ w (hw : w ∈ P), (θ (⟨w, hw⟩ * ⟨z, hMP (hNM hz)⟩) : K →L[ℂ] K) =
          θ ⟨w, hw⟩ * θ ⟨z, hMP (hNM hz)⟩ := fun w hw => by rw [map_mul]; rfl
      exact (congrArg τ' (h3 y hyP)).trans (h2.trans (congrArg τ' (h3 x (hMP hx))).symm)
    · rw [map_mul, map_mul, map_mul, hq]
      exact hey
  · rintro z ⟨x, hx, y, hy, rfl⟩
    show x * e₀ * y ∈ P
    exact mul_mem (mul_mem (hMP hx) he) (hMP hy)
  · have h1 : (θ ⟨z, hz⟩ : K →L[ℂ] K) ∈ C.toStarSubalgebra.toSubalgebra.toSubmodule :=
      (θ ⟨z, hz⟩).2
    rw [← h.span_eq] at h1
    obtain ⟨n, a', b', ha', hb', hab⟩ := Subfactor.BasicConstruction.exists_sum_eq_of_mem_span
      (A := M'.toStarSubalgebra) h1
    choose a haP ha using fun i => hsurj (h.le (ha' i))
    choose b hbP hb using fun i => hsurj (h.le (hb' i))
    have h2 : z = ∑ i, a i * e₀ * b i := by
      refine (hinj (x := ⟨z, hz⟩) (y := ∑ i, ⟨a i, haP i⟩ * ⟨e₀, he⟩ * ⟨b i, hbP i⟩) ?_).trans ?_
      · rw [hab, map_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_mul, hq, ← ha, ← hb]
        rfl
      · rw [AddSubmonoidClass.coe_finsetSum]
        rfl
    rw [h2]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
      ⟨a i, (hθ _).2.1.1 (ha i ▸ ha' i), b i, (hθ _).2.1.1 (hb i ▸ hb' i), rfl⟩
  · obtain ⟨σ', hσ'⟩ := h.isIIOneFactor.2.2
    have h1 : ∀ w (hw : w ∈ P), σ w = σ' (θ ⟨w, hw⟩) := fun w hw =>
      (hσ.apply_starAlgEquiv hP.1 hσ' θ ⟨w, hw⟩).symm
    rw [h1 _ (mul_mem (hMP hx) he), h1 _ (hMP hx), ← hidx,
      ← h.markov σ' hσ' _ ((hθ ⟨x, hMP hx⟩).2.1.2 hx)]
    have h2 : (θ (⟨x, hMP hx⟩ * ⟨e₀, he⟩) : K →L[ℂ] K) = θ ⟨x, hMP hx⟩ * e' := by
      rw [map_mul, hq]
      rfl
    exact congrArg σ' h2

end Transport

section Extension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M P : VonNeumannAlgebra H} {e : H →L[ℂ] H}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N' M' C : VonNeumannAlgebra K} {e' : K →L[ℂ] K}

/-- A factor of type II₁ has a trace that is linear on all bounded operators. -/
theorem exists_linearMap_isTrace (hP : P.IsIIOneFactor) :
    ∃ tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ, P.IsTrace tr := by
  obtain ⟨σ, hσ⟩ := hP.2.2
  obtain ⟨Ξ, hΞ, -⟩ := hσ.exists_isTraceVector
  exact ⟨⟨⟨vecSum Ξ, vecSum_add Ξ⟩, vecSum_smul Ξ⟩, hΞ.isTrace⟩

/-- The index is a nonzero real number: otherwise the Markov property gives the projection the
trace `0`, and the products that span the algebra vanish. -/
theorem toReal_jonesIndex_ne_zero (h : _root_.Subfactor.IsBasicConstruction N M P e) :
    (jonesIndex N M).toReal ≠ 0 := by
  intro h0
  obtain ⟨σ, hσ⟩ := h.isIIOneFactor.2.2
  have he : e = 0 := by
    refine hσ.eq_zero_of_star_mul_self (Subfactor.BasicConstruction.e_mem_of_span
      (A := M.toStarSubalgebra) (D := P.toStarSubalgebra) h.span_eq) ?_
    rw [h.isStarProjection.isSelfAdjoint.star_eq, h.isStarProjection.isIdempotentElem.eq]
    simpa [h0] using h.markov σ hσ 1 (one_mem M)
  have h1 : (1 : H →L[ℂ] H) ∈ P.toStarSubalgebra.toSubalgebra.toSubmodule := one_mem P
  rw [← h.span_eq, he] at h1
  obtain ⟨n, a, b, -, -, hab⟩ := Subfactor.BasicConstruction.exists_sum_eq_of_mem_span
    (A := M.toStarSubalgebra) h1
  refine zero_ne_one (hσ.map_zero.symm.trans (Eq.trans ?_ hσ.map_one))
  rw [hab]
  simp

/-- An isomorphism of subfactors extends to the algebras with the properties of the basic
construction, and carries one projection to the other. -/
theorem exists_starAlgEquiv (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hNM' : N' ≤ M')
    (h : _root_.Subfactor.IsBasicConstruction N M P e)
    (h' : _root_.Subfactor.IsBasicConstruction N' M' C e')
    (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M'.toStarSubalgebra)
    (hφ : ∀ x, (φ x : K →L[ℂ] K) ∈ N' ↔ (x : H →L[ℂ] H) ∈ N) :
    ∃ θ : P.toStarSubalgebra ≃⋆ₐ[ℂ] C.toStarSubalgebra, ∀ x : P.toStarSubalgebra,
      ((θ x : K →L[ℂ] K) ∈ N' ↔ (x : H →L[ℂ] H) ∈ N) ∧
      ((θ x : K →L[ℂ] K) ∈ M' ↔ (x : H →L[ℂ] H) ∈ M) ∧
      ((θ x : K →L[ℂ] K) = e' ↔ (x : H →L[ℂ] H) = e) := by
  obtain ⟨tr, htr⟩ := exists_linearMap_isTrace h.isIIOneFactor
  obtain ⟨tr', htr'⟩ := exists_linearMap_isTrace h'.isIIOneFactor
  obtain ⟨-, θ, hθ, hθe, -⟩ := Subfactor.BasicConstruction.exists_starAlgEquiv_of_span
    (C := N.toStarSubalgebra) (A := M.toStarSubalgebra) (D := P.toStarSubalgebra)
    (C' := N'.toStarSubalgebra) (A' := M'.toStarSubalgebra) (D' := C.toStarSubalgebra)
    htr.map_one hNM (fun _ hx _ hy => htr.mul_comm hx hy)
    (fun x hx h0 => htr.exists_pos_eq_star_mul_self hx h0) h.isStarProjection
    (h.mul_mul_eq tr (htr.of_le h.le)) h.span_eq (h.markov tr htr)
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (toReal_jonesIndex_ne_zero h))) hNM'
    (fun _ hx _ hy => htr'.mul_comm hx hy)
    (fun x hx h0 => htr'.exists_pos_eq_star_mul_self hx h0) h'.isStarProjection
    (h'.mul_mul_eq tr' (htr'.of_le h'.le)) h'.span_eq (h'.markov tr' htr')
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (toReal_jonesIndex_ne_zero h'))) φ hφ
    ((htr.of_le h.le).apply_starAlgEquiv hM.1 (htr'.of_le h'.le) φ)
  have hinj : ∀ {x y : P.toStarSubalgebra}, (θ x : K →L[ℂ] K) = θ y → (x : H →L[ℂ] H) = y :=
    fun hxy => congrArg Subtype.val (θ.injective (Subtype.ext hxy))
  have hM' : ∀ x : P.toStarSubalgebra, (θ x : K →L[ℂ] K) ∈ M' ↔ (x : H →L[ℂ] H) ∈ M := by
    refine fun x => ⟨fun hx => ?_, fun hx => (hθ ⟨x, hx⟩).symm ▸ (φ ⟨x, hx⟩).2⟩
    obtain ⟨y, (hy : φ y = _)⟩ := φ.surjective ⟨_, hx⟩
    exact hinj ((hθ y).trans (congrArg Subtype.val hy)) ▸ y.2
  refine ⟨θ, fun x => ⟨⟨fun hx => ?_, fun hx => ?_⟩, hM' x, fun hx => hinj (hx.trans hθe.symm),
    fun hx => ?_⟩⟩
  · have hxM := (hM' x).1 (hNM' hx)
    exact (hφ ⟨x, hxM⟩).1 (hθ ⟨x, hxM⟩ ▸ hx)
  · rw [← hφ ⟨x, hNM hx⟩, ← hθ] at hx
    exact hx
  · subst hx
    exact hθe

end Extension

section Comparison

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M P : VonNeumannAlgebra H} {e : H →L[ℂ] H}

/-- At finite index the basic construction has the properties of the algebra `⟨M, e⟩`. -/
theorem isBasicConstruction_of_published (h : Published.Subfactor.IsBasicConstruction N M P e)
    (hfin : jonesIndex N M ≠ ⊤) : _root_.Subfactor.IsBasicConstruction N M P e := by
  obtain ⟨hN, hM, hNM, hMP, K, _, _, _, N', M', C, Ω, e', θ, hC, hθ⟩ := h
  have hM'C : M' ≤ C := fun _ hx => hC.2.2.2.2.2.1 (Set.mem_insert_of_mem _ hx)
  obtain ⟨φ, hφ⟩ := Subfactor.BasicConstruction.exists_starAlgEquiv_restrict
    (U := P.toStarSubalgebra) (V := M.toStarSubalgebra) (U' := C.toStarSubalgebra)
    (V' := M'.toStarSubalgebra) hMP hM'C θ fun x => (hθ x).2.1
  have hφN : ∀ x : M.toStarSubalgebra, (φ x : K →L[ℂ] K) ∈ N' ↔ (x : H →L[ℂ] H) ∈ N := fun x => by
    rw [hφ]
    exact (hθ ⟨x, hMP x.2⟩).1
  have hM' : M'.IsIIOneFactor := hM.of_starAlgEquiv φ
  refine isBasicConstruction_of_starAlgEquiv hN hM hNM hMP hC.1
    (isBasicConstruction_of_isGeneratedByJonesProjection
      (isIIOneFactor_of_starAlgEquiv hM' φ hNM hC.1 hφN hN) hM' ?_ hC) θ hθ
  rwa [jonesIndex_eq_of_starAlgEquiv hM hM' φ hNM hC.1 hφN hN]

/-- An algebra with the properties of the basic construction of a subfactor is its basic
construction. -/
theorem published_of_isBasicConstruction (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : jonesIndex N M ≠ ⊤) (h : _root_.Subfactor.IsBasicConstruction N M P e) :
    Published.Subfactor.IsBasicConstruction N M P e := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨n, b, r, -, hb, hr, -⟩ :=
    Subfactor.exists_isQuasiBasis_sum_mul_star_eq hN.1 hM.1 hNM hτ hfin
  obtain ⟨K, _, _, _, π, Ω, -, Q, -, hΩ, hcyc, -, -, hQ, hQfac, -⟩ :=
    hτ.exists_isIIOneFactor_basicConstruction hN.1 hM.1 hM.2.1
      (hτ.isExpectation_traceExpectation hNM) (fun _ hx => hτ.traceExpectation_trace hNM hx) hb hr
  have hπ : ∀ x, π x ∈ Q := fun x => hQ.ge ⟨x, rfl⟩
  have hinj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    refine hτ.eq_zero_of_star_mul_self x.2 ((hΩ (star x * x)).symm.trans ?_)
    rw [map_mul, hx, mul_zero]
    exact inner_zero_right _
  let φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra := StarAlgEquiv.ofBijective
    (π.codRestrict Q.toStarSubalgebra hπ) ⟨(StarAlgHom.injective_codRestrict _ _ _).2 hinj,
      fun y => (hQ.le y.2).elim fun x hx => ⟨x, Subtype.ext hx⟩⟩
  obtain ⟨N', hN'Q, hφ⟩ := exists_vonNeumannAlgebra_map hM hQfac φ hNM
  have hC : IsGeneratedByJonesProjection N' Q (basicConstruction N' Q Ω) Ω (expProj N' Ω) := by
    have hdense : Dense {v : K | ∃ x ∈ Q, x Ω = v} := by
      refine hcyc.mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨π x, hπ x, rfl⟩
    refine isGeneratedByJonesProjection_basicConstruction hN'Q hdense
      (isTrace_of_isCyclic ?_ hdense fun x hx y hy => ?_)
    · have h1 : ⟪Ω, Ω⟫_ℂ = 1 := by
        have h2 := hΩ 1
        rw [map_one] at h2
        exact h2.trans hτ.map_one
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h1, RCLike.one_re, Real.sqrt_one]
    · obtain ⟨a, rfl⟩ := hQ.le hx
      obtain ⟨b, rfl⟩ := hQ.le hy
      rw [← map_mul, ← map_mul, hΩ, hΩ]
      exact hτ.mul_comm a.2 b.2
  have hidx := jonesIndex_eq_of_starAlgEquiv hM hQfac φ hNM hN'Q hφ hN
  obtain ⟨θ, hθ⟩ := exists_starAlgEquiv hM hNM hN'Q h
    (isBasicConstruction_of_isGeneratedByJonesProjection
      (isIIOneFactor_of_starAlgEquiv hQfac φ hNM hN'Q hφ hN) hQfac (hidx ▸ hfin) hC) φ hφ
  exact ⟨hN, hM, hNM, h.le, K, _, _, _, N', Q, _, Ω, _, θ, hC, hθ⟩

/-- The properties of `Subfactor.IsBasicConstruction` single out the basic construction
`Published.Subfactor.IsBasicConstruction` of a subfactor `N ⊆ M` of finite index, and no algebra has
them if the index is infinite. -/
theorem isBasicConstruction_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) :
    _root_.Subfactor.IsBasicConstruction N M P e ↔
      Published.Subfactor.IsBasicConstruction N M P e ∧ jonesIndex N M ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => isBasicConstruction_of_published h.1 h.2⟩
  have hfin : jonesIndex N M ≠ ⊤ := fun htop => toReal_jonesIndex_ne_zero h (by rw [htop]; rfl)
  exact ⟨published_of_isBasicConstruction hN hM hNM hfin h, hfin⟩

/-- The two notions differ at infinite index: the factor of the permutations of `ℕ` has a basic
construction over the factor of those that fix `0`, but no algebra with the properties of
`Subfactor.IsBasicConstruction`. -/
theorem exists_published_forall_not_isBasicConstruction :
    ∃ N M : VonNeumannAlgebra (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)),
      (∃ P e, Published.Subfactor.IsBasicConstruction N M P e) ∧
        ∀ P e, ¬ _root_.Subfactor.IsBasicConstruction N M P e := by
  obtain ⟨hN, hM, hNM, htop⟩ := GroupVonNeumann.jonesIndex_groupVN_stabilizer 0
  refine ⟨_, _, ⟨_, _, hN, hM, hNM, le_basicConstruction, _, _, _, _, _, _, _, _, _,
    StarAlgEquiv.refl _ _, isGeneratedByJonesProjection_basicConstruction hNM
      GroupVonNeumann.isCyclic_groupVN_top (GroupVonNeumann.isTrace_groupVN ⊤),
    fun _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩, fun P e h => ?_⟩
  exact ((isBasicConstruction_iff hN hM hNM).1 h).2 htop

end Comparison

end Published.Links.BasicConstruction
