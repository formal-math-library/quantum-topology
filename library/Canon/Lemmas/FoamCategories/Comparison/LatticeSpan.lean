/-
The lattice of a web spans its coloured paths.
-/
import Canon.Lemmas.FoamCategories.Comparison.CrossingSpanning
import Canon.Lemmas.FoamCategories.Comparison.LatticeBimodules
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Polynomial functions separate the paths of a web

The elementary functions of the sets of a path determine it, so over the field of the pigments the
polynomial functions span all functions on the disjointly coloured paths.  A foam whose map of
bimodules is zero is therefore zero on every such path.

* `FoamCat.span_pathPolynomials_eq_top`: the span is everything.
* `FoamCat.modelOp_single_eq_zero_of_foamQuotMap_eq_zero`: the foams of zero maps.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory SymModel

variable {n : ℕ} {k : Type} [Field k] {K : Type*} [Field K] [Algebra k K] {x : Fin n → K}

variable {w : List WebStep} {l l' : List ℕ} (h : wordAct (webAct n) w (some l) = some l')

include h

/-- The elementary functions of the facets determine a disjointly coloured path. -/
theorem eq_of_pathVar_eq (hx : Function.Injective x) {s t : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (n := n) (some l) w) (ht : t ∈ disjointStates (n := n) (some l) w)
    (he : ∀ q, pathVar x q s = pathVar x q t) : s = t := by
  have hs' := hs
  have ht' := ht
  obtain ⟨_, _, -, hps⟩ := hs'
  obtain ⟨_, _, -, hpt⟩ := ht'
  refine List.ext_getElem (hps.length_eq.trans hpt.length_eq.symm) fun r h₁ h₂ => ?_
  have hr : r < w.length + 1 := hps.length_eq ▸ h₁
  obtain ⟨⟨_, e, hcs⟩, -⟩ := disjointOk_getD h hs ⟨r, hr⟩
  obtain ⟨⟨_, e', hct⟩, -⟩ := disjointOk_getD h ht ⟨r, hr⟩
  cases e
  cases e'
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.getD_some, Colours] at hcs hct
  have hlen : s[r].length = t[r].length := by
    simpa using congrArg List.length (hcs.trans hct.symm)
  refine List.ext_getElem hlen fun p h₃ h₄ => ?_
  refine eq_of_elemOn_eq hx ?_ fun j => ?_
  · have e := congrArg (fun c => c.getD p 0) (hcs.trans hct.symm)
    simpa [List.getD_eq_getElem?_getD, h₃, h₄] using e.symm
  cases j with
  | zero => rw [elemOn_zero, elemOn_zero]
  | succ j => simpa [pathVar, List.getD_eq_getElem?_getD, h₁, h₂, h₃, h₄] using he (r, p, j)

/-- **Over the field of the pigments the polynomial functions span all functions on paths.** -/
theorem span_pathPolynomials_eq_top (hx : Function.Injective x) :
    Submodule.span K (pathPolynomials k x (disjointStates (n := n) (some l) w) :
      Set (disjointStates (n := n) (some l) w → K)) = ⊤ := by
  classical
  have := (finite_disjointStates (n := n) (some l) w).fintype
  set T := disjointStates (n := n) (some l) w
  set S : Set (T → K) := Set.range fun q => T.domRestrict (pathVar x q)
  have hsub : (Algebra.adjoin K S).toSubmodule ≤
      Submodule.span K (pathPolynomials k x T : Set (T → K)) := by
    rw [Algebra.adjoin_eq_span]
    refine Submodule.span_mono (Submonoid.closure_le (S :=
      (pathPolynomials k x T).toSubsemiring.toSubmonoid).2 ?_)
    exact fun f hf => Algebra.subset_adjoin hf
  refine eq_top_iff.2 (le_trans (fun f _ => ?_) hsub)
  have hdelta : ∀ s₀ : T, (Pi.single s₀ (1 : K) : T → K) ∈ Algebra.adjoin K S := fun s₀ => by
    have hsep : ∀ t : T, ∃ g ∈ Algebra.adjoin K S, g s₀ = 1 ∧ (t ≠ s₀ → g t = 0) := fun t => by
      by_cases ht : t = s₀
      · exact ⟨1, one_mem _, rfl, fun hne => absurd ht hne⟩
      obtain ⟨q, hq⟩ : ∃ q, pathVar x q s₀.1 ≠ pathVar x q t.1 := by
        by_contra! hall
        exact ht (Subtype.ext (eq_of_pathVar_eq h hx s₀.2 t.2 hall).symm)
      refine ⟨(pathVar x q s₀.1 - pathVar x q t.1)⁻¹ •
          (T.domRestrict (pathVar x q) - pathVar x q t.1 • (1 : T → K)),
        Subalgebra.smul_mem _ (sub_mem (Algebra.subset_adjoin (Set.mem_range_self q))
          (Subalgebra.smul_mem _ (one_mem _) _)) _, ?_, fun _ => by simp⟩
      simp [inv_mul_cancel₀ (sub_ne_zero.2 hq)]
    choose g hg h1 h0 using hsep
    rw [show (Pi.single s₀ (1 : K) : T → K) = ∏ t, g t from funext fun u => ?_]
    · exact prod_mem fun t _ => hg t
    rw [Finset.prod_apply]
    by_cases hu : u = s₀
    · subst hu
      simp [h1]
    · rw [Pi.single_eq_of_ne hu,
        Finset.prod_eq_zero (f := fun c => g c u) (Finset.mem_univ u) (h0 u hu)]
  rw [pi_eq_sum_univ' f]
  exact sum_mem fun s _ => Submodule.smul_mem _ _ (hdelta s)

variable {h} [CharZero k] {N : ℕ} {w' : List WebStep}
  {h' : wordAct (webAct n) w' (some l) = some l'} {f : FoamCell k}
  {hf : f ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}

/-- **A foam with zero map of bimodules is zero on every disjointly coloured path.** -/
theorem modelOp_single_eq_zero_of_foamQuotMap_eq_zero {hx : AlgebraicIndependent k x}
    {hl : l.sum ≤ n}
    (h0 : foamQuotMap h h' hx hl N f hf = 0) {s : List (List (Finset (Fin n)))}
    (hs : s ∈ disjointStates (n := n) (some l) w) :
    modelOp x f (Finsupp.single s 1) = 0 := by
  classical
  have := (finite_disjointStates (n := n) (some l) w).fintype
  let Φ : (disjointStates (n := n) (some l) w → K) →ₗ[K] List (List (Finset (Fin n))) →₀ K :=
    ∑ t, (LinearMap.proj (R := K) (φ := fun _ => K) t).smulRight
      (modelOp x f (Finsupp.single t.1 1))
  have hΦ : ∀ p, Φ p = modelOp x f (∑ t, Finsupp.single t.1 (p t)) := fun p => by
    simp [Φ, map_sum, ← map_smul, Finsupp.smul_single]
  have hzero : Submodule.span K
      (pathPolynomials k x (disjointStates (n := n) (some l) w) : Set _) ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 fun p hp => LinearMap.mem_ker.2 ?_
    rw [SetLike.mem_coe, ← range_pathEval h x] at hp
    obtain ⟨P, rfl⟩ := hp
    have hv : ∑ t, Finsupp.single t.1 (pathEval h x P t) = latticeVector h x P :=
      eq_latticeVector h x (Submodule.sum_mem _ fun t _ => Finsupp.single_mem_supported K _ t.2)
        fun u => by
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single u (fun t _ ht =>
            Finsupp.single_eq_of_ne' fun e => ht (Subtype.ext e)) (by simp)]
          simp
    refine (hΦ _).trans ?_
    rw [show (∑ t, Finsupp.single t.1 ((pathEval h x).toRingHom P t)) = latticeVector h x P from hv]
    obtain ⟨Q, hQ⟩ := exists_pathEval_eq_modelOp h h' hx hf P
    have hQ0 : pathEval h' x Q = 0 := (pathEval_eq_zero_iff h' hx hl).2
      ((Submodule.Quotient.mk_eq_zero _).1 (((foamQuotMap_eq_of h h' N hQ).symm.trans
        (LinearMap.congr_fun h0 _) : bimoduleClass h' N Q = 0)))
    refine Finsupp.ext fun t => ?_
    by_cases ht : t ∈ disjointStates (n := n) (some l) w'
    · rw [← hQ ⟨t, ht⟩, hQ0]
      rfl
    · exact (Finsupp.mem_supported' K _).1 (mem_webLattice.1
        (stateOp_mem_webLattice hx.injective hf (latticeVector_mem h x P))).1 t ht
  have hsingle := hzero ((span_pathPolynomials_eq_top (k := k) h hx.injective).ge
    (Submodule.mem_top (x := Pi.single ⟨s, hs⟩ (1 : K))))
  rw [LinearMap.mem_ker, hΦ] at hsingle
  rw [← hsingle]
  congr 1
  rw [Finset.sum_eq_single ⟨s, hs⟩ (fun t _ ht => by simp [ht]) (by simp)]
  simp

end FoamCat

end
