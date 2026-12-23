/-
Betti numbers by the reduced homology of a space with a point added.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CubicSurface
import Canon.Lemmas.SingularHomology.SumBetti

/-!
# Reduced homology with a point added

The Euler characteristic of a surface of a cubic polynomial is computed with the reduced homology of
the surface and one more point.  Its ranks are the Betti numbers of the surface.

## Main result

* `FurtherProofs.PropertyP.eulerCharacteristic_eq_of_hasEulerChar`
-/

open AlgebraicTopology Port

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : Type} [TopologicalSpace X]

/-- With a point added, reduced homology in degree zero counts the path components. -/
private theorem rank_reducedHomology_zero :
    Module.rank ℤ (ReducedHomology (X ⊕ Unit) 0) = Cardinal.mk (ZerothHomotopy X) := by
  classical
  let dot (p : X ⊕ Unit) : singularChains (X ⊕ Unit) 0 :=
    SingularSimplex.toChain (ContinuousMap.const _ p : SingularSimplex (X ⊕ Unit) 0)
  have hdot (σ : SingularSimplex (X ⊕ Unit) 0) : σ.toChain = dot (σ (stdSimplex.vertex 0)) :=
    congrArg _ (ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim t _))
  let comp (x : X) : ZerothHomotopy X := Quotient.mk _ x
  let part : X ⊕ Unit → ZerothHomotopy X →₀ ℤ := Sum.elim (fun x => .single (comp x) 1) 0
  have hpart {a b : X ⊕ Unit} (h : Joined a b) : part a = part b := by
    have h1 : a.isLeft = b.isLeft := by
      obtain ⟨γ⟩ := h
      simpa using PreconnectedSpace.constant (x := 0) (y := 1) inferInstance
        (continuous_isLeft.comp γ.continuous)
    match a, b, h1, h with
    | .inl x, .inl _, _, h =>
      exact congrArg (Finsupp.single · 1)
        (Quotient.sound (h.map (f := Sum.elim id fun _ => x) (by fun_prop)))
    | .inr _, .inr _, _, _ => rfl
  let φ : singularChains (X ⊕ Unit) 0 →+ ZerothHomotopy X →₀ ℤ :=
    evalChain fun σ => part (σ (stdSimplex.vertex 0))
  have hφ (p) : φ (dot p) = part p := evalChain_toChain _ _
  have hφB (w) : φ (singularBoundary _ 0 w) = 0 := DFunLike.congr_fun
    (singularChains_addHom_ext (f := φ.comp (singularBoundary _ 0)) (g := 0) fun τ => by
      have h1 : Joined (τ.face 0 (stdSimplex.vertex 0)) (τ.face 1 (stdSimplex.vertex 0)) :=
        (PathConnectedSpace.joined _ _).map τ.continuous
      rw [AddMonoidHom.comp_apply, singularBoundary_toChain, Fin.sum_univ_two, map_add, map_zsmul,
        map_zsmul, hdot, hdot, hφ, hφ, hpart h1]
      simp) w
  let s : (ZerothHomotopy X →₀ ℤ) →+ reducedCycles (X ⊕ Unit) 0 :=
    Finsupp.liftAddHom fun d => zmultiplesHom _ ⟨dot (.inl d.out) - dot (.inr ()), by
      show chainAugmentation _ _ = 0
      rw [map_sub, chainAugmentation_toChain, chainAugmentation_toChain, sub_self]⟩
  have hs1 (d) : (s (.single d 1) : singularChains (X ⊕ Unit) 0) =
      dot (.inl d.out) - dot (.inr ()) := by simp [s]
  have hs (f) : φ (s f) = f := DFunLike.congr_fun
    (Finsupp.addHom_ext' (f := φ.comp ((reducedCycles _ 0).subtype.comp s)) (g := .id _) fun d =>
      AddMonoidHom.ext_int <| (congrArg φ (hs1 d)).trans <| by
        rw [map_sub, hφ, hφ]
        exact (sub_zero _).trans (congrArg (Finsupp.single · 1) (Quotient.out_eq d))) f
  let q := QuotientAddGroup.mk' (singularBoundary (X ⊕ Unit) 0).range
  have hq {a b : X ⊕ Unit} (h : Joined a b) : q (dot b) = q (dot a) := by
    obtain ⟨γ⟩ := h
    refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨_, (singularBoundary_pathSimplex γ.1).trans ?_⟩
    show dot (γ 1) - dot (γ 0) = _
    rw [γ.source, γ.target]
  have hc (c) : q c = q (s (φ c)) + chainAugmentation _ c • q (dot (.inr ())) := by
    refine DFunLike.congr_fun (singularChains_addHom_ext (f := q)
      (g := q.comp ((reducedCycles _ 0).subtype.comp (s.comp φ)) +
        (zmultiplesHom _ (q (dot (.inr ())))).comp (chainAugmentation _)) fun σ => ?_) c
    show q σ.toChain = q (s (φ σ.toChain)) + chainAugmentation _ σ.toChain • q (dot (.inr ()))
    rw [chainAugmentation_toChain, one_smul, hdot, hφ]
    rcases σ (stdSimplex.vertex 0) with x | ⟨⟩
    · rw [show part (.inl x) = .single (comp x) 1 from rfl, hs1, map_sub, sub_add_cancel]
      exact hq ((Quotient.exact (Quotient.out_eq (comp x)) : Joined _ x).map continuous_inl)
    · rw [show part (.inr ()) = 0 from rfl, map_zero]
      exact (zero_add _).symm
  refine (LinearEquiv.rank_eq (AddEquiv.ofBijective (reducedClass.comp s)
    ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun x => ?_⟩).toIntLinearEquiv).symm.trans
      (rank_finsupp_self' ℤ)
  · obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 hf
    rw [← hs f, ← hw, hφB]
  · obtain ⟨z, rfl⟩ := reducedClass_surjective x
    have h1 := hc z
    rw [show chainAugmentation (X ⊕ Unit) z = 0 from z.2, zero_smul, add_zero] at h1
    obtain ⟨w, hw⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h1.symm
    exact ⟨φ z, reducedClass_eq_of_sub_eq hw⟩

/-- With a point added, the ranks of reduced homology are the Betti numbers. -/
private theorem rank_reducedHomology (n : ℕ) :
    Module.rank ℤ (ReducedHomology (X ⊕ Unit) n) = bettiNumber n X := by
  cases n with
  | zero =>
    exact rank_reducedHomology_zero.trans
      (bettiNumber_zero_eq_mk_zerothHomotopy X).symm
  | succ n =>
    rw [(reducedHomologyEquiv _ n).toIntLinearEquiv.rank_eq]
    refine (bettiNumber_eq_rank_of_linearEquiv
      (((singularHomologyFunctor _ (n + 1)).mapIso
        ULift.moduleEquiv.toModuleIso).app _).toLinearEquiv).symm.trans ?_
    rw [bettiNumber_sum,
      bettiNumber_of_contractibleSpace n.succ_ne_zero Unit, add_zero]

/-- The alternating sum in `HasEulerChar` is the singular Euler characteristic. -/
theorem eulerCharacteristic_eq_of_hasEulerChar {χ : ℤ} (h : HasEulerChar X χ) :
    eulerCharacteristic X = χ := by
  obtain ⟨r, N, hr, hN, rfl⟩ := h
  have hb (n : ℕ) : (bettiNumber n X).toNat = r n := by
    rw [← rank_reducedHomology, hr, Cardinal.toNat_natCast]
  refine (finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn => ?_).trans
    (Finset.sum_congr rfl fun n _ => by rw [hb])
  by_contra h
  exact hn (by simp [hb, hN n (not_lt.1 (mt Finset.mem_range.2 h))])

end FurtherProofs.PropertyP
