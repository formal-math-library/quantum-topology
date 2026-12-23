import Canon.Lemmas.Links3.Proofs.Manifold.StandardKahlerForm
import Canon.Lemmas.Manifold.MetricPullback
import Canon.Published3.Complex.HermitianHodgeStar

/-!
# The star operator of a positive form of type (1, 1)

The proof of the Hodge-Riemann relations has star operators of a form `w` of degree two on `ℂ^d`:
complex frames carry them to the star operator of the standard form.  They are the official Hodge
stars of the fundamental form `w`, up to a sign that depends on the degree alone.

## Main results

* `Published3.Links.HermitianStar.apply_eq_hodgeStar`: the official star of a fundamental form is
  the Hodge star of the metric.
* `Published3.Links.HermitianStar.isStarAt_iff`: the star operators agree.
-/

open Bundle Module HodgeRiemann HodgeRiemann.Form
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.HermitianStar

open CoordinateForms KahlerHodgeStar

variable {d k l : ℕ}

section InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V']

/-- The Hodge star commutes with continuous linear maps of the values. -/
theorem hodgeStar_comp {n : ℕ} [Fact (finrank ℝ W = n)] (o : Orientation ℝ W (Fin n))
    (L : V →L[ℝ] V') (α : W [⋀^Fin k]→L[ℝ] V) :
    o.hodgeStar l (L.compContinuousAlternatingMap α) =
      L.compContinuousAlternatingMap (o.hodgeStar l α) := by
  simp only [Orientation.hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · ext v
    simp [map_sum]
  · ext v
    exact (map_zero L).symm

/-- The Hodge star does not depend on the number that names the dimension. -/
theorem hodgeStar_reindex {m n : ℕ} [Fact (finrank ℝ W = m)] [Fact (finrank ℝ W = n)] (h : m = n)
    (b : Basis (Fin m) ℝ W) (α : W [⋀^Fin k]→L[ℝ] V) :
    (b.reindex (finCongr h)).orientation.hodgeStar l α = b.orientation.hodgeStar l α := by
  subst h
  simp

end InnerProductSpace

/-- The real coordinates of `ℂ^d` in their order. -/
theorem coordIndex_apply (h : finrank ℝ (Fin d → ℂ) = d * 2) (i : Fin (finrank ℝ (Fin d → ℂ))) :
    coordIndex d i = toLex (finProdFinEquiv.symm (Fin.cast h i)) := by
  have hm : StrictMono fun j : Fin (finrank ℝ (Fin d → ℂ)) =>
      (toLex (finProdFinEquiv.symm (Fin.cast h j)) : Coord d) := fun a b hab => by
    have hab' : (a : ℕ) < b := hab
    rw [Prod.Lex.toLex_lt_toLex]
    simp only [finProdFinEquiv_symm_apply, Fin.lt_def, Fin.ext_iff, Fin.coe_divNat, Fin.coe_modNat,
      Fin.val_cast]
    omega
  have hs : Function.Surjective fun j : Fin (finrank ℝ (Fin d → ℂ)) =>
      (toLex (finProdFinEquiv.symm (Fin.cast h j)) : Coord d) :=
    toLex.surjective.comp (finProdFinEquiv.symm.surjective.comp (finCongr h).surjective)
  exact DFunLike.congr_fun (Subsingleton.elim (coordIndex d) (hm.orderIsoOfSurjective _ hs)) i

/-- The official real basis of `ℂ^d` has the vectors of the real coordinates in their order. -/
theorem map_coordBasis (h : finrank ℝ (EuclideanSpace ℂ (Fin d)) = finrank ℝ (Fin d → ℂ)) :
    ((coordBasis d).reindex (coordIndex d).symm.toEquiv).map
        (WithLp.linearEquiv 2 ℝ (Fin d → ℂ)).symm =
      (Manifold.complexRealBasis d).reindex (finCongr h) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  have h2 : finrank ℝ (Fin d → ℂ) = d * 2 := by
    rw [finrank_real_of_complex, finrank_fin_fun, mul_comm]
  have h1 : ((coordBasis d).reindex (coordIndex d).symm.toEquiv) i = coordVec (coordIndex d i) := by
    simp [coordBasis_apply]
  have h3 : ((Manifold.complexRealBasis d).reindex (finCongr h)) i =
      ![1, Complex.I] (Fin.cast h2 i).modNat •
        EuclideanSpace.single (Fin.cast h2 i).divNat (1 : ℂ) := by
    simp [Manifold.complexRealBasis]
  rw [Basis.map_apply, h1, coordIndex_apply h2, h3]
  simp only [coordVec, finProdFinEquiv_symm_apply, ofLex_toLex]
  generalize (Fin.cast h2 i).modNat = c
  refine PiLp.ext fun j => ?_
  fin_cases c <;> simp

/-- The official star with any number equal to the dimension. -/
theorem isHermitianHodgeStar_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {m : ℕ}
    (hm : finrank ℂ V = m) {w : V [⋀^Fin 2]→L[ℝ] ℝ}
    {S : (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin l]→L[ℝ] ℂ)} :
    haveI : Fact (finrank ℝ (EuclideanSpace ℂ (Fin m)) = _) := ⟨rfl⟩
    IsHermitianHodgeStar w S ↔ ∃ φ : V ≃L[ℂ] EuclideanSpace ℂ (Fin m),
      (∀ u v : V, w ![u, v] = (inner ℂ (φ u) (φ v)).im) ∧
        ∀ (α : V [⋀^Fin k]→L[ℝ] ℂ) (v : Fin l → V),
          S α v = (Manifold.complexRealBasis m).orientation.hodgeStar l
            (α.compContinuousLinearMap (φ.symm.toContinuousLinearMap.restrictScalars ℝ))
              (φ ∘ v) := by
  subst hm
  rfl

/-- **The official star of a fundamental form on `ℂ^d` is the Hodge star of its metric.** -/
theorem apply_eq_hodgeStar {w : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {S : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ)}
    (hS : IsHermitianHodgeStar w S)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z)} {z : Fin d → ℂ}
    (hg : ∀ u v : Fin d → ℂ, g.inner z u v = w ![u, Complex.I • v])
    (α : (z : Fin d → ℂ) → TangentSpace 𝓘(ℝ, Fin d → ℂ) z [⋀^Fin k]→L[ℝ] ℂ) :
    S (α z) = Manifold.hodgeStar g (complexOrientation d) l α z := by
  obtain ⟨φ, hφ, hS⟩ := (isHermitianHodgeStar_iff (finrank_fin_fun ℂ)).1 hS
  let : RiemannianBundle (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) = finrank ℝ (Fin d → ℂ)) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin d → ℂ))
  have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin d)) = _) := ⟨rfl⟩
  have h : finrank ℝ (EuclideanSpace ℂ (Fin d)) = finrank ℝ (Fin d → ℂ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℂ)).finrank_eq
  have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin d)) = finrank ℝ (Fin d → ℂ)) := ⟨h⟩
  have hi : ∀ u v : Fin d → ℂ, inner ℝ (φ u) (φ v) = g.inner z u v := fun u v => by
    rw [hg, hφ, map_smul, inner_smul_right, PiLp.inner_apply, PiLp.inner_apply, Complex.I_mul_im,
      Complex.re_sum]
    rfl
  let A : TangentSpace 𝓘(ℝ, Fin d → ℂ) z ≃ₗ[ℝ] EuclideanSpace ℂ (Fin d) :=
    φ.toLinearEquiv.restrictScalars ℝ
  let Φ : TangentSpace 𝓘(ℝ, Fin d → ℂ) z ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) :=
    A.isometryOfInner hi
  have key := Orientation.hodgeStar_compContinuousLinearMap_map
    ((complexOrientation d).toFun z) Φ
    (o' := ((Manifold.complexRealBasis d).reindex (finCongr h)).orientation) ?_ l
    ((α z).compContinuousLinearMap (φ.symm.toContinuousLinearMap.restrictScalars ℝ))
  · rw [hodgeStar_reindex] at key
    refine ContinuousAlternatingMap.ext fun v => (hS (α z) v).trans ?_
    refine (congrArg (fun β => β v) key).trans ?_
    refine congrArg (fun β => ((complexOrientation d).toFun z).hodgeStar l β v)
      (ContinuousAlternatingMap.ext fun u => ?_)
    exact congrArg (α z) (funext fun i => φ.symm_apply_apply (u i))
  · let T := WithLp.linearEquiv 2 ℂ (Fin d → ℂ)
    have hU := (Basis.orientation_comp_linearEquiv_eq_iff_det_pos
      ((Manifold.complexRealBasis d).reindex (finCongr h))
      ((T.trans φ.toLinearEquiv).restrictScalars ℝ)).2 (by
        change 0 < LinearMap.det ((T.trans φ.toLinearEquiv).toLinearMap.restrictScalars ℝ)
        rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
        exact (T.trans φ.toLinearEquiv).isUnit_det'.ne_zero)
    rw [← hU, ← map_coordBasis]
    refine (Basis.orientation_map _ _).symm.trans (congrArg Basis.orientation ?_)
    exact Basis.eq_of_apply_eq fun i => rfl

/-- The official star of a fundamental form on real forms. -/
theorem apply_ofReal {w : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {S : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ)}
    (hS : IsHermitianHodgeStar w S)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z)} {z : Fin d → ℂ}
    (hg : ∀ u v : Fin d → ℂ, g.inner z u v = w ![u, Complex.I • v])
    (α : (z : Fin d → ℂ) → TangentSpace 𝓘(ℝ, Fin d → ℂ) z [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin l → Fin d → ℂ) :
    S (Complex.ofRealCLM.compContinuousAlternatingMap (α z)) v =
      (Manifold.hodgeStar g (complexOrientation d) l α z v : ℝ) := by
  refine (congrArg (fun β => β v) (apply_eq_hodgeStar hS hg fun z =>
    Complex.ofRealCLM.compContinuousAlternatingMap (α z))).trans ?_
  let : RiemannianBundle (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) = finrank ℝ (Fin d → ℂ)) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin d → ℂ))
  exact congrArg (fun β => β v) (hodgeStar_comp ((complexOrientation d).toFun z)
    Complex.ofRealCLM (α z))

/-- A complex linear isomorphism that carries a form to the standard one gives an official star. -/
theorem exists_isHermitianHodgeStar {w : (Fin d → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (φ : (Fin d → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin d))
    (hφ : ∀ u v : Fin d → ℂ, w ![u, v] = (inner ℂ (φ u) (φ v)).im) (k l : ℕ) :
    ∃ S : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ),
      IsHermitianHodgeStar w S := by
  have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin d)) = _) := ⟨rfl⟩
  let o := (Manifold.complexRealBasis d).orientation
  let φ' := φ.toContinuousLinearMap.restrictScalars ℝ
  let ψ := φ.symm.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨{ toFun α := (o.hodgeStar l (α.compContinuousLinearMap ψ)).compContinuousLinearMap φ'
            map_add' α β := ?_
            map_smul' c α := ?_ }, (isHermitianHodgeStar_iff (finrank_fin_fun ℂ)).2
              ⟨φ, hφ, fun α v => rfl⟩⟩
  · ext v
    exact congrArg (fun β => β (φ' ∘ v)) ((o.hodgeStar l).map_add (α.compContinuousLinearMap ψ)
      (β.compContinuousLinearMap ψ))
  · ext v
    exact congrArg (fun β => β (φ' ∘ v)) (hodgeStar_comp (l := l) o
      (c • ContinuousLinearMap.id ℝ ℂ) (α.compContinuousLinearMap ψ))

/-- A form of degree `k` is determined by its alternating form of that degree. -/
theorem eq_of_alternating_eq {f f' : Form d} (hf : f ∈ gr d k) (hf' : f' ∈ gr d k)
    (h : alternating k f = alternating k f') : f = f' := by
  funext s
  by_cases hs : s.card = k
  · have h1 := alternating_apply_coordVec f ⟨s, hs⟩
    rw [h, alternating_apply_coordVec] at h1
    exact h1.symm
  · rw [hf s hs, hf' s hs]

/-- On real forms of degree `k` a star operator of `w` is the official star of the fundamental form
`w`, up to the sign of the degree. -/
theorem apply_of_isStarAt {w : Form d} {st : Form d →ₗ[ℝ] Form d} (h : IsStarAt w st)
    {S : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ)}
    (hS : IsHermitianHodgeStar (alternating 2 w) S) (hkl : k + l = 2 * d) (f : Form d)
    (v : Fin l → Fin d → ℂ) :
    S (Complex.ofRealCLM.compContinuousAlternatingMap (alternating k f)) v =
      (hodgeSign k * alternating l (st f) v : ℝ) := by
  obtain ⟨g, hg⟩ := exists_metric (w := fun _ => w) contDiff_const fun _ =>
    h.imp fun _ h => h.1
  refine (apply_ofReal hS (hg 0) (fun _ => alternating k f) v).trans (congrArg _ ?_)
  rw [alternating_of_isStarAt h (hg 0) hkl fun _ => f]
  refine Eq.trans ?_ (mul_assoc (hodgeSign k) (hodgeSign k) _)
  rw [hodgeSign_mul_self, one_mul]
  rfl

/-- **The star operators agree**: `st` is a star operator of `w` exactly when `w` has degree two
and, in the degrees `k` and `2 d - k`, the operator `(-1) ^ (k (k + 1) / 2) st` on real forms is the
official Hodge star of the fundamental form `w`. -/
theorem isStarAt_iff {w : Form d} {st : Form d →ₗ[ℝ] Form d} :
    IsStarAt w st ↔ w ∈ gr d 2 ∧ ∀ k l, k + l = 2 * d →
      ∃ S : ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ),
        IsHermitianHodgeStar (alternating 2 w) S ∧ ∀ f v,
          S (Complex.ofRealCLM.compContinuousAlternatingMap (alternating k f)) v =
            (hodgeSign k * alternating l (st f) v : ℝ) := by
  have hstd : standardForm d ∈ gr d 2 :=
    sum_mem fun j _ => mul_mem_gr (coordForm_mem_gr _) (coordForm_mem_gr _)
  let T := WithLp.linearEquiv 2 ℂ (Fin d → ℂ)
  refine ⟨fun h => ?_, fun ⟨hw, H⟩ => ?_⟩
  · obtain ⟨G, hG, -⟩ := id h
    refine ⟨?_, fun k l hkl => ?_⟩
    · rw [← pullback_symm_apply G w, hG]
      exact pullback_mem_gr _ hstd
    obtain ⟨S, hS⟩ := exists_isHermitianHodgeStar (w := alternating 2 w)
      (G.symm.trans T.symm).toContinuousLinearEquiv (fun u v => by
        refine Eq.trans ?_ (StandardKahlerForm.alternating_standardForm_eq _ _)
        rw [← hG, alternating_pullback]
        refine congrArg _ (funext fun i => ?_)
        fin_cases i <;> simp [T]) k l
    exact ⟨S, hS, apply_of_isStarAt h hS hkl⟩
  · obtain ⟨S, hS, -⟩ := H 0 (2 * d) (zero_add _)
    obtain ⟨φ, hφ, -⟩ := (isHermitianHodgeStar_iff (finrank_fin_fun ℂ)).1 hS
    let G : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := T.symm.trans φ.symm.toLinearEquiv
    have hG : pullback (G.toLinearMap.restrictScalars ℝ) w = standardForm d := by
      refine eq_of_alternating_eq (pullback_mem_gr _ hw) hstd
        (ContinuousAlternatingMap.ext fun v => ?_)
      have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
      have hGv : G.toLinearMap.restrictScalars ℝ ∘ v = ![G (v 0), G (v 1)] :=
        funext fun i => by fin_cases i <;> rfl
      rw [alternating_pullback, hGv, hφ, hv]
      refine Eq.trans ?_ (StandardKahlerForm.alternating_standardForm_eq
        (T.symm (v 0)) (T.symm (v 1))).symm
      simp [G, EmbeddedKahler.symplecticForm]
    have h : IsStarAt w ((pullback (G.symm.toLinearMap.restrictScalars ℝ)).toLinearMap ∘ₗ
        stdStar d ∘ₗ (pullback (G.toLinearMap.restrictScalars ℝ)).toLinearMap) :=
      ⟨G, hG, fun f => pullback_symm_apply G.symm _⟩
    convert h using 1
    refine LinearMap.ext fun f => funext fun s => ?_
    obtain ⟨k, hk⟩ : ∃ k, k + s.card = 2 * d := ⟨_, Nat.sub_add_cancel (card_le_two_mul s)⟩
    obtain ⟨S, hS, hst⟩ := H k s.card hk
    refine (alternating_apply_coordVec _ ⟨s, rfl⟩).symm.trans
      (Eq.trans ?_ (alternating_apply_coordVec _ ⟨s, rfl⟩))
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hodgeSign_mul_self k))
      (Complex.ofReal_injective ((hst f _).symm.trans (apply_of_isStarAt h hS hk f _)))

end Published3.Links.HermitianStar
