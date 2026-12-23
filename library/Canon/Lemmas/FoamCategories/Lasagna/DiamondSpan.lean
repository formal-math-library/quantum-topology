/-
The chains at zero of the empty diagram and of the diamond.
-/
import Canon.Lemmas.FoamCategories.Lasagna.CupMap
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingEmpty
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMaps

/-!
# The chains at zero of the empty diagram and of the diamond

The classes of the empty web are the multiples of that of the empty foam, and the identity of the
diamond is minus the sum over `i < N` of the diamond taken out with the combination of dots that
is dual to `i` dots and put back with `i` dots.  At `x₁ = … = x_N = 0` only the top summand of the
combination is left, so with every ring of coefficients the empty diagram has at most one line of
chains, in the degree `0`, and the diamond at most one in each of the degrees `2 i + 1 - N`.

## Main results

* `FoamCat.IsDiamondWeb.eq_sum_cupMap_capMap`: the identity of the diamond.
* `FoamCat.Crossingless.exists_specialPart_empty_le`: the chains of the empty diagram.
* `FoamCat.Crossingless.specialPart_diamond_eq_bot`,
  `FoamCat.Crossingless.exists_specialPart_diamond_le`: the chains of the diamond.
-/

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open GlFoam GlFoam.DrawnDiagram GlFoam.CurlMaps LinkPoly.FoamEvaluation TensorProduct

variable {N : ℕ}

namespace IsDiamondWeb

variable {Γ₀ Γ : PlaneWeb} (hE : IsEmpty (Fin Γ₀.numEdges)) (hΓ : IsDiamondWeb Γ)

open Classical in
/-- **The identity of the diamond through cups and caps.** -/
theorem eq_sum_cupMap_capMap (h₀ : HasIntegralSplitting N Γ₀) (h₁ : HasIntegralSplitting N Γ)
    (x : StateSpace N ℤ Γ) :
    x = -∑ i ∈ Finset.range N, ∑ m ∈ Finset.Icc (i + 1) N, rootSym N m •
      StateSpace.foamMap N ℤ (FoamBetween.polygonStep (hΓ.isPolygonStep hE) (dotPower i))
        (StateSpace.foamMap N ℤ (FoamBetween.polygonStep (hΓ.isPolygonStep hE).symm
          (dotPower (m - (i + 1)))) x) := by
  have h := hΓ.isCycleStep hE
  have ex := hΓ.hasExits hE
  simp only [foamMap_polygonStep _ h _ ex.1 h₀.isDualWeb h₁.isDualWeb,
    foamMap_polygonStep _ h.symm _ ex.2 h₁.isDualWeb h₀.isDualWeb]
  set A := fun i => colourBlock (SlabFoam.colourMatrix N (h.slab (dotPower i)))
  set B := fun k => colourBlock (SlabFoam.colourMatrix N (h.symm.slab (dotPower k)))
  obtain ⟨ε, hε⟩ := hΓ.exists_pigmentEquiv (N := N)
  let g : {γ // γ ∈ Γ₀.colourings N} := ⟨fun e => hE.elim e, Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun e => hE.elim e, fun e => hE.elim e, fun e => hE.elim e,
      fun p i => ⟨fun ⟨e, _⟩ => hE.elim e, fun ⟨e, _⟩ => hE.elim e⟩⟩⟩
  have hg : ∀ g' : {γ // γ ∈ Γ₀.colourings N}, g' = g := fun g' =>
    Subtype.ext (funext fun e => hE.elim e)
  have hw : ∀ a, ∃ u v : RatFun (Fin N) ℤ,
      u * v * ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j = -1 ∧
        (∀ i, A i g (ε a) = varFun a ^ i * u) ∧ ∀ k, B k (ε a) g = varFun a ^ k * v := fun a => by
    have hs : IsPigmentStep g.1 (ε a).1 {a} diamondCorner := by
      rw [hε]
      exact (hΓ.isPigmentStep_const_iff hE _ a a).2 rfl
    have ig := (Finset.mem_filter.1 g.2).2
    have ia := (Finset.mem_filter.1 (ε a).2).2
    obtain ⟨y, hb, ht, hS, e₁⟩ := h.exists_colourMatrix_eq ig ia (h₀.isFillable ig)
      (h₁.isFillable ia) hs
    obtain ⟨y', hb', ht', -, e₂⟩ := h.symm.exists_colourMatrix_eq ia ig (h₁.isFillable ia)
      (h₀.isFillable ig) hs.rev
    refine ⟨_, _, transferWeight_circle h (hΓ.netFlow_side_top hE) ex.1 ex.2 1 1 y y' hS
      (hb'.trans ht.symm) (ht'.trans hb.symm) (hb.symm ▸ h₀.isFillable ig)
      (ht.symm ▸ h₁.isFillable ia)
      (fun i j => (crossings_eq_empty_of_injective hΓ.tail_head_injective.1 _ _ i j).trans
        (crossings_eq_empty_of_injective (fun e => hE.elim e) _ _ i j).symm)
      (fun i j => (crossings_eq_empty_of_injective hΓ.tail_head_injective.2 _ _ i j).trans
        (crossings_eq_empty_of_injective (fun e => hE.elim e) _ _ i j).symm), fun i => ?_,
      fun k => ?_⟩
    · simp only [A, colourBlock, Matrix.submatrix_apply]
      rw [e₁, rename_dotPower, map_pow, ← varFun]
    · simp only [B, colourBlock, Matrix.submatrix_apply]
      rw [e₂, rename_dotPower, map_pow, ← varFun]
  have hid : -∑ i ∈ Finset.range N, ∑ m ∈ Finset.Icc (i + 1) N,
      nodalCoeff N m • (B (m - (i + 1)) * A i) = 1 := by
    ext γ γ'
    obtain ⟨a, rfl⟩ := ε.surjective γ
    obtain ⟨b, rfl⟩ := ε.surjective γ'
    obtain ⟨ua, va, hwa, hAa, hBa⟩ := hw a
    obtain ⟨ub, vb, -, hAb, -⟩ := hw b
    have hmul : ∀ k i, (B k * A i) (ε a) (ε b) = varFun a ^ k * va * (varFun b ^ i * ub) := by
      intro k i
      rw [Matrix.mul_apply, Finset.sum_eq_single g (fun g' _ hg' => absurd (hg g') hg')
        fun hn => absurd (Finset.mem_univ g) hn, hBa, hAb]
    simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hmul,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
    have hs := sum_coeff_nodal_erase_mul_pow (Finset.mem_univ a) (Finset.mem_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have e : ∀ i, ∑ m ∈ Finset.Icc (i + 1) N,
        nodalCoeff N m * (varFun a ^ (m - (i + 1)) * va * (varFun b ^ i * ub)) =
        va * ub * ((Lagrange.nodal (Finset.univ.erase a) varFun).coeff i * varFun b ^ i) :=
      fun i => by
      rw [coeff_nodal_erase (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [coeff_nodal_univ (Finset.mem_Icc.1 hm).2]
      ring
    simp only [e]
    rw [← Finset.mul_sum, hs]
    split_ifs with hab
    · subst hab
      obtain rfl : ua = ub := by simpa using (hAa 0).symm.trans (hAb 0)
      linear_combination -hwa
    · rw [mul_zero, neg_zero]
  have hmap : ∀ (i k : ℕ), HasColourBlock (((h.slab (dotPower i)).map h₀.isDualWeb h₁.isDualWeb).comp
      ((h.symm.slab (dotPower k)).map h₁.isDualWeb h₀.isDualWeb)) (B k * A i) := fun i k =>
    (SlabFoam.hasColourBlock_map _ _ _).comp (SlabFoam.hasColourBlock_map _ _ _)
  have hsum := (HasColourBlock.sum (Finset.range N) fun i _ =>
    HasColourBlock.sum (Finset.Icc (i + 1) N) fun m _ =>
      (hmap i (m - (i + 1))).smul (rootSym N m)).smul (-1 : SymPoly N ℤ)
  simp only [NegMemClass.coe_neg, OneMemClass.coe_one, map_neg, map_one, neg_smul, one_smul] at hsum
  have e := hsum.unique (hid.symm ▸ HasColourBlock.id (N := N) (Γ := Γ))
  simpa [LinearMap.neg_apply, LinearMap.sum_apply] using (LinearMap.congr_fun e x).symm

end IsDiamondWeb

namespace Crossingless

open Witness StateSpace

/-- The state space of the empty web consists of the multiples of the class of the empty foam, and
the factor of a class of degree `j` has monomials of degree `j / 2` only. -/
theorem exists_eq_smul_unit {Γ : PlaneWeb} (h : Γ = PlaneWeb.empty) :
    ∃ u : StateSpace N ℤ Γ, ∀ j, ∀ x ∈ StateSpace.part N ℤ Γ j, ∃ p : SymPoly N ℤ,
      x = p • u ∧ ∀ d ∈ p.1.support, 2 * (d.degree : ℤ) = j := by
  subst h
  refine ⟨foamClass N ℤ emptyBetween, fun j x hx =>
    ⟨emptyPairing N ℤ x, ?_, two_mul_degree_emptyPairing N ℤ hx⟩⟩
  have hsub : ∀ γ : Fin PlaneWeb.empty.numEdges → Finset (Fin N), γ = fun e => e.elim0 :=
    fun γ => funext fun e => e.elim0
  have hval : ∀ y : colourLattice N PlaneWeb.empty,
      algebraMap (SymPoly N ℤ) (RatFunInt N) (emptyPairing N ℤ (classOfVector N _ y)) =
        y.1 (fun e => e.elim0) * FoamBetween.colourCovector N emptyBetween fun e => e.elim0 := fun y => by
    refine (pairingWith_classOfVector y emptyBetween).trans ?_
    rw [dotProduct, Finset.sum_eq_single (fun e => e.elim0) (fun γ _ hγ => absurd (hsub γ) hγ)
      fun hn => absurd (Finset.mem_univ _) hn]
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  obtain ⟨w, hw⟩ := classOfVector_surjective (foamClass N ℤ (emptyBetween))
  have h1 := hval w
  rw [hw, emptyPairing_empty, map_one] at h1
  rw [← hw, ← map_smul]
  congr 1
  refine Subtype.ext (funext fun γ => ?_)
  rw [hsub γ, Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, hval v]
  linear_combination (v.1 fun e => e.elim0) * h1

/-- A symmetric polynomial without constant term kills at zero. -/
theorem mkQ_smul_eq_zero {D : DrawnDiagram} {i : ℤ} {p : SymPoly N ℤ}
    (hp : MvPolynomial.constantCoeff p.1 = 0) (x : D.Chain N ℤ i) :
    (Submodule.Quotient.mk (p • x) : D.ReducedChain N ℤ i) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hp Submodule.mem_top)

variable (N) (k : Type) [CommRing k]

set_option maxHeartbeats 800000 in
/-- With every ring of coefficients the chains of the empty diagram at zero lie in the degree `0`,
on one line. -/
theorem exists_specialPart_empty_le :
    ∃ u : emptyDiagram.SpecialChain N ℤ k 0, ∀ j,
      emptyDiagram.specialPart N ℤ k 0 j ≤ if j = 0 then k ∙ u else ⊥ := by
  classical
  have hzero : ∀ r : emptyDiagram.State, emptyDiagram.stateShift N r = 0 := fun r => by
    simp [stateShift]
  choose u hu using fun r : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} =>
    exists_eq_smul_unit (N := N) (emptyDiagram_resolution r.1)
  refine ⟨(1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk u, fun j => ?_⟩
  rw [specialPart, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  let r₀ : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} :=
    ⟨fun c => c.elim0, by simp [stateDegree]⟩
  have hr : ∀ r, r = r₀ := fun r => Subtype.ext (funext fun c => c.elim0)
  obtain ⟨p, hp, hdeg⟩ := hu r₀ j (x r₀) (by
    have := (Submodule.mem_pi.1 hx) r₀ trivial
    rwa [hzero, sub_zero] at this)
  have hxp : x = p • u := funext fun r => by rw [hr r]; exact hp
  subst hxp
  show (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk (p • u) : emptyDiagram.ReducedChain N ℤ 0) ∈ _
  split_ifs with hj
  · let c : ℤ := MvPolynomial.constantCoeff p.1
    have hc : MvPolynomial.constantCoeff (p - algebraMap ℤ (SymPoly N ℤ) c).1 = 0 := by
      show MvPolynomial.constantCoeff (p.1 - algebraMap ℤ (MvPolynomial (Fin N) ℤ) c) = 0
      simp [c]
    have e : (Submodule.Quotient.mk (p • u) : emptyDiagram.ReducedChain N ℤ 0) =
        c • Submodule.Quotient.mk u := by
      have h := mkQ_smul_eq_zero (D := emptyDiagram) (i := 0) hc u
      have e₀ : (p - algebraMap ℤ (SymPoly N ℤ) c) • u = p • u - c • u := by
        exact (sub_smul (M := emptyDiagram.Chain N ℤ 0) p _ u).trans
          (congrArg _ (algebraMap_smul (SymPoly N ℤ) c u))
      rw [e₀, Submodule.Quotient.mk_sub, sub_eq_zero] at h
      exact h
    rw [e, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul k]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · have hc : MvPolynomial.constantCoeff p.1 = 0 := by
      by_contra hne
      refine hj ((hdeg 0 (MvPolynomial.mem_support_iff.2 ?_)).symm.trans (by simp))
      rwa [MvPolynomial.constantCoeff_eq] at hne
    rw [mkQ_smul_eq_zero hc, TensorProduct.tmul_zero]
    exact zero_mem _

variable {N}

/-- Without crossings a chain map in the degree `0` is its component. -/
theorem toFun_zero_apply {D D' : DrawnDiagram} {d : ℤ} (hD : D.numCrossings = 0)
    (F : GradedChainMap N D D' d) (x : D.Chain N ℤ 0)
    (r : {r : D.State // D.stateDegree r = 0}) (s : {s : D'.State // D'.stateDegree s = 0}) :
    F.toFun 0 x s = F.component r.1 s.1 (x r) := by
  obtain ⟨r, hr⟩ := r
  obtain ⟨s, hs⟩ := s
  have key : ∀ (i : ℤ) (e : D.stateDegree r = i) (y : D.Chain N ℤ i)
      (e' : D'.stateDegree s = i), F.toFun i y ⟨s, e'⟩ = F.component r s (y ⟨r, e⟩) := by
    rintro i rfl y e'
    exact toFun_apply hD F r y s e'
  exact key 0 hr x hs

set_option maxHeartbeats 800000 in
/-- With every ring of coefficients the chains of the diamond at zero are put in by the cups from
those of the empty diagram. -/
theorem exists_cups_span_diamond (N : ℕ) :
    ∃ (F : ∀ i : Fin N, GradedChainMap N emptyDiagram (DrawnCurves.diamond true 1 one_pos)
        (2 * ((i : ℕ) : ℤ) - ((N : ℤ) - 1))),
      ∀ j, (DrawnCurves.diamond true 1 one_pos).specialPart N ℤ k 0 j ≤
        ⨆ i : Fin N, (emptyDiagram.specialPart N ℤ k 0
          (j + ((N : ℤ) - 1) - 2 * ((i : ℕ) : ℤ))).map ((F i).specialMap k 0) := by
  classical
  choose F hF using fun i : ℕ => (exists_cup_cap_chainMaps N i).1
  choose G hG using fun i : ℕ => (exists_cup_cap_chainMaps N i).2
  refine ⟨fun i => F i, fun j => ?_⟩
  let D := DrawnCurves.diamond true 1 one_pos
  let r₀ : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} :=
    ⟨fun c => c.elim0, by simp [stateDegree]⟩
  have hid : ∀ x : D.Chain N ℤ 0, x = -∑ i ∈ Finset.range N, ∑ m ∈ Finset.Icc (i + 1) N,
      rootSym N m • (F i).toFun 0 ((G (m - (i + 1))).toFun 0 x) := fun x => funext fun s => by
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply]
    conv_lhs => rw [(isDiamondWeb_resolution s.1).eq_sum_cupMap_capMap
      (diamond_resolution_facts r₀.1 s.1).1
      (emptyDiagram.hasIntegralSplitting_resolution N r₀.1)
      (D.hasIntegralSplitting_resolution N s.1) (x s)]
    simp only [toFun_zero_apply (D := emptyDiagram) rfl _ _ r₀,
      toFun_zero_apply (D := D) rfl _ x s, hF, hG]
  rw [specialPart, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have e : (Submodule.Quotient.mk x : D.ReducedChain N ℤ 0) = -∑ i : Fin N,
      Submodule.Quotient.mk ((F i).toFun 0 ((G (N - ((i : ℕ) + 1))).toFun 0 x)) := by
    conv_lhs => rw [hid x]
    rw [Finset.sum_range fun i => ∑ m ∈ Finset.Icc (i + 1) N,
      rootSym N m • (F i).toFun 0 ((G (m - (i + 1))).toFun 0 x), ← Submodule.mkQ_apply, map_neg,
      map_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_sum, Finset.sum_eq_single N]
    · rw [show rootSym N N = 1 from Subtype.ext (by simp [rootSym, Vinyl.rootCoeff]), one_smul]
      rfl
    · intro m hm hne
      refine mkQ_smul_eq_zero ?_ _
      refine MvPolynomial.IsHomogeneous.coeff_eq_zero (isHomogeneous_rootSym N m) ?_
      have := (Finset.mem_Icc.1 hm).2
      simp
      omega
    · exact fun hn => absurd (Finset.mem_Icc.2 ⟨by have := i.2; omega, le_rfl⟩) hn
  show (1 : k) ⊗ₜ[ℤ] (Submodule.Quotient.mk x : D.ReducedChain N ℤ 0) ∈ _
  rw [e, TensorProduct.tmul_neg, TensorProduct.tmul_sum]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
    ⟨(1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk ((G (N - ((i : ℕ) + 1))).toFun 0 x),
      Submodule.tmul_mem_baseChange_of_mem _ ⟨_, ?_, rfl⟩, GradedChainMap.specialMap_tmul_mk _ _ _ _ _⟩)
  have h := (G (N - ((i : ℕ) + 1))).shifts 0 j x hx
  have hi := i.2
  rw [show j + (2 * ((N - ((i : ℕ) + 1) : ℕ) : ℤ) - ((N : ℤ) - 1)) =
    j + ((N : ℤ) - 1) - 2 * ((i : ℕ) : ℤ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at h
  exact h

variable (N)

/-- The chains of the diamond at zero lie in the degrees `2 i + 1 - N` with `i < N`. -/
theorem specialPart_diamond_eq_bot {j : ℤ} (hj : ∀ i < N, j ≠ 2 * (i : ℤ) + 1 - N) :
    (DrawnCurves.diamond true 1 one_pos).specialPart N ℤ k 0 j = ⊥ := by
  obtain ⟨F, hF⟩ := exists_cups_span_diamond k N
  obtain ⟨u, hu⟩ := exists_specialPart_empty_le N k
  refine le_bot_iff.1 ((hF j).trans (iSup_le fun i => ?_))
  have h := hu (j + ((N : ℤ) - 1) - 2 * ((i : ℕ) : ℤ))
  rw [if_neg fun e => hj i i.2 (by omega), le_bot_iff] at h
  rw [h, Submodule.map_bot]

/-- The chains of the diamond at zero in one degree lie on a line. -/
theorem exists_specialPart_diamond_le (j : ℤ) :
    ∃ x, (DrawnCurves.diamond true 1 one_pos).specialPart N ℤ k 0 j ≤ k ∙ x := by
  by_cases hj : ∀ i < N, j ≠ 2 * (i : ℤ) + 1 - N
  · exact ⟨0, by rw [specialPart_diamond_eq_bot N k hj]; exact bot_le⟩
  · simp only [ne_eq, not_forall, not_not] at hj
    obtain ⟨i₀, hi₀, rfl⟩ := hj
    obtain ⟨F, hF⟩ := exists_cups_span_diamond k N
    obtain ⟨u, hu⟩ := exists_specialPart_empty_le N k
    refine ⟨(F ⟨i₀, hi₀⟩).specialMap k 0 u, (hF _).trans (iSup_le fun i => ?_)⟩
    refine (Submodule.map_mono (hu _)).trans ?_
    split_ifs with h
    · obtain rfl : i = ⟨i₀, hi₀⟩ := Fin.ext (show (i : ℕ) = i₀ by omega)
      rw [Submodule.map_span, Set.image_singleton]
    · rw [Submodule.map_bot]
      exact bot_le

end Crossingless

end FoamCat
