/-
Khovanov's complex written out in foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovComparison
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovRules

/-!
# Khovanov's complex written out in foams

The chains of an uncoloured diagram at zero, for `N = 3` and integral coefficients, are the
combinations of foams into its flattenings, and such a combination vanishes when its composites with
all foams out of the flattenings evaluate to zero by Khovanov's rules.

## Main results

* `KhovanovFoam.exists_specialChain_foams`: the chains, their degrees and the differential.
* `KhovanovFoam.exists_specialComplex_foams`: the complex in one degree.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace KhovanovFoam

open GlFoam.DrawnDiagram

/-- The pairing of a combination of foams with one foam. -/
theorem pairing_single_right {Γ : Web} (u : Foam .empty Γ →₀ ℤ) (V : Foam Γ .empty) :
    pairing Γ u (Finsupp.single V 1) =
      u.sum fun U n => n * value (U.stack V).vertex (U.stack V).dots := by
  simp [pairing, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]

/-- A combination of foams vanishes when its composites with all foams out of the web evaluate to
zero. -/
theorem Space.mk_eq_zero_iff {Γ : Web} (u : Foam .empty Γ →₀ ℤ) :
    (Submodule.Quotient.mk u : Space Γ) = 0 ↔ ∀ V : Foam Γ .empty,
      u.sum (fun U n => n * value (U.stack V).vertex (U.stack V).dots) = 0 := by
  simp only [← pairing_single_right]
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  exact ⟨fun hu V => by rw [hu, LinearMap.zero_apply],
    fun hu => Finsupp.lhom_ext' fun V => LinearMap.ext_ring (hu V)⟩

/-- The elements of degree `j` are the classes of combinations of foams of degree `j`. -/
theorem Space.mem_part_iff {Γ : Web} {j : ℤ} (x : Space Γ) : x ∈ Space.part Γ j ↔
    ∃ u : Foam .empty Γ →₀ ℤ, Submodule.Quotient.mk u = x ∧ ∀ U ∈ u.support, U.degree = j := by
  have hl : Finsupp.linearCombination ℤ (foamClass (Γ := Γ)) = (LinearMap.ker (pairing Γ)).mkQ :=
    Finsupp.lhom_ext' fun U => LinearMap.ext_ring <| by simp [foamClass]
  refine (Finsupp.mem_span_image_iff_linearCombination ℤ (v := foamClass)
    (s := {U | U.degree = j})).trans ?_
  rw [hl]
  exact exists_congr fun u => and_comm

/-- **The chains at `x₁ = x₂ = x₃ = 0` are the terms of Khovanov's complex `F(D)`, written out in
foams**, for `N = 3`, `k = L = ℤ` and an uncoloured diagram `D`: in homological degree `i - p₋` they
are the combinations of foams from the empty web to the webs `D_J` with `i` elements in `J`, and
such a combination vanishes when its composites with all foams from `D_J` to the empty web evaluate
to zero by his rules.  The degree of a foam is moved up by `3 p₋ - 2 p₊ - i`, and the differential
composes foams with the basic cobordisms, with any signs that make the squares of the cube
anticommute. -/
theorem exists_specialChain_foams (D : GlFoam.DrawnDiagram) (h : D.IsUncoloured)
    {F : PreFoam → ℤ} (hF : PreFoam.IsEvaluation F)
    {s : Finset (Fin D.numCrossings) → Fin D.numCrossings → ℤˣ} (hs : ∀ J b c, b ∉ J → c ∉ J →
      b ≠ c → s J b * s (insert b J) c = -(s J c * s (insert c J) b)) :
    ∃ q : ∀ i : ℤ, (∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
        Foam .empty (D.flattening h J.1) →₀ ℤ) →ₗ[ℤ] D.SpecialChain 3 ℤ ℤ i,
      (∀ i, Function.Surjective (q i)) ∧
      (∀ i u, q i u = 0 ↔ ∀ J (V : Foam _ .empty),
        (u J).sum (fun U n => n * F (preFoam (U.stack V).vertex (U.stack V).dots)) = 0) ∧
      (∀ i j x, x ∈ D.specialPart 3 ℤ ℤ i j ↔ ∃ u, q i u = x ∧ ∀ J, ∀ U ∈ (u J).support,
        U.degree + 3 * D.numPositive - 2 * D.numNegative - J.1.card = j) ∧
      ∀ i u, D.specialDifferential 3 ℤ ℤ i (i + 1) (q i u) = q (i + 1) fun J =>
        ∑ b : {b // b ∈ J.1}, s (J.1.erase b) b •
          (u (eraseIndex J b)).mapDomain fun U => U.stack (D.basicFoam h b.2) := by
  obtain rfl := hF.eq_value
  obtain ⟨e, hpart, hd⟩ := D.exists_specialChain_equiv_khovanov h hs
  let p : ∀ i, (∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
      Foam .empty (D.flattening h J.1) →₀ ℤ) →ₗ[ℤ]
        ∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
          Space (D.flattening h J.1) := fun i => LinearMap.pi fun J =>
    (LinearMap.ker (pairing (D.flattening h J.1))).mkQ.comp (LinearMap.proj J)
  refine ⟨fun i => (e i).symm.toLinearMap.comp (p i), fun i x => ?_, fun i u => ?_,
    fun i j x => ?_, fun i u => ?_⟩
  · choose u hu using fun J => Submodule.Quotient.mk_surjective _ (e i x J)
    exact ⟨u, (LinearEquiv.symm_apply_eq _).2 (funext hu)⟩
  · exact (e i).symm.map_eq_zero_iff.trans (funext_iff.trans (forall_congr' fun J =>
      Space.mk_eq_zero_iff (u J)))
  · rw [hpart]
    constructor
    · intro hx
      choose u hu hj using fun J => (Space.mem_part_iff _).1 (hx J)
      refine ⟨u, (LinearEquiv.symm_apply_eq _).2 (funext hu), fun J U hU => ?_⟩
      rw [hj J U hU]
      ring
    · rintro ⟨u, rfl, hu⟩ J
      refine (Space.mem_part_iff _).2 ⟨u J, ?_, fun U hU => ?_⟩
      · exact (congrFun ((e i).apply_symm_apply (p i u)) J).symm
      · rw [← hu J U hU]
        ring
  · refine (e (i + 1)).injective (funext fun J => (hd i _ J).trans ?_)
    refine Eq.trans ?_ (congrFun ((e (i + 1)).apply_symm_apply (p (i + 1) _)) J).symm
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_)
      (map_sum (LinearMap.ker (pairing (D.flattening h J.1))).mkQ _ _).symm
    have hb : e i ((e i).symm (p i u)) (eraseIndex J b) = Submodule.Quotient.mk _ :=
      congrFun ((e i).apply_symm_apply (p i u)) (eraseIndex J b)
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    exact congrArg _ (congrArg _ hb)

/-- **The complex in degree `j` at `x₁ = x₂ = x₃ = 0` is the part of degree `j` of Khovanov's
complex `F(D)`, written out in foams**, for `N = 3`, `k = L = ℤ` and an uncoloured diagram `D`: its
term in homological degree `i - p₋` consists of the combinations of foams `U` from the empty web to
the webs `D_J` with `i` elements in `J`, of degree `j - (3 p₋ - 2 p₊ - i)`, and such a combination
vanishes when its composites with all foams `V` from `D_J` to the empty web evaluate to zero by his
rules.  The differential sends `u` to the class of `v` when the composites of `u` with the basic
cobordisms, with signs that make the squares of the cube anticommute, add up to `v` under every such
`V`. -/
theorem exists_specialComplex_foams (D : GlFoam.DrawnDiagram) (h : D.IsUncoloured)
    {F : PreFoam → ℤ} (hF : PreFoam.IsEvaluation F)
    {s : Finset (Fin D.numCrossings) → Fin D.numCrossings → ℤˣ} (hs : ∀ J b c, b ∉ J → c ∉ J →
      b ≠ c → s J b * s (insert b J) c = -(s J c * s (insert c J) b)) (j : ℤ) :
    ∃ q : ∀ i : ℤ, (∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
        {U : Foam .empty (D.flattening h J.1) //
          U.degree + 3 * D.numPositive - 2 * D.numNegative - J.1.card = j} →₀ ℤ) →ₗ[ℤ]
        (D.specialComplex 3 ℤ ℤ j).X i,
      (∀ i, Function.Surjective (q i)) ∧
      (∀ i u, q i u = 0 ↔ ∀ J (V : Foam _ .empty),
        (u J).sum (fun U n => n * F (preFoam (U.1.stack V).vertex (U.1.stack V).dots)) = 0) ∧
      ∀ i u v, (D.specialComplex 3 ℤ ℤ j).d i (i + 1) (q i u) = q (i + 1) v ↔
        ∀ J (V : Foam _ .empty), ∑ b : {b // b ∈ J.1}, s (J.1.erase b) b *
          (u (eraseIndex J b)).sum (fun U n =>
            n * F (preFoam ((U.1.stack (D.basicFoam h b.2)).stack V).vertex
              ((U.1.stack (D.basicFoam h b.2)).stack V).dots)) =
          (v J).sum fun U n => n * F (preFoam (U.1.stack V).vertex (U.1.stack V).dots) := by
  obtain ⟨q, hq, h0, hpart, hd⟩ := exists_specialChain_foams D h hF hs
  obtain rfl := hF.eq_value
  let l : ∀ i, (∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
      {U : Foam .empty (D.flattening h J.1) //
        U.degree + 3 * D.numPositive - 2 * D.numNegative - J.1.card = j} →₀ ℤ) →ₗ[ℤ]
      ∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
        Foam .empty (D.flattening h J.1) →₀ ℤ := fun i => LinearMap.pi fun J =>
    (Finsupp.lmapDomain ℤ ℤ Subtype.val).comp (LinearMap.proj J)
  have hl : ∀ i u J (V : Foam _ .empty), pairing _ (l i u J) (Finsupp.single V 1) =
        (u J).sum fun U n => n * value (U.1.stack V).vertex (U.1.stack V).dots := by
    intro i u J V
    rw [pairing_single_right]
    exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  have hmem : ∀ i u, q i (l i u) ∈ D.specialPart 3 ℤ ℤ i j := by
    classical
    intro i u
    refine (hpart i j _).2 ⟨l i u, rfl, fun J U hU => ?_⟩
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hU)
    exact U.2
  refine ⟨fun i => LinearMap.codRestrict (D.specialPart 3 ℤ ℤ i j) ((q i).comp (l i)) (hmem i),
    fun i x => ?_, fun i u => ?_, fun i u v => ?_⟩
  · obtain ⟨u, hu, hU⟩ := (hpart i j x.1).1 x.2
    refine ⟨fun J => (u J).subtypeDomain _,
      Subtype.ext (Eq.trans (congrArg (q i) (funext fun J => ?_)) hu)⟩
    refine Eq.trans ?_ (Finsupp.extendDomain_subtypeDomain (u J) (hU J))
    rw [Finsupp.extendDomain_eq_embDomain_subtype, Finsupp.embDomain_eq_mapDomain]
    rfl
  · exact Subtype.ext_iff.trans ((h0 i (l i u)).trans (forall₂_congr fun J V =>
      Eq.congr_left ((pairing_single_right _ V).symm.trans (hl i u J V))))
  · have hx : ∀ x : (D.specialComplex 3 ℤ ℤ j).X i, ((D.specialComplex 3 ℤ ℤ j).d i (i + 1) x :
        D.specialPart 3 ℤ ℤ (i + 1) j).1 = D.specialDifferential 3 ℤ ℤ i (i + 1) x.1 := fun x => by
      simp only [GlFoam.DrawnDiagram.specialComplex, CochainComplex.of_d]
      rfl
    refine Subtype.ext_iff.trans ?_
    rw [hx]
    refine (Eq.congr_left (hd i (l i u))).trans ?_
    refine (sub_eq_zero.symm.trans (Eq.congr_left (map_sub (q (i + 1)) _ _).symm)).trans
      ((h0 (i + 1) _).trans (forall₂_congr fun J V => ?_))
    have hb : ∀ b : {b // b ∈ J.1}, pairing _ ((l i u (eraseIndex J b)).mapDomain fun U =>
        U.stack (D.basicFoam h b.2)) (Finsupp.single V 1) = (u (eraseIndex J b)).sum fun U n =>
          n * value ((U.1.stack (D.basicFoam h b.2)).stack V).vertex
            ((U.1.stack (D.basicFoam h b.2)).stack V).dots := fun b => by
      rw [pairing_single_right]
      exact (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
        (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _)
    refine (Eq.congr_left ((pairing_single_right _ V).symm.trans ?_)).trans sub_eq_zero
    rw [Pi.sub_apply, map_sub, LinearMap.sub_apply, hl, map_sum, LinearMap.sum_apply]
    refine congrArg (· - _) (Finset.sum_congr rfl fun b _ => ?_)
    rw [Units.smul_def, map_zsmul, LinearMap.smul_apply, hb, smul_eq_mul]
    rfl

end KhovanovFoam
