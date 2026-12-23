import Canon.Lemmas.FurtherTheory.OblomkovRozansky.BorelExactness
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TorusInvariantClasses
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Derived invariants of a free action of the Borel subgroup

Let a space over one copy of the Borel subgroup `B` have an equivariant regular map to `B`, on which
`B` acts by right translations, so that it is the product of `B` and a quotient.  The cochains of
the unipotent radical with values in a representation `W` that the torus fixes have cohomology only
in degree zero, and there it consists of the equivariant regular maps to `W`.

## Main definitions

* `FurtherTheory.equivariantMaps`: the equivariant regular maps to a representation.

## Main results

* `FurtherTheory.existsUnique_equivariantMaps`: the cohomology of a free action.
* `FurtherTheory.exists_ce_eq_of_morphism`: it vanishes in positive degrees.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {S : BorelSpace Unit unitFunctions n 1} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup Unit n 1) W}

/-! ### Equivariant maps -/

variable (S ρ) in
/-- The regular maps to a representation that commute with the Borel subgroup. -/
def equivariantMaps : Submodule ℂ (S.Point → W) where
  carrier := {f | f ∈ regularMaps S.ring W ∧
    ∀ b z, f (borelIncl Unit n b • z) = ρ (borelIncl Unit n b) (f z)}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun b z => by
    rw [Pi.add_apply, Pi.add_apply, hf.2, hg.2, map_add]⟩
  zero_mem' := ⟨zero_mem _, fun b z => (map_zero (ρ (borelIncl Unit n b))).symm⟩
  smul_mem' c f hf := ⟨Submodule.smul_mem _ c hf.1, fun b z => by
    rw [Pi.smul_apply, Pi.smul_apply, hf.2, map_smul]⟩

theorem mapRep_eq_self {f : S.Point → W} (hf : f ∈ equivariantMaps S ρ) (b : borelSubgroup n) :
    S.mapRep ρ (borelIncl Unit n b) f = f := by
  funext z
  rw [mapRep_apply, ← hf.2, smul_inv_smul]

theorem rootSubgroup_eq_borelIncl (a : Root n 1) (t : ℂ) : rootSubgroup a t =
    borelIncl Unit n (borelTransvection a.row a.col a.row_lt_col t) := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  rw [Subsingleton.elim k a.copy]
  simp [rootSubgroup, borelIncl]

theorem strongIncl_eq_borelIncl (t : Fin 1 → Fin n → ℂˣ) :
    strongIncl Unit n 1 ((), t, 1) = borelIncl Unit n (borelDiag (t 0)) :=
  Prod.ext rfl (Prod.ext (funext fun k => congrArg (fun k => borelDiag (t k))
    (Subsingleton.elim k 0)) rfl)

/-- The torus acts on forms of degree zero through the action on maps. -/
theorem formRep_single_empty (t : Fin 1 → Fin n → ℂˣ) (f : S.Point → W) :
    S.formRep ρ ((), t, 1) (Forms.single ∅ f) =
      Forms.single ∅ (S.mapRep ρ (borelIncl Unit n (borelDiag (t 0))) f) := by
  funext T
  rw [← strongIncl_eq_borelIncl]
  by_cases hT : T = ∅
  · subst hT
    rw [formRep, Forms.single_apply_self, Forms.single_apply_self, monomialWeight,
      Finset.prod_empty]
    exact one_smul ℂ _
  · rw [formRep, Forms.single_apply_ne hT, Forms.single_apply_ne hT, map_zero, smul_zero]

/-- The equivariant maps are the closed cochains of degree zero that the torus fixes. -/
theorem mem_equivariantMaps_iff (hρ : IsRationalRep unitFunctions ρ) {f : S.Point → W} :
    f ∈ equivariantMaps S ρ ↔ f ∈ regularMaps S.ring W ∧
      (∀ t, S.formRep ρ ((), t, 1) (Forms.single ∅ f) = Forms.single ∅ f) ∧
        S.ce ρ (Forms.single ∅ f) = 0 := by
  refine ⟨fun hf => ⟨hf.1, fun t => ?_, ce_single_eq_zero fun a => ?_⟩, fun ⟨hf, ht, hce⟩ =>
    ⟨hf, fun b z => ?_⟩⟩
  · rw [formRep_single_empty, mapRep_eq_self hf]
  · refine (congrArg curveDeriv (funext fun t => ?_)).trans (curveDeriv_const f)
    rw [rootSubgroup_eq_borelIncl]
    exact mapRep_eq_self hf _
  · let f' : S.regularModule W := ⟨f, hf⟩
    have h := rep_eq_self_of_rootLie_eq_zero (isRationalRep_moduleRep (S := S) hρ)
      (w := f') (fun a => Subtype.ext ((coe_rootLie_moduleRep hρ a f').trans
        (lie_eq_zero_of_ce_single hce a)))
      (fun c => Subtype.ext (by
        have e := congrFun ((formRep_single_empty (fun _ => c) f).symm.trans (ht fun _ => c)) ∅
        rwa [Forms.single_apply_self, Forms.single_apply_self] at e)) b
    have e := congrFun (congrArg Subtype.val h) (borelIncl Unit n b • z)
    refine e.symm.trans ?_
    show ρ (borelIncl Unit n b) (f ((borelIncl Unit n b)⁻¹ • borelIncl Unit n b • z)) = _
    rw [inv_smul_smul]

/-! ### Exactness -/

section Free

variable (β : Morphism S (rightTranslations n))

/-- The element of the Borel subgroup at a point. -/
abbrev elementAt (z : S.Point) : borelSubgroup n :=
  β.toFun z

theorem elementAt_smul (h : EquivGroup Unit n 1) (z : S.Point) :
    elementAt β (h • z) = elementAt β z * (h.2.1 0)⁻¹ := by
  refine (β.map_smul h z).trans ?_
  show elementAt β z * (h.2.1 (β.copies 0))⁻¹ = _
  rw [Subsingleton.elim (β.copies 0) 0]

/-- The regular functions of the element at a point. -/
def pullFunctions : (rightTranslations n).ring →ₐ[ℂ] S.ring where
  toFun a := ⟨fun z => a.1 (β.toFun z), β.regular a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem translationDerivation_pullFunctions (a : Root n 1) (f : (rightTranslations n).ring) :
    translationDerivation a (pullFunctions β f) = pullFunctions β (translationDerivation a f) := by
  refine Subtype.ext ?_
  have h := β.lie_comap isRationalRep_trivial a (regularMaps_complex.2 f.2)
  have e : Root.mapCopy β.copies a = a :=
    Root.ext (Subsingleton.elim _ _) rfl rfl
  rw [e] at h
  exact h

/-- The function `z ↦ a (b z)`, `b` the element at `z`, which is constant on the orbits. -/
def slideFunction (a : S.ring) : S.ring :=
  ⟨fun z => a.1 (borelIncl Unit n (elementAt β z) • z), by
    refine comp_prodRing_mem (S.regular_smul a.1 a.2)
      (φ := fun z => (borelIncl Unit n (elementAt β z), z)) (fun c hc => ?_) fun c hc => hc
    exact β.regular _ (comp_borelIncl_mem hc)⟩

theorem translationDerivation_slideFunction (a : S.ring) (r : Root n 1) :
    translationDerivation r (slideFunction β a) = 0 :=
  translationDerivation_eq_zero fun t z => by
    show a.1 (borelIncl Unit n (elementAt β (rootSubgroup r t • z)) • rootSubgroup r t • z) =
      a.1 (borelIncl Unit n (elementAt β z) • z)
    rw [elementAt_smul, ← SemigroupAction.mul_smul, rootSubgroup_eq_borelIncl, ← map_mul]
    exact congrArg (fun b => a.1 (borelIncl Unit n b • z)) (inv_mul_cancel_right _ _)

/-- The functions that the unipotent radical fixes generate all functions, together with the entries
of the element at a point. -/
theorem adjoin_pullFunctions :
    Algebra.adjoin ℂ ({f : S.ring | ∀ a, translationDerivation a f = 0} ∪
      Set.range fun p : Fin n × Fin n => pullFunctions β (entryMatrix n p.1 p.2)) = ⊤ := by
  set A := Algebra.adjoin ℂ ({f : S.ring | ∀ a, translationDerivation a f = 0} ∪
    Set.range fun p : Fin n × Fin n => pullFunctions β (entryMatrix n p.1 p.2))
  have h₁ : ∀ a, pullFunctions β a ∈ A := fun a => by
    have h : pullFunctions β a ∈ (Algebra.adjoin ℂ ({f : (rightTranslations n).ring |
        ∀ a, translationDerivation a f = 0} ∪
          Set.range fun p : Fin n × Fin n => entryMatrix n p.1 p.2)).map (pullFunctions β) := by
      rw [adjoin_entryMatrix]
      exact ⟨a, Algebra.mem_top, rfl⟩
    rw [AlgHom.map_adjoin] at h
    refine Algebra.adjoin_mono ?_ h
    rintro _ ⟨f, hf | ⟨p, rfl⟩, rfl⟩
    · exact Or.inl fun r => by rw [translationDerivation_pullFunctions, hf, map_zero]
    · exact Or.inr ⟨p, rfl⟩
  refine top_le_iff.1 fun f _ => ?_
  have hF : (fun q : borelSubgroup n × S.Point => f.1 (borelIncl Unit n q.1⁻¹ • q.2)) ∈
      prodRing (borelRing n) S.ring :=
    comp_prodRing_mem (S.regular_smul f.1 f.2)
      (φ := fun q : borelSubgroup n × S.Point => (borelIncl Unit n q.1⁻¹, q.2))
      (fun c hc => fst_mem_prodRing (comp_inv_mem (fun _ h => h) (comp_borelIncl_mem hc)))
      fun c hc => snd_mem_prodRing hc
  have h := comp_prodRing_mem (R'' := A.map S.ring.val) hF
    (φ := fun z => (elementAt β z, borelIncl Unit n (elementAt β z) • z))
    (fun a ha => ⟨pullFunctions β ⟨a, ha⟩, h₁ _, rfl⟩) fun a ha =>
      ⟨slideFunction β ⟨a, ha⟩, Algebra.subset_adjoin
        (Or.inl (translationDerivation_slideFunction β ⟨a, ha⟩)), rfl⟩
  obtain ⟨g, hg, e⟩ := h
  have e' : f = g := Subtype.ext (funext fun z =>
    (congrArg f.1 (borelIncl_inv_smul S (elementAt β z) z).symm).trans (congrFun e z).symm)
  exact e' ▸ hg

include β in
/-- **The cochains of positive degree are exact.** -/
theorem exists_ce_eq_of_morphism (hρ : IsRationalRep unitFunctions ρ)
    {x : Finset (Root n 1) → S.Point → W} (hx : x ∈ S.cochains W) (hx₀ : x ∅ = 0)
    (hce : S.ce ρ x = 0) : ∃ y ∈ S.cochains W, S.ce ρ y = x := by
  let x' : Finset (Root n 1) → S.regularModule W := fun T => ⟨x T, hx T⟩
  have hinv : (entryMatrix n).map (pullFunctions β) * (inverseMatrix n).map (pullFunctions β) =
      1 := by
    rw [← Matrix.map_mul, entryMatrix_mul_inverseMatrix, Matrix.map_one _ (map_zero _) (map_one _)]
  have hD : ∀ a, ((entryMatrix n).map (pullFunctions β)).map (translationDerivation a) =
      (entryMatrix n).map (pullFunctions β) * Matrix.single a.row a.col 1 := fun a => by
    have h := congrArg (fun M => M.map (pullFunctions β)) (map_entryMatrix (n := n) a)
    rw [Matrix.map_mul, Matrix.map_single, map_one] at h
    exact (Matrix.ext fun i j => translationDerivation_pullFunctions β a _).trans h
  obtain ⟨y, hy⟩ := exists_ceMap_eq_of_slice (W := S.regularModule W)
    (A := S.ring) (D := translationDerivation)
    (hρ := isRationalRep_moduleRep (S := S) hρ)
    (Matrix.isUnit_det_of_right_inverse hinv) (fun _ _ h => by
      rw [Matrix.map_apply, entryMatrix_blockTriangular h, map_zero])
    hD (S := {f | ∀ a, translationDerivation a f = 0}) (fun a f hf => hf a)
    (adjoin_pullFunctions β) (rootLie_smul_moduleRep hρ) (x := x') (Subtype.ext hx₀)
    (funext fun T => Subtype.ext (funext fun z =>
      (coe_ceMap_moduleRep hρ _ T z).trans (congrFun (congrFun hce T) z)))
  exact ⟨fun T => (y T).1, fun T => (y T).2, funext fun T => funext fun z =>
    (coe_ceMap_moduleRep hρ y T z).symm.trans (by rw [hy])⟩

end Free

/-! ### The invariants of the torus -/

variable (S) in
/-- The trivial bundle of a representation with the differential zero. -/
def zeroFactorization (hρ : IsRationalRep unitFunctions ρ) :
    MixedFactorization S fun _ => 0 :=
  EquivariantFactorization.ofStrict S _ ρ hρ LinearMap.id (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp) fun _ _ => by simp

theorem total_zeroFactorization (hρ : IsRationalRep unitFunctions ρ)
    (m : Finset (Root n 1) → S.Point → W) : (zeroFactorization S hρ).total m = S.ce ρ m := by
  have h := act_single_empty (S := S) (σ := LinearMap.id) (σ' := LinearMap.id) (fun _ => rfl)
    (L := fun _ => (0 : W →ₗ[ℂ] W)) (fun _ _ => by simp) m
  refine (congrArg (S.ce ρ m + ·) h).trans ?_
  funext T b
  simp [Forms.signedMap]

theorem ce_empty (hρ : IsRationalRep unitFunctions ρ) {x : Finset (Root n 1) → S.Point → W}
    (hx : x ∈ S.cochains W) : S.ce ρ x ∅ = 0 :=
  ce_eq_zero_of_card hρ hx fun U hU => absurd hU (by simp)

/-- **The derived invariants of a free action are the equivariant maps.**  Every cocycle that the
torus fixes differs from exactly one equivariant map by the differential of a cochain that the torus
fixes. -/
theorem existsUnique_equivariantMaps (β : Morphism S (rightTranslations n))
    (hρ : IsRationalRep unitFunctions ρ) {x : Finset (Root n 1) → S.Point → W}
    (hx : x ∈ S.cochains W) (ht : ∀ t, S.formRep ρ ((), t, 1) x = x) (hce : S.ce ρ x = 0) :
    ∃! f, f ∈ equivariantMaps S ρ ∧ ∃ y ∈ S.cochains W, (∀ t, S.formRep ρ ((), t, 1) y = y) ∧
      S.ce ρ y = x - Forms.single ∅ f := by
  have e₀ : degreePart S.Point W 0 x = Forms.single ∅ (x ∅) := funext fun V => by
    rw [degreePart_apply]
    by_cases hV : V = ∅
    · rw [hV, Forms.single_apply_self, Finset.card_empty, if_pos rfl]
    · rw [Forms.single_apply_ne hV, if_neg fun h => hV (Finset.card_eq_zero.1 h)]
  have hc : S.ce ρ (Forms.single ∅ (x ∅)) = 0 := by
    rw [← e₀, ce_degreePart hρ hx, hce, map_zero]
  have htf : ∀ t, S.formRep ρ ((), t, 1) (Forms.single ∅ (x ∅)) = Forms.single ∅ (x ∅) :=
    fun t => by
      rw [formRep_single_empty]
      have h := congrFun (ht t) ∅
      rw [formRep, monomialWeight, Finset.prod_empty, strongIncl_eq_borelIncl] at h
      exact congrArg (Forms.single ∅) ((one_smul ℂ _).symm.trans h)
  have hf : x ∅ ∈ equivariantMaps S ρ := (mem_equivariantMaps_iff hρ).2 ⟨hx ∅, htf, hc⟩
  have hs := single_mem_cochains (S := S) ∅ (hx ∅)
  obtain ⟨y, hy, e⟩ := exists_ce_eq_of_morphism β hρ (sub_mem hx hs)
    (by rw [Pi.sub_apply, Forms.single_apply_self, sub_self])
    (by
      have h := ceOn_add (K := Finset.univ) hρ (sub_mem hx hs) hs
      rw [sub_add_cancel] at h
      exact ((add_zero _).symm.trans (congrArg (_ + ·) hc.symm)).trans (h.symm.trans hce))
  obtain ⟨y', hy', ht', e'⟩ := exists_invariant_primitive (zeroFactorization S hρ) hy
    (e.symm.trans (total_zeroFactorization hρ y).symm) fun t => by
      have h := (formRep_add (S := S) (ρ := ρ) ((), t, 1) (x - Forms.single ∅ (x ∅))
        (Forms.single ∅ (x ∅))).symm
      rw [sub_add_cancel, ht, htf] at h
      exact eq_sub_of_add_eq h
  refine ⟨x ∅, ⟨hf, y', hy', ht', (total_zeroFactorization hρ y').symm.trans e'⟩, ?_⟩
  rintro g ⟨-, y, hy, -, h⟩
  have h' := congrFun h ∅
  rw [ce_empty hρ hy, Pi.sub_apply, Forms.single_apply_self] at h'
  exact (sub_eq_zero.1 h'.symm).symm

end FurtherTheory
