import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Object

/-!
# Factorizations on which only the torus acts

If the unipotent radicals act trivially on the quotients of the filtration of a factorization, then
their infinitesimal action may be moved to the corrections: the factorization is isomorphic to one
on the same space on which only the torus acts.

## Main definitions

* `FurtherTheory.EquivariantSplitting.actionField`: the infinitesimal action as a field.
* `FurtherTheory.EquivariantSplitting.torusForm`: the factorization with the action of the torus.

## Main results

* `FurtherTheory.EquivariantSplitting.torusFormIso`: the isomorphism.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.EquivariantSplitting

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

section Field

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {σ : W →ₗ[ℂ] W} {Γ : Subgroup (StrongGroup G n ℓ)}

variable (S) in
/-- The infinitesimal action of the unipotent radicals, as a field of operators. -/
def actionField (hρ : IsRationalRep R₀ ρ) : S.Field W W := fun T z =>
  LinearMap.proj z ∘ₗ LinearMap.proj T ∘ₗ (S.cochains W).subtype ∘ₗ ceC hρ ∘ₗ constC

theorem actionField_apply (hρ : IsRationalRep R₀ ρ) (T : Finset (Root n ℓ)) (z : S.Point) (w : W) :
    actionField S hρ T z w =
      ∑ a, if T = {a} then curveDeriv fun t => ρ (rootSubgroup a t) w else 0 := by
  show (ceC hρ (constC w : S.cochains W)).1 T z = _
  rw [ceC_constC, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coe_extC, coe_constC, Forms.ext_single, if_neg (Finset.notMem_empty a), Finset.union_empty]
  by_cases h : T = {a}
  · rw [if_pos h, h, Forms.single_apply_self]
    simp
  · rw [if_neg h, Forms.single_apply_ne h, Pi.zero_apply]

theorem actionField_singleton (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) (z : S.Point) (w : W) :
    actionField S hρ {a} z w = curveDeriv fun t => ρ (rootSubgroup a t) w := by
  rw [actionField_apply, Finset.sum_eq_single a (fun b _ h => if_neg fun e =>
    h (Finset.singleton_injective e).symm) (by simp), if_pos rfl]

theorem isParityRep_comp_torusProj (h : IsParityRep R₀ ρ σ) :
    IsParityRep R₀ (ρ.comp torusProj) σ where
  rational w := comp_mem_regularMaps (fun g => torusProj g)
    (fun _ ha => torusProj_mem_equivGroupRing ha) (h.rational w)
  sign_sign := h.sign_sign
  sign_rep _ := h.sign_rep _

theorem comp_torusProj_strongIncl (s : StrongGroup G n ℓ) :
    ρ.comp torusProj (strongIncl G n ℓ s) = ρ (strongIncl G n ℓ s) :=
  congrArg ρ (torusProj_strongIncl s)

theorem comp_torusProj_rootSubgroup (a : Root n ℓ) (t : ℂ) :
    ρ.comp torusProj (rootSubgroup a t) = 1 := by
  rw [MonoidHom.comp_apply, torusProj, MonoidHom.comp_apply, torusPart_rootSubgroup, map_one,
    map_one]

/-- The infinitesimal action is homogeneous, and it is the difference of the Chevalley–Eilenberg
differentials of the representation and of its restriction to the torus. -/
theorem actionField_spec (h : IsParityRep R₀ ρ σ) :
    IsHomogeneousFor S Γ (ρ.comp torusProj) σ (ρ.comp torusProj) σ 1 (actionField S h.rational) ∧
      ∀ m ∈ S.cochains W, S.ce (ρ.comp torusProj) m + S.act σ σ (actionField S h.rational) m =
        S.ce ρ m := by
  have h' := isParityRep_comp_torusProj h
  have hid : IsFormMap Γ 0 (ρ.comp torusProj) σ ρ σ (LinearMap.id : Module.End ℂ (S.cochains W)) :=
    { map_ext := fun a m => by simp
      map_mul := fun g m => rfl
      map_sign := fun m => by simp
      map_weight := fun s _ m => by
        refine Subtype.ext (funext fun T => funext fun z => ?_)
        rw [LinearMap.id_apply, coe_weightC, comp_torusProj_strongIncl]
        simp }
  obtain ⟨f, hf, e⟩ := (hid.commutator_ceC h' h).exists_field h' h
  have hc (w : W) : ceC h'.rational (constC w : S.cochains W) = 0 := by
    rw [ceC_constC]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [comp_torusProj_rootSubgroup]
    rw [curveDeriv_const, map_zero, map_zero]
  have hfield : f = actionField S h.rational := funext fun T => funext fun z =>
    LinearMap.ext fun w => by
      have := congrFun (congrFun ((coe_actC_constC f hf.regular w).symm.trans (e (constC w))) T) z
      rw [zpow_zero, one_smul, LinearMap.sub_apply, LinearMap.id_comp, hc, sub_zero] at this
      exact this
  rw [← hfield]
  refine ⟨⟨hf.regular, hf.parity, fun s hs T z w => ?_⟩, fun m hm => ?_⟩
  · have := hf.equivariant s hs T z w
    rw [this, comp_torusProj_strongIncl]
    simp
  · rw [e ⟨m, hm⟩]
    simp

end Field

variable {F : S.Point → ℂ} {graded : Bool} (X : MixedFactorization S F graded)

/-- A filtration by subrepresentations, raised by the corrections and by the unipotent radicals. -/
structure IsUnipotentFiltration (N : ℕ) (Φ : ℕ → Submodule ℂ X.carrier) : Prop where
  zero : Φ 0 = ⊤
  last : Φ N = ⊥
  antitone : Antitone Φ
  rep : ∀ k h, ∀ w ∈ Φ k, X.rep h w ∈ Φ k
  sign : ∀ k, ∀ w ∈ Φ k, X.sign w ∈ Φ k
  diff : ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, X.diff T z w ∈ Φ (k + 1)
  unipotent : ∀ (a : Root n ℓ) t k, ∀ w ∈ Φ k, X.rep (rootSubgroup a t) w - w ∈ Φ (k + 1)

variable {X} {N : ℕ} {Φ : ℕ → Submodule ℂ X.carrier}

/-- The derivative of the action of a root subgroup raises the filtration. -/
theorem IsUnipotentFiltration.curveDeriv_mem (h : IsUnipotentFiltration X N Φ) (a : Root n ℓ)
    {k : ℕ} {w : X.carrier} (hw : w ∈ Φ k) :
    (curveDeriv fun t => X.rep (rootSubgroup a t) w) ∈ Φ (k + 1) := by
  have hc := comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup (G := G) a t)
    (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf) (X.rational w)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← curveDeriv_linearMap _ hc,
    show (fun t => (Φ (k + 1)).mkQ (X.rep (rootSubgroup a t) w)) = fun _ => (Φ (k + 1)).mkQ w from
      funext fun t => (Submodule.Quotient.eq _).2 (h.unipotent a t k w hw), curveDeriv_const]

/-- Moving the infinitesimal action to the corrections does not change the total operator. -/
theorem total_torusForm {m : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.cochains X.carrier) :
    S.totalOp (X.rep.comp torusProj) X.sign (X.diff + actionField S X.rational) m = X.total m := by
  rw [EquivariantFactorization.total, totalOp, totalOp, add_act, ← (actionField_spec (Γ := ⊥)
    (isParityRep_rep X)).2 m hm]
  abel

/-- The factorization on the same space on which only the torus acts: the infinitesimal action of
the unipotent radicals is moved to the corrections. -/
def torusForm (h : IsUnipotentFiltration X N Φ) : MixedFactorization S F graded where
  carrier := X.carrier
  rep := X.rep.comp torusProj
  rational := (isParityRep_comp_torusProj (isParityRep_rep X)).rational
  sign := X.sign
  sign_sign := X.sign_sign
  sign_rep _ := X.sign_rep _
  diff := X.diff + actionField S X.rational
  homogeneous := by
    have hd := (isHomogeneousIf_of_eq (isHomogeneousFor_diff X)
      (fun s _ => comp_torusProj_strongIncl s) fun s _ => comp_torusProj_strongIncl s).add
        (isHomogeneousIf_iff.2 (actionField_spec (isParityRep_rep X)).1)
    cases graded with
    | true => exact hd
    | false =>
      refine ⟨hd, fun g s => (congrArg X.rep ?_).trans (X.homogeneous.2 g s)⟩
      refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
      exact (congrArg borelDiag (map_one (borelTorus n))).trans (map_one _)
  filtered := by
    refine ⟨N, Φ, h.zero, h.last, h.antitone, fun k g => h.rep k _, h.sign, fun T hT z k w hw => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, LinearMap.add_apply, actionField_apply]
    refine add_mem (h.diff T hT z k w hw) (Submodule.sum_mem _ fun a _ => ?_)
    split_ifs
    · exact h.curveDeriv_mem a hw
    · exact Submodule.zero_mem _
  total_total m hm := by
    rw [total_torusForm hm, total_torusForm (X.total_mem_cochains hm)]
    exact X.total_total m hm

/-- The identity of the space is an isomorphism of both factorizations. -/
def torusFormIso (h : IsUnipotentFiltration X N Φ) : torusForm h ≅ X where
  hom :=
    { field := S.idField X.carrier
      homogeneous := isHomogeneousIf_of_eq (isHomogeneousIf_iff.1 IsHomogeneousIf.id)
        (fun s _ => comp_torusProj_strongIncl s) fun _ _ => rfl
      comm := fun m hm => (act_idField X.sign_sign _).trans
        ((total_torusForm (X := X) hm).trans
          (congrArg X.total (act_idField X.sign_sign m).symm)) }
  inv :=
    { field := S.idField X.carrier
      homogeneous := isHomogeneousIf_of_eq (isHomogeneousIf_iff.1 IsHomogeneousIf.id)
        (fun _ _ => rfl) fun s _ => comp_torusProj_strongIncl s
      comm := fun m hm => (act_idField X.sign_sign _).trans ((total_torusForm hm).symm.trans
        (congrArg (torusForm h).total (act_idField X.sign_sign m).symm)) }
  hom_inv_id := EquivariantFactorization.Hom.ext (compField_id _)
  inv_hom_id := EquivariantFactorization.Hom.ext (compField_id _)

end FurtherTheory.EquivariantSplitting
