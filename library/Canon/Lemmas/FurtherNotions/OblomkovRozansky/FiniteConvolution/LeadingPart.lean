import Canon.Lemmas.OblomkovRozansky.InvariantFrame
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Bounded
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.FlagRestriction
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.LeadingHomology

/-!
# Factorizations with a leading part

Suppose that, where `X` vanishes, the differentials of a factorization agree up to operators that
raise a level with operators that depend only on the first copy.  If these have finite-dimensional
homology, then the factorization is isomorphic to a unipotent one.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_isUnipotent_of_leadingPart`: the isomorphism.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open FurtherTheory FurtherTheory.EquivariantSplitting
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

section Trivialise

variable {F : (configurationSpace n 2).Point → ℂ}
  {X : MixedFactorization (configurationSpace n 2) F}

/-- The differentials after `GL n` is made to act trivially. -/
theorem trivialise_diff (k : Fin 2) (T : Finset (Root n 2)) (z : (configurationSpace n 2).Point)
    (v : X.carrier) : ((coordinateSection k).trivialise X).diff T z v =
      X.diff T (framePoint k z) v := by
  let γ := coordinateSection (n := n) k
  have h := X.homogeneous.equivariant ((γ.toFun z)⁻¹, 1, 1) T z (γ.ofTrivial X z v)
  rw [strongIncl_left, monomialWeight_left] at h
  simp only [Units.val_one, one_zpow, one_mul, Prod.snd_one, one_smul] at h
  exact h.symm.trans (congrArg (X.diff T (framePoint k z)) (γ.toTrivial_ofTrivial X z v))

end Trivialise

section Constant

variable {ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  (hρ : IsRationalRep R₀ ρ) (v : W)

theorem ceC_constC_apply (T : Finset (Root n ℓ)) (z : S.Point) :
    (ceC hρ (constC v : S.cochains W)).1 T z = ∑ a, if a ∈ T then
      Forms.shuffle {a} (T.erase a) • (constC (curveDeriv fun t => ρ (rootSubgroup a t) v) :
        S.cochains W).1 (T.erase a) z else 0 := by
  rw [ceC_constC, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coe_extC, Forms.ext_apply]

theorem ceC_constC_empty (z : S.Point) : (ceC hρ (constC v : S.cochains W)).1 ∅ z = 0 := by
  rw [ceC_constC_apply]
  exact Finset.sum_eq_zero fun a _ => if_neg (Finset.notMem_empty a)

theorem ceC_constC_eq (T : Finset (Root n ℓ)) (z z' : S.Point) :
    (ceC hρ (constC v : S.cochains W)).1 T z = (ceC hρ (constC v : S.cochains W)).1 T z' := by
  rw [ceC_constC_apply, ceC_constC_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  rw [coe_constC]
  by_cases h : T.erase a = ∅
  · rw [h, Forms.single_apply_self]
  · rw [Forms.single_apply_ne h]
    rfl

theorem ceC_constC_mem {Q : Submodule ℂ W} (hQ : ∀ h, ρ h v ∈ Q) (T : Finset (Root n ℓ))
    (z : S.Point) : (ceC hρ (constC v : S.cochains W)).1 T z ∈ Q := by
  rw [ceC_constC_apply]
  refine Q.sum_mem fun a _ => ?_
  split_ifs
  · exact Q.smul_mem _ (constC_apply_mem (curveDeriv_mem
      (comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup (G := G) a t)
        (fun f hf => by simpa using comp_rootSubgroup_mem_polyRing a 1 hf) (hρ v))
          fun t => hQ _) _ z)
  · exact Q.zero_mem

end Constant

/-- A factorization with a leading part that has finite-dimensional homology at the origin is
isomorphic, up to homotopy, to a unipotent factorization. -/
theorem exists_isUnipotent_of_leadingPart
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    {L : (configurationSpace n 2).Field X.carrier X.carrier}
    (hL : (configurationSpace n 2).IsHomogeneous X.rep X.sign X.rep X.sign 1 L)
    (hL' : ∀ (x x' : ConfigPoint n 2), x.X = x'.X → x.g 0 = x'.g 0 → x.Y 0 = x'.Y 0 → ∀ T,
      L T x = L T x')
    (hL₀ : ∀ v, L ∅ (origin n 2) (L ∅ (origin n 2) v) = 0)
    {E : Submodule ℂ X.carrier} [FiniteDimensional ℂ E]
    (hE : ∀ v, L ∅ (origin n 2) v = 0 → ∃ e ∈ E, ∃ u, v = e + L ∅ (origin n 2) u)
    {ι : Type*} [Fintype ι] {π : ι → Module.End ℂ X.carrier}
    (hπ : CompleteOrthogonalIdempotents π) {level : ι → ℕ}
    (hrep : ∀ a h v, π a (X.rep h v) = X.rep h (π a v))
    (hsign : ∀ a v, π a (X.sign v) = X.sign (π a v))
    (hπL : ∀ a T z v, π a (L T z v) = L T z (π a v))
    (hdiff : ∀ T (x : ConfigPoint n 2), x.X = 0 → ∀ k, ∀ v ∈ levelSpace π level k,
      X.diff T x v - L T x v ∈ levelSpace π level (k + 1)) {e : ℤ} (he : lowest X.rep e = ⊥) :
    ∃ Z : MixedFactorization (configurationSpace n 2) (potential n), IsUnipotent Z ∧
      Nonempty ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj Z ≅
        (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X) := by
  let o := origin n 2
  have hframe : ∀ z : (configurationSpace n 2).Point, z.X = 0 → (framePoint 0 z).X = 0 :=
    fun z hz => (framePoint_X 0 z).trans ((congrArg (· * _)
      ((congrArg (_ * ·) hz).trans (Matrix.mul_zero _))).trans (Matrix.zero_mul _))
  have hframe' : ∀ (z : (configurationSpace n 2).Point) T, L T (framePoint 0 (scale 0 z)) = L T o :=
    fun z T => hL' _ _ (hframe _ (scale_zero_X z)) ((framePoint_g 0 0 _).trans (inv_mul_cancel _))
      ((framePoint_Y 0 0 _).trans (zero_smul _ _)) T
  have hodd : ∀ v, L ∅ o (X.sign v) = -X.sign (L ∅ o v) := fun v => by
    rw [hL.parity, Finset.card_empty, Nat.cast_zero, add_zero, zpow_one, neg_one_smul, neg_neg]
  have hdeg : ∀ (s : StrongGroup (GL (Fin n) ℂ) n 2) v,
      L ∅ o (X.rep ((coordinateSection 0).forget (strongIncl _ n 2 s)) v) =
        (s.2.2.2 : ℂ) • X.rep ((coordinateSection 0).forget (strongIncl _ n 2 s)) (L ∅ o v) := by
    intro s v
    let s' : StrongGroup (GL (Fin n) ℂ) n 2 := (borelDiag (s.2.1 0), s.2)
    have h := hL.equivariant s' ∅ o v
    rw [hL' (strongIncl _ n 2 s' • o) o ((smul_X ..).trans (by simp [o, origin]))
      ((smul_g ..).trans (by simp [o, origin, s', strongIncl]))
        ((smul_Y ..).trans (by simp [o, origin])), zpow_one] at h
    have h₁ : (monomialWeight _ (∅ : Finset (Root n 2)) s' : ℂ) = 1 := by simp [monomialWeight]
    rw [h₁, one_mul] at h
    exact h
  have hd : ∀ T (z : (configurationSpace n 2).Point), z.X = 0 → ∀ k, ∀ v ∈ levelSpace π level k,
      X.diff T (framePoint 0 z) v ∈ levelSpace π level k := fun T z hz k v hv => by
    rw [← sub_add_cancel (X.diff T (framePoint 0 z) v) (L T (framePoint 0 z) v)]
    exact add_mem (levelSpace_antitone level k.le_succ (hdiff T _ (hframe z hz) k v hv))
      (mem_levelSpace.2 fun a ha => (hπL a T _ v).trans
        ((congrArg _ (mem_levelSpace.1 hv a ha)).trans (map_zero _)))
  have hd' : ∀ T (z : (configurationSpace n 2).Point) k, ∀ v ∈ levelSpace π level k,
      X.diff T (framePoint 0 (scale 0 z)) v - L T o v ∈ levelSpace π level (k + 1) := by
    intro T z k v hv
    rw [← hframe' z]
    exact hdiff T _ (hframe _ (scale_zero_X z)) k v hv
  let M := (coordinateSection (0 : Fin 2)).trivialise X
  have hG : ∀ g, M.rep (g, 1, 1) = 1 := fun g =>
    LinearMap.ext fun w => StrongSection.trivialise_rep_left _ X g w
  suffices h : ∃ (m : ℕ) (ψ : Fin m → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ) (q : Fin m → ℕ),
      Nonempty (LeadingContraction M ψ q) by
    obtain ⟨m, ψ, q, ⟨C⟩⟩ := h
    obtain ⟨Z, hZ, ⟨i⟩⟩ := C.exists_isUnipotent hG (lowest_trivialise_eq_bot 0 he)
    exact ⟨Z, hZ, ⟨i ≪≫ (CategoryTheory.Quotient.functor _).mapIso
      ((coordinateSection (0 : Fin 2)).trivialiseIso X).symm⟩⟩
  let E' : Submodule ℂ M.carrier := E
  have : FiniteDimensional ℂ E' := inferInstanceAs (FiniteDimensional ℂ E)
  let π' : ι → Module.End ℂ M.carrier := π
  let base : Module.End ℂ M.carrier := L ∅ o
  let d (T : Finset (Root n 2)) (z : (configurationSpace n 2).Point) : Module.End ℂ M.carrier :=
    X.diff T (framePoint 0 z)
  have htot : ∀ (v : M.carrier) T z, (cochainTotal M (constC v)).1 T z =
      (ceC M.rational (constC v)).1 T z + d T z v := fun v T z =>
    congrArg (_ + ·) ((congrFun (congrFun (coe_actC_constC M.diff _ v) T) z).trans
      (trivialise_diff (X := X) 0 T z v))
  refine exists_leadingContraction (base := base) (E := E') (π := π') hG hL₀ hodd hdeg hE hπ level
    (fun a h v => hrep a _ v) hsign (fun a v => hπL a _ _ v) (fun T z hz k v hv => ?_)
      (fun z k v hv => ?_) fun a z z' k v hv => ?_
  · have h := ceC_constC_mem (S := configurationSpace n 2) M.rational v
      (Q := levelSpace π' level k) (fun h => mem_levelSpace.2 fun a ha => (hrep a _ v).trans
        ((congrArg _ (mem_levelSpace.1 hv a ha)).trans (map_zero _))) T z
    exact Set.mem_of_eq_of_mem (htot v T z) (add_mem h (hd T z hz k v hv))
  · have h := ceC_constC_empty (S := configurationSpace n 2) M.rational v (scale 0 z)
    exact Set.mem_of_eq_of_mem (congrArg (· - base v) ((htot v ∅ (scale 0 z)).trans
      ((congrArg (· + _) h).trans (zero_add _)))) (hd' ∅ z k v hv)
  · have h := ceC_constC_eq (S := configurationSpace n 2) M.rational v {a} (scale 0 z) (scale 0 z')
    exact Set.mem_of_eq_of_mem ((congrArg₂ (· - ·) ((htot v {a} (scale 0 z)).trans
      (congrArg (· + _) h)) (htot v {a} (scale 0 z'))).trans ((add_sub_add_left_eq_sub _ _ _).trans
        (sub_sub_sub_cancel_right _ _ _).symm)) (sub_mem (hd' {a} z k v hv) (hd' {a} z' k v hv))

end FurtherNotions.OblomkovRozansky
